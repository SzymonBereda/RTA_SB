# PROJEKT  -  portfel: Pekao (peo) + PZU (pzu),  wagi w = (0.5, 0.5)
#
# Wymagane pakiety: zoo xts moments forecast tseries rugarch rmgarch copula
#                   MASS knitr ggplot2   
# W katalogu roboczym musi byc: wig20.Rdata

setwd("~/Downloads/Block2codes")

#install.packages(c("zoo","xts","moments","forecast","tseries","rugarch","rmgarch","copula","MASS","knitr","ggplot2","gsl"))

# Uwaga macOS + R 4.4: jesli 'copula' nie chce sie zaladowac przez brak 'gsl',
# install.packages("https://cran.r-project.org/bin/macosx/big-sur-arm64/contrib/4.4/gsl_2.1-8.tgz", repos=NULL)
rm(list = ls()); set.seed(7)
suppressWarnings(Sys.setlocale("LC_ALL", "English"))
library(zoo); library(xts); library(moments); library(forecast); library(tseries)
library(rugarch); library(rmgarch); library(copula); library(MASS)
library(knitr); library(ggplot2)

# 0. FUNKCJE POMOCNICZE (z Block2Functions.R)

# VaR/ES z macierzy losowan MC (H x Nsim) dla zwrotow skumulowanych
RdrawsToVaRES <- function(Rdraws, p){
  H    <- dim(Rdraws)[1]
  Nsim <- dim(Rdraws)[2]
  RdrawsC <- apply(Rdraws, 2, cumsum)
  VaR <- ES <- rep(NaN, H)
  M0  <- floor(Nsim * p)
  for (h in 1:H){
    temp   <- sort(RdrawsC[h, ])
    VaR[h] <- temp[M0]
    ES[h]  <- mean(temp[1:M0])
  }
  list(VaR = VaR, ES = ES)
}

# --- rolling VaR/ES (do backtestingu, sekcja E) ---
NORMfct <- function(y, M, R, p = 0.05){
  T <- length(y); VaR <- ES <- rep(NA, M)
  for (i in 1:M){
    z <- tail(y[1:(T-1-M+i)], R); m <- mean(z); s <- sd(z)
    VaR[i] <- qnorm(p)*s + m; ES[i] <- m - s*dnorm(qnorm(p))/p
  }
  list(VaR = zoo(VaR, tail(index(y), M)), ES = zoo(ES, tail(index(y), M)))
}
HSfct <- function(y, M, R, p = 0.05){
  T <- length(y); VaR <- ES <- rep(NA, M); N0 <- floor(R*p)
  for (i in 1:M){
    z <- sort(coredata(tail(y[1:(T-1-M+i)], R)))
    VaR[i] <- z[N0]; ES[i] <- mean(z[1:N0])
  }
  list(VaR = zoo(VaR, tail(index(y), M)), ES = zoo(ES, tail(index(y), M)))
}
Tfct <- function(y, M, R, p = 0.05, v = 5){
  T <- length(y); VaR <- ES <- rep(NA, M); qf <- function(x) qdist("std", p=x, shape=v)
  for (i in 1:M){
    z <- tail(y[1:(T-1-M+i)], R); m <- mean(z); s <- sd(z)
    VaR[i] <- m + s*qdist("std", p, shape=v); ES[i] <- m + s*(1/p*integrate(qf,0,p)$value)
  }
  list(VaR = zoo(VaR, tail(index(y), M)), ES = zoo(ES, tail(index(y), M)))
}
EWMAfct <- function(y, M, R, p = 0.05, lambda = 0.94){
  T <- length(y); VaR <- ES <- rep(NA, M)
  for (i in 1:M){
    z <- tail(y[1:(T-1-M+i)], R); m <- mean(z); zs <- coredata(z) - m
    vv <- numeric(R); vv[1] <- var(zs)
    for (t in 2:R) vv[t] <- lambda*vv[t-1] + (1-lambda)*zs[t-1]^2
    s <- sqrt(lambda*vv[R] + (1-lambda)*zs[R]^2)
    VaR[i] <- qnorm(p)*s + m; ES[i] <- m - s*dnorm(qnorm(p))/p
  }
  list(VaR = zoo(VaR, tail(index(y), M)), ES = zoo(ES, tail(index(y), M)))
}
# eGARCH rolling (powolne)
GARCHfct <- function(y, M, R, p = 0.05, v = 5){
  T <- length(y); a0 <- 0.05; b0 <- 0.94; w0 <- var(y)*(1-a0-b0)
  VaR <- ES <- rep(NA, M); qf <- function(x) qdist("std", p=x, shape=v)
  for (i in 1:M){
    z <- tail(y[1:(T-1-M+i)], R)
    spec <- ugarchspec(variance.model=list(model="sGARCH", garchOrder=c(1,1)),
                       mean.model=list(armaOrder=c(0,0), include.mean=TRUE),
                       distribution.model="std",
                       start.pars=list(omega=w0, alpha1=a0, beta1=b0),
                       fixed.pars=list(shape=v))
    fit <- ugarchfit(data=z, spec=spec, solver="hybrid")
    w0 <- fit@fit$coef["omega"]; a0 <- fit@fit$coef["alpha1"]; b0 <- fit@fit$coef["beta1"]
    fct <- ugarchforecast(fit, data=z, n.ahead=1); sig <- sigma(fct); mu <- fitted(fct)
    VaR[i] <- mu + sig*qdist("std", p, shape=v); ES[i] <- mu + sig*(1/p*integrate(qf,0,p)$value)
  }
  list(VaR = zoo(VaR, tail(index(y), M)), ES = zoo(ES, tail(index(y), M)))
}

# 4 testy backtestingowe -> p-values
backtest <- function(realized, VaR, p){
  HR <- as.numeric(coredata(realized) < coredata(VaR)); M <- length(HR)
  n1 <- sum(HR); n0 <- M - n1; a <- mean(HR)
  # Kupiec (unconditional coverage)
  stat_uc <- if (n1 == 0) -2*log((1-p)^n0) else -2*log((p/a)^n1 * ((1-p)/(1-a))^n0)
  p_uc <- 1 - pchisq(stat_uc, 1)
  # Christoffersen: independence + conditional coverage
  HR0 <- HR[2:M]; HR1 <- HR[1:(M-1)]
  n00 <- sum(!HR1 & !HR0); n01 <- sum(!HR1 & HR0); n10 <- sum(HR1 & !HR0); n11 <- sum(HR1 & HR0)
  pi01 <- ifelse((n00+n01)>0, n01/(n00+n01), 0); pi11 <- ifelse((n10+n11)>0, n11/(n10+n11), 0)
  pi <- (n01+n11)/(n00+n01+n10+n11)
  num <- pi^(n01+n11) * (1-pi)^(n00+n10)
  den <- pi01^n01 * pi11^n11 * (1-pi01)^n00 * (1-pi11)^n10
  stat_ind <- if (den > 0 && num > 0) -2*log(num/den) else 0
  p_ind <- 1 - pchisq(stat_ind, 1)
  stat_cc <- stat_uc + stat_ind; p_cc <- 1 - pchisq(stat_cc, 2)
  # Christoffersen-Pelletier (Weibull vs Exp na czasach miedzy przekroczeniami)
  tau <- which(HR == 1); d <- diff(tau); p_chp <- NA
  if (length(d) >= 5 && sd(d) > 0)
    p_chp <- tryCatch({
      fW <- fitdistr(d, "weibull", method="BFGS"); fE <- fitdistr(d, "exponential")
      1 - pchisq(2*(fW$loglik - fE$loglik), 1)}, error = function(e) NA)
  c(exc = n1, exp = round(p*M,1), Kupiec = p_uc, Christ1 = p_ind, Christ2 = p_cc, ChP = p_chp)
}

# 1. DANE I PORTFEL

load("wig20.Rdata")                       # obiekt 'data' (zoo)
dates <- index(data)
startDate <- as.Date("2005-01-01"); endDate <- as.Date("2050-01-01")
y  <- window(data, start = startDate, end = endDate)
y  <- na.omit(y[, c("peo", "pzu")])       # <-- nasz portfel
dy <- 100*diff(log(y))                    # log-zwroty skladnikow [%]
w  <- c(0.5, 0.5)                         # wagi
r  <- zoo(coredata(dy) %*% w, index(dy))  # zwrot portfela
R  <- as.numeric(coredata(r))
P  <- exp(cumsum(r/100))                  # wartosc inwestycji


# A. OPIS ZWROTOW
# szereg czasowy, momenty, QQ, ACF, ACF kwadratow

par(mfrow = c(2,1), cex = 0.75, bty = "l")
plot(P, main = "Wartosc inwestycji (peo+pzu 50/50)")
plot(r, main = "Log-zwroty portfela [%]"); abline(h = 0)

# momenty (mu, sig w skali rocznej)
Nyear <- 365/as.numeric(mean(diff(dates)))
mom <- data.frame(value = c(
  N = length(R), mu = mean(R)*Nyear, sig = sd(R)*sqrt(Nyear),
  min = min(R), max = max(R), skew = skewness(R), kurt = kurtosis(R),
  JB = as.numeric(jarque.bera.test(R)$statistic)))
print(kable(mom, digits = 3))

# ACF zwrotow i kwadratow (klastrowanie zmiennosci)
par(mfrow = c(1,2), cex = 0.7, bty = "l")
Acf(R,   main = "ACF zwrotow")
Acf(R^2, main = "ACF kwadratow zwrotow")
print(Box.test(R,   lag = 1,  type = "Ljung-Box"))
print(Box.test(R^2, lag = 20, type = "Ljung-Box"))

# QQ plot wzgledem t-Studenta
Rstar <- (R - mean(R))/sd(R)
v_qq  <- 4 + 6/(kurtosis(R) - 3)
q     <- seq(1/length(Rstar), 1 - 1/length(Rstar), 1/length(Rstar))
QQ <- data.frame(Qemp = quantile(Rstar, q), Qteo = qdist("std", p = q, shape = v_qq))
print(ggplot(QQ) + geom_point(aes(Qemp, Qteo), shape = 23, col = "blue") +
        geom_abline(intercept = 0, slope = 1) + theme_light() + labs(title = "QQ plot (t-Student)"))

# B. NAJLEPSZY UNIVARIATE GARCH
# estymaty parametrow, sd warunkowe, metody doboru modelu

# GARCH(1,1)-norm jako punkt wyjscia
spec0 <- ugarchspec(variance.model = list(model="sGARCH", garchOrder=c(1,1)),
                    mean.model = list(armaOrder=c(0,0), include.mean=TRUE),
                    distribution.model = "norm")
fit0  <- ugarchfit(data = r, spec = spec0)
print(fit0)
sigGARCH <- as.zoo(sigma(fit0))
sig2eq   <- fit0@fit$coef["omega"]/(1 - fit0@fit$coef["alpha1"] - fit0@fit$coef["beta1"])

# dobor rzedow GARCH(p,q) wg SIC (rozklad t-Studenta)
LagSel <- function(x, Pmax=4, Qmax=4, crit="SIC", dist="std"){
  IC <- matrix(NA, Pmax, Qmax+1)
  for (pp in 1:Pmax) for (qq in 0:Qmax){
    sp <- ugarchspec(variance.model=list(model="sGARCH", garchOrder=c(pp,qq)),
                     mean.model=list(armaOrder=c(0,0), include.mean=TRUE),
                     distribution.model=dist)
    ft <- ugarchfit(data=x, spec=sp)
    IC[pp, qq+1] <- if (crit=="AIC") infocriteria(ft)[1] else if (crit=="SIC") infocriteria(ft)[2] else infocriteria(ft)[4]
  }
  rownames(IC) <- paste0("p=",1:Pmax); colnames(IC) <- paste0("q=",0:Qmax); IC
}
print(kable(LagSel(r, 4, 4, "SIC", "std"), digits = 3))

# porownanie rozszerzen: GARCH / eGARCH / gjrGARCH / GARCH-in-mean (t-Student)
pq <- c(1,1); PQ <- c(0,0); dist <- "std"
fit1   <- ugarchfit(data=r, spec=ugarchspec(variance.model=list(model="sGARCH",   garchOrder=pq),
                                            mean.model=list(armaOrder=PQ, include.mean=TRUE), distribution.model=dist))
fit.e  <- ugarchfit(data=r, spec=ugarchspec(variance.model=list(model="eGARCH",   garchOrder=pq),
                                            mean.model=list(armaOrder=PQ, include.mean=TRUE), distribution.model=dist))
fit.gjr<- ugarchfit(data=r, spec=ugarchspec(variance.model=list(model="gjrGARCH", garchOrder=pq),
                                            mean.model=list(armaOrder=PQ, include.mean=TRUE), distribution.model=dist))
fit.m  <- ugarchfit(data=r, spec=ugarchspec(variance.model=list(model="gjrGARCH", garchOrder=pq),
                                            mean.model=list(armaOrder=PQ, include.mean=TRUE, archm=TRUE), distribution.model=dist))
IC <- cbind(infocriteria(fit1), infocriteria(fit.e), infocriteria(fit.gjr), infocriteria(fit.m))
colnames(IC) <- c("GARCH","eGARCH","gjrGARCH","GARCH-in-mean")
print(kable(IC, digits = 3))

# najlepszy model (gjrGARCH-in-mean, t-Student) - mozesz zmienic wg tabeli IC
fit2 <- fit.m
v    <- fit2@fit$coef["shape"]
plot(as.zoo(sigma(fit2)), main = "Warunkowe odchylenie std. (najlepszy GARCH)")

# D (czesc 1/3). VaR/ES UNIVARIATE dla H=1..10  (Normal, t, HS, EWMA, GARCH)
# Losowania MC zachowujemy, by policzyc VaR/ES dla p=5% i p=1%.

H <- 10; Nsim <- 10000
m <- mean(R); s <- sd(R)

# --- draws (niezalezne od p) ---
Rdraws_t   <- matrix(rdist("std", Nsim*H, mu=m, sigma=s, shape=5), H, Nsim)          # t-Student MC
Rdraws_hs  <- matrix(sample(R, Nsim*H, replace=TRUE), H, Nsim)                        # HS bootstrap
sim2       <- ugarchsim(fit2, n.sim=H, n.start=0, m.sim=Nsim, startMethod="sample")   # GARCH MC
Rdraws_gar <- fitted(sim2)

# --- EWMA: 1-krokowa sigma (do square-root-of-time) ---
lambda <- 0.94; tmp <- numeric(length(R)); tmp[1] <- var(R)
for (t in 2:length(R)) tmp[t] <- lambda*tmp[t-1] + (1-lambda)*R[t-1]^2
sE <- sqrt(lambda*tmp[length(R)] + (1-lambda)*R[length(R)]^2)

# funkcja skladajaca VaR/ES (jako STRATY, czyli -VaR) dla zadanego p
build_uni <- function(p){
  VaRn <- sqrt(1:H)*qnorm(p)*s  + (1:H)*m
  ESn  <- (1:H)*m - sqrt(1:H)*s *dnorm(qnorm(p))/p
  VaRe <- sqrt(1:H)*qnorm(p)*sE + (1:H)*m                 # EWMA (ogony normalne, SQRT)
  ESe  <- (1:H)*m - sqrt(1:H)*sE*dnorm(qnorm(p))/p
  tt <- RdrawsToVaRES(Rdraws_t,   p)
  hs <- RdrawsToVaRES(Rdraws_hs,  p)
  gg <- RdrawsToVaRES(Rdraws_gar, p)
  list(VaR = cbind(HS=hs$VaR, tStud=tt$VaR, Normal=VaRn, EWMA=VaRe, GARCH=gg$VaR),
       ES  = cbind(HS=hs$ES,  tStud=tt$ES,  Normal=ESn,  EWMA=ESe,  GARCH=gg$ES))
}

# D (czesc 2/3). MGARCH: GO-GARCH i DCC-GARCH  -> VaR/ES portfela
# GO-GARCH
specGO <- gogarchspec(mean.model=list(model="constant"),
                      variance.model=list(model="gjrGARCH", garchOrder=c(1,1)),
                      distribution.model="mvnorm")
fitGO  <- gogarchfit(specGO, dy)
simGO  <- gogarchsim(fitGO, n.sim=H, m.sim=Nsim, startMethod="sample")
drawsGO <- simGO@msim$seriesSim
Rdraws_go <- matrix(NA, H, Nsim); for (mm in 1:Nsim) Rdraws_go[,mm] <- drawsGO[[mm]] %*% w

# DCC-GARCH
specU  <- ugarchspec(variance.model=list(model="gjrGARCH", garchOrder=c(1,1)),
                     mean.model=list(armaOrder=c(0,0), include.mean=TRUE), distribution.model="std")
specDCC <- dccspec(multispec(c(specU, specU)), dccOrder=c(1,1), model="DCC")
fitDCC  <- dccfit(specDCC, dy)
simDCC  <- dccsim(fitDCC, n.sim=H, m.sim=Nsim, startMethod="sample", rseed=7)
drawsDCC <- simDCC@msim$simX
Rdraws_dcc <- matrix(NA, H, Nsim); for (mm in 1:Nsim) Rdraws_dcc[,mm] <- drawsDCC[[mm]] %*% w

# C. NAJLEPSZA KOPULA   (+ D czesc 3/3: VaR/ES z kopuly)
# do pokazania: porownanie kopul (LL), symulacja vs realizacje (scatter)

# brzegowe: rozklad normalny (standaryzacja)
m1 <- mean(dy[,1]); s1 <- sd(dy[,1]); U <- pdist("norm", (dy[,1]-m1)/s1)
m2 <- mean(dy[,2]); s2 <- sd(dy[,2]); V <- pdist("norm", (dy[,2]-m2)/s2)
UV <- as.matrix(cbind(U, V))

# dopasowanie i porownanie 5 kopul po log-likelihood
copulas <- list(Normal = normalCopula(), t = tCopula(dispstr="un"),
                Gumbel = gumbelCopula(), Clayton = claytonCopula(), Frank = frankCopula())
LLtab <- data.frame(copula = names(copulas), logLik = NA, par = NA)
fits  <- list()
for (k in seq_along(copulas)){
  fk <- tryCatch({
    sv <- fitCopula(copulas[[k]], UV, method="itau")@estimate
    fitCopula(copulas[[k]], UV, method="ml", start=sv)
  }, error = function(e) NULL)
  fits[[names(copulas)[k]]] <- fk
  if (!is.null(fk)){ LLtab$logLik[k] <- fk@loglik; LLtab$par[k] <- paste(round(fk@estimate,3), collapse=", ") }
}
print(kable(LLtab, digits = 3))
best <- names(which.max(sapply(fits, function(f) if (is.null(f)) -Inf else f@loglik)))
CopEst <- fits[[best]]
cat("Najlepsza kopula:", best,
    ifelse(best %in% c("Normal","t"), "(eliptyczna)", "(archimedesowa)"), "\n")

# symulacja z najlepszej kopuly -> obserwowalne (brzegowe normalne)
UVsim <- rCopula(Nsim*H, CopEst@copula)
XYsim <- cbind(qdist("norm", UVsim[,1])*s1 + m1, qdist("norm", UVsim[,2])*s2 + m2)
par(mfrow = c(1,2), cex = 0.7, bty = "l")
plot(coredata(dy), main = "Realizacje")
plot(XYsim[1:nrow(dy), ], col = "red", main = paste("Symulacja z kopuly:", best))
Rdraws_cop <- matrix(XYsim %*% w, H, Nsim)

# D (zlozenie). TABELA VaR/ES dla H=1 i H=10, p=5% i 1%, wszystkie metody

assemble <- function(p){
  uni <- build_uni(p)
  go  <- RdrawsToVaRES(Rdraws_go,  p)
  dcc <- RdrawsToVaRES(Rdraws_dcc, p)
  cop <- RdrawsToVaRES(Rdraws_cop, p)
  VaR <- cbind(uni$VaR, GO_GARCH = go$VaR, DCC = dcc$VaR, Copula = cop$VaR)
  ES  <- cbind(uni$ES,  GO_GARCH = go$ES,  DCC = dcc$ES,  Copula = cop$ES)
  list(VaR = VaR, ES = ES)
}
for (p in c(0.05, 0.01)){
  out <- assemble(p)
  cat("\n############ VaR (strata) dla p =", p*100, "% ############\n")
  print(kable(data.frame(H = c(1, H), -out$VaR[c(1, H), ]), digits = 2, row.names = FALSE))
  cat("\n############ ES (strata) dla p =", p*100, "% ############\n")
  print(kable(data.frame(H = c(1, H), -out$ES[c(1, H), ]),  digits = 2, row.names = FALSE))
}

# E. BACKTESTING + TABELA SUMMARY

p <- 0.05; M <- 250; Rw <- 500           # poziom tolerancji, dlugosc backtestingu, okno
realized <- tail(r, M)

methods <- list(
  "Historical simulation" = HSfct(r, M, Rw, p),
  "Normal distribution"   = NORMfct(r, M, Rw, p),
  "t-Stud. Distribution"  = Tfct(r, M, Rw, p, v = 5),
  "EWMA norm."            = EWMAfct(r, M, Rw, p, lambda = 0.94),
  "GARCH t-Stud."       = GARCHfct(r, M, Rw, p, v = 5)   # <- (powolne)
)

res <- t(sapply(methods, function(mm) backtest(realized, mm$VaR, p)))
res <- as.data.frame(res)
cat("\n############ E. Backtesting (p-values; p=5%, M=250, R=500) ############\n")
print(kable(res, digits = 3))

# tabela summary: TRUE = przeszedl (p-value > 0.05)
pass <- data.frame(
  Kupiec  = res$Kupiec  > 0.05,
  Christ1 = res$Christ1 > 0.05,
  Christ2 = res$Christ2 > 0.05,
  ChP     = ifelse(is.na(res$ChP), NA, res$ChP > 0.05))
rownames(pass) <- rownames(res)
cat("\n############ Tabela summary (V = pass) ############\n")
print(ifelse(is.na(as.matrix(pass)), "-", ifelse(as.matrix(pass), "V", "x")))

# wykres VaR/ES vs realizacje (przyklad: EWMA)
plot(realized, main = "Portfel vs VaR/ES (EWMA)"); abline(h = 0)
lines(methods[["EWMA norm."]]$VaR, col = "red",  lwd = 2)
lines(methods[["EWMA norm."]]$ES,  col = "blue", lwd = 2)
  