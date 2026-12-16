package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type brownianEndpoint struct {
	infinite int
	value    *big.Rat
}

type brownianPathSimulation struct {
	sigma2       *big.Rat
	delta        *big.Rat
	variance     *big.Rat
	scale        *big.Rat
	scaleExact   bool
	scaleExpr    string
	driftPerStep *big.Rat
	initial      *big.Rat
	zValues      []*big.Rat
}

func BrownianDataString(sigma2Expr string) (string, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = ordinary Brownian motion",
		"diffusion_coefficient = "+ratExpr(sigma2),
		"X(t) = Normal(0, "+ratExpr(sigma2)+"*t)",
		"increment = X(s+t)-X(s) ~ Normal(0, "+ratExpr(sigma2)+"*t)",
		"independent_increments = true",
		"stationary_increments = true",
		"continuous_paths = true",
		"pdf = 1/sqrt(2*pi*"+ratExpr(sigma2)+"*t)*exp(-x^2/(2*"+ratExpr(sigma2)+"*t))",
		"cdf = Phi(x/sqrt("+ratExpr(sigma2)+"*t))",
		"source = M343 Book 5 lines 2763-2773",
	), nil
}

func BrownianPathString(sigma2Expr, deltaExpr, zValuesExpr string, opts ...string) (string, error) {
	initialExpr := "0"
	if len(opts) > 1 {
		return "", fmt.Errorf("usage: brownian_path(sigma2, delta, [z_i][, x0])")
	}
	if len(opts) == 1 && strings.TrimSpace(opts[0]) != "" {
		initialExpr = opts[0]
	}
	sim, err := newBrownianPathSimulation(sigma2Expr, deltaExpr, zValuesExpr, "0", initialExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = ordinary Brownian path simulation",
		"source = M343 Book 5 lines 3406-3437",
		"sigma2 = "+ratExpr(sim.sigma2),
		"delta = "+ratExpr(sim.delta),
		"increment_distribution = Normal(0, "+ratExpr(sim.variance)+")",
		"increment_scale = sqrt("+ratExpr(sim.variance)+") = "+sim.scaleExpr,
		"initial = "+ratExpr(sim.initial),
		"z_observations = "+formatRatVector(sim.zValues),
		"rows = "+formatBrownianPathRows(sim, "x", false),
	), nil
}

func DriftedBrownianPathString(muExpr, sigma2Expr, deltaExpr, zValuesExpr string, opts ...string) (string, error) {
	initialExpr := "0"
	if len(opts) > 1 {
		return "", fmt.Errorf("usage: drifted_brownian_path(mu, sigma2, delta, [z_i][, d0])")
	}
	if len(opts) == 1 && strings.TrimSpace(opts[0]) != "" {
		initialExpr = opts[0]
	}
	sim, err := newBrownianPathSimulation(sigma2Expr, deltaExpr, zValuesExpr, muExpr, initialExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = Brownian path simulation with drift",
		"source = M343 Book 5 lines 3441-3457",
		"mu = "+ratExpr(probQuo(sim.driftPerStep, sim.delta)),
		"sigma2 = "+ratExpr(sim.sigma2),
		"delta = "+ratExpr(sim.delta),
		"drift_increment = mu*delta = "+ratExpr(sim.driftPerStep),
		"stochastic_scale = sqrt("+ratExpr(sim.variance)+") = "+sim.scaleExpr,
		"increment_formula = "+ratExpr(sim.driftPerStep)+" + "+sim.scaleExpr+"*z",
		"initial = "+ratExpr(sim.initial),
		"z_observations = "+formatRatVector(sim.zValues),
		"rows = "+formatBrownianPathRows(sim, "d", false),
	), nil
}

func GeometricBrownianPathString(sigma2Expr, deltaExpr, initialExpr, zValuesExpr string) (string, error) {
	sim, err := newBrownianPathSimulation(sigma2Expr, deltaExpr, zValuesExpr, "0", "0")
	if err != nil {
		return "", err
	}
	initial, err := parsePositiveRat(initialExpr, "geometric Brownian initial value")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = geometric Brownian path simulation",
		"source = M343 Book 5 lines 3466-3480 and 6162-6172",
		"sigma2 = "+ratExpr(sim.sigma2),
		"delta = "+ratExpr(sim.delta),
		"underlying_increment_distribution = Normal(0, "+ratExpr(sim.variance)+")",
		"underlying_increment_scale = sqrt("+ratExpr(sim.variance)+") = "+sim.scaleExpr,
		"initial = "+ratExpr(initial),
		"relationship = Z(t) = initial*exp(X(t))",
		"z_observations = "+formatRatVector(sim.zValues),
		"rows = "+formatBrownianPathRowsWithGeometric(sim, initial),
	), nil
}

func BrownianIntervalProbabilityString(sigma2Expr, timeExpr, lowerExpr, upperExpr string) (string, error) {
	sigma2, time, variance, err := brownianVarianceAtTime(sigma2Expr, timeExpr)
	if err != nil {
		return "", err
	}
	lower, upper, err := parseBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	prob := brownianNormalIntervalProbability(big.NewRat(0, 1), variance, lower, upper)
	return formatBlumFields(
		"process = ordinary Brownian motion",
		"diffusion_coefficient = "+ratExpr(sigma2),
		"time = "+ratExpr(time),
		"distribution = X("+ratExpr(time)+") ~ Normal(0, "+ratExpr(variance)+")",
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"source = M343 Book 5 lines 2811-2845",
	), nil
}

func BrownianMarkovIntervalProbabilityString(sigma2Expr, t1Expr, x1Expr, t2Expr, lowerExpr, upperExpr string) (string, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return "", err
	}
	t1, err := parseNonNegativeRat(t1Expr, "conditioning time")
	if err != nil {
		return "", err
	}
	t2, err := parsePositiveRat(t2Expr, "future time")
	if err != nil {
		return "", err
	}
	if t2.Cmp(t1) <= 0 {
		return "", fmt.Errorf("future time must be greater than conditioning time")
	}
	x1, err := parseExactRationalStandalone(x1Expr, "conditioning position")
	if err != nil {
		return "", err
	}
	lower, upper, err := parseBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	delta := probSub(t2, t1)
	variance := probMul(sigma2, delta)
	prob := brownianNormalIntervalProbability(x1, variance, lower, upper)
	return formatBlumFields(
		"process = ordinary Brownian motion",
		"conditioning = X("+ratExpr(t1)+") = "+ratExpr(x1),
		"future_time = "+ratExpr(t2),
		"increment_variance = "+ratExpr(sigma2)+"*("+ratExpr(delta)+") = "+ratExpr(variance),
		"conditional_distribution = X("+ratExpr(t2)+") | X("+ratExpr(t1)+")="+ratExpr(x1)+" ~ Normal("+ratExpr(x1)+", "+ratExpr(variance)+")",
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"source = M343 Book 5 lines 2865-2891",
	), nil
}

func BrownianBridgeDataString(sigma2Expr, t1Expr, x1Expr, t2Expr, x2Expr, tExpr string) (string, error) {
	_, t1, x1, t2, x2, t, mean, variance, err := brownianBridgeMoments(sigma2Expr, t1Expr, x1Expr, t2Expr, x2Expr, tExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = Brownian bridge conditional distribution",
		"conditioning = X("+ratExpr(t1)+") = "+ratExpr(x1)+", X("+ratExpr(t2)+") = "+ratExpr(x2),
		"time = "+ratExpr(t),
		"mean = "+ratExpr(mean),
		"variance = "+ratExpr(variance),
		"distribution = X("+ratExpr(t)+") | endpoints ~ Normal("+ratExpr(mean)+", "+ratExpr(variance)+")",
		"mean_formula = (x1*(t2-t)+x2*(t-t1))/(t2-t1)",
		"variance_formula = ((t2-t)*(t-t1)/(t2-t1))*sigma^2",
		"source = M343 Book 5 lines 2918-2924",
	), nil
}

func BrownianBridgeIntervalProbabilityString(sigma2Expr, t1Expr, x1Expr, t2Expr, x2Expr, tExpr, lowerExpr, upperExpr string) (string, error) {
	_, t1, x1, t2, x2, t, mean, variance, err := brownianBridgeMoments(sigma2Expr, t1Expr, x1Expr, t2Expr, x2Expr, tExpr)
	if err != nil {
		return "", err
	}
	lower, upper, err := parseBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	prob := brownianNormalIntervalProbability(mean, variance, lower, upper)
	return formatBlumFields(
		"process = Brownian bridge conditional probability",
		"conditioning = X("+ratExpr(t1)+") = "+ratExpr(x1)+", X("+ratExpr(t2)+") = "+ratExpr(x2),
		"time = "+ratExpr(t),
		"conditional_distribution = Normal("+ratExpr(mean)+", "+ratExpr(variance)+")",
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"source = M343 Book 5 lines 2918-2924",
	), nil
}

func BrownianHittingDataString(sigma2Expr, levelExpr string) (string, error) {
	sigma2, level, err := parseBrownianHittingInputs(sigma2Expr, levelExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = ordinary Brownian motion",
		"hitting_time = W_"+ratExpr(level),
		"cdf = P(W_"+ratExpr(level)+"<=w) = 2*(1 - Phi("+ratExpr(level)+"/sqrt("+ratExpr(sigma2)+"*w)))",
		"survival = P(W_"+ratExpr(level)+">w) = 2*Phi("+ratExpr(level)+"/sqrt("+ratExpr(sigma2)+"*w)) - 1",
		"pdf = "+ratExpr(level)+"/(sqrt("+ratExpr(sigma2)+")*w*sqrt(2*pi*w))*exp(-"+ratExpr(probMul(level, level))+"/(2*"+ratExpr(sigma2)+"*w))",
		"eventual_hit_probability = 1",
		"mean = inf",
		"source = M343 Book 5 lines 3007-3123",
	), nil
}

func BrownianHittingCDFString(sigma2Expr, levelExpr, timeExpr string) (string, error) {
	sigma2, level, err := parseBrownianHittingInputs(sigma2Expr, levelExpr)
	if err != nil {
		return "", err
	}
	time, err := parsePositiveRat(timeExpr, "hitting-time evaluation time")
	if err != nil {
		return "", err
	}
	return "2*(1 - Phi(" + brownianStandardScore(level, big.NewRat(0, 1), probMul(sigma2, time)) + "))", nil
}

func BrownianHittingSurvivalString(sigma2Expr, levelExpr, timeExpr string) (string, error) {
	sigma2, level, err := parseBrownianHittingInputs(sigma2Expr, levelExpr)
	if err != nil {
		return "", err
	}
	time, err := parsePositiveRat(timeExpr, "hitting-time evaluation time")
	if err != nil {
		return "", err
	}
	return "2*Phi(" + brownianStandardScore(level, big.NewRat(0, 1), probMul(sigma2, time)) + ") - 1", nil
}

func BrownianHittingPDFString(sigma2Expr, levelExpr, timeExpr string) (string, error) {
	sigma2, level, err := parseBrownianHittingInputs(sigma2Expr, levelExpr)
	if err != nil {
		return "", err
	}
	time, err := parsePositiveRat(timeExpr, "hitting-time evaluation time")
	if err != nil {
		return "", err
	}
	denom := "sqrt(" + ratExpr(sigma2) + ")*" + ratExpr(time) + "*sqrt(2*pi*" + ratExpr(time) + ")"
	exponentDen := probMul(big.NewRat(2, 1), probMul(sigma2, time))
	return ratExpr(level) + "/(" + denom + ")*exp(-" + ratExpr(probMul(level, level)) + "/(" + ratExpr(exponentDen) + "))", nil
}

func BrownianMaximumDataString(sigma2Expr, timeExpr string) (string, error) {
	sigma2, time, variance, err := brownianVarianceAtTime(sigma2Expr, timeExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = ordinary Brownian maximum M(t)=max_{0<u<=t} X(u)",
		"diffusion_coefficient = "+ratExpr(sigma2),
		"time = "+ratExpr(time),
		"cdf = P(M(t)<=x) = 2*Phi(x/sqrt("+ratExpr(variance)+")) - 1 for x>=0",
		"pdf = 2/sqrt(2*pi*"+ratExpr(variance)+")*exp(-x^2/(2*"+ratExpr(variance)+")) for x>=0",
		"mean = sqrt(2*"+ratExpr(variance)+"/pi)",
		"source = M343 Book 5 lines 3160-3165 and 6418-6448",
	), nil
}

func BrownianMaximumCDFString(sigma2Expr, timeExpr, xExpr string) (string, error) {
	_, _, variance, err := brownianVarianceAtTime(sigma2Expr, timeExpr)
	if err != nil {
		return "", err
	}
	x, err := parseExactRationalStandalone(xExpr, "maximum height")
	if err != nil {
		return "", err
	}
	if x.Sign() < 0 {
		return "0", nil
	}
	return "2*Phi(" + brownianStandardScore(x, big.NewRat(0, 1), variance) + ") - 1", nil
}

func DriftedBrownianDataString(muExpr, sigma2Expr string) (string, error) {
	mu, sigma2, err := parseDriftedBrownianInputs(muExpr, sigma2Expr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = Brownian motion with drift",
		"drift_coefficient = "+ratExpr(mu),
		"diffusion_coefficient = "+ratExpr(sigma2),
		"D(t) = "+ratExpr(mu)+"*t + X(t)",
		"X(t) = ordinary Brownian motion with diffusion coefficient "+ratExpr(sigma2),
		"D(t) = Normal("+ratExpr(mu)+"*t, "+ratExpr(sigma2)+"*t)",
		"increment = D(s+t)-D(s) ~ Normal("+ratExpr(mu)+"*t, "+ratExpr(sigma2)+"*t)",
		"independent_increments = true",
		"stationary_increments = true",
		"continuous_paths = true",
		"source = M343 Book 5 lines 3187-3249",
	), nil
}

func DriftedBrownianIntervalProbabilityString(muExpr, sigma2Expr, timeExpr, lowerExpr, upperExpr string) (string, error) {
	mu, sigma2, err := parseDriftedBrownianInputs(muExpr, sigma2Expr)
	if err != nil {
		return "", err
	}
	time, err := parsePositiveRat(timeExpr, "Brownian time")
	if err != nil {
		return "", err
	}
	lower, upper, err := parseBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	mean := probMul(mu, time)
	variance := probMul(sigma2, time)
	prob := brownianNormalIntervalProbability(mean, variance, lower, upper)
	return formatBlumFields(
		"process = Brownian motion with drift",
		"drift_coefficient = "+ratExpr(mu),
		"diffusion_coefficient = "+ratExpr(sigma2),
		"time = "+ratExpr(time),
		"distribution = D("+ratExpr(time)+") ~ Normal("+ratExpr(mean)+", "+ratExpr(variance)+")",
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"ordinary_brownian_reduction = D(t)-"+ratExpr(mu)+"*t",
		"source = M343 Book 5 lines 3187-3249",
	), nil
}

func DriftedBrownianMarkovIntervalProbabilityString(muExpr, sigma2Expr, t1Expr, d1Expr, t2Expr, lowerExpr, upperExpr string) (string, error) {
	mu, sigma2, err := parseDriftedBrownianInputs(muExpr, sigma2Expr)
	if err != nil {
		return "", err
	}
	t1, err := parseNonNegativeRat(t1Expr, "conditioning time")
	if err != nil {
		return "", err
	}
	t2, err := parsePositiveRat(t2Expr, "future time")
	if err != nil {
		return "", err
	}
	if t2.Cmp(t1) <= 0 {
		return "", fmt.Errorf("future time must be greater than conditioning time")
	}
	d1, err := parseExactRationalStandalone(d1Expr, "conditioning position")
	if err != nil {
		return "", err
	}
	lower, upper, err := parseBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	delta := probSub(t2, t1)
	mean := probAdd(d1, probMul(mu, delta))
	variance := probMul(sigma2, delta)
	prob := brownianNormalIntervalProbability(mean, variance, lower, upper)
	return formatBlumFields(
		"process = Brownian motion with drift",
		"conditioning = D("+ratExpr(t1)+") = "+ratExpr(d1),
		"future_time = "+ratExpr(t2),
		"increment_distribution = D("+ratExpr(t1)+", "+ratExpr(t2)+") ~ Normal("+ratExpr(probMul(mu, delta))+", "+ratExpr(variance)+")",
		"conditional_distribution = D("+ratExpr(t2)+") | D("+ratExpr(t1)+")="+ratExpr(d1)+" ~ Normal("+ratExpr(mean)+", "+ratExpr(variance)+")",
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"source = M343 Book 5 lines 3187-3249 and 6120-6148",
	), nil
}

func DriftedBrownianBridgeIntervalProbabilityString(muExpr, sigma2Expr, t1Expr, d1Expr, t2Expr, d2Expr, tExpr, lowerExpr, upperExpr string) (string, error) {
	mu, sigma2, err := parseDriftedBrownianInputs(muExpr, sigma2Expr)
	if err != nil {
		return "", err
	}
	t1, d1, t2, d2, t, mean, variance, err := driftedBrownianBridgeMoments(sigma2Expr, t1Expr, d1Expr, t2Expr, d2Expr, tExpr)
	if err != nil {
		return "", err
	}
	lower, upper, err := parseBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	prob := brownianNormalIntervalProbability(mean, variance, lower, upper)
	return formatBlumFields(
		"process = Brownian motion with drift bridge",
		"drift_coefficient = "+ratExpr(mu),
		"diffusion_coefficient = "+ratExpr(sigma2),
		"conditioning = D("+ratExpr(t1)+") = "+ratExpr(d1)+", D("+ratExpr(t2)+") = "+ratExpr(d2),
		"time = "+ratExpr(t),
		"conditional_distribution = D("+ratExpr(t)+") | endpoints ~ Normal("+ratExpr(mean)+", "+ratExpr(variance)+")",
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"ordinary_brownian_reduction = X(t)=D(t)-"+ratExpr(mu)+"*t; bridge mean for D is linear interpolation of endpoint positions",
		"source = M343 Book 5 lines 3187-3249 and 6120-6148",
	), nil
}

func GeometricBrownianDataString(sigma2Expr string) (string, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"process = geometric Brownian motion",
		"diffusion_coefficient = "+ratExpr(sigma2),
		"Z(t) = exp(X(t))",
		"X(t) = ordinary Brownian motion with diffusion coefficient "+ratExpr(sigma2),
		"log Z(t) = X(t) ~ Normal(0, "+ratExpr(sigma2)+"*t)",
		"support = Z(t) > 0",
		"cdf = P(Z(t)<=z) = Phi(log(z)/sqrt("+ratExpr(sigma2)+"*t)) for z>0",
		"source = M343 Book 5 lines 3253-3318",
	), nil
}

func GeometricBrownianIntervalProbabilityString(sigma2Expr, timeExpr, lowerExpr, upperExpr string) (string, error) {
	sigma2, time, variance, err := brownianVarianceAtTime(sigma2Expr, timeExpr)
	if err != nil {
		return "", err
	}
	lower, upper, err := parseGeometricBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	prob := geometricBrownianIntervalProbability(big.NewRat(1, 1), variance, lower, upper)
	return formatBlumFields(
		"process = geometric Brownian motion",
		"diffusion_coefficient = "+ratExpr(sigma2),
		"time = "+ratExpr(time),
		"log_distribution = log Z("+ratExpr(time)+") ~ Normal(0, "+ratExpr(variance)+")",
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"ordinary_brownian_reduction = apply log to interval endpoints",
		"source = M343 Book 5 lines 3253-3318",
	), nil
}

func GeometricBrownianMarkovIntervalProbabilityString(sigma2Expr, t1Expr, z1Expr, t2Expr, lowerExpr, upperExpr string) (string, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return "", err
	}
	t1, err := parseNonNegativeRat(t1Expr, "conditioning time")
	if err != nil {
		return "", err
	}
	t2, err := parsePositiveRat(t2Expr, "future time")
	if err != nil {
		return "", err
	}
	if t2.Cmp(t1) <= 0 {
		return "", fmt.Errorf("future time must be greater than conditioning time")
	}
	z1, err := parsePositiveRat(z1Expr, "conditioning geometric Brownian value")
	if err != nil {
		return "", err
	}
	lower, upper, err := parseGeometricBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	delta := probSub(t2, t1)
	variance := probMul(sigma2, delta)
	prob := geometricBrownianIntervalProbability(z1, variance, lower, upper)
	return formatBlumFields(
		"process = geometric Brownian motion",
		"conditioning = Z("+ratExpr(t1)+") = "+ratExpr(z1),
		"future_time = "+ratExpr(t2),
		"log_increment_distribution = log(Z("+ratExpr(t2)+")/"+ratExpr(z1)+") ~ Normal(0, "+ratExpr(variance)+")",
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"ordinary_brownian_reduction = condition on X("+ratExpr(t1)+")=log("+ratExpr(z1)+") and use independent increments",
		"source = M343 Book 5 lines 3319-3358",
	), nil
}

func GeometricBrownianBridgeIntervalProbabilityString(sigma2Expr, t1Expr, z1Expr, t2Expr, z2Expr, tExpr, lowerExpr, upperExpr string) (string, error) {
	sigma2, t1, z1, t2, z2, t, meanLog, variance, err := geometricBrownianBridgeMoments(sigma2Expr, t1Expr, z1Expr, t2Expr, z2Expr, tExpr)
	if err != nil {
		return "", err
	}
	lower, upper, err := parseGeometricBrownianInterval(lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	prob := geometricBrownianBridgeProbability(meanLog, variance, lower, upper)
	return formatBlumFields(
		"process = geometric Brownian bridge probability",
		"diffusion_coefficient = "+ratExpr(sigma2),
		"conditioning = Z("+ratExpr(t1)+") = "+ratExpr(z1)+", Z("+ratExpr(t2)+") = "+ratExpr(z2),
		"time = "+ratExpr(t),
		"log_mean = "+meanLog,
		"log_variance = "+ratExpr(variance),
		"interval = ["+lower.String()+", "+upper.String()+"]",
		"probability = "+prob,
		"ordinary_brownian_reduction = condition on X endpoints log(z1), log(z2) and apply Brownian bridge",
		"source = M343 Book 5 lines 3359-3383",
	), nil
}

func GeometricBrownianHittingCDFString(sigma2Expr, levelExpr, timeExpr string) (string, error) {
	sigma2, level, time, err := parseGeometricBrownianHittingInputs(sigma2Expr, levelExpr, timeExpr)
	if err != nil {
		return "", err
	}
	score := geometricBrownianHittingScore(level, probMul(sigma2, time))
	return "2*(1 - Phi(" + score + "))", nil
}

func GeometricBrownianHittingSurvivalString(sigma2Expr, levelExpr, timeExpr string) (string, error) {
	sigma2, level, time, err := parseGeometricBrownianHittingInputs(sigma2Expr, levelExpr, timeExpr)
	if err != nil {
		return "", err
	}
	score := geometricBrownianHittingScore(level, probMul(sigma2, time))
	return "2*Phi(" + score + ") - 1", nil
}

func brownianVarianceAtTime(sigma2Expr, timeExpr string) (*big.Rat, *big.Rat, *big.Rat, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return nil, nil, nil, err
	}
	time, err := parsePositiveRat(timeExpr, "Brownian time")
	if err != nil {
		return nil, nil, nil, err
	}
	return sigma2, time, probMul(sigma2, time), nil
}

func brownianBridgeMoments(sigma2Expr, t1Expr, x1Expr, t2Expr, x2Expr, tExpr string) (*big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, nil, err
	}
	t1, err := parseNonNegativeRat(t1Expr, "bridge left time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, nil, err
	}
	t2, err := parsePositiveRat(t2Expr, "bridge right time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, nil, err
	}
	t, err := parsePositiveRat(tExpr, "bridge intermediate time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, nil, err
	}
	if t1.Cmp(t2) >= 0 || t.Cmp(t1) <= 0 || t.Cmp(t2) >= 0 {
		return nil, nil, nil, nil, nil, nil, nil, nil, fmt.Errorf("bridge times must satisfy t1 < t < t2")
	}
	x1, err := parseExactRationalStandalone(x1Expr, "bridge left position")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, nil, err
	}
	x2, err := parseExactRationalStandalone(x2Expr, "bridge right position")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, nil, err
	}
	span := probSub(t2, t1)
	leftWeight := probSub(t2, t)
	rightWeight := probSub(t, t1)
	mean := probQuo(probAdd(probMul(x1, leftWeight), probMul(x2, rightWeight)), span)
	variance := probMul(sigma2, probQuo(probMul(leftWeight, rightWeight), span))
	return sigma2, t1, x1, t2, x2, t, mean, variance, nil
}

func parseDriftedBrownianInputs(muExpr, sigma2Expr string) (*big.Rat, *big.Rat, error) {
	mu, err := parseExactRationalStandalone(muExpr, "Brownian drift coefficient")
	if err != nil {
		return nil, nil, err
	}
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return nil, nil, err
	}
	return mu, sigma2, nil
}

func driftedBrownianBridgeMoments(sigma2Expr, t1Expr, d1Expr, t2Expr, d2Expr, tExpr string) (*big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, err
	}
	t1, err := parseNonNegativeRat(t1Expr, "bridge left time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, err
	}
	t2, err := parsePositiveRat(t2Expr, "bridge right time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, err
	}
	t, err := parsePositiveRat(tExpr, "bridge intermediate time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, err
	}
	if t1.Cmp(t2) >= 0 || t.Cmp(t1) <= 0 || t.Cmp(t2) >= 0 {
		return nil, nil, nil, nil, nil, nil, nil, fmt.Errorf("bridge times must satisfy t1 < t < t2")
	}
	d1, err := parseExactRationalStandalone(d1Expr, "bridge left position")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, err
	}
	d2, err := parseExactRationalStandalone(d2Expr, "bridge right position")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, err
	}
	span := probSub(t2, t1)
	leftWeight := probSub(t2, t)
	rightWeight := probSub(t, t1)
	mean := probQuo(probAdd(probMul(d1, leftWeight), probMul(d2, rightWeight)), span)
	variance := probMul(sigma2, probQuo(probMul(leftWeight, rightWeight), span))
	return t1, d1, t2, d2, t, mean, variance, nil
}

type geometricBrownianEndpoint struct {
	infinite int
	value    *big.Rat
}

func parseGeometricBrownianInterval(lowerExpr, upperExpr string) (geometricBrownianEndpoint, geometricBrownianEndpoint, error) {
	lower, err := parseGeometricBrownianEndpoint(lowerExpr, true)
	if err != nil {
		return geometricBrownianEndpoint{}, geometricBrownianEndpoint{}, err
	}
	upper, err := parseGeometricBrownianEndpoint(upperExpr, false)
	if err != nil {
		return geometricBrownianEndpoint{}, geometricBrownianEndpoint{}, err
	}
	if lower.infinite == 1 {
		return geometricBrownianEndpoint{}, geometricBrownianEndpoint{}, fmt.Errorf("lower endpoint cannot be +inf")
	}
	if upper.infinite == -1 {
		return geometricBrownianEndpoint{}, geometricBrownianEndpoint{}, fmt.Errorf("upper endpoint must be positive or +inf")
	}
	if lower.infinite == 0 && upper.infinite == 0 && lower.value.Cmp(upper.value) >= 0 {
		return geometricBrownianEndpoint{}, geometricBrownianEndpoint{}, fmt.Errorf("interval endpoints must satisfy lower < upper")
	}
	return lower, upper, nil
}

func parseGeometricBrownianEndpoint(raw string, lower bool) (geometricBrownianEndpoint, error) {
	s := strings.TrimSpace(strings.ToLower(raw))
	switch s {
	case "inf", "+inf", "infinity", "+infinity":
		return geometricBrownianEndpoint{infinite: 1}, nil
	case "-inf", "-infinity":
		return geometricBrownianEndpoint{infinite: -1}, nil
	}
	value, err := parseExactRationalStandalone(raw, "geometric Brownian interval endpoint")
	if err != nil {
		return geometricBrownianEndpoint{}, err
	}
	if lower && value.Sign() <= 0 {
		return geometricBrownianEndpoint{infinite: -1}, nil
	}
	if !lower && value.Sign() <= 0 {
		return geometricBrownianEndpoint{}, fmt.Errorf("upper endpoint must be positive or +inf")
	}
	return geometricBrownianEndpoint{value: value}, nil
}

func (e geometricBrownianEndpoint) String() string {
	switch e.infinite {
	case -1:
		return "0"
	case 1:
		return "inf"
	default:
		return ratExpr(e.value)
	}
}

func geometricBrownianIntervalProbability(center, variance *big.Rat, lower, upper geometricBrownianEndpoint) string {
	switch {
	case lower.infinite == -1 && upper.infinite == 1:
		return "1"
	case lower.infinite == -1:
		return "Phi(" + geometricBrownianLogRatioScore(upper.value, center, variance) + ")"
	case upper.infinite == 1:
		return "1 - Phi(" + geometricBrownianLogRatioScore(lower.value, center, variance) + ")"
	default:
		return "Phi(" + geometricBrownianLogRatioScore(upper.value, center, variance) + ") - Phi(" + geometricBrownianLogRatioScore(lower.value, center, variance) + ")"
	}
}

func geometricBrownianLogRatioScore(value, center, variance *big.Rat) string {
	ratio := probQuo(value, center)
	if probEq(ratio, probOne) {
		return "0"
	}
	score := "log(" + ratExpr(ratio) + ")"
	if probEq(variance, probOne) {
		return score
	}
	return score + "/sqrt(" + ratExpr(variance) + ")"
}

func geometricBrownianBridgeMoments(sigma2Expr, t1Expr, z1Expr, t2Expr, z2Expr, tExpr string) (*big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, *big.Rat, string, *big.Rat, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, "", nil, err
	}
	t1, err := parseNonNegativeRat(t1Expr, "bridge left time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, "", nil, err
	}
	t2, err := parsePositiveRat(t2Expr, "bridge right time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, "", nil, err
	}
	t, err := parsePositiveRat(tExpr, "bridge intermediate time")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, "", nil, err
	}
	if t1.Cmp(t2) >= 0 || t.Cmp(t1) <= 0 || t.Cmp(t2) >= 0 {
		return nil, nil, nil, nil, nil, nil, "", nil, fmt.Errorf("bridge times must satisfy t1 < t < t2")
	}
	z1, err := parsePositiveRat(z1Expr, "bridge left geometric Brownian value")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, "", nil, err
	}
	z2, err := parsePositiveRat(z2Expr, "bridge right geometric Brownian value")
	if err != nil {
		return nil, nil, nil, nil, nil, nil, "", nil, err
	}
	span := probSub(t2, t1)
	leftWeight := probQuo(probSub(t2, t), span)
	rightWeight := probQuo(probSub(t, t1), span)
	meanLog := geometricBrownianBridgeMeanLog(leftWeight, z1, rightWeight, z2)
	variance := probMul(sigma2, probQuo(probMul(probSub(t2, t), probSub(t, t1)), span))
	return sigma2, t1, z1, t2, z2, t, meanLog, variance, nil
}

func geometricBrownianBridgeMeanLog(leftWeight, z1, rightWeight, z2 *big.Rat) string {
	terms := []string{}
	if term := geometricBrownianWeightedLogTerm(leftWeight, z1); term != "" {
		terms = append(terms, term)
	}
	if term := geometricBrownianWeightedLogTerm(rightWeight, z2); term != "" {
		terms = append(terms, term)
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}

func geometricBrownianWeightedLogTerm(weight, value *big.Rat) string {
	if weight.Sign() == 0 || probEq(value, probOne) {
		return ""
	}
	logTerm := "log(" + ratExpr(value) + ")"
	if probEq(weight, probOne) {
		return logTerm
	}
	return ratExpr(weight) + "*" + logTerm
}

func geometricBrownianBridgeProbability(meanLog string, variance *big.Rat, lower, upper geometricBrownianEndpoint) string {
	switch {
	case lower.infinite == -1 && upper.infinite == 1:
		return "1"
	case lower.infinite == -1:
		return "Phi(" + geometricBrownianBridgeScore(upper.value, meanLog, variance) + ")"
	case upper.infinite == 1:
		return "1 - Phi(" + geometricBrownianBridgeScore(lower.value, meanLog, variance) + ")"
	default:
		return "Phi(" + geometricBrownianBridgeScore(upper.value, meanLog, variance) + ") - Phi(" + geometricBrownianBridgeScore(lower.value, meanLog, variance) + ")"
	}
}

func geometricBrownianBridgeScore(value *big.Rat, meanLog string, variance *big.Rat) string {
	valueLog := geometricBrownianLog(value)
	numerator := valueLog
	if meanLog != "0" {
		if valueLog == "0" {
			numerator = "-(" + meanLog + ")"
		} else {
			numerator = valueLog + " - (" + meanLog + ")"
		}
	}
	if numerator == "0" || probEq(variance, probOne) {
		return numerator
	}
	if strings.Contains(numerator, " ") || strings.HasPrefix(numerator, "-") {
		numerator = "(" + numerator + ")"
	}
	return numerator + "/sqrt(" + ratExpr(variance) + ")"
}

func geometricBrownianLog(value *big.Rat) string {
	if probEq(value, probOne) {
		return "0"
	}
	return "log(" + ratExpr(value) + ")"
}

func parseGeometricBrownianHittingInputs(sigma2Expr, levelExpr, timeExpr string) (*big.Rat, *big.Rat, *big.Rat, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return nil, nil, nil, err
	}
	level, err := parsePositiveRat(levelExpr, "geometric Brownian hitting level")
	if err != nil {
		return nil, nil, nil, err
	}
	if probEq(level, probOne) {
		return nil, nil, nil, fmt.Errorf("geometric Brownian hitting level must differ from 1")
	}
	time, err := parsePositiveRat(timeExpr, "hitting-time evaluation time")
	if err != nil {
		return nil, nil, nil, err
	}
	return sigma2, level, time, nil
}

func geometricBrownianHittingScore(level, variance *big.Rat) string {
	positiveLevel := new(big.Rat).Set(level)
	if positiveLevel.Cmp(probOne) < 0 {
		positiveLevel = probQuo(probOne, positiveLevel)
	}
	score := "log(" + ratExpr(positiveLevel) + ")"
	if probEq(variance, probOne) {
		return score
	}
	return score + "/sqrt(" + ratExpr(variance) + ")"
}

func parseBrownianHittingInputs(sigma2Expr, levelExpr string) (*big.Rat, *big.Rat, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian diffusion coefficient sigma^2")
	if err != nil {
		return nil, nil, err
	}
	level, err := parsePositiveRat(levelExpr, "hitting level")
	if err != nil {
		return nil, nil, err
	}
	return sigma2, level, nil
}

func newBrownianPathSimulation(sigma2Expr, deltaExpr, zValuesExpr, muExpr, initialExpr string) (*brownianPathSimulation, error) {
	sigma2, err := parsePositiveRat(sigma2Expr, "Brownian path sigma^2")
	if err != nil {
		return nil, err
	}
	delta, err := parsePositiveRat(deltaExpr, "Brownian path delta")
	if err != nil {
		return nil, err
	}
	mu, err := parseExactRationalStandalone(muExpr, "Brownian path drift mu")
	if err != nil {
		return nil, err
	}
	initial, err := parseExactRationalStandalone(initialExpr, "Brownian path initial value")
	if err != nil {
		return nil, err
	}
	zValues, err := parseExactRatVector(zValuesExpr, "Brownian path z")
	if err != nil {
		return nil, err
	}
	if len(zValues) == 0 {
		return nil, fmt.Errorf("Brownian path requires at least one standard-normal observation")
	}
	variance := probMul(sigma2, delta)
	scale, exact := isRationalPerfectSquare(variance)
	scaleExpr := "sqrt(" + ratExpr(variance) + ")"
	if exact {
		scaleExpr = ratExpr(scale)
	}
	return &brownianPathSimulation{
		sigma2:       sigma2,
		delta:        delta,
		variance:     variance,
		scale:        scale,
		scaleExact:   exact,
		scaleExpr:    scaleExpr,
		driftPerStep: probMul(mu, delta),
		initial:      initial,
		zValues:      zValues,
	}, nil
}

func formatBrownianPathRows(sim *brownianPathSimulation, valueName string, includeCumZ bool) string {
	rows := []string{"t=0, z=-, increment=-, " + valueName + "=0"}
	if sim.initial.Sign() != 0 {
		rows[0] = "t=0, z=-, increment=-, " + valueName + "=" + ratExpr(sim.initial)
	}
	cumZ := new(big.Rat)
	for i, z := range sim.zValues {
		cumZ.Add(cumZ, z)
		time := probMul(big.NewRat(int64(i+1), 1), sim.delta)
		incrementExpr := brownianPathLinearExpr(sim.driftPerStep, z, sim)
		valueBase := probAdd(sim.initial, probMul(big.NewRat(int64(i+1), 1), sim.driftPerStep))
		valueExpr := brownianPathLinearExpr(valueBase, cumZ, sim)
		parts := []string{
			"t=" + ratExpr(time),
			"z=" + ratExpr(z),
			"increment=" + incrementExpr,
		}
		if includeCumZ {
			parts = append(parts, "cumulative_z="+ratExpr(cumZ))
		}
		parts = append(parts, valueName+"="+valueExpr)
		rows = append(rows, strings.Join(parts, ", "))
	}
	return "[" + strings.Join(rows, "; ") + "]"
}

func formatBrownianPathRowsWithGeometric(sim *brownianPathSimulation, initial *big.Rat) string {
	rows := []string{"t=0, z=-, increment=-, x=0, relative=1, value=" + ratExpr(initial)}
	cumZ := new(big.Rat)
	for i, z := range sim.zValues {
		cumZ.Add(cumZ, z)
		time := probMul(big.NewRat(int64(i+1), 1), sim.delta)
		incrementExpr := brownianPathLinearExpr(big.NewRat(0, 1), z, sim)
		xExpr := brownianPathLinearExpr(big.NewRat(0, 1), cumZ, sim)
		relative := brownianExpExpr(xExpr)
		value := brownianScaledExpExpr(initial, xExpr)
		rows = append(rows, strings.Join([]string{
			"t=" + ratExpr(time),
			"z=" + ratExpr(z),
			"increment=" + incrementExpr,
			"x=" + xExpr,
			"relative=" + relative,
			"value=" + value,
		}, ", "))
	}
	return "[" + strings.Join(rows, "; ") + "]"
}

func brownianPathLinearExpr(base, zCoeff *big.Rat, sim *brownianPathSimulation) string {
	if sim.scaleExact {
		return ratExpr(probAdd(base, probMul(sim.scale, zCoeff)))
	}
	if base.Sign() == 0 && zCoeff.Sign() == 0 {
		return "0"
	}
	if zCoeff.Sign() == 0 {
		return ratExpr(base)
	}
	absCoeff := new(big.Rat).Abs(new(big.Rat).Set(zCoeff))
	radicalTerm := sim.scaleExpr
	if !probEq(absCoeff, probOne) {
		radicalTerm = ratExpr(absCoeff) + "*" + radicalTerm
	}
	if base.Sign() == 0 {
		if zCoeff.Sign() < 0 {
			return "-" + radicalTerm
		}
		return radicalTerm
	}
	if zCoeff.Sign() < 0 {
		return ratExpr(base) + " - " + radicalTerm
	}
	return ratExpr(base) + " + " + radicalTerm
}

func brownianExpExpr(exponent string) string {
	if exponent == "0" {
		return "1"
	}
	return "exp(" + exponent + ")"
}

func brownianScaledExpExpr(initial *big.Rat, exponent string) string {
	if exponent == "0" {
		return ratExpr(initial)
	}
	if probEq(initial, probOne) {
		return brownianExpExpr(exponent)
	}
	return ratExpr(initial) + "*exp(" + exponent + ")"
}

func parseBrownianInterval(lowerExpr, upperExpr string) (brownianEndpoint, brownianEndpoint, error) {
	lower, err := parseBrownianEndpoint(lowerExpr)
	if err != nil {
		return brownianEndpoint{}, brownianEndpoint{}, err
	}
	upper, err := parseBrownianEndpoint(upperExpr)
	if err != nil {
		return brownianEndpoint{}, brownianEndpoint{}, err
	}
	if lower.infinite == 1 {
		return brownianEndpoint{}, brownianEndpoint{}, fmt.Errorf("lower endpoint cannot be +inf")
	}
	if upper.infinite == -1 {
		return brownianEndpoint{}, brownianEndpoint{}, fmt.Errorf("upper endpoint cannot be -inf")
	}
	if lower.infinite == 0 && upper.infinite == 0 && lower.value.Cmp(upper.value) >= 0 {
		return brownianEndpoint{}, brownianEndpoint{}, fmt.Errorf("interval endpoints must satisfy lower < upper")
	}
	return lower, upper, nil
}

func parseBrownianEndpoint(raw string) (brownianEndpoint, error) {
	s := strings.TrimSpace(strings.ToLower(raw))
	switch s {
	case "inf", "+inf", "infinity", "+infinity":
		return brownianEndpoint{infinite: 1}, nil
	case "-inf", "-infinity":
		return brownianEndpoint{infinite: -1}, nil
	}
	value, err := parseExactRationalStandalone(raw, "Brownian interval endpoint")
	if err != nil {
		return brownianEndpoint{}, err
	}
	return brownianEndpoint{value: value}, nil
}

func (e brownianEndpoint) String() string {
	switch e.infinite {
	case -1:
		return "-inf"
	case 1:
		return "inf"
	default:
		return ratExpr(e.value)
	}
}

func brownianNormalIntervalProbability(mean, variance *big.Rat, lower, upper brownianEndpoint) string {
	switch {
	case lower.infinite == -1 && upper.infinite == 1:
		return "1"
	case lower.infinite == -1:
		return "Phi(" + brownianStandardScore(upper.value, mean, variance) + ")"
	case upper.infinite == 1:
		return "1 - Phi(" + brownianStandardScore(lower.value, mean, variance) + ")"
	default:
		return "Phi(" + brownianStandardScore(upper.value, mean, variance) + ") - Phi(" + brownianStandardScore(lower.value, mean, variance) + ")"
	}
}

func brownianStandardScore(value, mean, variance *big.Rat) string {
	delta := probSub(value, mean)
	if delta.Sign() == 0 {
		return "0"
	}
	if probEq(variance, probOne) {
		return ratExpr(delta)
	}
	den := "sqrt(" + ratExpr(variance) + ")"
	if probEq(delta, probOne) {
		return "1/" + den
	}
	if probEq(delta, big.NewRat(-1, 1)) {
		return "-1/" + den
	}
	return ratExpr(delta) + "/" + den
}
