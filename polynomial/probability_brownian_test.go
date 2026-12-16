package polynomial

import (
	"strings"
	"testing"
)

func TestBrownianDataAndIntervalProbability(t *testing.T) {
	data, err := BrownianDataString("160")
	if err != nil {
		t.Fatalf("BrownianDataString returned error: %v", err)
	}
	for _, want := range []string{
		"X(t) = Normal(0, 160*t)",
		"increment = X(s+t)-X(s) ~ Normal(0, 160*t)",
		"cdf = Phi(x/sqrt(160*t))",
	} {
		if !strings.Contains(data, want) {
			t.Fatalf("expected %q in %q", want, data)
		}
	}

	prob, err := BrownianIntervalProbabilityString("160", "10", "-50", "50")
	if err != nil {
		t.Fatalf("BrownianIntervalProbabilityString returned error: %v", err)
	}
	if !strings.Contains(prob, "distribution = X(10) ~ Normal(0, 1600)") {
		t.Fatalf("unexpected interval distribution: %q", prob)
	}
	if !strings.Contains(prob, "probability = Phi(50/sqrt(1600)) - Phi(-50/sqrt(1600))") {
		t.Fatalf("unexpected interval probability: %q", prob)
	}
}

func TestBrownianPathStringExample14_1(t *testing.T) {
	got, err := BrownianPathString("18", "1/2", "[-1621/1250,4751/5000,3263/5000,3317/10000,-903/2500,-6057/5000,219/2500,11267/10000,7911/10000,4389/5000]")
	if err != nil {
		t.Fatalf("BrownianPathString returned error: %v", err)
	}
	for _, want := range []string{
		"source = M343 Book 5 lines 3406-3437",
		"increment_distribution = Normal(0, 9)",
		"increment_scale = sqrt(9) = 3",
		"t=1/2, z=-1621/1250, increment=-4863/1250, x=-4863/1250",
		"t=4, z=11267/10000, increment=33801/10000, x=4191/5000",
		"t=5, z=4389/5000, increment=13167/5000, x=58449/10000",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestDriftedBrownianPathStringExample14_2(t *testing.T) {
	got, err := DriftedBrownianPathString("6/5", "18", "1/2", "[-1621/1250,4751/5000,3263/5000,3317/10000,-903/2500,-6057/5000,219/2500,11267/10000,7911/10000,4389/5000]")
	if err != nil {
		t.Fatalf("DriftedBrownianPathString returned error: %v", err)
	}
	for _, want := range []string{
		"source = M343 Book 5 lines 3441-3457",
		"drift_increment = mu*delta = 3/5",
		"increment_formula = 3/5 + 3*z",
		"t=1/2, z=-1621/1250, increment=-4113/1250, d=-4113/1250",
		"t=4, z=11267/10000, increment=39801/10000, d=28191/5000",
		"t=5, z=4389/5000, increment=16167/5000, d=118449/10000",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestGeometricBrownianPathStringExample14_3(t *testing.T) {
	got, err := GeometricBrownianPathString("1/4", "1/4", "100", "[1419/5000,6009/5000,5043/5000,-1841/1250]")
	if err != nil {
		t.Fatalf("GeometricBrownianPathString returned error: %v", err)
	}
	for _, want := range []string{
		"source = M343 Book 5 lines 3466-3480 and 6162-6172",
		"underlying_increment_distribution = Normal(0, 1/16)",
		"underlying_increment_scale = sqrt(1/16) = 1/4",
		"relationship = Z(t) = initial*exp(X(t))",
		"t=1/4, z=1419/5000, increment=1419/20000, x=1419/20000, relative=exp(1419/20000), value=100*exp(1419/20000)",
		"t=1, z=-1841/1250, increment=-1841/5000, x=5107/20000, relative=exp(5107/20000), value=100*exp(5107/20000)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestGeometricBrownianPathStringExerciseData(t *testing.T) {
	got, err := GeometricBrownianPathString("1/8", "2", "1000", "[4413/5000,-573/500,1331/5000]")
	if err != nil {
		t.Fatalf("GeometricBrownianPathString returned error: %v", err)
	}
	for _, want := range []string{
		"underlying_increment_distribution = Normal(0, 1/4)",
		"underlying_increment_scale = sqrt(1/4) = 1/2",
		"t=2, z=4413/5000, increment=4413/10000, x=4413/10000, relative=exp(4413/10000), value=1000*exp(4413/10000)",
		"t=6, z=1331/5000, increment=1331/10000, x=7/5000, relative=exp(7/5000), value=1000*exp(7/5000)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestBrownianPathStringNonSquareScale(t *testing.T) {
	got, err := BrownianPathString("2", "1", "[1, -1/2]")
	if err != nil {
		t.Fatalf("BrownianPathString returned error: %v", err)
	}
	for _, want := range []string{
		"increment_scale = sqrt(2) = sqrt(2)",
		"t=1, z=1, increment=sqrt(2), x=sqrt(2)",
		"t=2, z=-1/2, increment=-1/2*sqrt(2), x=1/2*sqrt(2)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestBrownianMarkovAndBridgeProbability(t *testing.T) {
	markov, err := BrownianMarkovIntervalProbabilityString("160", "5", "40", "10", "50", "inf")
	if err != nil {
		t.Fatalf("BrownianMarkovIntervalProbabilityString returned error: %v", err)
	}
	for _, want := range []string{
		"conditional_distribution = X(10) | X(5)=40 ~ Normal(40, 800)",
		"probability = 1 - Phi(10/sqrt(800))",
	} {
		if !strings.Contains(markov, want) {
			t.Fatalf("expected %q in %q", want, markov)
		}
	}

	bridge, err := BrownianBridgeDataString("160", "5", "20", "8", "30", "6")
	if err != nil {
		t.Fatalf("BrownianBridgeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"mean = 70/3",
		"variance = 320/3",
		"distribution = X(6) | endpoints ~ Normal(70/3, 320/3)",
	} {
		if !strings.Contains(bridge, want) {
			t.Fatalf("expected %q in %q", want, bridge)
		}
	}

	bridgeProb, err := BrownianBridgeIntervalProbabilityString("160", "5", "20", "8", "30", "6", "-inf", "50")
	if err != nil {
		t.Fatalf("BrownianBridgeIntervalProbabilityString returned error: %v", err)
	}
	if !strings.Contains(bridgeProb, "probability = Phi(80/3/sqrt(320/3))") {
		t.Fatalf("unexpected bridge probability: %q", bridgeProb)
	}
}

func TestBrownianHittingAndMaximum(t *testing.T) {
	hit, err := BrownianHittingDataString("160", "200")
	if err != nil {
		t.Fatalf("BrownianHittingDataString returned error: %v", err)
	}
	for _, want := range []string{
		"cdf = P(W_200<=w) = 2*(1 - Phi(200/sqrt(160*w)))",
		"eventual_hit_probability = 1",
		"mean = inf",
	} {
		if !strings.Contains(hit, want) {
			t.Fatalf("expected %q in %q", want, hit)
		}
	}

	cdf, err := BrownianHittingCDFString("160", "200", "120")
	if err != nil {
		t.Fatalf("BrownianHittingCDFString returned error: %v", err)
	}
	if cdf != "2*(1 - Phi(200/sqrt(19200)))" {
		t.Fatalf("hitting cdf = %q", cdf)
	}

	survival, err := BrownianHittingSurvivalString("160", "200", "120")
	if err != nil {
		t.Fatalf("BrownianHittingSurvivalString returned error: %v", err)
	}
	if survival != "2*Phi(200/sqrt(19200)) - 1" {
		t.Fatalf("hitting survival = %q", survival)
	}

	maxData, err := BrownianMaximumDataString("160", "10")
	if err != nil {
		t.Fatalf("BrownianMaximumDataString returned error: %v", err)
	}
	if !strings.Contains(maxData, "mean = sqrt(2*1600/pi)") {
		t.Fatalf("unexpected maximum data: %q", maxData)
	}

	maxCDF, err := BrownianMaximumCDFString("160", "10", "50")
	if err != nil {
		t.Fatalf("BrownianMaximumCDFString returned error: %v", err)
	}
	if maxCDF != "2*Phi(50/sqrt(1600)) - 1" {
		t.Fatalf("maximum cdf = %q", maxCDF)
	}
}

func TestDriftedBrownianProbability(t *testing.T) {
	data, err := DriftedBrownianDataString("240", "900")
	if err != nil {
		t.Fatalf("DriftedBrownianDataString returned error: %v", err)
	}
	for _, want := range []string{
		"D(t) = 240*t + X(t)",
		"D(t) = Normal(240*t, 900*t)",
		"increment = D(s+t)-D(s) ~ Normal(240*t, 900*t)",
	} {
		if !strings.Contains(data, want) {
			t.Fatalf("expected %q in %q", want, data)
		}
	}

	example, err := DriftedBrownianIntervalProbabilityString("2", "6", "5", "-15", "15")
	if err != nil {
		t.Fatalf("DriftedBrownianIntervalProbabilityString returned error: %v", err)
	}
	if !strings.Contains(example, "probability = Phi(5/sqrt(30)) - Phi(-25/sqrt(30))") {
		t.Fatalf("unexpected drifted Brownian interval probability: %q", example)
	}

	markov, err := DriftedBrownianMarkovIntervalProbabilityString("240", "900", "1", "250", "3/2", "400", "inf")
	if err != nil {
		t.Fatalf("DriftedBrownianMarkovIntervalProbabilityString returned error: %v", err)
	}
	for _, want := range []string{
		"conditional_distribution = D(3/2) | D(1)=250 ~ Normal(370, 450)",
		"probability = 1 - Phi(30/sqrt(450))",
	} {
		if !strings.Contains(markov, want) {
			t.Fatalf("expected %q in %q", want, markov)
		}
	}

	bridge, err := DriftedBrownianBridgeIntervalProbabilityString("240", "900", "0", "0", "1", "250", "3/4", "-inf", "200")
	if err != nil {
		t.Fatalf("DriftedBrownianBridgeIntervalProbabilityString returned error: %v", err)
	}
	for _, want := range []string{
		"conditional_distribution = D(3/4) | endpoints ~ Normal(375/2, 675/4)",
		"probability = Phi(25/2/sqrt(675/4))",
	} {
		if !strings.Contains(bridge, want) {
			t.Fatalf("expected %q in %q", want, bridge)
		}
	}
}

func TestGeometricBrownianProbability(t *testing.T) {
	data, err := GeometricBrownianDataString("1/4")
	if err != nil {
		t.Fatalf("GeometricBrownianDataString returned error: %v", err)
	}
	for _, want := range []string{
		"Z(t) = exp(X(t))",
		"log Z(t) = X(t) ~ Normal(0, 1/4*t)",
		"cdf = P(Z(t)<=z) = Phi(log(z)/sqrt(1/4*t)) for z>0",
	} {
		if !strings.Contains(data, want) {
			t.Fatalf("expected %q in %q", want, data)
		}
	}

	tail, err := GeometricBrownianIntervalProbabilityString("1/4", "3", "5/2", "inf")
	if err != nil {
		t.Fatalf("GeometricBrownianIntervalProbabilityString returned error: %v", err)
	}
	if !strings.Contains(tail, "probability = 1 - Phi(log(5/2)/sqrt(3/4))") {
		t.Fatalf("unexpected geometric Brownian tail: %q", tail)
	}

	markov, err := GeometricBrownianMarkovIntervalProbabilityString("1/4", "5", "5/2", "10", "0", "3")
	if err != nil {
		t.Fatalf("GeometricBrownianMarkovIntervalProbabilityString returned error: %v", err)
	}
	if !strings.Contains(markov, "probability = Phi(log(6/5)/sqrt(5/4))") {
		t.Fatalf("unexpected geometric Brownian Markov probability: %q", markov)
	}

	bridge, err := GeometricBrownianBridgeIntervalProbabilityString("1/4", "0", "1", "5", "5/2", "4", "3", "inf")
	if err != nil {
		t.Fatalf("GeometricBrownianBridgeIntervalProbabilityString returned error: %v", err)
	}
	for _, want := range []string{
		"log_mean = 4/5*log(5/2)",
		"log_variance = 1/5",
		"probability = 1 - Phi((log(3) - (4/5*log(5/2)))/sqrt(1/5))",
	} {
		if !strings.Contains(bridge, want) {
			t.Fatalf("expected %q in %q", want, bridge)
		}
	}

	hit, err := GeometricBrownianHittingCDFString("1/4", "2", "10")
	if err != nil {
		t.Fatalf("GeometricBrownianHittingCDFString returned error: %v", err)
	}
	if hit != "2*(1 - Phi(log(2)/sqrt(5/2)))" {
		t.Fatalf("geometric Brownian hitting cdf = %q", hit)
	}

	survival, err := GeometricBrownianHittingSurvivalString("1/8", "3", "5")
	if err != nil {
		t.Fatalf("GeometricBrownianHittingSurvivalString returned error: %v", err)
	}
	if survival != "2*Phi(log(3)/sqrt(5/8)) - 1" {
		t.Fatalf("geometric Brownian hitting survival = %q", survival)
	}
}
