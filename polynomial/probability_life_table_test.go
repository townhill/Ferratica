package polynomial

import (
	"strings"
	"testing"
)

func TestLifeTableExpectationAndMortalityEstimates(t *testing.T) {
	got, err := LifeTableExpectationString(
		"[0,1,5,10,15,20,25,30,35,40,45,50,55,60,65,70,75,80,85,90,95,100,105]",
		"[100000,95931,94693,94212,93838,93244,92429,91468,90349,88990,87267,84931,81653,77061,70377,60737,47434,31368,16017,5348,893,48,0]",
		"100000",
	)
	if err != nil {
		t.Fatalf("LifeTableExpectationString returned error: %v", err)
	}
	if !strings.Contains(got, "scaled_total_area = 6754266") || !strings.Contains(got, "e_0 = 3377133/50000") {
		t.Fatalf("expected Book 4 Table 20.1 trapezoid expectation, got:\n%s", got)
	}

	mortality, err := LifeTableIntervalMortalityString("[0,6,16]", "[100,64,40]")
	if err != nil {
		t.Fatalf("LifeTableIntervalMortalityString returned error: %v", err)
	}
	if !strings.Contains(mortality, "m_x = [3/41, 3/65]") {
		t.Fatalf("expected Graunt table interval mortality estimates, got:\n%s", mortality)
	}
}

func TestLifeTableSymbolicTransforms(t *testing.T) {
	mortality, err := MortalityFromSurvivalString("1 - x/100", "x")
	if err != nil {
		t.Fatalf("MortalityFromSurvivalString returned error: %v", err)
	}
	if !strings.Contains(mortality, "h(x) =") || !strings.Contains(mortality, "x - 100") {
		t.Fatalf("expected force of mortality for uniform lifetime survival, got:\n%s", mortality)
	}

	survival, err := SurvivalFromMortalityString("5/(90-x)", "x")
	if err != nil {
		t.Fatalf("SurvivalFromMortalityString returned error: %v", err)
	}
	if !strings.Contains(survival, "Q(x) =") || !strings.Contains(survival, "int(") && !strings.Contains(survival, "log") {
		t.Fatalf("expected source-backed survival transform from mortality, got:\n%s", survival)
	}

	stationary, err := StationaryAgeDensityString("1 - x/100", "x", "50")
	if err != nil {
		t.Fatalf("StationaryAgeDensityString returned error: %v", err)
	}
	if !strings.Contains(stationary, "g(x) =") || !strings.Contains(stationary, "5000") {
		t.Fatalf("expected stationary age density Q/e0, got:\n%s", stationary)
	}

	stable, err := StableAgeDensityString("1 - x/100", "x", "theta")
	if err != nil {
		t.Fatalf("StableAgeDensityString returned error: %v", err)
	}
	if !strings.Contains(stable, "exp(-(theta)*x)") || !strings.Contains(stable, "int(exp(-(theta)*u)") {
		t.Fatalf("expected stable age density normalizer, got:\n%s", stable)
	}
}

func TestLifetimeReliabilityTransforms(t *testing.T) {
	pdf, err := PDFFromSurvivalString("1/(1+t)^3", "t")
	if err != nil {
		t.Fatalf("PDFFromSurvivalString returned error: %v", err)
	}
	if !strings.Contains(pdf, "g(t) =") || !strings.Contains(pdf, "formula = g(t)=-Q'(t)") {
		t.Fatalf("expected pdf from survivor transform, got:\n%s", pdf)
	}

	fromHazard, err := PDFFromHazardString("4*t/(1+2*t)", "t")
	if err != nil {
		t.Fatalf("PDFFromHazardString returned error: %v", err)
	}
	if !strings.Contains(fromHazard, "Q(t) =") || !strings.Contains(fromHazard, "g(t) =") {
		t.Fatalf("expected pdf from hazard transform, got:\n%s", fromHazard)
	}

	remaining, err := RemainingLifetimeSurvivalString("1/(1+t)^3", "t", "z", "u")
	if err != nil {
		t.Fatalf("RemainingLifetimeSurvivalString returned error: %v", err)
	}
	if !strings.Contains(remaining, "formula = P(T_z>t)=Q(z+t)/Q(z)") {
		t.Fatalf("expected remaining-lifetime survivor formula, got:\n%s", remaining)
	}

	criterion, err := LifetimeAgingCriterionString("1/(1+t)^3", "t", "z", "u")
	if err != nil {
		t.Fatalf("LifetimeAgingCriterionString returned error: %v", err)
	}
	for _, want := range []string{
		"NBU_if = comparison > 0",
		"NWU_if = comparison < 0",
		"memoryless_if = comparison = 0",
	} {
		if !strings.Contains(criterion, want) {
			t.Fatalf("expected %q in aging criterion:\n%s", want, criterion)
		}
	}

	withSurges, err := SurvivalWithExtraPoissonHazardString("exp(-t^2)", "lambda", "t")
	if err != nil {
		t.Fatalf("SurvivalWithExtraPoissonHazardString returned error: %v", err)
	}
	if !strings.Contains(withSurges, "formula = Q1(t)=Q0(t)*exp(-lambda*t), h1(t)=h0(t)+lambda") {
		t.Fatalf("expected additive surge-hazard formula, got:\n%s", withSurges)
	}
}

func TestEquilibriumRenewalTransforms(t *testing.T) {
	discrete, err := RenewalLengthBiasedDiscreteString("[1,4]", "[1/4,3/4]")
	if err != nil {
		t.Fatalf("RenewalLengthBiasedDiscreteString returned error: %v", err)
	}
	if !strings.Contains(discrete, "mean_lifetime = 13/4") || !strings.Contains(discrete, "length_biased_probabilities = [1/13, 12/13]") {
		t.Fatalf("expected exact length-biased distribution, got:\n%s", discrete)
	}

	totalDensity, err := RenewalTotalLifetimeDensityString("lambda*exp(-lambda*t)", "t", "1/lambda")
	if err != nil {
		t.Fatalf("RenewalTotalLifetimeDensityString returned error: %v", err)
	}
	if !strings.Contains(totalDensity, "f_W(t) = t*(lambda*exp(-lambda*t))/(1/lambda)") || !strings.Contains(totalDensity, "formula = f_W(w)=w*g(w)/mu_T") {
		t.Fatalf("expected observer-biased total-lifetime density, got:\n%s", totalDensity)
	}

	residualDensity, err := RenewalResidualLifetimeDensityString("exp(-lambda*t)", "t", "1/lambda")
	if err != nil {
		t.Fatalf("RenewalResidualLifetimeDensityString returned error: %v", err)
	}
	if !strings.Contains(residualDensity, "f_V(t) = (exp(-lambda*t))/(1/lambda)") || !strings.Contains(residualDensity, "formula = f_V(v)=Q(v)/mu_T") {
		t.Fatalf("expected residual-lifetime density, got:\n%s", residualDensity)
	}

	firstRenewal, err := EquilibriumFirstRenewalDensityString("exp(-lambda*t)", "t", "1/lambda")
	if err != nil {
		t.Fatalf("EquilibriumFirstRenewalDensityString returned error: %v", err)
	}
	if !strings.Contains(firstRenewal, "g*(t) = (exp(-lambda*t))/(1/lambda)") || !strings.Contains(firstRenewal, "formula = g*(t)=Q(t)/mu_T") {
		t.Fatalf("expected equilibrium first-renewal density, got:\n%s", firstRenewal)
	}

	function, err := EquilibriumRenewalFunctionString("2/5", "24")
	if err != nil {
		t.Fatalf("EquilibriumRenewalFunctionString returned error: %v", err)
	}
	if !strings.Contains(function, "mu*(t) = 60") || !strings.Contains(function, "formula = mu*(t)=t/mu_T") {
		t.Fatalf("expected exact equilibrium renewal function value, got:\n%s", function)
	}

	means, err := RenewalTotalResidualMeansString("1/2", "1/12")
	if err != nil {
		t.Fatalf("RenewalTotalResidualMeansString returned error: %v", err)
	}
	if !strings.Contains(means, "E(W) = 2/3") || !strings.Contains(means, "E(V) = 1/3") {
		t.Fatalf("expected exact observer-biased renewal means, got:\n%s", means)
	}
}

func TestLifetimeFamilyData(t *testing.T) {
	exponential, err := LifetimeExponentialDataString("lambda")
	if err != nil {
		t.Fatalf("LifetimeExponentialDataString returned error: %v", err)
	}
	if !strings.Contains(exponential, "aging_class = memoryless") || !strings.Contains(exponential, "hazard = lambda") {
		t.Fatalf("expected exponential lifetime summary, got:\n%s", exponential)
	}

	gamma2, err := LifetimeGamma2DataString("lambda")
	if err != nil {
		t.Fatalf("LifetimeGamma2DataString returned error: %v", err)
	}
	if !strings.Contains(gamma2, "survivor = (1 + lambda*t)*exp(-lambda*t)") || !strings.Contains(gamma2, "aging_class = NBU") {
		t.Fatalf("expected Gamma(2,lambda) lifetime summary, got:\n%s", gamma2)
	}

	uniform, err := LifetimeUniformDataString("1")
	if err != nil {
		t.Fatalf("LifetimeUniformDataString returned error: %v", err)
	}
	if !strings.Contains(uniform, "survivor = (1 - t)/(1)") || !strings.Contains(uniform, "aging_class = NBU") {
		t.Fatalf("expected uniform lifetime summary, got:\n%s", uniform)
	}

	pareto, err := LifetimeParetoDataString("1", "3")
	if err != nil {
		t.Fatalf("LifetimeParetoDataString returned error: %v", err)
	}
	if !strings.Contains(pareto, "survivor = 1/(1 + 1*t)^(3)") || !strings.Contains(pareto, "aging_class = NWU") {
		t.Fatalf("expected Pareto lifetime summary, got:\n%s", pareto)
	}
}

func TestPopulationPyramidBins(t *testing.T) {
	got, err := PopulationPyramidBinsString("(1/50)*(1 - x/100)", "x", "[0,10,100]")
	if err != nil {
		t.Fatalf("PopulationPyramidBinsString returned error: %v", err)
	}
	if !strings.Contains(got, "bin_proportions = [19/100, 81/100]") {
		t.Fatalf("expected exact population-pyramid bin proportions, got:\n%s", got)
	}
}
