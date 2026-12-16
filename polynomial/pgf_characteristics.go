package polynomial

import (
	"fmt"
	"strings"
)

// PGFCharacteristicString returns the Lagrange-characteristic data for the
// probability-generating-function PDEs in M343 Book 4.
//
// Supported models:
//   - poisson(lambda, initial_population, t)
//   - simple_birth(beta, initial_population, t)
//   - pure_death(nu, initial_population, t)
//   - simple_birth_death(beta, nu, initial_population, t)
//   - immigration_death(lambda, nu, initial_population, t)
//   - immigration_birth_death(beta, nu, lambda, initial_population, t)
func PGFCharacteristicString(model string, args ...string) (string, error) {
	switch normalizePGFCharacteristicModel(model) {
	case "poisson":
		if len(args) != 3 {
			return "", fmt.Errorf("usage: pgf_characteristics(poisson, lambda, initial_population, t)")
		}
		return pgfPoissonCharacteristicString(args[0], args[1], args[2])
	case "simple_birth":
		if len(args) != 3 {
			return "", fmt.Errorf("usage: pgf_characteristics(simple_birth, beta, initial_population, t)")
		}
		return pgfSimpleBirthCharacteristicString(args[0], args[1], args[2])
	case "pure_death":
		if len(args) != 3 {
			return "", fmt.Errorf("usage: pgf_characteristics(pure_death, nu, initial_population, t)")
		}
		return pgfPureDeathCharacteristicString(args[0], args[1], args[2])
	case "simple_birth_death":
		if len(args) != 4 {
			return "", fmt.Errorf("usage: pgf_characteristics(simple_birth_death, beta, nu, initial_population, t)")
		}
		return pgfSimpleBirthDeathCharacteristicString(args[0], args[1], args[2], args[3])
	case "immigration_death":
		if len(args) != 4 {
			return "", fmt.Errorf("usage: pgf_characteristics(immigration_death, lambda, nu, initial_population, t)")
		}
		return pgfImmigrationDeathCharacteristicString(args[0], args[1], args[2], args[3])
	case "immigration_birth_death":
		if len(args) != 5 {
			return "", fmt.Errorf("usage: pgf_characteristics(immigration_birth_death, beta, nu, lambda, initial_population, t)")
		}
		return pgfImmigrationBirthDeathCharacteristicString(args[0], args[1], args[2], args[3], args[4])
	default:
		return "", fmt.Errorf("unsupported PGF characteristic model %q", model)
	}
}

func normalizePGFCharacteristicModel(model string) string {
	model = strings.ToLower(strings.TrimSpace(model))
	model = strings.ReplaceAll(model, "-", "_")
	model = strings.ReplaceAll(model, " ", "_")
	switch model {
	case "poisson_process":
		return "poisson"
	case "birth", "yule", "yule_process":
		return "simple_birth"
	case "death":
		return "pure_death"
	case "birth_death":
		return "simple_birth_death"
	case "immigrationdeath":
		return "immigration_death"
	case "immigration_birthdeath", "immigration_birth_and_death":
		return "immigration_birth_death"
	default:
		return model
	}
}

func pgfPoissonCharacteristicString(lambdaExpr, initialExpr, timeVar string) (string, error) {
	lambdaText, _, _, err := parseQueuePositiveRate(lambdaExpr, "Poisson rate lambda")
	if err != nil {
		return "", err
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	oneMinusS := bdSub("1", "s")
	pgf := bdMul(bdPow("s", initial), bdExp(bdMul("-1", lambdaText, oneMinusS, tVar)))
	return formatBlumFields(
		"model = poisson",
		"pde = Pi_t = -("+lambdaText+")*(1-s)*Pi",
		"lagrange_form = 0*Pi_s + Pi_t = -("+lambdaText+")*(1-s)*Pi",
		"auxiliary_equations = ds/0 = d"+tVar+"/1 = dPi/(-("+lambdaText+")*(1-s)*Pi)",
		"characteristic_invariant = s",
		"initial_pgf = s^"+fmt.Sprint(initial),
		"particular_pgf = "+pgf,
		"source = M343 Book 4 lines 771-834",
	), nil
}

func pgfSimpleBirthCharacteristicString(betaExpr, initialExpr, timeVar string) (string, error) {
	betaText, _, _, err := parseQueuePositiveRate(betaExpr, "birth rate beta")
	if err != nil {
		return "", err
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	expNeg := birthDeathNegExp(betaText, tVar)
	denominator := bdSub("1", bdMul(bdSub("1", expNeg), "s"))
	core := bdQuo(bdMul("s", expNeg), denominator)
	return formatBlumFields(
		"model = simple_birth",
		"pde = Pi_t = -("+betaText+")*s*(1-s)*Pi_s",
		"lagrange_form = ("+betaText+")*s*(1-s)*Pi_s + Pi_t = 0",
		"auxiliary_equations = ds/(("+betaText+")*s*(1-s)) = d"+tVar+"/1 = dPi/0",
		"characteristic_invariant = (s/(1-s))*exp(-("+betaText+")*"+tVar+")",
		"general_solution = Pi(s,"+tVar+") = psi((s/(1-s))*exp(-("+betaText+")*"+tVar+"))",
		"initial_pgf = s^"+fmt.Sprint(initial),
		"particular_pgf = "+bdPow(core, initial),
		"source = M343 Book 4 lines 835-863 and 1457-1555",
	), nil
}

func pgfPureDeathCharacteristicString(nuExpr, initialExpr, timeVar string) (string, error) {
	nuText, _, _, err := parseQueuePositiveRate(nuExpr, "death rate nu")
	if err != nil {
		return "", err
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	expNeg := birthDeathNegExp(nuText, tVar)
	core := bdSub("1", bdMul(bdSub("1", "s"), expNeg))
	return formatBlumFields(
		"model = pure_death",
		"pde = Pi_t = ("+nuText+")*(1-s)*Pi_s",
		"lagrange_form = -("+nuText+")*(1-s)*Pi_s + Pi_t = 0",
		"auxiliary_equations = ds/(-("+nuText+")*(1-s)) = d"+tVar+"/1 = dPi/0",
		"characteristic_invariant = (1-s)*exp(-("+nuText+")*"+tVar+")",
		"general_solution = Pi(s,"+tVar+") = psi((1-s)*exp(-("+nuText+")*"+tVar+"))",
		"initial_pgf = s^"+fmt.Sprint(initial),
		"particular_pgf = "+bdPow(core, initial),
		"source = M343 Book 4 lines 865-871",
	), nil
}

func pgfSimpleBirthDeathCharacteristicString(betaExpr, nuExpr, initialExpr, timeVar string) (string, error) {
	betaText, betaRat, betaNumeric, err := parseQueueNonNegativeRate(betaExpr, "birth rate beta")
	if err != nil {
		return "", err
	}
	nuText, nuRat, nuNumeric, err := parseQueueNonNegativeRate(nuExpr, "death rate nu")
	if err != nil {
		return "", err
	}
	if betaNumeric && nuNumeric && betaRat.Sign() == 0 && nuRat.Sign() == 0 {
		return "", fmt.Errorf("at least one of beta or nu must be positive")
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	baseFields := []string{
		"model = simple_birth_death",
		"pde = (1-s)*((" + nuText + ")-(" + betaText + ")*s)*Pi_s - Pi_t = 0",
		"lagrange_form = (1-s)*((" + nuText + ")-(" + betaText + ")*s)*Pi_s - Pi_t = 0",
		"auxiliary_equations = ds/((1-s)*((" + nuText + ")-(" + betaText + ")*s)) = d" + tVar + "/(-1) = dPi/0",
		"initial_pgf = s^" + fmt.Sprint(initial),
	}
	if birthDeathRatesEqual(betaText, nuText, betaRat, nuRat, betaNumeric, nuNumeric) {
		betaT := bdMul(betaText, tVar)
		numerator := bdSub(bdAdd(betaT, "s"), bdMul("s", betaT))
		denominator := bdSub(bdAdd(betaT, "1"), bdMul("s", betaT))
		baseFields = append(baseFields,
			"critical_case = beta = nu",
			"characteristic_invariant = 1/(1-s) + ("+betaText+")*"+tVar,
			"general_solution = Pi(s,"+tVar+") = psi(1/(1-s) + ("+betaText+")*"+tVar+")",
			"particular_pgf = "+bdPow(bdQuo(numerator, denominator), initial),
			"source = M343 Book 4 lines 1945-1959",
		)
		return formatBlumFields(baseFields...), nil
	}
	deltaText := queueSubExpr(nuText, betaText)
	expDelta := birthDeathExp(deltaText, tVar)
	oneMinusS := bdSub("1", "s")
	nuMinusBetaS := bdSub(nuText, bdMul(betaText, "s"))
	numerator := bdSub(bdMul(nuText, oneMinusS), bdMul(nuMinusBetaS, expDelta))
	denominator := bdSub(bdMul(betaText, oneMinusS), bdMul(nuMinusBetaS, expDelta))
	baseFields = append(baseFields,
		"noncritical_case = beta != nu",
		"characteristic_invariant = ((("+nuText+")-("+betaText+")*s)/(1-s))*exp((("+nuText+")-("+betaText+"))*"+tVar+")",
		"general_solution = Pi(s,"+tVar+") = psi(((("+nuText+")-("+betaText+")*s)/(1-s))*exp((("+nuText+")-("+betaText+"))*"+tVar+"))",
		"particular_pgf = "+bdPow(bdQuo(numerator, denominator), initial),
		"source = M343 Book 4 lines 1902-1924",
	)
	return formatBlumFields(baseFields...), nil
}

func pgfImmigrationDeathCharacteristicString(lambdaExpr, nuExpr, initialExpr, timeVar string) (string, error) {
	lambdaText, _, _, err := parseQueuePositiveRate(lambdaExpr, "immigration rate lambda")
	if err != nil {
		return "", err
	}
	nuText, _, _, err := parseQueuePositiveRate(nuExpr, "death rate nu")
	if err != nil {
		return "", err
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	expNeg := birthDeathNegExp(nuText, tVar)
	oneMinusS := bdSub("1", "s")
	core := bdSub("1", bdMul(oneMinusS, expNeg))
	immigrationFactor := bdExp(bdMul("-1", queueQuoExpr(lambdaText, nuText), oneMinusS, bdSub("1", expNeg)))
	return formatBlumFields(
		"model = immigration_death",
		"pde = ("+nuText+")*(1-s)*Pi_s - Pi_t = ("+lambdaText+")*(1-s)*Pi",
		"lagrange_form = ("+nuText+")*(1-s)*Pi_s - Pi_t = ("+lambdaText+")*(1-s)*Pi",
		"auxiliary_equations = ds/(("+nuText+")*(1-s)) = d"+tVar+"/(-1) = dPi/(("+lambdaText+")*(1-s)*Pi)",
		"characteristic_invariant = (1-s)*exp(-("+nuText+")*"+tVar+")",
		"general_solution = Pi(s,"+tVar+") = exp(("+lambdaText+")*s/("+nuText+"))*psi((1-s)*exp(-("+nuText+")*"+tVar+"))",
		"initial_pgf = s^"+fmt.Sprint(initial),
		"particular_pgf = "+bdMul(immigrationFactor, bdPow(core, initial)),
		"source = M343 Book 4 lines 2170-2182",
	), nil
}

func pgfImmigrationBirthDeathCharacteristicString(betaExpr, nuExpr, lambdaExpr, initialExpr, timeVar string) (string, error) {
	betaText, betaRat, betaNumeric, err := parseQueueNonNegativeRate(betaExpr, "birth rate beta")
	if err != nil {
		return "", err
	}
	nuText, nuRat, nuNumeric, err := parseQueueNonNegativeRate(nuExpr, "death rate nu")
	if err != nil {
		return "", err
	}
	lambdaText, lambdaRat, lambdaNumeric, err := parseQueueNonNegativeRate(lambdaExpr, "immigration rate lambda")
	if err != nil {
		return "", err
	}
	if betaNumeric && betaRat.Sign() == 0 {
		return pgfImmigrationDeathCharacteristicString(lambdaExpr, nuExpr, initialExpr, timeVar)
	}
	if lambdaNumeric && lambdaRat.Sign() == 0 {
		return pgfSimpleBirthDeathCharacteristicString(betaExpr, nuExpr, initialExpr, timeVar)
	}
	if betaNumeric && nuNumeric && betaRat.Sign() == 0 && nuRat.Sign() == 0 {
		return "", fmt.Errorf("at least one of beta or nu must be positive")
	}
	if birthDeathRatesEqual(betaText, nuText, betaRat, nuRat, betaNumeric, nuNumeric) {
		return "", fmt.Errorf("critical immigration-birth-death characteristics with beta = nu require a separate source-backed formula")
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	invariant := "(((" + nuText + ")-(" + betaText + ")*s)/(1-s))*exp(((" + nuText + ")-(" + betaText + "))*" + tVar + ")"
	initialS := "((I-(" + nuText + "))/(I-(" + betaText + ")))"
	lambdaOverBeta := queueQuoExpr(lambdaText, betaText)
	nuMinusBetaS := "((" + nuText + ")-(" + betaText + ")*s)"
	return formatBlumFields(
		"model = immigration_birth_death",
		"pde = (1-s)*(("+nuText+")-("+betaText+")*s)*Pi_s - Pi_t = ("+lambdaText+")*(1-s)*Pi",
		"lagrange_form = (1-s)*(("+nuText+")-("+betaText+")*s)*Pi_s - Pi_t = ("+lambdaText+")*(1-s)*Pi",
		"auxiliary_equations = ds/((1-s)*(("+nuText+")-("+betaText+")*s)) = d"+tVar+"/(-1) = dPi/(("+lambdaText+")*(1-s)*Pi)",
		"conditions = beta != 0 and beta != nu; use immigration_death or critical birth-death subfamilies for degenerate cases",
		"where_I = I = "+invariant,
		"characteristic_invariant = I",
		"general_solution = Pi(s,"+tVar+") = "+nuMinusBetaS+"^(-"+lambdaOverBeta+")*psi(I)",
		"initial_pgf = s^"+fmt.Sprint(initial),
		"particular_solution_template = Pi(s,"+tVar+") = "+nuMinusBetaS+"^(-"+lambdaOverBeta+")*("+initialS+")^"+fmt.Sprint(initial)+"*(("+nuText+")-("+betaText+")*"+initialS+")^("+lambdaOverBeta+")",
		"source = M343 Book 4 lines 1868-1874 with Lagrange method lines 900-1439",
	), nil
}
