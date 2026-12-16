package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func QueueNotationString(arrivalCode, serviceCode, serversExpr string) (string, error) {
	arrival, err := normalizeQueueCode(arrivalCode, "arrival code")
	if err != nil {
		return "", err
	}
	service, err := normalizeQueueCode(serviceCode, "service code")
	if err != nil {
		return "", err
	}
	serversText, _, err := parseQueueServerDescriptor(serversExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"specification = "+arrival+"/"+service+"/"+serversText,
		"arrival_distribution = "+queueCodeMeaning(arrival),
		"service_distribution = "+queueCodeMeaning(service),
		"servers = "+serversText,
		"source = M343 Book 4 lines 2494-2531",
	), nil
}

func MM1QueueDataString(lambdaExpr, epsilonExpr string) (string, error) {
	lambdaText, lambdaRat, lambdaNumeric, err := parseQueuePositiveRate(lambdaExpr, "arrival rate lambda")
	if err != nil {
		return "", err
	}
	epsilonText, epsilonRat, epsilonNumeric, err := parseQueuePositiveRate(epsilonExpr, "service rate epsilon")
	if err != nil {
		return "", err
	}

	rhoText := queueQuoExpr(lambdaText, epsilonText)
	fields := []string{
		"specification = M/M/1",
		"lambda = " + lambdaText,
		"epsilon = " + epsilonText,
		"rho = " + rhoText,
		"forward_equations = dp_0/dt = epsilon*p_1 - lambda*p_0; dp_x/dt = lambda*p_{x-1} + epsilon*p_{x+1} - (lambda + epsilon)*p_x for x >= 1",
		"equilibrium_condition = lambda < epsilon",
		"equilibrium_queue_pmf = p_x = (1-rho)*rho^x for x >= 0",
		"equilibrium_mean_queue_size = rho/(1-rho)",
		"idle_probability = 1-rho",
		"queueing_time_in_equilibrium = Exponential(epsilon-lambda)",
		"mean_queueing_time = 1/(epsilon-lambda)",
		"idle_period = Exponential(lambda), mean = 1/lambda",
		"mean_busy_period = 1/(epsilon-lambda)",
		"mean_customers_per_busy_period = 1/(1-rho)",
		"source = M343 Book 4 lines 2549-2828",
	}

	if lambdaNumeric && epsilonNumeric {
		rho := probQuo(lambdaRat, epsilonRat)
		fields = append(fields,
			"rho_exact = "+ratExpr(rho),
			"equilibrium_exists = "+queueBoolField(rho.Cmp(big.NewRat(1, 1)) < 0),
		)
		if rho.Cmp(big.NewRat(1, 1)) < 0 {
			oneMinusRho := probSub(probOne, rho)
			queueRate := probSub(epsilonRat, lambdaRat)
			fields = append(fields,
				"p_0 = "+ratExpr(oneMinusRho),
				"mean_queue_size = "+ratExpr(probQuo(rho, oneMinusRho)),
				"queueing_time_rate = "+ratExpr(queueRate),
				"mean_queueing_time_exact = "+ratExpr(probQuo(probOne, queueRate)),
				"mean_idle_period = "+ratExpr(probQuo(probOne, lambdaRat)),
				"mean_busy_period_exact = "+ratExpr(probQuo(probOne, queueRate)),
				"mean_customers_per_busy_period_exact = "+ratExpr(probQuo(probOne, oneMinusRho)),
			)
		}
	}

	return formatBlumFields(fields...), nil
}

func MMnQueueDataString(lambdaExpr, epsilonExpr, serversExpr string) (string, error) {
	lambdaText, lambdaRat, lambdaNumeric, err := parseQueuePositiveRate(lambdaExpr, "arrival rate lambda")
	if err != nil {
		return "", err
	}
	epsilonText, epsilonRat, epsilonNumeric, err := parseQueuePositiveRate(epsilonExpr, "service rate epsilon")
	if err != nil {
		return "", err
	}
	n, err := parsePositiveIntExpr(serversExpr, "number of servers")
	if err != nil {
		return "", err
	}

	nText := fmt.Sprint(n)
	rhoText := queueQuoExpr(lambdaText, queueMulExpr(nText, epsilonText))
	kFormula := mmnKFormulaString(n, rhoText)
	fields := []string{
		"specification = M/M/" + nText,
		"lambda = " + lambdaText,
		"epsilon = " + epsilonText,
		"n = " + nText,
		"rho = " + rhoText,
		"equilibrium_condition = lambda < " + queueMulExpr(nText, epsilonText),
		"p_x_for_x<n = (1/K)*n^x*rho^x/x!",
		"p_x_for_x>=n = (1/K)*(n^n/n!)*rho^x",
		"K = " + kFormula,
		"source = M343 Book 4 lines 2873-3114",
	}

	if lambdaNumeric && epsilonNumeric {
		rho := probQuo(lambdaRat, probMul(big.NewRat(int64(n), 1), epsilonRat))
		fields = append(fields,
			"rho_exact = "+ratExpr(rho),
			"equilibrium_exists = "+queueBoolField(rho.Cmp(big.NewRat(1, 1)) < 0),
		)
		if rho.Cmp(big.NewRat(1, 1)) < 0 {
			kExact := mmnKExact(n, rho)
			p0 := probQuo(probOne, kExact)
			immediate := mmnImmediateServiceExact(n, rho, p0)
			fields = append(fields,
				"K_exact = "+ratExpr(kExact),
				"p_0 = "+ratExpr(p0),
				"immediate_service_probability = "+ratExpr(immediate),
			)
		}
	}

	return formatBlumFields(fields...), nil
}

func MMInfQueueDataString(lambdaExpr, epsilonExpr string, timeExpr ...string) (string, error) {
	lambdaText, _, _, err := parseQueuePositiveRate(lambdaExpr, "arrival rate lambda")
	if err != nil {
		return "", err
	}
	epsilonText, _, _, err := parseQueuePositiveRate(epsilonExpr, "service rate epsilon")
	if err != nil {
		return "", err
	}
	fields := []string{
		"specification = M/M/infinity",
		"lambda = " + lambdaText,
		"epsilon = " + epsilonText,
		"equilibrium_distribution = Poisson(" + queueQuoExpr(lambdaText, epsilonText) + ")",
		"source = M343 Book 4 lines 3056-3064",
	}
	if len(timeExpr) > 0 {
		tText := normalizeStandaloneVariable(timeExpr[0], "t")
		transientMean := "((" + lambdaText + ")*(1-exp(-(" + epsilonText + ")*(" + tText + "))))/(" + epsilonText + ")"
		fields = append(fields,
			"initial_condition = X(0)=0",
			"transient_distribution = Poisson("+transientMean+")",
		)
	}
	return formatBlumFields(fields...), nil
}

func MarkovQueueFiniteEquilibriumString(betaListExpr, nuListExpr string) (string, error) {
	betas, err := parseQueueExprList(betaListExpr, "birth rates beta")
	if err != nil {
		return "", err
	}
	nus, err := parseQueueExprList(nuListExpr, "death rates nu")
	if err != nil {
		return "", err
	}
	if len(betas) == 0 || len(nus) == 0 {
		return "", fmt.Errorf("markov_queue_equilibrium requires non-empty beta and nu lists")
	}
	if len(betas) != len(nus) {
		return "", fmt.Errorf("beta and nu lists must have the same length for states 0..N")
	}

	rhoTerms := make([]string, len(betas)+1)
	rhoTerms[0] = "1"
	allNumeric := true
	rhoRats := make([]*big.Rat, len(betas)+1)
	rhoRats[0] = big.NewRat(1, 1)
	for i := 1; i <= len(betas); i++ {
		rhoTerms[i] = queueQuoExpr(queueMulExpr(rhoTerms[i-1], betas[i-1]), nus[i-1])
		value, ok := queueEvalExactRat(rhoTerms[i])
		if ok {
			rhoRats[i] = value
		} else {
			allNumeric = false
		}
	}

	fields := []string{
		"states = 0.." + fmt.Sprint(len(betas)),
		"rho_terms = " + formatQueueIndexedList("rho", rhoTerms),
		"formula = p_x = rho_x/K with K = 1 + rho_1 + rho_2 + ...",
		"source = M343 Book 4 lines 3066-3114",
	}

	if allNumeric {
		k := big.NewRat(0, 1)
		for _, term := range rhoRats {
			k = probAdd(k, term)
		}
		pmf := make([]string, len(rhoRats))
		for i, term := range rhoRats {
			pmf[i] = ratExpr(probQuo(term, k))
		}
		fields = append(fields,
			"K_exact = "+ratExpr(k),
			"pmf = "+formatQueueIndexedList("p", pmf),
		)
	} else {
		kText := queueAddExpr(rhoTerms...)
		pmf := make([]string, len(rhoTerms))
		for i, term := range rhoTerms {
			pmf[i] = queueQuoExpr(term, kText)
		}
		fields = append(fields,
			"K = "+kText,
			"pmf = "+formatQueueIndexedList("p", pmf),
		)
	}

	return formatBlumFields(fields...), nil
}

func MG1PollaczekString(lambdaExpr, meanServiceExpr, varianceExpr string) (string, error) {
	lambdaText, lambdaRat, lambdaNumeric, err := parseQueuePositiveRate(lambdaExpr, "arrival rate lambda")
	if err != nil {
		return "", err
	}
	meanText, meanRat, meanNumeric, err := parseQueuePositiveRate(meanServiceExpr, "mean service time")
	if err != nil {
		return "", err
	}
	varianceText, varianceRat, varianceNumeric, err := parseQueueNonNegativeRate(varianceExpr, "service-time variance")
	if err != nil {
		return "", err
	}
	rhoText := queueMulExpr(lambdaText, meanText)
	formulaText := queueQuoExpr(
		queueAddExpr(
			rhoText,
			queueMulExpr("-1/2", queuePowExpr(rhoText, 2)),
			queueMulExpr("1/2", queuePowExpr(lambdaText, 2), varianceText),
		),
		queueSubExpr("1", rhoText),
	)
	fields := []string{
		"specification = M/G/1",
		"lambda = " + lambdaText,
		"E(T) = " + meanText,
		"V(T) = " + varianceText,
		"rho = " + rhoText,
		"equilibrium_condition = rho < 1",
		"Pollaczek_mean_queue_size = " + formulaText,
		"source = M343 Book 4 lines 3137-3161",
	}
	if lambdaNumeric && meanNumeric && varianceNumeric {
		rho := probMul(lambdaRat, meanRat)
		fields = append(fields,
			"rho_exact = "+ratExpr(rho),
			"equilibrium_exists = "+queueBoolField(rho.Cmp(big.NewRat(1, 1)) < 0),
		)
		if rho.Cmp(big.NewRat(1, 1)) < 0 {
			numerator := probAdd(
				probSub(rho, probMul(big.NewRat(1, 2), probMul(rho, rho))),
				probMul(big.NewRat(1, 2), probMul(probMul(lambdaRat, lambdaRat), varianceRat)),
			)
			meanQueue := probQuo(numerator, probSub(probOne, rho))
			fields = append(fields, "mean_queue_size_exact = "+ratExpr(meanQueue))
		}
	}
	return formatBlumFields(fields...), nil
}

func normalizeQueueCode(raw, what string) (string, error) {
	code := strings.TrimSpace(raw)
	if code == "" {
		return "", fmt.Errorf("%s cannot be empty", what)
	}
	lower := strings.ToLower(code)
	switch lower {
	case "m":
		return "M", nil
	case "d":
		return "D", nil
	case "g":
		return "G", nil
	case "u":
		return "U", nil
	case "gamma":
		return "Gamma", nil
	default:
		return "", fmt.Errorf("unsupported %s %q", what, raw)
	}
}

func queueCodeMeaning(code string) string {
	switch code {
	case "M":
		return "random/Poisson arrivals or exponential service times"
	case "D":
		return "deterministic/constant"
	case "G":
		return "general/unspecified"
	case "U":
		return "uniform"
	case "Gamma":
		return "gamma"
	default:
		return code
	}
}

func parseQueueServerDescriptor(raw string) (string, bool, error) {
	trimmed := strings.TrimSpace(raw)
	switch strings.ToLower(trimmed) {
	case "inf", "infty", "infinity":
		return "infinity", true, nil
	}
	n, err := parsePositiveIntExpr(trimmed, "number of servers")
	if err != nil {
		return "", false, err
	}
	return fmt.Sprint(n), false, nil
}

func parseQueuePositiveRate(raw, what string) (string, *big.Rat, bool, error) {
	text, value, numeric, err := parseQueueRate(raw)
	if err != nil {
		return "", nil, false, err
	}
	if numeric && value.Sign() <= 0 {
		return "", nil, false, fmt.Errorf("%s must be positive", what)
	}
	return text, value, numeric, nil
}

func parseQueueNonNegativeRate(raw, what string) (string, *big.Rat, bool, error) {
	text, value, numeric, err := parseQueueRate(raw)
	if err != nil {
		return "", nil, false, err
	}
	if numeric && value.Sign() < 0 {
		return "", nil, false, fmt.Errorf("%s must be non-negative", what)
	}
	return text, value, numeric, nil
}

func parseQueueRate(raw string) (string, *big.Rat, bool, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return "", nil, false, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	text := simplifyStandaloneFormattedExpr(parsed, "x")
	value, ok := evalNumericRat(parsed)
	if ok {
		return text, value, true, nil
	}
	return text, nil, false, nil
}

func parseQueueExprList(raw, what string) ([]string, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", what, err)
	}
	values := make([]string, 0, len(parts))
	for i, part := range parts {
		text, _, _, err := parseQueueRate(part)
		if err != nil {
			return nil, fmt.Errorf("%s entry %d: %w", what, i, err)
		}
		values = append(values, text)
	}
	return values, nil
}

func queueEvalExactRat(raw string) (*big.Rat, bool) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, false
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	return evalNumericRat(parsed)
}

func queueMulExpr(parts ...string) string {
	clean := make([]string, 0, len(parts))
	for _, part := range parts {
		part = strings.TrimSpace(part)
		if part == "" || part == "1" {
			continue
		}
		clean = append(clean, "("+part+")")
	}
	if len(clean) == 0 {
		return "1"
	}
	return queueSimplifyExpr(strings.Join(clean, "*"))
}

func queueAddExpr(parts ...string) string {
	clean := make([]string, 0, len(parts))
	for _, part := range parts {
		part = strings.TrimSpace(part)
		if part == "" || part == "0" {
			continue
		}
		clean = append(clean, "("+part+")")
	}
	if len(clean) == 0 {
		return "0"
	}
	return queueSimplifyExpr(strings.Join(clean, " + "))
}

func queueSubExpr(a, b string) string {
	return queueSimplifyExpr("((" + a + ")-(" + b + "))")
}

func queueQuoExpr(a, b string) string {
	return queueSimplifyExpr("((" + a + ")/(" + b + "))")
}

func queuePowExpr(base string, n int) string {
	if n == 0 {
		return "1"
	}
	return queueSimplifyExpr("((" + base + ")^" + fmt.Sprint(n) + ")")
}

func queueSimplifyExpr(raw string) string {
	out, err := SimplifyString(raw, "x")
	if err == nil && strings.TrimSpace(out) != "" {
		return out
	}
	return strings.TrimSpace(raw)
}

func queueBoolField(ok bool) string {
	if ok {
		return "true"
	}
	return "false"
}

func mmnKFormulaString(n int, rhoText string) string {
	terms := make([]string, 0, n+1)
	for k := 0; k < n; k++ {
		if k == 0 {
			terms = append(terms, "1")
			continue
		}
		terms = append(terms, queueQuoExpr(queuePowExpr(queueMulExpr(fmt.Sprint(n), rhoText), k), fmt.Sprint(queueFactorialInt(k))))
	}
	last := queueQuoExpr(
		queuePowExpr(queueMulExpr(fmt.Sprint(n), rhoText), n),
		queueMulExpr(fmt.Sprint(queueFactorialInt(n)), queueSubExpr("1", rhoText)),
	)
	terms = append(terms, last)
	return queueAddExpr(terms...)
}

func mmnKExact(n int, rho *big.Rat) *big.Rat {
	total := big.NewRat(0, 1)
	nRat := big.NewRat(int64(n), 1)
	for k := 0; k < n; k++ {
		term := probQuo(queuePowRat(probMul(nRat, rho), k), big.NewRat(int64(queueFactorialInt(k)), 1))
		total = probAdd(total, term)
	}
	lastNum := queuePowRat(probMul(nRat, rho), n)
	lastDen := probMul(big.NewRat(int64(queueFactorialInt(n)), 1), probSub(probOne, rho))
	total = probAdd(total, probQuo(lastNum, lastDen))
	return total
}

func mmnImmediateServiceExact(n int, rho, p0 *big.Rat) *big.Rat {
	total := big.NewRat(0, 1)
	nRat := big.NewRat(int64(n), 1)
	for k := 0; k < n; k++ {
		term := probMul(p0, probQuo(queuePowRat(probMul(nRat, rho), k), big.NewRat(int64(queueFactorialInt(k)), 1)))
		total = probAdd(total, term)
	}
	return total
}

func queuePowRat(base *big.Rat, n int) *big.Rat {
	out := big.NewRat(1, 1)
	for i := 0; i < n; i++ {
		out = probMul(out, base)
	}
	return out
}

func queueFactorialInt(n int) int {
	if n <= 1 {
		return 1
	}
	out := 1
	for i := 2; i <= n; i++ {
		out *= i
	}
	return out
}

func formatQueueIndexedList(prefix string, values []string) string {
	parts := make([]string, len(values))
	for i, value := range values {
		parts[i] = prefix + "_" + fmt.Sprint(i) + "=" + value
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
