package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type renewalWaitingLaw struct {
	values        []int
	probabilities []*big.Rat
	pgf           string
}

func RenewalOccurrencePGFString(valuesExpr, probabilitiesExpr, variable string) (string, error) {
	law, variable, err := parseRenewalWaitingLaw(valuesExpr, probabilitiesExpr, variable)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"waiting_time_values = "+formatIntVector(law.values),
		"waiting_time_probabilities = "+formatRatVector(law.probabilities),
		"F("+variable+") = "+law.pgf,
		"U("+variable+") = 1/(1 - ("+law.pgf+"))",
		"formula = U(s)=1/(1-F(s))",
		"source = M343 Book 5 lines 1517-1538",
	), nil
}

func RenewalOccurrenceProbabilityString(valuesExpr, probabilitiesExpr, nExpr string) (string, error) {
	law, _, err := parseRenewalWaitingLaw(valuesExpr, probabilitiesExpr, "s")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "renewal occurrence time n")
	if err != nil {
		return "", err
	}
	coeffs := renewalOccurrenceCoefficients(law.values, law.probabilities, n)
	return formatBlumFields(
		"waiting_time_values = "+formatIntVector(law.values),
		"waiting_time_probabilities = "+formatRatVector(law.probabilities),
		"n = "+fmt.Sprint(n),
		"u_n = "+ratExpr(coeffs[n]),
		"coefficients_u_0_to_n = "+formatIndexedRatVector("u", coeffs),
		"recurrence = u_0=1, u_n=sum_{k=1}^n f_k*u_{n-k}",
		"source = M343 Book 5 lines 1517-1538 and 1571-1583",
	), nil
}

func RenewalLimitString(valuesExpr, probabilitiesExpr string) (string, error) {
	law, _, err := parseRenewalWaitingLaw(valuesExpr, probabilitiesExpr, "s")
	if err != nil {
		return "", err
	}
	mean := renewalWaitingMean(law.values, law.probabilities)
	limit := probQuo(probOne, mean)
	return formatBlumFields(
		"waiting_time_values = "+formatIntVector(law.values),
		"waiting_time_probabilities = "+formatRatVector(law.probabilities),
		"mu_T = "+ratExpr(mean),
		"lim_u_n = "+ratExpr(limit),
		"formula = lim_{n->inf} u_n=1/mu_T=1/F'(1)",
		"source = M343 Book 5 lines 1645-1655",
	), nil
}

func RenewalRthWaitingPGFString(valuesExpr, probabilitiesExpr, rExpr, variable string) (string, error) {
	law, variable, err := parseRenewalWaitingLaw(valuesExpr, probabilitiesExpr, variable)
	if err != nil {
		return "", err
	}
	r, err := parsePositiveIntExpr(rExpr, "renewal occurrence index r")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"waiting_time_values = "+formatIntVector(law.values),
		"waiting_time_probabilities = "+formatRatVector(law.probabilities),
		"r = "+fmt.Sprint(r),
		"F("+variable+") = "+law.pgf,
		"Pi_W_"+fmt.Sprint(r)+"("+variable+") = "+formatPowerExpr(law.pgf, r),
		"formula = Pi_W_r(s)=F(s)^r",
		"source = M343 Book 5 lines 1662-1668",
	), nil
}

func RenewalRthWaitingPMFString(valuesExpr, probabilitiesExpr, rExpr, nExpr string) (string, error) {
	law, _, err := parseRenewalWaitingLaw(valuesExpr, probabilitiesExpr, "s")
	if err != nil {
		return "", err
	}
	r, err := parsePositiveIntExpr(rExpr, "renewal occurrence index r")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "renewal waiting time n")
	if err != nil {
		return "", err
	}
	dist := renewalWaitingDistributionUpTo(law.values, law.probabilities, r, n)
	return formatBlumFields(
		"waiting_time_values = "+formatIntVector(law.values),
		"waiting_time_probabilities = "+formatRatVector(law.probabilities),
		"r = "+fmt.Sprint(r),
		"n = "+fmt.Sprint(n),
		"P(W_"+fmt.Sprint(r)+" = "+fmt.Sprint(n)+") = "+ratExpr(dist[n]),
		"coefficients_W_"+fmt.Sprint(r)+"_0_to_n = "+formatIndexedRatVector("p", dist),
		"formula = [s^n] F(s)^r",
		"source = M343 Book 5 lines 1662-1688 and 1708-1728",
	), nil
}

func RenewalCountAtLeastString(valuesExpr, probabilitiesExpr, rExpr, nExpr string) (string, error) {
	law, _, err := parseRenewalWaitingLaw(valuesExpr, probabilitiesExpr, "s")
	if err != nil {
		return "", err
	}
	r, err := parsePositiveIntExpr(rExpr, "renewal count threshold r")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "renewal count time n")
	if err != nil {
		return "", err
	}
	value := renewalWaitingCDFUpTo(law.values, law.probabilities, r, n)
	return formatBlumFields(
		"waiting_time_values = "+formatIntVector(law.values),
		"waiting_time_probabilities = "+formatRatVector(law.probabilities),
		"r = "+fmt.Sprint(r),
		"n = "+fmt.Sprint(n),
		"P(X_"+fmt.Sprint(n)+" >= "+fmt.Sprint(r)+") = "+ratExpr(value),
		"formula = P(X_n>=r)=P(W_r<=n)",
		"source = M343 Book 5 lines 1738-1764",
	), nil
}

func RenewalCountExactString(valuesExpr, probabilitiesExpr, xExpr, nExpr string) (string, error) {
	law, _, err := parseRenewalWaitingLaw(valuesExpr, probabilitiesExpr, "s")
	if err != nil {
		return "", err
	}
	x, err := parseNonNegativeIntExprLocal(xExpr, "renewal count x")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "renewal count time n")
	if err != nil {
		return "", err
	}
	atLeastX := big.NewRat(1, 1)
	if x > 0 {
		atLeastX = renewalWaitingCDFUpTo(law.values, law.probabilities, x, n)
	}
	atLeastNext := renewalWaitingCDFUpTo(law.values, law.probabilities, x+1, n)
	exact := probSub(atLeastX, atLeastNext)
	return formatBlumFields(
		"waiting_time_values = "+formatIntVector(law.values),
		"waiting_time_probabilities = "+formatRatVector(law.probabilities),
		"x = "+fmt.Sprint(x),
		"n = "+fmt.Sprint(n),
		"P(X_"+fmt.Sprint(n)+" = "+fmt.Sprint(x)+") = "+ratExpr(exact),
		"formula = P(X_n=x)=P(W_x<=n)-P(W_{x+1}<=n), with P(W_0<=n)=1",
		"source = M343 Book 5 lines 1738-1772",
	), nil
}

func parseRenewalWaitingLaw(valuesExpr, probabilitiesExpr, variable string) (*renewalWaitingLaw, string, error) {
	values, probabilities, err := parsePGFPMFInputs(valuesExpr, probabilitiesExpr)
	if err != nil {
		return nil, "", err
	}
	for i, value := range values {
		if value <= 0 {
			return nil, "", fmt.Errorf("renewal waiting-time support[%d] must be a positive integer", i)
		}
	}
	variable = normalizeStandaloneVariable(variable, "s")
	return &renewalWaitingLaw{
		values:        values,
		probabilities: probabilities,
		pgf:           formatPGFPolynomial(values, probabilities, variable),
	}, variable, nil
}

func renewalOccurrenceCoefficients(values []int, probabilities []*big.Rat, n int) []*big.Rat {
	coeffs := zeroRatSlice(n + 1)
	coeffs[0] = big.NewRat(1, 1)
	for target := 1; target <= n; target++ {
		sum := big.NewRat(0, 1)
		for i, value := range values {
			if value <= target {
				sum = probAdd(sum, probMul(probabilities[i], coeffs[target-value]))
			}
		}
		coeffs[target] = sum
	}
	return coeffs
}

func renewalWaitingDistributionUpTo(values []int, probabilities []*big.Rat, r, n int) []*big.Rat {
	current := zeroRatSlice(n + 1)
	current[0] = big.NewRat(1, 1)
	for step := 0; step < r; step++ {
		next := zeroRatSlice(n + 1)
		for total, currentProb := range current {
			if currentProb.Sign() == 0 {
				continue
			}
			for i, value := range values {
				newTotal := total + value
				if newTotal <= n {
					next[newTotal] = probAdd(next[newTotal], probMul(currentProb, probabilities[i]))
				}
			}
		}
		current = next
	}
	return current
}

func renewalWaitingCDFUpTo(values []int, probabilities []*big.Rat, r, n int) *big.Rat {
	if r == 0 {
		return big.NewRat(1, 1)
	}
	dist := renewalWaitingDistributionUpTo(values, probabilities, r, n)
	total := big.NewRat(0, 1)
	for _, p := range dist {
		total = probAdd(total, p)
	}
	return total
}

func renewalWaitingMean(values []int, probabilities []*big.Rat) *big.Rat {
	mean := big.NewRat(0, 1)
	for i, value := range values {
		mean = probAdd(mean, probMul(big.NewRat(int64(value), 1), probabilities[i]))
	}
	return mean
}

func zeroRatSlice(n int) []*big.Rat {
	values := make([]*big.Rat, n)
	for i := range values {
		values[i] = big.NewRat(0, 1)
	}
	return values
}

func formatIndexedRatVector(prefix string, values []*big.Rat) string {
	parts := make([]string, len(values))
	for i, value := range values {
		parts[i] = prefix + "_" + fmt.Sprint(i) + "=" + ratExpr(value)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
