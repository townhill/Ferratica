package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"
	"time"

	"ferratica/ast"
)

// Coefficients of Fourier and Fourier-Bessel series as definite integrals. The value is that of
// DefiniteIntegrateReport; for a Fourier-Bessel coefficient without one it is the number of NIntegrateString,
// and the output says so.

// expansionBudget is the time for the integrals of one expansion. No integral is begun after it.
const expansionBudget = 20 * time.Second

// expansionIntegrals computes the integrals of one expansion and collects what their values need.
type expansionIntegrals struct {
	variable, lower, upper string
	until                  time.Time
	conditions             []string
	zero                   string // a value of a function that is 0, as defint writes it
}

func newExpansionIntegrals(variable, lower, upper string) *expansionIntegrals {
	return &expansionIntegrals{variable: variable, lower: lower, upper: upper, until: time.Now().Add(expansionBudget)}
}

// value is factor times the integral of the integrand, or "" when it is not found. A divergent integral is an
// error: the function has no such series.
func (x *expansionIntegrals) value(integrand, factor string) (string, error) {
	if time.Now().After(x.until) {
		return "", nil
	}
	report, err := DefiniteIntegrateReport(integrand, x.variable, x.lower, x.upper)
	if err != nil {
		return "", nil
	}
	if report.Convergence == DefiniteDivergent {
		return "", declineCommand("the integral of %s from %s to %s does not converge, so the coefficient does not exist", integrand, x.lower, x.upper)
	}
	if strings.Contains(report.Value, "Derivative(") { // of a function without a definition
		return "", nil
	}
	value := report.Value
	if x.zero != "" {
		value = strings.ReplaceAll(value, x.zero, "0")
	}
	text := "(" + factor + ")*(" + value + ")"
	v := newDfEnv()
	form, ok := v.readForm(text)
	if !ok {
		if text, err = SimplifyExactString(text); err != nil {
			return "", nil
		}
	} else {
		text = v.format(form)
	}
	for _, c := range report.Conditions {
		if !slices.Contains(x.conditions, c) {
			x.conditions = append(x.conditions, c)
		}
	}
	return text, nil
}

// expansionDigits are the digits printed of a coefficient that is only known as a number.
const expansionDigits = 10

// number is factor times the integral of the integrand by quadrature, with the digits that the error estimate
// leaves. Fewer than 3 are not a value: whether a number that small is 0 is not known then.
func (x *expansionIntegrals) number(integrand, factor string) (string, bool) {
	if time.Now().After(x.until) {
		return "", false
	}
	scale, ok := systemValue(factor, nil)
	if !ok || imag(scale) != 0 {
		return "", false
	}
	res, err := NIntegrateString(integrand, x.variable, x.lower, x.upper)
	if err != nil || res.Rough {
		return "", false
	}
	value, off := res.Value*real(scale), math.Abs(res.ErrorEstimate*real(scale))
	digits := expansionDigits
	for ; digits > 0 && off > math.Abs(value)*math.Pow(10, float64(-digits))/2; digits-- {
	}
	if digits < 3 {
		return "", false
	}
	text := strconv.FormatFloat(value, 'g', digits, 64)
	if mantissa, exponent, scientific := strings.Cut(text, "e"); scientific {
		power, _ := strconv.Atoi(exponent)
		text = fmt.Sprintf("%s*10^(%d)", mantissa, power)
	}
	return text, true
}

// signedSum writes the sum of the products of coefficients and basis functions, which come in turn. The basis
// "" stands for 1.
func signedSum(terms []string) string {
	var out strings.Builder
	for i := 0; i < len(terms); i += 2 {
		if terms[i] == "0" {
			continue
		}
		coeff, negative := strings.CutPrefix(terms[i], "-")
		if e, err := parseStandaloneExpr(terms[i]); err == nil {
			if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
				coeff, negative = "("+terms[i]+")", false
			}
		}
		switch {
		case out.Len() == 0 && negative:
			out.WriteString("-")
		case out.Len() > 0 && negative:
			out.WriteString(" - ")
		case out.Len() > 0:
			out.WriteString(" + ")
		}
		switch {
		case terms[i+1] == "":
			out.WriteString(coeff)
		case coeff == "1":
			out.WriteString(terms[i+1])
		default:
			out.WriteString(coeff + "*" + terms[i+1])
		}
	}
	if out.Len() == 0 {
		return "0"
	}
	return out.String()
}

// fourierHalfPeriod reads the half period L of a Fourier series: a positive number or an expression without
// the variable. The text is "pi" when none is given.
func fourierHalfPeriod(given []string, variable string) (string, error) {
	switch len(given) {
	case 0:
		return "pi", nil
	case 1:
	default:
		return "", fmt.Errorf("usage: fourier_series(expr, t, N[, L])")
	}
	e, err := parseStandaloneConstantAST(given[0], variable, "the half period")
	if err != nil {
		return "", err
	}
	text := simplifyStandaloneFormattedExpr(e, variable)
	if value, ok := systemValue(text, nil); ok && (imag(value) != 0 || real(value) <= 0) {
		return "", fmt.Errorf("the half period must be positive, not %s", strings.TrimSpace(given[0]))
	}
	return text, nil
}

// fourierPeriod is 2*L.
func fourierPeriod(half string) string {
	if e, err := parseStandaloneExpr(half); err == nil {
		if q, ok := evalNumericRationalConstant(e); ok {
			return new(big.Rat).Add(q, q).RatString()
		}
	}
	return "2*" + standaloneFactorText(half)
}

// fourierHarmonic is the argument n*pi*t/L of the n-th harmonic.
func fourierHarmonic(n int, variable, half string) string {
	if half == "pi" {
		return fmt.Sprintf("%d*%s", n, variable)
	}
	if e, err := parseStandaloneExpr(half); err == nil {
		if q, ok := evalNumericRationalConstant(e); ok {
			q = new(big.Rat).Quo(big.NewRat(int64(n), 1), q)
			return ratTimes(q, "pi*"+variable)
		}
	}
	return fmt.Sprintf("%d*pi*%s/%s", n, variable, standaloneFactorText(half))
}

// ratTimes is q*text without a factor 1.
func ratTimes(q *big.Rat, text string) string {
	switch {
	case q.Cmp(big.NewRat(1, 1)) == 0:
		return text
	case q.IsInt():
		return q.RatString() + "*" + text
	}
	return "(" + q.RatString() + ")*" + text
}
