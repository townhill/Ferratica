package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// InfiniteProductDataString reports the Andrews-Askey Appendix A convergence
// reduction for product(1+a_n). It deliberately returns theorem-backed
// diagnostics rather than attempting unsafe global convergence proofs.
func InfiniteProductDataString(termExpr, indexRaw string) (string, error) {
	index := normalizeStandaloneVariable(indexRaw, "n")
	if _, err := parseStandaloneExpr(termExpr); err != nil {
		return "", err
	}
	lines := []string{
		"source = Andrews-Askey Appendix A, Theorems A.1.2-A.1.5 lines 26820-26898",
		"product = product_(n>=1) (1 + (" + termExpr + "))",
		"convergence_test = product converges iff sum log(1 + a_" + index + ") converges, after finitely many zero/excluded factors",
		"absolute_test = product converges absolutely iff sum a_" + index + " converges absolutely",
		"uniform_test = if sum |a_" + index + "(x)| converges uniformly, product(1+a_" + index + "(x)) converges uniformly",
		"analyticity = uniformly convergent products of analytic factors represent analytic functions on the region",
		"cas_note = use series/limit tools on log(1+a_" + index + ") or |a_" + index + "| for a concrete certificate",
	}
	return strings.Join(lines, "\n"), nil
}

// AbelMeanString computes Abel means for exactly inferred C-finite coefficient
// sequences by recovering their ordinary generating function and evaluating it
// at x=1 when the denominator is nonzero.
func AbelMeanString(termExpr, indexRaw string) (string, error) {
	index := normalizeStandaloneVariable(indexRaw, "n")
	terms, err := exactSequenceTerms(termExpr, index, 40)
	if err != nil {
		return "", err
	}
	coeffs, ok := inferCFiniteRecurrence(terms, 8)
	if !ok {
		return strings.Join([]string{
			"source = Andrews-Askey Appendix B, Abel mean definition B.1.1 lines 26917-26931",
			"abel_mean = not certified",
			"reason = coefficient sequence was not recognized as C-finite from exact samples up to order 8",
		}, "\n"), nil
	}
	initials := make([]*big.Rat, len(coeffs))
	for i := range initials {
		initials[i] = new(big.Rat).Set(terms[i])
	}
	seq := &CFiniteSequence{Coefficients: coeffs, Initials: initials}
	num, den := seq.GeneratingFunctionPolynomialsIn("x")
	mean, finite, err := evalRationalGeneratingFunctionAtOne(num, den)
	if err != nil {
		return "", err
	}
	lines := []string{
		"source = Andrews-Askey Appendix B, Abel mean definition B.1.1 lines 26917-26931",
		"term = " + termExpr,
		"ordinary_generating_function = (" + num + ") / (" + den + ")",
		"recovered_recurrence = " + seq.RecurrenceString("b"),
	}
	if !finite {
		lines = append(lines,
			"abel_mean = not finite",
			"reason = recovered generating function has a pole at x=1")
	} else {
		lines = append(lines, "abel_mean = "+mean.RatString())
	}
	lines = append(lines, "definition = lim_(x->1-) sum_(n>=0) b_n*x^n")
	return strings.Join(lines, "\n"), nil
}

// CesaroMeanString evaluates the finite Andrews-Askey (C,alpha) quotient
// from B.2.4. The existence of the limit N->infinity is intentionally reported
// as a separate obligation.
func CesaroMeanString(termExpr, indexRaw, alphaExpr, upperExpr string) (string, error) {
	index := normalizeStandaloneVariable(indexRaw, "n")
	alpha, err := parseStandaloneRationalConstant(alphaExpr, "Cesaro alpha")
	if err != nil {
		return "", err
	}
	if alpha.Cmp(big.NewRat(-1, 1)) <= 0 {
		return "", fmt.Errorf("cesaro_mean requires alpha > -1")
	}
	N, err := parseNonNegativeIntExpr(upperExpr, "Cesaro truncation N")
	if err != nil {
		return "", err
	}
	if N > 500 {
		return "", fmt.Errorf("cesaro_mean truncation too large (max 500)")
	}
	terms, err := exactSequenceTerms(termExpr, index, N+1)
	if err != nil {
		return "", err
	}
	sum := new(big.Rat)
	alpha1 := new(big.Rat).Add(alpha, big.NewRat(1, 1))
	for ell := 0; ell <= N; ell++ {
		weight := risingRat(alpha1, ell)
		weight.Quo(weight, new(big.Rat).SetInt(factorialBig(ell)))
		sum.Add(sum, new(big.Rat).Mul(weight, terms[N-ell]))
	}
	scale := new(big.Rat).SetInt(factorialBig(N))
	scale.Quo(scale, risingRat(alpha1, N))
	mean := new(big.Rat).Mul(scale, sum)
	lines := []string{
		"source = Andrews-Askey Appendix B, Cesaro mean formula B.2.4 lines 27043-27139",
		"term = " + termExpr,
		"alpha = " + alpha.RatString(),
		fmt.Sprintf("N = %d", N),
		"finite_cesaro_mean = " + mean.RatString(),
		"formula = N!/(alpha+1)_N * sum_{ell=0}^N ((alpha+1)_ell/ell!) b_(N-ell)",
		"summability_obligation = finite (C,alpha) summability requires the displayed quotient to have a limit as N -> infinity",
	}
	return strings.Join(lines, "\n"), nil
}

// FractionalIntegralString implements the normalized Riemann-Liouville
// fractional integral I_alpha from Andrews-Askey B.3.2.
//
// tau is the integration variable of the answer: see integrationVariable for its name.
func FractionalIntegralString(expr, timeVar, alphaExpr string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	if len(extras) > 1 {
		return "", fmt.Errorf("usage: fractional_integral(expr, t, alpha[, tau])")
	}
	tauGiven := ""
	if len(extras) == 1 {
		tauGiven = extras[0]
	}
	tauVar, err := integrationVariable("fractional_integral", tauGiven, timeVar, expr)
	if err != nil {
		return "", err
	}
	alpha, err := parseStandaloneRationalConstant(alphaExpr, "fractional integral alpha")
	if err != nil {
		return "", err
	}
	if alpha.Sign() <= 0 {
		return "", fmt.Errorf("fractional_integral requires alpha > 0")
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, timeVar)
	if coeff, power, ok := matchOperatorPowerLaw(parsed, timeVar); ok && power.Cmp(big.NewRat(-1, 1)) > 0 {
		total := new(big.Rat).Add(power, alpha)
		gammas := gammaRatioText(
			[]*big.Rat{new(big.Rat).Add(power, big.NewRat(1, 1))},
			[]*big.Rat{new(big.Rat).Add(total, big.NewRat(1, 1))},
		)
		result := powerTextForRational(timeVar, total)
		if gammas != "1" {
			result = multiplyStandaloneFactors(gammas, result)
		}
		// I_alpha is linear, so a constant input c gives c*I_alpha(1).
		result = timesConstant(coeff, result)
		if parsed.IsZero() {
			result = "0"
		}
		return strings.Join([]string{
			"source = Andrews-Askey Appendix B, fractional integral B.3.2 lines 27169-27178",
			"operator = I_" + alpha.RatString(),
			"input = " + ast.Format(parsed),
			"result = " + result,
			"rule = I_alpha(t^p) = Gamma(p+1)/Gamma(p+alpha+1)*t^(p+alpha), p > -1",
		}, "\n"), nil
	}
	funcTau, changed := substituteSymbolInExpr(parsed, timeVar, ast.NewVariable(tauVar))
	if !changed {
		funcTau = parsed
	}
	kernelPower := new(big.Rat).Sub(alpha, big.NewRat(1, 1))
	kernel := powerTextForRational("("+timeVar+" - "+tauVar+")", kernelPower)
	return strings.Join([]string{
		"source = Andrews-Askey Appendix B, fractional integral B.3.2 lines 27169-27178",
		"operator = I_" + alpha.RatString(),
		"result = (1/Gamma(" + alpha.RatString() + "))*int((" + kernel + ")*(" + formatRawStandaloneExpr(funcTau, tauVar) + "), " + tauVar + ", 0, " + timeVar + ")",
		"semigroup = I_alpha I_beta = I_(alpha+beta), Re(alpha),Re(beta)>0",
	}, "\n"), nil
}

// LagrangeInversionString computes the truncated Lagrange inversion expansion
// for x = y*phi(x) and f(x(y)).
func LagrangeInversionString(phiExpr, fExpr, variableRaw, targetRaw, orderExpr string) (string, error) {
	variable := normalizeStandaloneVariable(variableRaw, "x")
	target := normalizeStandaloneVariable(targetRaw, "y")
	order, err := parseNonNegativeIntExpr(orderExpr, "Lagrange inversion order")
	if err != nil {
		return "", err
	}
	if order > 20 {
		return "", fmt.Errorf("lagrange_inversion order too large (max 20)")
	}
	phiAST, err := parseStandaloneExpr(phiExpr)
	if err != nil {
		return "", err
	}
	phiAST = normalizeStandaloneExpr(phiAST, variable)
	fAST, err := parseStandaloneExpr(fExpr)
	if err != nil {
		return "", err
	}
	fAST = normalizeStandaloneExpr(fAST, variable)
	phiText := ast.Format(phiAST)
	fText := ast.Format(fAST)
	f0, err := substituteSingleVarIntoString(fText, variable, ast.NewNumberLiteral(big.NewRat(0, 1)))
	if err != nil {
		return "", err
	}
	fPrime, err := DifferentiateString(fText, variable)
	if err != nil {
		return "", fmt.Errorf("lagrange_inversion f' failed: %w", err)
	}
	terms := []string{}
	if !isStandaloneZeroString(f0) {
		terms = append(terms, f0)
	}
	for r := 1; r <= order; r++ {
		body, err := multiplyStandaloneStrings(fPrime, "("+phiText+")^"+strconv.Itoa(r), variable)
		if err != nil {
			return "", err
		}
		for d := 0; d < r-1; d++ {
			body, err = DifferentiateString(body, variable)
			if err != nil {
				return "", fmt.Errorf("lagrange_inversion derivative %d for coefficient %d failed: %w", d+1, r, err)
			}
		}
		coeff, err := substituteSingleVarIntoString(body, variable, ast.NewNumberLiteral(big.NewRat(0, 1)))
		if err != nil {
			return "", err
		}
		scale := new(big.Rat).Inv(new(big.Rat).SetInt(factorialBig(r)))
		coeff, err = scaleStandaloneString(coeff, scale, variable)
		if err != nil {
			return "", err
		}
		if isStandaloneZeroString(coeff) {
			continue
		}
		term := coeff
		if r == 1 {
			term = multiplyStandaloneFactors(term, target)
		} else {
			term = multiplyStandaloneFactors(term, target+"^"+strconv.Itoa(r))
		}
		terms = append(terms, term)
	}
	expansion := "0"
	if len(terms) > 0 {
		expansion = normalizeSeriesSigns(strings.Join(terms, " + "))
	}
	lines := []string{
		"source = Andrews-Askey Appendix E, Lagrange inversion E.1.2 lines 28165-28255",
		"functional_equation = " + variable + " = " + target + "*(" + phiText + ")",
		"function = " + fText,
		"expansion = " + expansion,
		"coefficient_rule = [y^r] f(x(y)) = 1/r! * [D_x^(r-1)(f'(x)*phi(x)^r)]_{x=0}",
	}
	return strings.Join(lines, "\n"), nil
}

func exactSequenceTerms(termExpr, variable string, count int) ([]*big.Rat, error) {
	if count < 0 {
		return nil, fmt.Errorf("negative sequence sample count")
	}
	out := make([]*big.Rat, count)
	for n := 0; n < count; n++ {
		sub, err := substituteSingleVarIntoString(termExpr, variable, ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
		if err != nil {
			return nil, fmt.Errorf("term at %s=%d: %w", variable, n, err)
		}
		rf, _, err := parseStandaloneRational(sub, "x")
		if err != nil {
			return nil, fmt.Errorf("term at %s=%d is not rational: %w", variable, n, err)
		}
		rat, ok := algorithmHyperConstantRat(rf)
		if !ok || rat == nil {
			return nil, fmt.Errorf("term at %s=%d did not evaluate to an exact rational", variable, n)
		}
		out[n] = rat
	}
	return out, nil
}

func evalRationalGeneratingFunctionAtOne(num, den string) (*big.Rat, bool, error) {
	numVal, err := evalRatPolyStringAtOne(num)
	if err != nil {
		return nil, false, err
	}
	denVal, err := evalRatPolyStringAtOne(den)
	if err != nil {
		return nil, false, err
	}
	if denVal.Sign() == 0 {
		return nil, false, nil
	}
	return new(big.Rat).Quo(numVal, denVal), true, nil
}

func evalRatPolyStringAtOne(polyText string) (*big.Rat, error) {
	p, err := parseStandalonePoly(polyText, "x")
	if err != nil {
		return nil, err
	}
	coeffs, err := polyOverFieldRatCoeffs(p)
	if err != nil {
		return nil, err
	}
	out := new(big.Rat)
	for _, c := range coeffs {
		out.Add(out, c)
	}
	return out, nil
}

func risingRat(a *big.Rat, n int) *big.Rat {
	out := big.NewRat(1, 1)
	for i := 0; i < n; i++ {
		out.Mul(out, new(big.Rat).Add(a, big.NewRat(int64(i), 1)))
	}
	return out
}
