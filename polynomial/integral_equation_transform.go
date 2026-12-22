package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// VolterraSolveString solves Volterra convolution equations by Laplace methods.
//
// Usage:
//
//	volterra_solve(kernel, forcing, t[, kind[, s[, tau]]])
//
// The kernel is supplied as a function of the lag variable. The optional kind is
// "second" (default) for u(t)=f(t)+∫_0^t k(t-tau)u(tau)d tau and "first" for
// f(t)=∫_0^t k(t-tau)u(tau)d tau.
//
// The lag variable tau is part of how the input is read (lagKernelInputError). The transform
// variable s and the names u, U of the unknown and its transform are added by the answer, so
// they are taken from what the input leaves unused (madeUpSymbol, unknownFunctionNames).
func VolterraSolveString(kernelExpr, forcingExpr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	opts, err := parseVolterraSolveExtras(timeVar, kernelExpr, forcingExpr, extras...)
	if err != nil {
		return "", err
	}
	u, bigU := opts.unknown, opts.unknownTransform

	kernelAST, err := parseIntegralEquationExpr(kernelExpr, opts.tauVar)
	if err != nil {
		return "", err
	}
	forcingAST, err := parseIntegralEquationExpr(forcingExpr, timeVar)
	if err != nil {
		return "", err
	}

	kernelText := formatRawStandaloneExpr(kernelAST, opts.tauVar)
	forcingText := formatRawStandaloneExpr(forcingAST, timeVar)
	lagText := lagKernelDisplay(kernelAST, opts.tauVar, timeVar, opts.tauVar)

	forcingTransform, err := laplaceIntegralEquationTransformAST(forcingAST, timeVar, opts.transformVar)
	if err != nil {
		return "", err
	}
	kernelTransform, err := laplaceIntegralEquationTransformAST(kernelAST, opts.tauVar, opts.transformVar)
	if err != nil {
		return "", err
	}

	var transformEquation string
	var transformSolution string
	switch opts.kind {
	case "first":
		if laplaceTextIsZero(kernelTransform, opts.transformVar) {
			return "", fmt.Errorf("volterra_solve: the kernel is zero, so the equation of the first kind determines no solution")
		}
		transformEquation = forcingTransform + " = (" + kernelTransform + ")*" + bigU + "(" + opts.transformVar + ")"
		transformSolution, err = quotientStandaloneStrings(forcingTransform, kernelTransform, opts.transformVar)
		if err != nil {
			return "", err
		}
	case "second":
		denominator, derr := subtractStandaloneStrings("1", kernelTransform, opts.transformVar)
		if derr != nil {
			return "", derr
		}
		if laplaceTextIsZero(denominator, opts.transformVar) {
			return "", fmt.Errorf("volterra_solve: the transform of the kernel is 1, so the equation of the second kind determines no solution")
		}
		transformEquation = bigU + "(" + opts.transformVar + ") = " + forcingTransform + " + (" + kernelTransform + ")*" + bigU + "(" + opts.transformVar + ")"
		transformSolution, err = quotientStandaloneStrings(forcingTransform, denominator, opts.transformVar)
		if err != nil {
			return "", err
		}
	default:
		return "", fmt.Errorf("unsupported Volterra kind %q", opts.kind)
	}

	solution, err := inverseLaplaceIntegralEquationTransform(transformSolution, opts.transformVar, timeVar)
	if err != nil {
		solution = "inverse_laplace(" + transformSolution + ", " + opts.transformVar + ", " + timeVar + ")"
	}

	equation := u + "(" + timeVar + ") = " + forcingText + " + int((" + lagText + ")*" + u + "(" + opts.tauVar + "), " + opts.tauVar + ", 0, " + timeVar + ")"
	if opts.kind == "first" {
		equation = forcingText + " = int((" + lagText + ")*" + u + "(" + opts.tauVar + "), " + opts.tauVar + ", 0, " + timeVar + ")"
	}

	lines := []string{
		"kind = " + opts.kind,
		"equation = " + equation,
		"kernel = " + kernelText,
		"forcing = " + forcingText,
		"laplace_forcing = " + forcingTransform,
		"laplace_kernel = " + kernelTransform,
		"transform_equation = " + transformEquation,
		"transform_solution = " + bigU + "(" + opts.transformVar + ") = " + transformSolution,
		"solution = " + solution,
	}
	return strings.Join(lines, "\n"), nil
}

// AbelSolveString solves Abel and generalized Abel equations by Laplace methods.
//
// Usage:
//
//	abel_solve(forcing, t[, alpha[, tau[, s]]])
//
// The integration variable tau, the transform variable s and the names u, U of the unknown and
// its transform are added by the answer, so they are taken from what the forcing leaves unused
// (integrationVariable, madeUpSymbol, unknownFunctionNames). The solution is the inversion
// formula of InverseAbelString.
func AbelSolveString(forcingExpr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	opts, err := parseAbelSolveExtras(timeVar, forcingExpr, extras...)
	if err != nil {
		return "", err
	}
	u, bigU := opts.unknown, opts.unknownTransform

	forcingAST, err := parseIntegralEquationExpr(forcingExpr, timeVar)
	if err != nil {
		return "", err
	}
	kernelAST := rewriteIntegralEquationUnaryExpr(fractionalKernelPower(opts.alpha, opts.tauVar))

	forcingText := formatRawStandaloneExpr(forcingAST, timeVar)
	kernelText := formatRawStandaloneExpr(kernelAST, opts.tauVar)
	abelKernel := kernelTextForShift(opts.alpha, timeVar, opts.tauVar)

	forcingTransform, err := laplaceIntegralEquationTransformAST(forcingAST, timeVar, opts.transformVar)
	if err != nil {
		return "", err
	}
	kernelTransform := abelKernelTransformText(opts.alpha, opts.transformVar)
	transformSolution, err := quotientStandaloneStrings(forcingTransform, kernelTransform, opts.transformVar)
	if err != nil {
		return "", err
	}

	solution, err := fractionalAbelInverseExpr(forcingExpr, timeVar, opts.tauVar, opts.alpha)
	if err != nil {
		return "", err
	}

	lines := []string{
		"equation = " + forcingText + " = int((" + abelKernel + ")*" + u + "(" + opts.tauVar + "), " + opts.tauVar + ", 0, " + timeVar + ")",
		"alpha = " + opts.alpha.RatString(),
		"kernel = " + kernelText,
		"laplace_forcing = " + forcingTransform,
		"laplace_kernel = " + kernelTransform,
		"transform_equation = " + forcingTransform + " = (" + kernelTransform + ")*" + bigU + "(" + opts.transformVar + ")",
		"transform_solution = " + bigU + "(" + opts.transformVar + ") = " + transformSolution,
		"solution = " + solution,
	}
	return strings.Join(lines, "\n"), nil
}

// WienerHopfString solves supported full-line Wiener-Hopf convolution equations
// by raw Fourier transforms and reports the textbook half-line factorization
// template without claiming to solve that harder boundary-value problem.
//
// Usage:
//
//	wiener_hopf(kernel, forcing, t[, w])
//
// The frequency variable w, the integration variable tau of the displayed equation and the names
// u, U of the unknown and its transform are added by the answer, so they are taken from what the
// kernel and the forcing leave unused (madeUpSymbol, unknownFunctionNames).
func WienerHopfString(kernelExpr, forcingExpr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	used := identifiersIn(kernelExpr, forcingExpr)
	used[timeVar] = true
	freqVar, err := parseWienerHopfExtras(timeVar, used, extras...)
	if err != nil {
		return "", err
	}
	tauVar := firstUnusedSymbol(used, "tau")
	u, bigU := unknownFunctionNames(used)

	kernelAST, err := parseIntegralEquationExpr(kernelExpr, timeVar)
	if err != nil {
		return "", err
	}
	forcingAST, err := parseIntegralEquationExpr(forcingExpr, timeVar)
	if err != nil {
		return "", err
	}

	kernelText := formatRawStandaloneExpr(kernelAST, timeVar)
	forcingText := formatRawStandaloneExpr(forcingAST, timeVar)
	lagText := lagKernelDisplay(kernelAST, timeVar, timeVar, tauVar)

	forcingTransform, err := fourierIntegralEquationTransformAST(forcingAST, timeVar, freqVar)
	if err != nil {
		return "", err
	}
	kernelTransform, err := fourierIntegralEquationTransformAST(kernelAST, timeVar, freqVar)
	if err != nil {
		return "", err
	}
	if laplaceTextIsZero(kernelTransform, freqVar) {
		return "", fmt.Errorf("wiener_hopf: the kernel is zero, so the equation determines no solution")
	}
	transformSolution, err := quotientStandaloneStrings(forcingTransform, kernelTransform, freqVar)
	if err != nil {
		return "", err
	}

	solution, err := inverseFourierIntegralEquationTransform(transformSolution, freqVar, timeVar)
	if err != nil {
		solution = "inverse_fourier(" + transformSolution + ", " + freqVar + ", " + timeVar + ")"
	}

	lines := []string{
		"equation = " + forcingText + " = int((" + lagText + ")*" + u + "(" + tauVar + "), " + tauVar + ", -inf, inf)",
		"kernel = " + kernelText,
		"forcing = " + forcingText,
		"fourier_convention = F(" + freqVar + ") = int(f(" + timeVar + ")*exp(-i*" + freqVar + "*" + timeVar + "), " + timeVar + ", -inf, inf)",
		"fourier_forcing = " + forcingTransform,
		"fourier_kernel = " + kernelTransform,
		"transform_equation = " + forcingTransform + " = (" + kernelTransform + ")*" + bigU + "(" + freqVar + ")",
		"transform_solution = " + bigU + "(" + freqVar + ") = " + transformSolution,
		"solution = " + solution,
		"half_line_status = not_solved_formal_setup_only",
		"half_line_reason = certified Wiener-Hopf factorization and Hardy plus/minus split are not implemented",
		"half_line_factorization_required = H_-(" + freqVar + ") + G_+(" + freqVar + ") = K(" + freqVar + ")*" + bigU + "(" + freqVar + ")",
		"kernel_split_required = K(" + freqVar + ") = K_-(" + freqVar + ")/K_+(" + freqVar + ")",
		"hardy_split_required = K_+(" + freqVar + ")*H_-(" + freqVar + ") = P_+(" + freqVar + ") + Q_-(" + freqVar + ")",
		"half_line_solution_returned = false",
	}
	return strings.Join(lines, "\n"), nil
}

type volterraSolveOptions struct {
	kind             string
	transformVar     string
	tauVar           string
	unknown          string
	unknownTransform string
}

type abelSolveOptions struct {
	alpha            *big.Rat
	transformVar     string
	tauVar           string
	unknown          string
	unknownTransform string
}

// unknownFunctionNames returns the names of an unknown function and of its transform: u and U,
// or the first of u1 and U1, u2 and U2, ... of which used holds neither. Both are added to used.
// With a parameter u in the input, u(t) = u*t + ... would mean two things by one letter.
func unknownFunctionNames(used map[string]bool) (string, string) {
	lower, upper := "u", "U"
	for k := 1; used[lower] || used[upper]; k++ {
		lower, upper = fmt.Sprintf("u%d", k), fmt.Sprintf("U%d", k)
	}
	used[lower], used[upper] = true, true
	return lower, upper
}

func parseVolterraSolveExtras(timeVar, kernelExpr, forcingExpr string, extras ...string) (*volterraSolveOptions, error) {
	opts := &volterraSolveOptions{
		kind:   "second",
		tauVar: "tau",
	}
	if len(extras) > 3 {
		return nil, fmt.Errorf("usage: volterra_solve(kernel, forcing, t[, kind[, s[, tau]]])")
	}
	start := 0
	if len(extras) > 0 {
		switch strings.ToLower(strings.TrimSpace(extras[0])) {
		case "first", "second":
			opts.kind = strings.ToLower(strings.TrimSpace(extras[0]))
			start = 1
		}
	}
	transformGiven := ""
	if len(extras) > start {
		transformGiven = strings.TrimSpace(extras[start])
	}
	if len(extras) > start+1 {
		opts.tauVar = normalizeStandaloneVariable(extras[start+1], "tau")
	}
	if len(extras) > start+2 {
		return nil, fmt.Errorf("usage: volterra_solve(kernel, forcing, t[, kind[, s[, tau]]])")
	}
	if err := lagKernelInputError("volterra_solve", kernelExpr, forcingExpr, timeVar, opts.tauVar); err != nil {
		return nil, err
	}
	if transformGiven == timeVar || transformGiven == opts.tauVar {
		return nil, fmt.Errorf("volterra_solve requires distinct transform, time, and lag variables")
	}
	used := identifiersIn(kernelExpr, forcingExpr)
	used[timeVar], used[opts.tauVar] = true, true
	var err error
	if opts.transformVar, err = madeUpSymbol("volterra_solve", "transform variable", transformGiven, used, "s"); err != nil {
		return nil, err
	}
	opts.unknown, opts.unknownTransform = unknownFunctionNames(used)
	return opts, nil
}

func parseAbelSolveExtras(timeVar, forcingExpr string, extras ...string) (*abelSolveOptions, error) {
	alpha, tauGiven, err := parseFractionalOperatorArgs(extras[:integralEquationMinInt(len(extras), 2)]...)
	if err != nil {
		return nil, fmt.Errorf("usage: abel_solve(forcing, t[, alpha[, tau[, s]]]): %w", err)
	}
	opts := &abelSolveOptions{alpha: alpha}
	transformGiven := ""
	switch len(extras) {
	case 0, 1, 2:
	case 3:
		transformGiven = strings.TrimSpace(extras[2])
	default:
		return nil, fmt.Errorf("usage: abel_solve(forcing, t[, alpha[, tau[, s]]])")
	}
	if opts.alpha.Sign() <= 0 || opts.alpha.Cmp(big.NewRat(1, 1)) >= 0 {
		return nil, fmt.Errorf("abel_solve requires 0 < alpha < 1")
	}
	if tauGiven == timeVar {
		return nil, fmt.Errorf("abel_solve requires distinct time and lag variables")
	}
	if transformGiven != "" && (transformGiven == timeVar || transformGiven == tauGiven) {
		return nil, fmt.Errorf("abel_solve requires distinct transform, time, and lag variables")
	}
	used := identifiersIn(forcingExpr)
	used[timeVar] = true
	// A transform variable that is given is set aside first, so that a default tau avoids it.
	if transformGiven != "" {
		if opts.transformVar, err = madeUpSymbol("abel_solve", "transform variable", transformGiven, used, "s"); err != nil {
			return nil, err
		}
	}
	if opts.tauVar, err = madeUpSymbol("abel_solve", "integration variable", tauGiven, used, "tau"); err != nil {
		return nil, err
	}
	if transformGiven == "" {
		opts.transformVar = firstUnusedSymbol(used, "s")
	}
	opts.unknown, opts.unknownTransform = unknownFunctionNames(used)
	return opts, nil
}

// parseWienerHopfExtras settles the frequency variable: w, or the first of w1, w2, ... that used
// does not hold, unless one is given.
func parseWienerHopfExtras(timeVar string, used map[string]bool, extras ...string) (string, error) {
	if len(extras) > 1 {
		return "", fmt.Errorf("usage: wiener_hopf(kernel, forcing, t[, w])")
	}
	given := ""
	if len(extras) == 1 {
		given = strings.TrimSpace(extras[0])
	}
	if given == timeVar {
		return "", fmt.Errorf("wiener_hopf requires distinct time and frequency variables")
	}
	return madeUpSymbol("wiener_hopf", "frequency variable", given, used, "w")
}

func parseIntegralEquationExpr(raw, variable string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	return rewriteIntegralEquationUnaryExpr(parsed), nil
}

func rewriteIntegralEquationUnaryExpr(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return cloneExprAST(n)
	case *ast.Symbol:
		return cloneExprAST(n)
	case *ast.UnaryExpr:
		inner := rewriteIntegralEquationUnaryExpr(n.Expr)
		switch n.Op {
		case ast.UnaryPlus:
			return inner
		case ast.UnaryMinus:
			return ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), inner)
		default:
			return &ast.UnaryExpr{Op: n.Op, Expr: inner}
		}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    n.Op,
			Left:  rewriteIntegralEquationUnaryExpr(n.Left),
			Right: rewriteIntegralEquationUnaryExpr(n.Right),
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, 0, len(n.Args))
		for _, arg := range n.Args {
			args = append(args, rewriteIntegralEquationUnaryExpr(arg))
		}
		return ast.NewCall(n.Callee.Name, args...)
	default:
		return cloneExprAST(expr)
	}
}

func laplaceIntegralEquationTransformAST(expr ast.Expr, timeVar, transformVar string) (string, error) {
	out, err := laplaceExprString(rewriteIntegralEquationUnaryExpr(cloneExprAST(expr)), timeVar, transformVar)
	if err != nil {
		return "", err
	}
	return normalizeLaplaceRepeatedDenominatorDisplay(out, transformVar), nil
}

func fourierIntegralEquationTransformAST(expr ast.Expr, timeVar, freqVar string) (string, error) {
	return fourierExprString(rewriteIntegralEquationUnaryExpr(cloneExprAST(expr)), timeVar, freqVar)
}

func inverseLaplaceIntegralEquationTransform(expr, transformVar, timeVar string) (string, error) {
	parsed, err := parseIntegralEquationExpr(expr, transformVar)
	if err != nil {
		return "", err
	}
	return inverseLaplaceExprString(parsed, transformVar, timeVar)
}

func inverseFourierIntegralEquationTransform(expr, freqVar, timeVar string) (string, error) {
	parsed, err := parseIntegralEquationExpr(expr, freqVar)
	if err != nil {
		return "", err
	}
	out, err := inverseFourierIntegralEquationAST(parsed, freqVar, timeVar)
	if err != nil {
		return "", err
	}
	cleaned, cerr := parseIntegralEquationExpr(out, timeVar)
	if cerr != nil {
		return out, nil
	}
	return formatTimeDomainOutputAST(cleaned, timeVar), nil
}

func inverseFourierIntegralEquationAST(expr ast.Expr, freqVar, timeVar string) (string, error) {
	out, err := inverseFourierExprString(expr, freqVar, timeVar)
	if err == nil {
		return out, nil
	}
	if out, ok, derr := inverseFourierAdditiveExtended(expr, freqVar, timeVar); ok {
		return out, derr
	}
	if out, ok, derr := inverseFourierConstantFactorExtended(expr, freqVar, timeVar); ok {
		return out, derr
	}
	if out, ok, derr := inverseFourierFrequencyPolynomialRule(expr, freqVar, timeVar); ok {
		return out, derr
	}
	return "", err
}

func inverseFourierAdditiveExtended(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false, nil
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return "", false, nil
	}
	left, err := inverseFourierIntegralEquationAST(bin.Left, freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	right, err := inverseFourierIntegralEquationAST(bin.Right, freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	if bin.Op == ast.BinaryAdd {
		out, err := addTimeDomainOutputStrings(left, right, timeVar)
		return out, true, err
	}
	out, err := subtractTimeDomainOutputStrings(left, right, timeVar)
	return out, true, err
}

func inverseFourierConstantFactorExtended(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	factors := flattenMul(expr)
	if len(factors) <= 1 {
		return "", false, nil
	}
	constFactors := make([]ast.Expr, 0, len(factors))
	depFactors := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if containsVariable(factor, freqVar) {
			depFactors = append(depFactors, factor)
		} else {
			constFactors = append(constFactors, factor)
		}
	}
	if len(constFactors) == 0 || len(depFactors) == 0 {
		return "", false, nil
	}
	base, err := inverseFourierIntegralEquationAST(rebuildMul(depFactors), freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	constText := simplifyStandaloneFormattedExpr(rebuildMul(constFactors), freqVar)
	out, err := multiplyTimeDomainOutputStrings(constText, base, timeVar)
	return out, true, err
}

func inverseFourierFrequencyPolynomialRule(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	factors := flattenMul(expr)
	if len(factors) < 2 {
		return "", false, nil
	}
	for i, factor := range factors {
		if constantText, coreText, ok := inverseFourierGaussianCore(factor, timeVar, freqVar); ok {
			rest := make([]ast.Expr, 0, len(factors)-1)
			rest = append(rest, factors[:i]...)
			rest = append(rest, factors[i+1:]...)
			polyTerms, ok := frequencyPolynomialTerms(rebuildMul(rest), freqVar)
			if !ok {
				continue
			}
			out, derr := applyFrequencyPolynomialToInverseFourier(polyTerms, coreText, timeVar)
			if derr != nil {
				return "", true, derr
			}
			if constantText != "1" {
				out, derr = multiplyTimeDomainOutputStrings(constantText, out, timeVar)
			}
			return out, true, derr
		}
		base, err := inverseFourierExprString(factor, freqVar, timeVar)
		if err != nil {
			continue
		}
		rest := make([]ast.Expr, 0, len(factors)-1)
		rest = append(rest, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		polyTerms, ok := frequencyPolynomialTerms(rebuildMul(rest), freqVar)
		if !ok {
			continue
		}
		out, derr := applyFrequencyPolynomialToInverseFourier(polyTerms, base, timeVar)
		return out, true, derr
	}
	return "", false, nil
}

func inverseFourierGaussianCore(expr ast.Expr, timeVar, freqVar string) (string, string, bool) {
	a, ok := matchGaussianKernel(expr, freqVar)
	if !ok || a == nil || a.Sign() <= 0 {
		return "", "", false
	}
	aText := a.RatString()
	constantText := "1/(2*sqrt(pi*(" + aText + ")))"
	coreText := "exp(-(" + powerExpr(timeVar, 2) + ")/(4*(" + aText + ")))"
	return constantText, coreText, true
}

func applyFrequencyPolynomialToInverseFourier(terms map[int]*big.Rat, baseText, timeVar string) (string, error) {
	degrees := make([]int, 0, len(terms))
	for degree, coeff := range terms {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		degrees = append(degrees, degree)
	}
	if len(degrees) == 0 {
		return "0", nil
	}
	sort.Ints(degrees)
	var result string
	for _, degree := range degrees {
		term, err := inverseFourierPolynomialTerm(baseText, timeVar, degree, terms[degree])
		if err != nil {
			return "", err
		}
		if result == "" {
			result = term
			continue
		}
		result, err = addTimeDomainOutputStrings(result, term, timeVar)
		if err != nil {
			return "", err
		}
	}
	return result, nil
}

func inverseFourierPolynomialTerm(baseText, timeVar string, degree int, coeff *big.Rat) (string, error) {
	if coeff == nil || coeff.Sign() == 0 {
		return "0", nil
	}
	derivativeText := baseText
	if degree > 0 {
		derivativeText = "diff(" + baseText + ", " + timeVar + ", " + strconv.Itoa(degree) + ")"
	}
	coeffText := negativeIPowerText(degree)
	if coeff.Cmp(big.NewRat(1, 1)) != 0 {
		ratText := coeff.RatString()
		if coeffText == "1" {
			coeffText = ratText
		} else {
			coeffText = "(" + ratText + ")*(" + coeffText + ")"
		}
	}
	if coeffText == "1" {
		return derivativeText, nil
	}
	return multiplyTimeDomainOutputStrings(coeffText, derivativeText, timeVar)
}

func negativeIPowerText(order int) string {
	switch ((order % 4) + 4) % 4 {
	case 0:
		return "1"
	case 1:
		return "(-i)"
	case 2:
		return "-1"
	default:
		return "i"
	}
}

func frequencyPolynomialTerms(expr ast.Expr, variable string) (map[int]*big.Rat, bool) {
	switch n := expr.(type) {
	case nil:
		return map[int]*big.Rat{0: big.NewRat(1, 1)}, true
	case *ast.NumberLiteral:
		return map[int]*big.Rat{0: new(big.Rat).Set(n.Value)}, true
	case *ast.Symbol:
		if n.Name != variable {
			return nil, false
		}
		return map[int]*big.Rat{1: big.NewRat(1, 1)}, true
	case *ast.UnaryExpr:
		terms, ok := frequencyPolynomialTerms(n.Expr, variable)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return terms, true
		case ast.UnaryMinus:
			for degree, coeff := range terms {
				terms[degree] = new(big.Rat).Neg(coeff)
			}
			return terms, true
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			left, ok := frequencyPolynomialTerms(n.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := frequencyPolynomialTerms(n.Right, variable)
			if !ok {
				return nil, false
			}
			return addPolynomialTerms(left, right), true
		case ast.BinarySub:
			left, ok := frequencyPolynomialTerms(n.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := frequencyPolynomialTerms(n.Right, variable)
			if !ok {
				return nil, false
			}
			for degree, coeff := range right {
				right[degree] = new(big.Rat).Neg(coeff)
			}
			return addPolynomialTerms(left, right), true
		case ast.BinaryMul:
			left, ok := frequencyPolynomialTerms(n.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := frequencyPolynomialTerms(n.Right, variable)
			if !ok {
				return nil, false
			}
			return multiplyPolynomialTerms(left, right), true
		case ast.BinaryDiv:
			left, ok := frequencyPolynomialTerms(n.Left, variable)
			if !ok {
				return nil, false
			}
			den, ok := evalNumericRat(n.Right)
			if !ok || den == nil || den.Sign() == 0 {
				return nil, false
			}
			inv := new(big.Rat).Inv(den)
			for degree, coeff := range left {
				left[degree] = new(big.Rat).Mul(coeff, inv)
			}
			return left, true
		case ast.BinaryPow:
			if rat, ok := evalNumericRat(n.Right); ok && rat != nil && rat.IsInt() && rat.Sign() >= 0 {
				exp := int(rat.Num().Int64())
				base, ok := frequencyPolynomialTerms(n.Left, variable)
				if !ok {
					return nil, false
				}
				result := map[int]*big.Rat{0: big.NewRat(1, 1)}
				for i := 0; i < exp; i++ {
					result = multiplyPolynomialTerms(result, base)
				}
				return result, true
			}
			return nil, false
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func addPolynomialTerms(left, right map[int]*big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat, len(left)+len(right))
	for degree, coeff := range left {
		out[degree] = new(big.Rat).Set(coeff)
	}
	for degree, coeff := range right {
		if existing, ok := out[degree]; ok {
			sum := new(big.Rat).Add(existing, coeff)
			if sum.Sign() == 0 {
				delete(out, degree)
				continue
			}
			out[degree] = sum
			continue
		}
		out[degree] = new(big.Rat).Set(coeff)
	}
	return out
}

func multiplyPolynomialTerms(left, right map[int]*big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat, len(left)*len(right))
	for leftDegree, leftCoeff := range left {
		for rightDegree, rightCoeff := range right {
			degree := leftDegree + rightDegree
			product := new(big.Rat).Mul(leftCoeff, rightCoeff)
			if product.Sign() == 0 {
				continue
			}
			if existing, ok := out[degree]; ok {
				sum := new(big.Rat).Add(existing, product)
				if sum.Sign() == 0 {
					delete(out, degree)
					continue
				}
				out[degree] = sum
				continue
			}
			out[degree] = product
		}
	}
	return out
}

func quotientStandaloneStrings(numer, denom, variable string) (string, error) {
	numerAST, err := parseStandaloneExpr(numer)
	if err != nil {
		return "", err
	}
	denomAST, err := parseStandaloneExpr(denom)
	if err != nil {
		return "", err
	}
	numerAST = normalizeStandaloneExpr(numerAST, variable)
	denomAST = normalizeStandaloneExpr(denomAST, variable)
	quotientAST := simplifyIntegralEquationQuotientAST(numerAST, denomAST)
	return simplifyStandaloneFormattedExpr(quotientAST, variable), nil
}

func lagKernelDisplay(kernelAST ast.Expr, kernelVar, timeVar, tauVar string) string {
	lagKernel, changed := substituteSymbolInExpr(kernelAST, kernelVar, ast.NewSub(ast.NewVariable(timeVar), ast.NewVariable(tauVar)))
	if !changed {
		lagKernel = kernelAST
	}
	return formatRawStandaloneExpr(lagKernel, timeVar)
}

func kernelTextForShift(alpha *big.Rat, timeVar, tauVar string) string {
	base := "(" + timeVar + " - " + tauVar + ")"
	if alpha.Cmp(big.NewRat(1, 2)) == 0 {
		return "1/sqrt" + base
	}
	return powerTextForRational(base, new(big.Rat).Neg(alpha))
}

func abelKernelTransformText(alpha *big.Rat, transformVar string) string {
	exp := new(big.Rat).Sub(big.NewRat(1, 1), alpha)
	numer := gammaText(exp)
	denom := powerTextForRational(transformVar, exp)
	if denom == "1" {
		return numer
	}
	if numer == "1" {
		return "1/(" + denom + ")"
	}
	return numer + "/(" + denom + ")"
}

func simplifyIntegralEquationQuotientAST(numerAST, denomAST ast.Expr) ast.Expr {
	if bin, ok := denomAST.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryDiv {
		return ast.NewDiv(ast.NewMul(cloneExprAST(numerAST), cloneExprAST(bin.Right)), cloneExprAST(bin.Left))
	}
	return ast.NewDiv(cloneExprAST(numerAST), cloneExprAST(denomAST))
}

func integralEquationMinInt(a, b int) int {
	if a < b {
		return a
	}
	return b
}
