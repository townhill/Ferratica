package polynomial

// Hyperbolic functions and the Gamma family in the limit and series engines
// (Ferratica-x6un5, plumu, tssux).
//
//  1. HYPERBOLIC FUNCTIONS. The field builder returns sinh(k*x), cosh(k*x), ... as a placeholder
//     indeterminate with derivative 0 (buildSymbolicHyperbolic); the integrator replaces it later.
//     The limit and series engines never did, and read the placeholder as a constant coefficient:
//     sinh(x)/x -> 0 at infinity "by degree comparison", series(sinh(x)) = "sinh(s)",
//     residue(sinh(x)/x^2) = 0. seriesBuilderHasConstantDerivation now refuses such a build, and
//     the engines work on the definitions
//
//     sinh u = (e^u - e^-u)/2,  cosh u = (e^u + e^-u)/2,  tanh = sinh/cosh,
//     csch = 1/sinh,  sech = 1/cosh,  coth = cosh/sinh
//
//     (NIST Handbook 4.28.1-4.28.7), which are identities of meromorphic functions.
//
//  2. EXPONENTIAL POLYNOMIALS AT INFINITY (limitInfinityExpPolynomial). After that rewrite a limit
//     at infinity is a rational function R(x, E) of x and E = exp(x/D). Write its numerator and
//     denominator as polynomials in E with coefficients in K(x):
//
//     R = (a_m(x) E^m + ... + a_0(x)) / (b_n(x) E^n + ... + b_0(x)),   a_m, b_n != 0.
//
//     For j < m, a_j(x) E^j / (a_m(x) E^m) is a rational function of x times E^(j-m), which tends
//     to 0 as x -> +infinity because x^a e^(-x) -> 0 for every a (NIST Handbook 4.4.15). So
//     R = (a_m(x)/b_n(x)) E^(m-n) (1 + o(1)), and
//
//     m < n: R -> 0;
//     m = n: lim R = lim a_m(x)/b_n(x), a rational limit;
//     m > n: R -> +-infinity with the eventual sign of a_m(x)/b_n(x).
//
//     E is transcendental over K(x), so R(x, E) is the expression wherever its denominator is not
//     0. x -> -infinity is the same statement for R(-x, E).
//
//  3. THE GAMMA FAMILY AT A POLE (limitRewriteGammaPoles). Gamma, digamma and polygamma have poles
//     exactly at the non-positive integers. Direct substitution read gamma(0) as a constant, so
//     x*gamma(x) -> 0*gamma(0) = 0. For an argument u with u(p) = -n, n >= 0, the recurrences
//
//     Gamma(z+1) = z Gamma(z)                                     (NIST Handbook 5.5.1)
//     psi(z+1) = psi(z) + 1/z                                      (5.5.2)
//     psi^(m)(z+1) = psi^(m)(z) + (-1)^m m! z^(-m-1)                (5.15.5)
//
//     applied n+1 times give, as identities of meromorphic functions,
//
//     Gamma(u) = Gamma(u+n+1) / (u (u+1) ... (u+n)),
//     psi(u) = psi(u+n+1) - sum_{k=0..n} 1/(u+k),
//     psi^(m)(u) = psi^(m)(u+n+1) - (-1)^m m! sum_{k=0..n} (u+k)^(-m-1),
//
//     whose special-function calls are analytic at p (their argument is 1 there). A Gamma factor
//     of a product is then replaced by its VALUE at p: if g -> c with c > 0 finite, then h*g has a
//     limit in the extended reals exactly when h has one, and lim h*g = c * lim h (h = (h*g)/g).
//     Gamma(1) = 1, and Gamma(k) = (k-1)! for a positive integer k.
//
// Every rule here proves its conclusion or reports "not handled".

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// limitGammaFamilyMaxShift bounds the number of recurrence steps (the pole index n) and the size of
// a factorial that is folded.
const limitGammaFamilyMaxShift = 20

// limitExpPolynomialMaxPower bounds the power of the common exponential E a term may carry.
const limitExpPolynomialMaxPower = 256

// exprHasVariableHyperbolicCall reports whether expr applies a hyperbolic function to an argument
// that depends on variable.
func exprHasVariableHyperbolicCall(expr ast.Expr, variable string) bool {
	found := false
	mapExprAST(expr, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 && containsVariable(call.Args[0], variable) {
			if _, isHyp := hyperbolicDefinitionAST(strings.ToLower(strings.TrimSpace(call.Callee.Name)), call.Args[0]); isHyp {
				found = true
			}
		}
		return n
	})
	return found
}

// expandVariableHyperbolicCalls replaces every hyperbolic call whose argument depends on variable
// by its definition through exp (NIST Handbook 4.28.1-4.28.7). changed is false when there is none.
func expandVariableHyperbolicCalls(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil || !exprHasVariableHyperbolicCall(expr, variable) {
		return expr, false
	}
	out := mapExprAST(expr, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
			return n
		}
		if def, isHyp := hyperbolicDefinitionAST(strings.ToLower(strings.TrimSpace(call.Callee.Name)), call.Args[0]); isHyp {
			return def
		}
		return n
	})
	return out, true
}

// expRate is the affine argument k*x + b of an exponential.
type expRate struct{ k, b *big.Rat }

// collectAffineExpRates lists the exp calls of expr whose argument depends on variable, keyed by
// their text. ok is false when one of them is not exp(k*x + b) with rational k != 0 and b.
func collectAffineExpRates(expr ast.Expr, variable string) (map[string]expRate, bool) {
	rates := map[string]expRate{}
	ok := true
	mapExprAST(expr, func(n ast.Expr) ast.Expr {
		call, isCall := n.(*ast.CallExpr)
		if !isCall || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
			return n
		}
		if !strings.EqualFold(strings.TrimSpace(call.Callee.Name), "exp") {
			return n
		}
		coeffs, isPoly := definitePolynomialCoeffs(call.Args[0], variable)
		if !isPoly || definitePolyDegree(definitePolyTrim(coeffs)) != 1 {
			ok = false
			return n
		}
		rates[ast.Format(call)] = expRate{k: definitePolyCoeff(coeffs, 1), b: definitePolyCoeff(coeffs, 0)}
		return n
	})
	return rates, ok
}

// replaceExpByCommonGenerator writes every exp(k*x + b) of expr as exp(b)*g^(k*D), g standing for
// exp(x/D) with D the common denominator of the rates.
func replaceExpByCommonGenerator(expr ast.Expr, rates map[string]expRate, gVar string) (ast.Expr, bool) {
	den := big.NewInt(1)
	for _, r := range rates {
		g := new(big.Int).GCD(nil, nil, den, r.k.Denom())
		den.Mul(den, new(big.Int).Quo(r.k.Denom(), g))
	}
	ok := true
	out := mapExprAST(expr, func(n ast.Expr) ast.Expr {
		call, isCall := n.(*ast.CallExpr)
		if !isCall || call.Callee == nil {
			return n
		}
		r, known := rates[ast.Format(call)]
		if !known {
			return n
		}
		power := new(big.Rat).Mul(r.k, new(big.Rat).SetInt(den))
		if !power.IsInt() || !power.Num().IsInt64() {
			ok = false
			return n
		}
		p := power.Num().Int64()
		if p > limitExpPolynomialMaxPower || p < -limitExpPolynomialMaxPower {
			ok = false
			return n
		}
		var term ast.Expr
		if p >= 0 {
			term = ast.NewPower(ast.NewVariable(gVar), ratLiteral(p))
		} else {
			term = ast.NewDiv(ratLiteral(1), ast.NewPower(ast.NewVariable(gVar), ratLiteral(-p)))
		}
		if r.b.Sign() != 0 {
			term = ast.NewMul(ast.NewCall("exp", ast.NewNumberLiteral(new(big.Rat).Set(r.b))), term)
		}
		return term
	})
	return out, ok
}

// limitInfinityExpPolynomial decides the limit at +-infinity of a rational function of the variable
// and of exponentials exp(k*x + b) with rational k and b (point 2 of the file comment). ok is false
// when the expression is not of that form or a sign it needs is not known.
func limitInfinityExpPolynomial(parsed ast.Expr, variable string, isNegInfinity bool) (string, bool) {
	if parsed == nil {
		return "", false
	}
	expr := cloneExprAST(parsed)
	if isNegInfinity {
		expr = substituteSymbolAST(expr, variable, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVariable(variable)})
	}
	rates, ok := collectAffineExpRates(expr, variable)
	if !ok || len(rates) == 0 {
		return "", false
	}
	gVar := chooseFreshAuxVar(expr, "g")
	replaced, ok := replaceExpByCommonGenerator(expr, rates, gVar)
	if !ok {
		return "", false
	}
	rf, builder, err := limitParseRational(ast.Format(replaced), variable)
	if err != nil || rf == nil || rf.IsZero() || !seriesBuilderHasConstantDerivation(builder) {
		return "", false
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, gVar)
	if err != nil {
		return "", false
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, gVar)
	if err != nil {
		return "", false
	}
	m, n := numPoly.Degree(), denPoly.Degree()
	if m <= 0 && n <= 0 {
		return "", false
	}
	numLead, denLead := numPoly.LeadingCoeff(), denPoly.LeadingCoeff()
	if numLead == nil || denLead == nil || numLead.IsZero() || denLead.IsZero() {
		return "", false
	}
	if m < n {
		return "0", true
	}
	ratioText := FinalizeOutput(numLead.Div(denLead).Simplify().String(), OutputFinalizeOptions{
		Variable:                  variable,
		Builder:                   builder,
		PreserveAdditiveConstants: true,
	})
	ratio, err := parseStandaloneExpr(ratioText)
	if err != nil || containsVariable(ratio, gVar) {
		return "", false
	}
	ratio = limitNormalize(ratio, variable)
	if m == n {
		out, decided, rerr := limitAtInfinityRational(ratio, variable, false)
		if rerr != nil || !decided {
			return "", false
		}
		return out, true
	}
	law, known := limitInfinityPowerLaw(ratio, variable, false)
	if !known || law.sign == 0 {
		return "", false
	}
	if law.sign < 0 {
		return limitNegativeInfinity, true
	}
	return limitPositiveInfinity, true
}

// gammaFamilyCall describes a gamma, digamma/psi or polygamma call: its argument and the order m
// of polygamma (0 for digamma, -1 for gamma).
type gammaFamilyCall struct {
	arg   ast.Expr
	order int
}

func asGammaFamilyCall(n ast.Expr) (gammaFamilyCall, bool) {
	call, ok := n.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil {
		return gammaFamilyCall{}, false
	}
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "gamma":
		if len(call.Args) == 1 {
			return gammaFamilyCall{arg: call.Args[0], order: -1}, true
		}
	case "digamma", "psi":
		if len(call.Args) == 1 {
			return gammaFamilyCall{arg: call.Args[0], order: 0}, true
		}
	case "polygamma":
		if len(call.Args) == 2 {
			if m, isRat := evalNumericRationalConstant(call.Args[0]); isRat && m.IsInt() && m.Sign() >= 0 && m.Num().IsInt64() && m.Num().Int64() <= limitGammaFamilyMaxShift {
				return gammaFamilyCall{arg: call.Args[1], order: int(m.Num().Int64())}, true
			}
		}
	}
	return gammaFamilyCall{}, false
}

// limitIntegerValueAtPoint is the value of u at variable = point when that value is provably an
// integer.
func limitIntegerValueAtPoint(u ast.Expr, variable string, point ast.Expr) (int64, bool) {
	value := foldKnownZeroValues(substituteSymbolAST(cloneExprAST(u), variable, cloneExprAST(point)))
	r, ok := evalNumericRationalConstant(value)
	if !ok || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	return r.Num().Int64(), true
}

// limitGammaFamilyPoleAtPoint reports whether n is a gamma, digamma or polygamma call whose
// argument is a non-positive integer at the point, and returns the pole index (minus that integer).
func limitGammaFamilyPoleAtPoint(n ast.Expr, variable string, point ast.Expr) (gammaFamilyCall, int, bool) {
	call, ok := asGammaFamilyCall(n)
	if !ok {
		return gammaFamilyCall{}, 0, false
	}
	v, isInt := limitIntegerValueAtPoint(call.arg, variable, point)
	if !isInt || v > 0 || v < -(1<<20) {
		return gammaFamilyCall{}, 0, false
	}
	return call, int(-v), true
}

// exprHasGammaFamilyPoleAtPoint reports whether expr contains such a call.
func exprHasGammaFamilyPoleAtPoint(expr ast.Expr, variable string, point ast.Expr) bool {
	found := false
	mapExprAST(expr, func(n ast.Expr) ast.Expr {
		if _, _, ok := limitGammaFamilyPoleAtPoint(n, variable, point); ok {
			found = true
		}
		return n
	})
	return found
}

func ratLiteral(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }

// gammaFamilyShiftedArg is u + k.
func gammaFamilyShiftedArg(u ast.Expr, k int) ast.Expr {
	if k == 0 {
		return cloneExprAST(u)
	}
	return ast.NewAdd(cloneExprAST(u), ratLiteral(int64(k)))
}

// gammaPoleDenominator is u (u+1) ... (u+n).
func gammaPoleDenominator(u ast.Expr, n int) ast.Expr {
	var prod ast.Expr
	for k := 0; k <= n; k++ {
		f := gammaFamilyShiftedArg(u, k)
		if prod == nil {
			prod = f
		} else {
			prod = ast.NewMul(prod, f)
		}
	}
	return prod
}

// gammaFamilyRecurrence rewrites one call with pole index n by its recurrence (point 3 of the file
// comment). ok is false when n is too large.
func gammaFamilyRecurrence(call gammaFamilyCall, n int) (ast.Expr, bool) {
	if n > limitGammaFamilyMaxShift {
		return nil, false
	}
	shifted := gammaFamilyShiftedArg(call.arg, n+1)
	if call.order < 0 {
		return ast.NewDiv(ast.NewCall("gamma", shifted), gammaPoleDenominator(call.arg, n)), true
	}
	if call.order == 0 {
		var out ast.Expr = ast.NewCall("digamma", shifted)
		for k := 0; k <= n; k++ {
			out = ast.NewAdd(out, ast.NewDiv(ratLiteral(-1), gammaFamilyShiftedArg(call.arg, k)))
		}
		return out, true
	}
	// (-1)^m m!
	scale := big.NewInt(1)
	for i := 2; i <= call.order; i++ {
		scale.Mul(scale, big.NewInt(int64(i)))
	}
	if call.order%2 == 0 {
		scale.Neg(scale) // the terms are added: -(-1)^m m!
	}
	var out ast.Expr = ast.NewCall("polygamma", ratLiteral(int64(call.order)), shifted)
	for k := 0; k <= n; k++ {
		term := ast.NewDiv(ast.NewNumberLiteral(new(big.Rat).SetInt(scale)),
			ast.NewPower(gammaFamilyShiftedArg(call.arg, k), ratLiteral(int64(call.order+1))))
		out = ast.NewAdd(out, term)
	}
	return out, true
}

// rewriteGammaFamilyPolesByRecurrence applies gammaFamilyRecurrence to every gamma-family call of
// expr that has a pole at the point. The result is the same meromorphic function. ok is false when
// a pole call could not be rewritten; changed is false when there is none.
func rewriteGammaFamilyPolesByRecurrence(expr ast.Expr, variable string, point ast.Expr) (out ast.Expr, changed, ok bool) {
	ok = true
	out = mapExprAST(expr, func(n ast.Expr) ast.Expr {
		call, index, isPole := limitGammaFamilyPoleAtPoint(n, variable, point)
		if !isPole {
			return n
		}
		rewritten, done := gammaFamilyRecurrence(call, index)
		if !done {
			ok = false
			return n
		}
		changed = true
		return rewritten
	})
	return out, changed, ok
}

// gammaAtPositiveInteger is Gamma(k) = (k-1)! for 1 <= k <= limitGammaFamilyMaxShift+1.
func gammaAtPositiveInteger(k int64) (ast.Expr, bool) {
	if k < 1 || k > limitGammaFamilyMaxShift+1 {
		return nil, false
	}
	f := big.NewInt(1)
	for i := int64(2); i < k; i++ {
		f.Mul(f, big.NewInt(i))
	}
	return ast.NewNumberLiteral(new(big.Rat).SetInt(f)), true
}

// limitGammaFactorValue is the replacement of one gamma(u) factor whose argument is an integer v at
// the point: Gamma(v) = (v-1)! for v >= 1, and 1/(u (u+1) ... (u-v)) for v <= 0, the recurrence
// with Gamma(u-v+1) -> Gamma(1) = 1.
func limitGammaFactorValue(n *ast.CallExpr, variable string, point ast.Expr) (ast.Expr, bool) {
	call, isGamma := asGammaFamilyCall(n)
	if !isGamma || call.order >= 0 || !containsVariable(call.arg, variable) {
		return n, false
	}
	v, isInt := limitIntegerValueAtPoint(call.arg, variable, point)
	if !isInt {
		return n, false
	}
	if v >= 1 {
		if lit, ok := gammaAtPositiveInteger(v); ok {
			return lit, true
		}
		return n, false
	}
	if -v > limitGammaFamilyMaxShift {
		return n, false
	}
	return ast.NewDiv(ratLiteral(1), gammaPoleDenominator(call.arg, int(-v))), true
}

// limitReplaceGammaFactorsByValue applies limitGammaFactorValue to the factors of a product or
// quotient (and under integer powers and unary signs). The replacement has the same limit at the
// point as the original, in the sense of point 3 of the file comment. It is NOT the same function,
// so it is applied to top-level factors only.
func limitReplaceGammaFactorsByValue(expr ast.Expr, variable string, point ast.Expr) (ast.Expr, bool) {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil || (n.Op != ast.UnaryMinus && n.Op != ast.UnaryPlus) {
			return expr, false
		}
		inner, changed := limitReplaceGammaFactorsByValue(n.Expr, variable, point)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		if n == nil {
			return expr, false
		}
		if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
			left, lc := limitReplaceGammaFactorsByValue(n.Left, variable, point)
			right, rc := limitReplaceGammaFactorsByValue(n.Right, variable, point)
			if !lc && !rc {
				return expr, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
		}
		if n.Op == ast.BinaryPow {
			if k, isRat := evalNumericRationalConstant(n.Right); isRat && k.IsInt() {
				if left, lc := limitReplaceGammaFactorsByValue(n.Left, variable, point); lc {
					return &ast.BinaryExpr{Op: n.Op, Left: left, Right: n.Right}, true
				}
			}
		}
		return expr, false
	case *ast.CallExpr:
		if n == nil {
			return expr, false
		}
		return limitGammaFactorValue(n, variable, point)
	}
	return expr, false
}

// limitRewriteGammaPoles prepares an expression that has a gamma-family pole at the point for the
// finite-point rules: Gamma factors
// of the product are replaced by their limits, the remaining
// pole calls are rewritten by their recurrences, and the result is expanded so that
// x*(psi(x+1) - 1/x) becomes x*psi(x+1) - 1. handled is false when there is nothing to rewrite or a rewrite
// failed.
func limitRewriteGammaPoles(expr ast.Expr, variable string, point ast.Expr) (ast.Expr, bool) {
	if !exprHasGammaFamilyPoleAtPoint(expr, variable, point) {
		return expr, false
	}
	out, _ := limitReplaceGammaFactorsByValue(expr, variable, point)
	out, _, ok := rewriteGammaFamilyPolesByRecurrence(out, variable, point)
	if !ok || exprHasGammaFamilyPoleAtPoint(out, variable, point) {
		return expr, false
	}
	if expanded, err := expandStandaloneExprAST(out); err == nil {
		out = expanded
	}
	// Cancel the rational factors the expansion exposed (x*(-1/x)).
	out = cancelThroughRegularGammaCalls(out, variable, point)
	return out, true
}

// foldGammaAtPositiveIntegers rewrites gamma(k) for a positive integer literal k as (k-1)! in a
// limit value.
func foldGammaAtPositiveIntegers(text, variable string) string {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	changed := false
	out := mapExprAST(parsed, func(n ast.Expr) ast.Expr {
		call, ok := asGammaFamilyCall(n)
		if !ok || call.order >= 0 {
			return n
		}
		if k, isRat := evalNumericRationalConstant(call.arg); isRat && k.IsInt() && k.Num().IsInt64() {
			if lit, done := gammaAtPositiveInteger(k.Num().Int64()); done {
				changed = true
				return lit
			}
		}
		return n
	})
	if !changed {
		return text
	}
	return simplifyLimitOutputText(ast.Format(out), variable)
}

// seriesRewriteHyperbolicAndGammaPoles returns the expression the series and Laurent engines
// expand: hyperbolic functions of the variable written through exp, and gamma-family calls with a
// pole at the expansion point written through their recurrences. Both rewrites are identities of
// meromorphic functions, so the expansion is unchanged. changed is false when neither applies.
func seriesRewriteHyperbolicAndGammaPoles(parsed ast.Expr, variable string, point ast.Expr) (ast.Expr, bool) {
	out, changed := expandVariableHyperbolicCalls(parsed, variable)
	if rewritten, gammaChanged, ok := rewriteGammaFamilyPolesByRecurrence(out, variable, point); ok && gammaChanged {
		out, changed = cancelThroughRegularGammaCalls(rewritten, variable, point), true
	}
	return out, changed
}

// gammaOpaqueSymbolPrefix names the indeterminates that stand for gamma-family calls in
// cancelThroughRegularGammaCalls.
const gammaOpaqueSymbolPrefix = "zzgammakernel"

// cancelThroughRegularGammaCalls cancels the rational factors of an expression whose gamma-family
// calls the field builder cannot read (Gamma of a non-constant argument). Each call is replaced by
// an indeterminate, the rational function is put in lowest terms, and the calls are put back: an
// identity of meromorphic functions. (x+1)^2*gamma(x+2)/(x*(x+1)^2) becomes gamma(x+2)/x, which is
// defined at -1 together with all its derivatives, so the Laurent coefficients are read by
// substitution, not by repeated L'Hopital steps on growing quotients. The expression is returned
// unchanged when it has no such call, when a call still has a pole at the point, or when the
// simplifier declines.
func cancelThroughRegularGammaCalls(expr ast.Expr, variable string, point ast.Expr) ast.Expr {
	if expr == nil || exprHasGammaFamilyPoleAtPoint(expr, variable, point) || strings.Contains(ast.Format(expr), gammaOpaqueSymbolPrefix) {
		return expr
	}
	symbolOf := make(map[string]string)
	callOf := make(map[string]ast.Expr)
	opaque := mapExprAST(cloneExprAST(expr), func(n ast.Expr) ast.Expr {
		if _, isFamily := asGammaFamilyCall(n); !isFamily || !containsSymbolName(n, variable) {
			return n
		}
		key := ast.Format(n)
		name, seen := symbolOf[key]
		if !seen {
			name = fmt.Sprintf("%s%d", gammaOpaqueSymbolPrefix, len(symbolOf))
			symbolOf[key] = name
			callOf[name] = cloneExprAST(n)
		}
		return ast.NewVariable(name)
	})
	if len(symbolOf) == 0 {
		return expr
	}
	text, err := limitSimplifyString(ast.Format(opaque), variable)
	if err != nil {
		return expr
	}
	simplified, err := parseStandaloneExpr(text)
	if err != nil {
		return expr
	}
	return mapExprAST(simplified, func(n ast.Expr) ast.Expr {
		if v, isVar := n.(*ast.Symbol); isVar && v != nil {
			if call, known := callOf[v.Name]; known {
				return cloneExprAST(call)
			}
		}
		return n
	})
}

// gammaFamilyRegularFormAtPoint writes expr with every gamma-family call regular at the point (by
// the recurrences) and in lowest terms over those calls. The differentiator prints the derivative
// of gamma(x+1) as gamma(x+1)*(Digamma(x) + 1/x), which is regular at 0 only after this step.
func gammaFamilyRegularFormAtPoint(expr ast.Expr, variable string, point ast.Expr) ast.Expr {
	if rewritten, _, ok := rewriteGammaFamilyPolesByRecurrence(expr, variable, point); ok {
		expr = rewritten
	}
	return cancelThroughRegularGammaCalls(expr, variable, point)
}
