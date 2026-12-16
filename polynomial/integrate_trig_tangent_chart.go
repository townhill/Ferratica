package polynomial

// Tangent and cotangent charts of the odd-parity chain route (Ferratica-klwpd).
//
// The field builder represents sin, cos, cot, sec and csc through the half-angle u = tan(theta/2),
// so sqrt(d*tan(theta)) becomes y^2 = 2 d u / (1-u^2), an ELLIPTIC curve, and the exact core declines
// RUBI rows such as
//
//	sin(a+b*x)^2 * (d*tan(a+b*x))^(1/2),   sqrt(d*cot(e+f*x)),   (b*tan(c+d*x))^(2/3).
//
// The integrand actually lies in Q(u)(sqrt(d u)) for u = tan(theta) (genus 0): every monomial
// sin^m cos^n of EVEN total degree m+n is a rational function of tan(theta). This file builds that
// rational image and hands it to the odd-parity route, which integrates it and back-substitutes
// u -> tan(theta) (or cot(theta)).
//
// THEOREM (tangent chart). Let theta = alpha + beta*x with beta = dtheta/dx a nonzero expression free
// of x, u = tan(theta), and D the derivation d/dx. Wherever cos(theta) != 0 the identities
//
//	sin(theta) = u cos(theta),      cos(theta)^2 = 1/(1+u^2)
//
// hold as identities of VALUES, hence sin^m cos^n = u^m cos^(m+n) = u^m (1+u^2)^(-(m+n)/2) when m+n is
// even. Replacing a radicand by an expression with the SAME VALUE leaves its principal radical
// unchanged, so no branch is chosen anywhere. If the integrand F (a function of x only through theta)
// is thereby rewritten exactly as F = G(tan theta), then with D(u) = beta (1+u^2) the chain rule
// (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2: for constant coefficients
// D(H(u)) = H'(u) D(u)) gives
//
//	int F dx = H(tan theta)    for any antiderivative H of h(u) = G(u) / (beta (1+u^2)).
//
// COTANGENT CHART (u = cot theta): cos = u sin, sin^2 = 1/(1+u^2), D(u) = -beta (1+u^2),
// h(u) = -G(u) / (beta (1+u^2)), int F dx = H(cot theta). This is Bioche's rule (F invariant under
// theta -> theta + pi) made exact.
//
// BUILDING G. Each subexpression E is mapped to a pair (R, k) meaning E = R * cos(theta)^k as values
// (sin(theta)^k for the cot chart), R an expression in u and the parameters, k an integer:
//
//	tan chart:  sin -> (u,1)   cos -> (1,1)   tan -> (u,0)   cot -> (1/u,0)   sec -> (1,-1)  csc -> (1/u,-1)
//	cot chart:  sin -> (1,1)   cos -> (u,1)   tan -> (1/u,0) cot -> (u,0)     sec -> (1/u,-1) csc -> (1,-1)
//
//	x-free c -> (c,0);   product (R1 R2, k1+k2);   quotient (R1/R2, k1-k2);   negation (-R, k);
//	integer power (R^n, n k);
//	sum or difference: k1 = k2 (mod 2) required, kmin = min(k1,k2), and with cos^(2j) = (1+u^2)^(-j)
//	    (R1 (1+u^2)^(-(k1-kmin)/2) +- R2 (1+u^2)^(-(k2-kmin)/2), kmin);
//	non-integer (rational or symbolic) power or sqrt: k EVEN required, the result is
//	    ((R (1+u^2)^(-k/2))^p, 0)  -- the radical is never split;
//
// and finally k must be even, G = R (1+u^2)^(-k/2). Any other x-dependent subexpression, a second trig
// argument, or an odd k where evenness is required is a decline ("not handled", never a verdict).
//
// Nothing here is shape-keyed: the recursion is the algebra of the ring Q(params)[u, (1+u^2)^(-1)]
// graded by powers of cos(theta).
//
// HYPERBOLIC TANGENT CHARTS (u = tanh(theta) and u = coth(theta), RUBI batch 16). The same recursion
// with the builder flag `hyperbolic`. Wherever cosh(theta) != 0, sinh(theta) = u cosh(theta) and
// cosh(theta)^2 (1 - u^2) = 1 hold as identities of VALUES (cosh^2 - sinh^2 = 1), so every monomial
// sinh^m cosh^n of EVEN total degree is u^m (1-u^2)^(-(m+n)/2), and a radicand is replaced by an
// expression of the same value: no branch is chosen. D(tanh theta) = beta sech^2 = beta (1-u^2).
// For u = coth(theta): cosh = u sinh, sinh^2 (u^2-1) = 1, D(coth theta) = -beta csch^2 = -beta (u^2-1)
// = beta (1-u^2). Both hyperbolic charts therefore have the SAME image denominator beta (1-u^2) and NO
// sign flip (the circular cot chart has D(u) = -beta (1+u^2)). With w = cosh (tanh chart) or sinh (coth
// chart) the forms R w^k use the table
//
//	tanh chart: sinh -> (u,1)  cosh -> (1,1)  tanh -> (u,0)  coth -> (1/u,0)  sech -> (1,-1)  csch -> (1/u,-1)
//	coth chart: sinh -> (1,1)  cosh -> (u,1)  tanh -> (1/u,0) coth -> (u,0)    sech -> (1/u,-1) csch -> (1,-1)
//
// and w^2 = 1/S(u) with S = 1-u^2 (tanh chart) or S = u^2-1 (coth chart), in place of S = 1+u^2
// (wSquareInverse). Products, quotients, sums, integer powers and the even-k rule for non-integer
// powers are unchanged. A call of the other family at the variable is a decline, and so is an integrand
// with the imaginary unit: the Q(i) radical merges (mergeImaginaryRadicals, oddParityKappaRewrite) were
// derived and tested for the circular functions only.

import (
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
)

// tangentChartForm is the pair (R, k): the value of a subexpression is R * w^k with w = cos(theta)
// (tan chart) or sin(theta) (cot chart), R an expression in the chart variable u and the parameters.
type tangentChartForm struct {
	r ast.Expr
	k int
}

// tangentChartBuilder carries the context of the (R,k) recursion.
type tangentChartBuilder struct {
	thetaStr string // trimmed text of the common trig argument
	variable string // integration variable
	uVar     string // chart variable name
	cot      bool   // true: u = cot(theta), forms are R*sin^k; false: u = tan(theta), forms are R*cos^k
	// hyperbolic selects the hyperbolic functions: u = tanh(theta) with forms R*cosh^k (cot=false) or
	// u = coth(theta) with forms R*sinh^k (cot=true); see the HYPERBOLIC TANGENT CHARTS paragraph.
	hyperbolic bool
	// override maps a top-level radical factor of the integrand to its normalized form c^p * u^(e*p)
	// (normalizeTopLevelMonomialRadicals); form() returns it in place of the recursion.
	override map[ast.Expr]tangentChartForm
	// mergeParts, set by mergeImaginaryRadicals, splits the merged image into its real and imaginary
	// parts (integrate_trig_tangent_chart_merge.go).
	mergeParts *tangentChartMergeParts
	// rationalRadicands lets powerForm keep a non-integer power of a radicand that is a rational (not
	// polynomial) function of u, as the power of that VALUE (no branch is chosen). Set only by the
	// post-failure special-image route (integrate_trig_tangent_special_image.go), whose images go to the
	// special-function builders, not to the inner pipeline the polynomial restriction protects.
	rationalRadicands bool
}

func tcOne() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }

func tcLiteral(e ast.Expr) (*big.Rat, bool) {
	if n, ok := e.(*ast.NumberLiteral); ok && n != nil && n.Value != nil {
		return n.Value, true
	}
	return nil, false
}

// tcMul multiplies two expressions, dropping a factor 1 and folding two numeric literals.
func tcMul(a, b ast.Expr) ast.Expr {
	la, aLit := tcLiteral(a)
	lb, bLit := tcLiteral(b)
	switch {
	case aLit && la.Cmp(big.NewRat(1, 1)) == 0:
		return b
	case bLit && lb.Cmp(big.NewRat(1, 1)) == 0:
		return a
	case aLit && bLit:
		return ast.NewNumberLiteral(new(big.Rat).Mul(la, lb))
	}
	// a * (1/x) is printed a/x rather than a*1/x
	if den, ok := tcReciprocalOf(b); ok {
		return tcDiv(a, den)
	}
	if den, ok := tcReciprocalOf(a); ok {
		return tcDiv(b, den)
	}
	return ast.NewMul(a, b)
}

// tcReciprocalOf returns x when e is the quotient 1/x.
func tcReciprocalOf(e ast.Expr) (ast.Expr, bool) {
	if q, ok := e.(*ast.BinaryExpr); ok && q.Op == ast.BinaryDiv {
		if l, isLit := tcLiteral(q.Left); isLit && l.Cmp(big.NewRat(1, 1)) == 0 {
			return q.Right, true
		}
	}
	return nil, false
}

// tcNeg negates an expression, folding literals and double negations.
func tcNeg(a ast.Expr) ast.Expr {
	if l, ok := tcLiteral(a); ok {
		return ast.NewNumberLiteral(new(big.Rat).Neg(l))
	}
	if un, ok := a.(*ast.UnaryExpr); ok && un.Op == ast.UnaryMinus {
		return un.Expr
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a}
}

// tcDiv divides two expressions, dropping a denominator 1 and folding two numeric literals (never a
// division by a zero literal).
func tcDiv(a, b ast.Expr) ast.Expr {
	la, aLit := tcLiteral(a)
	lb, bLit := tcLiteral(b)
	switch {
	case bLit && lb.Cmp(big.NewRat(1, 1)) == 0:
		return a
	case aLit && bLit && lb.Sign() != 0:
		return ast.NewNumberLiteral(new(big.Rat).Quo(la, lb))
	}
	return ast.NewDiv(a, b)
}

// tcPow raises an expression to an integer power (a negative power is a reciprocal), folding numeric
// literals of moderate size.
func tcPow(a ast.Expr, n int) ast.Expr {
	switch {
	case n == 0:
		return tcOne()
	case n == 1:
		return a
	case n < 0:
		return tcDiv(tcOne(), tcPow(a, -n))
	}
	if l, ok := tcLiteral(a); ok && n <= 64 {
		return ast.NewNumberLiteral(powRat(l, big.NewInt(int64(n))))
	}
	// (1/x)^n is written 1/x^n (exact for an integer n): the binomial-product recognizers of the
	// inner pipeline read x^(-n) * (a + b x^2)^p but not (1/x)^n * (a + b x^2)^p, so
	// cot(theta)^2 * (a + b tan(theta)^2)^p declined although its tan-chart image is an AppellF1
	// binomial product (RUBI batch 13).
	if den, ok := tcReciprocalOf(a); ok {
		return tcDiv(tcOne(), tcPow(den, n))
	}
	return ast.NewPower(a, ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
}

// uSquared is u^2 in the chart variable.
func (b *tangentChartBuilder) uSquared() ast.Expr {
	return ast.NewPower(&ast.Symbol{Name: b.uVar}, ast.NewNumberLiteral(big.NewRat(2, 1)))
}

// wSquareInverse is the polynomial S(u) with w^2 = 1/S(u) as values: 1 + u^2 for the circular charts
// (cos^2 = 1/(1+tan^2), sin^2 = 1/(1+cot^2)), 1 - u^2 for u = tanh(theta) (cosh^2 = 1/(1-tanh^2)) and
// u^2 - 1 for u = coth(theta) (sinh^2 = 1/(coth^2-1)).
func (b *tangentChartBuilder) wSquareInverse() ast.Expr {
	switch {
	case !b.hyperbolic:
		return ast.NewAdd(tcOne(), b.uSquared())
	case !b.cot:
		return ast.NewSub(tcOne(), b.uSquared())
	}
	return ast.NewSub(b.uSquared(), tcOne())
}

// jacobianFactor is the polynomial J(u) with D(u) = (+-)beta J(u): 1 + u^2 for the circular charts
// (D(tan) = beta (1+u^2), D(cot) = -beta (1+u^2)) and 1 - u^2 for BOTH hyperbolic charts
// (D(tanh) = beta sech^2 = beta (1-u^2), D(coth) = -beta csch^2 = beta (1-u^2), no sign flip).
func (b *tangentChartBuilder) jacobianFactor() ast.Expr {
	if b.hyperbolic {
		return ast.NewSub(tcOne(), b.uSquared())
	}
	return ast.NewAdd(tcOne(), b.uSquared())
}

// keptName is the name of the function that is the chart variable: tan or cot, tanh or coth.
func (b *tangentChartBuilder) keptName() string {
	switch {
	case b.hyperbolic && b.cot:
		return "coth"
	case b.hyperbolic:
		return "tanh"
	case b.cot:
		return "cot"
	}
	return "tan"
}

// wName is the name of the function w whose powers grade the forms R*w^k: cos or sin, cosh or sinh.
func (b *tangentChartBuilder) wName() string {
	switch {
	case b.hyperbolic && b.cot:
		return "sinh"
	case b.hyperbolic:
		return "cosh"
	case b.cot:
		return "sin"
	}
	return "cos"
}

func (b *tangentChartBuilder) u() ast.Expr { return &ast.Symbol{Name: b.uVar} }

// scaleByWPower returns R * S(u)^(-j), the value R * w^(2j) with w^2 = 1/S(u) (wSquareInverse).
func (b *tangentChartBuilder) scaleByWPower(r ast.Expr, j int) ast.Expr {
	switch {
	case j == 0:
		return r
	case j > 0:
		return tcDiv(r, tcPow(b.wSquareInverse(), j))
	}
	return tcMul(r, tcPow(b.wSquareInverse(), -j))
}

// final turns a form with EVEN k into the value R * S(u)^(-k/2); ok=false for an odd k.
func (b *tangentChartBuilder) final(f tangentChartForm) (ast.Expr, bool) {
	if f.k%2 != 0 {
		return nil, false
	}
	return b.scaleByWPower(f.r, f.k/2), true
}

// hyperbolicChartNames maps the hyperbolic function names to the circular ones whose form in the
// chart has the same shape (the tables of the header comment coincide under sinh -> sin, ...).
var hyperbolicChartNames = map[string]string{
	"sinh": "sin", "cosh": "cos", "tanh": "tan", "coth": "cot", "sech": "sec", "csch": "csc",
}

// trigForm is the form of sin, cos, tan, cot, sec, csc of theta in the chart (sinh, cosh, tanh, coth,
// sech, csch for a hyperbolic builder; a name of the other family is a decline).
func (b *tangentChartBuilder) trigForm(name string) (tangentChartForm, bool) {
	if b.hyperbolic {
		circular, ok := hyperbolicChartNames[name]
		if !ok {
			return tangentChartForm{}, false
		}
		name = circular
	} else if !isCircularTrigName(name) {
		return tangentChartForm{}, false
	}
	// sin and cos: the chart's own function w has form (1,1); the other is u*w.
	sin, cos := tangentChartForm{b.u(), 1}, tangentChartForm{tcOne(), 1}
	if b.cot {
		sin, cos = tangentChartForm{tcOne(), 1}, tangentChartForm{b.u(), 1}
	}
	inv := func(f tangentChartForm) tangentChartForm { return tangentChartForm{tcDiv(tcOne(), f.r), -f.k} }
	quo := func(p, q tangentChartForm) tangentChartForm { return tangentChartForm{tcDiv(p.r, q.r), p.k - q.k} }
	switch name {
	case "sin":
		return sin, true
	case "cos":
		return cos, true
	case "tan":
		return quo(sin, cos), true
	case "cot":
		return quo(cos, sin), true
	case "sec":
		return inv(cos), true
	case "csc":
		return inv(sin), true
	}
	return tangentChartForm{}, false
}

// form computes the pair (R,k) of e; ok=false is a decline.
func (b *tangentChartBuilder) form(e ast.Expr) (tangentChartForm, bool) {
	if e == nil {
		return tangentChartForm{}, false
	}
	if f, ok := b.override[e]; ok {
		return tangentChartForm{cloneExprAST(f.r), f.k}, true
	}
	if !containsVariable(e, b.variable) {
		return tangentChartForm{cloneExprAST(e), 0}, true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ok := b.form(n.Expr)
		if !ok {
			return tangentChartForm{}, false
		}
		if n.Op == ast.UnaryMinus {
			return tangentChartForm{tcNeg(inner.r), inner.k}, true
		}
		return inner, true
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return tangentChartForm{}, false
		}
		name := strings.ToLower(n.Callee.Name)
		isChartFunction := isCircularTrigName(name)
		if b.hyperbolic {
			_, _, isChartFunction = oddParityFamilyCall(n, true)
		}
		if isChartFunction {
			if strings.TrimSpace(formatExpr(n.Args[0])) != b.thetaStr {
				return tangentChartForm{}, false
			}
			return b.trigForm(name)
		}
		if name == "sqrt" || name == "cbrt" {
			base, ok := b.form(n.Args[0])
			if !ok {
				return tangentChartForm{}, false
			}
			radicand, ok := b.final(base)
			if !ok || !tcPolynomialInU(radicand, b.uVar) {
				return tangentChartForm{}, false
			}
			return tangentChartForm{ast.NewCall(n.Callee.Name, tcExpandedRadicand(radicand, b.uVar)), 0}, true
		}
		return tangentChartForm{}, false
	case *ast.BinaryExpr:
		return b.binaryForm(n)
	}
	return tangentChartForm{}, false
}

func (b *tangentChartBuilder) binaryForm(n *ast.BinaryExpr) (tangentChartForm, bool) {
	if n.Op == ast.BinaryPow {
		return b.powerForm(n)
	}
	l, okL := b.form(n.Left)
	if !okL {
		return tangentChartForm{}, false
	}
	r, okR := b.form(n.Right)
	if !okR {
		return tangentChartForm{}, false
	}
	switch n.Op {
	case ast.BinaryMul:
		return tangentChartForm{tcMul(l.r, r.r), l.k + r.k}, true
	case ast.BinaryDiv:
		return tangentChartForm{tcDiv(l.r, r.r), l.k - r.k}, true
	case ast.BinaryAdd, ast.BinarySub:
		// R1 w^k1 +- R2 w^k2 with k1 = k2 (mod 2): factor w^kmin and use w^(2j) = (1+u^2)^(-j).
		if (l.k-r.k)%2 != 0 {
			return tangentChartForm{}, false
		}
		kmin := l.k
		if r.k < kmin {
			kmin = r.k
		}
		left := b.scaleByWPower(l.r, (l.k-kmin)/2)
		right := b.scaleByWPower(r.r, (r.k-kmin)/2)
		if n.Op == ast.BinaryAdd {
			return tangentChartForm{ast.NewAdd(left, right), kmin}, true
		}
		return tangentChartForm{ast.NewSub(left, right), kmin}, true
	}
	return tangentChartForm{}, false
}

// powerForm handles E^p: an integer literal p multiplies k; any other exponent (rational or symbolic,
// free of the variable) is a principal power of the VALUE R (1+u^2)^(-k/2) and needs an even k.
func (b *tangentChartBuilder) powerForm(n *ast.BinaryExpr) (tangentChartForm, bool) {
	if containsVariable(n.Right, b.variable) {
		return tangentChartForm{}, false
	}
	base, ok := b.form(n.Left)
	if !ok {
		return tangentChartForm{}, false
	}
	if lit, isLit := extractSimpleRationalLiteral(n.Right); isLit && lit != nil && lit.IsInt() {
		if !lit.Num().IsInt64() {
			return tangentChartForm{}, false
		}
		m := lit.Num().Int64()
		if m > oddParityMaxExponent || m < -oddParityMaxExponent {
			return tangentChartForm{}, false
		}
		return tangentChartForm{tcPow(base.r, int(m)), base.k * int(m)}, true
	}
	radicand, ok := b.final(base)
	if !ok {
		return tangentChartForm{}, false
	}
	if !tcPolynomialInU(radicand, b.uVar) {
		if !b.rationalRadicands {
			return tangentChartForm{}, false
		}
		return tangentChartForm{ast.NewPower(radicand, cloneExprAST(n.Right)), 0}, true
	}
	return tangentChartForm{ast.NewPower(tcExpandedRadicand(radicand, b.uVar), cloneExprAST(n.Right)), 0}, true
}

// tcPolynomialInU reports whether the VALUE of e is a polynomial in the chart variable u over the
// parameters: e is built as a rational function of u (every other symbol a constant) and its
// denominator must be free of u, with no algebraic extension needed. The charts accept only such
// radicands. A radicand like 1/u (sqrt(cot(theta)) in the tan chart that is not a top-level factor, or
// a + b/u for a+b*tan in the cot chart) gives an image the inner pipeline integrates far more slowly
// than the original (1/(cot^(7/2)*(a+b*tan)^(3/2)) without the kappa normalization: 1.7 s on the
// original, 20 s on the image, a timeout in the route), and a rational radicand with a (1+u^2)
// denominator (sqrt(a+b*sin^2)) is an elliptic case for the kappa charts and the elliptic routes
// (Ferratica-klwpd). The test is semantic, so (a/(1+u^2) + b)*(1+u^2) from a+b*sec^2 passes.
func tcPolynomialInU(e ast.Expr, uVar string) bool {
	if e == nil {
		return true
	}
	if !containsVariable(e, uVar) {
		return true
	}
	params := collectFreeParams(e, uVar)
	builder := NewFieldBuilderWithParams(uVar, params)
	rf, err := builder.BuildNormalized(cloneExprAST(e))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return false
	}
	rf = rf.Simplify()
	return rf.Den == nil || !polyHasVariable(rf.Den, uVar)
}

// tcExpandedRadicand returns a radicand that tcPolynomialInU accepted in expanded polynomial form,
// the same VALUE, so the principal radical is unchanged: (a/(1+u^2) + b)*(1+u^2) from a+b*sec^2 becomes
// a + b + b*u^2, the binomial the AppellF1 and quadratic-radical routes recognize
// (Ferratica-3pgle). It returns the radicand unchanged when the expansion cannot be built or
// would print a symbol the radicand does not have (the builder renames e and pi to constant-field
// symbols).
func tcExpandedRadicand(radicand ast.Expr, uVar string) ast.Expr {
	if radicand == nil || !containsVariable(radicand, uVar) {
		return radicand
	}
	params := collectFreeParams(radicand, uVar)
	builder := NewFieldBuilderWithParams(uVar, params)
	rf, err := builder.BuildNormalized(cloneExprAST(radicand))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return radicand
	}
	rf = rf.Simplify()
	if rf.Den != nil && polyHasVariable(rf.Den, uVar) {
		return radicand
	}
	// sum_k (c_k/den) u^k, one term per power of u, so a binomial prints as A + B*u^n with A and B
	// free of u (the recursive PolyMV printing would give a + (u^2 + 1)*b).
	coeffs, _, ok := polyMVCoeffsByVar(rf.Num, uVar)
	if !ok {
		return radicand
	}
	var expanded ast.Expr
	for k, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		cAST, perr := parseStandaloneExpr(NewRationalFunc(c, rf.Den).Simplify().String())
		if perr != nil || cAST == nil {
			return radicand
		}
		term := cAST
		if k > 0 {
			term = tcMul(cAST, tcPow(&ast.Symbol{Name: uVar}, k))
		}
		if expanded == nil {
			expanded = term
		} else {
			expanded = ast.NewAdd(expanded, term)
		}
	}
	if expanded == nil {
		return radicand
	}
	allowed := map[string]bool{uVar: true}
	for _, name := range params {
		allowed[name] = true
	}
	for _, name := range collectFreeParams(expanded, uVar) {
		if !allowed[name] {
			return radicand
		}
	}
	return expanded
}

// tcMonomialInU reads e as c * u^n with c free of u and n an integer (ok=false otherwise).
func tcMonomialInU(e ast.Expr, uVar string) (ast.Expr, int, bool) {
	if !containsVariable(e, uVar) {
		return cloneExprAST(e), 0, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == uVar {
			return tcOne(), 1, true
		}
	case *ast.UnaryExpr:
		c, k, ok := tcMonomialInU(n.Expr, uVar)
		if !ok {
			return nil, 0, false
		}
		if n.Op == ast.UnaryMinus {
			return tcNeg(c), k, true
		}
		return c, k, true
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			c1, k1, ok1 := tcMonomialInU(n.Left, uVar)
			c2, k2, ok2 := tcMonomialInU(n.Right, uVar)
			if !ok1 || !ok2 {
				return nil, 0, false
			}
			if n.Op == ast.BinaryMul {
				return tcMul(c1, c2), k1 + k2, true
			}
			return tcDiv(c1, c2), k1 - k2, true
		case ast.BinaryPow:
			lit, isLit := extractSimpleRationalLiteral(n.Right)
			if !isLit || lit == nil || !lit.IsInt() || !lit.Num().IsInt64() {
				return nil, 0, false
			}
			m := lit.Num().Int64()
			if m > oddParityMaxExponent || m < -oddParityMaxExponent {
				return nil, 0, false
			}
			c, k, ok := tcMonomialInU(n.Left, uVar)
			if !ok {
				return nil, 0, false
			}
			return tcPow(c, int(m)), k * int(m), true
		}
	}
	return nil, 0, false
}

// normalizeTopLevelMonomialRadicals handles a radical factor F = B^p (p a rational literal, sqrt
// and cbrt included) that is a MULTIPLICATIVE factor of the whole integrand and whose chart radicand
// is a monomial c*u^e with e < 0 -- sqrt(cot(theta)) in the tan chart has radicand 1/u. The image
// takes c^p * u^(e*p) instead of (c*u^e)^p, and the answer is multiplied by
//
//	kappa = (c*kept(theta)^e)^p / (c^p * kept(theta)^(e*p)),   kept = tan (cot for the cot chart).
//
// c*kept(theta)^e has the same VALUE as B, so the numerator is F itself, and with p = r/q,
// kappa^q = (c*kept^e)^r / (c^r * kept^(e*r)) = 1: kappa is algebraic over the constants, hence a
// constant (Bronstein, Symbolic Integration I, section 3.3, Lemma 3.3.2), locally constant on the
// domain, so int F*R dx = kappa * int c^p kept^(e*p) R dx. Without it the image carries (1/u)^p, which
// the inner pipeline integrates about ten times more slowly than u^(-p) (Ferratica-klwpd).
// It returns the kappa factors, to be multiplied into the antiderivative.
func (b *tangentChartBuilder) normalizeTopLevelMonomialRadicals(working ast.Expr, theta ast.Expr) []ast.Expr {
	if theta == nil {
		return nil
	}
	kept := b.keptName()
	var extras []ast.Expr
	// inDen tracks whether the factor sits in a denominator: the image replaces the factor F by
	// F/kappa, so a factor in the numerator multiplies the antiderivative by kappa and one in a
	// denominator by 1/kappa. (For a square root kappa = +-1 and the two agree; for a cube root
	// kappa^6 = 1 and they do not.)
	addKappa := func(kappa ast.Expr, inDen bool) {
		if inDen {
			kappa = tcDiv(tcOne(), kappa)
		}
		extras = append(extras, kappa)
	}
	var walk func(e ast.Expr, inDen bool)
	walk = func(e ast.Expr, inDen bool) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr, inDen)
			return
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryMul {
				walk(n.Left, inDen)
				walk(n.Right, inDen)
				return
			}
			if n.Op == ast.BinaryDiv {
				walk(n.Left, inDen)
				walk(n.Right, !inDen)
				return
			}
		}
		if _, done := b.override[e]; done {
			return // merged by mergeImaginaryRadicals
		}
		var base ast.Expr
		var p *big.Rat
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt":
					base, p = n.Args[0], big.NewRat(1, 2)
				case "cbrt":
					base, p = n.Args[0], big.NewRat(1, 3)
				}
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && !containsVariable(n.Right, b.variable) {
				if lit, isLit := extractSimpleRationalLiteral(n.Right); isLit && lit != nil && !lit.IsInt() {
					base, p = n.Left, lit
				}
			}
		}
		if base == nil || p == nil || !containsVariable(base, b.variable) {
			return
		}
		f, ok := b.form(base)
		if !ok {
			return
		}
		if f.k%2 != 0 {
			// ODD k (a radical of sec, csc, or of an odd power of cos/sin times a tan-free factor:
			// (d*sec(theta))^(1/3)). Write B^p = kappa2 * (B^2)^(p/2): with p = r/q,
			// kappa2^(2q) = B^(2r) / (B^2)^r = 1, so kappa2 is algebraic over the constants, hence
			// constant (Lemma 3.3.2). B^2 has form (R^2, 2k), even, so its radicand is a value of u
			// alone; it is taken only when that radicand is polynomial in u.
			sq := tangentChartForm{tcMul(f.r, cloneExprAST(f.r)), 2 * f.k}
			radicand2, ok := b.final(sq)
			if !ok || !tcPolynomialInU(radicand2, b.uVar) {
				return
			}
			half := new(big.Rat).Quo(p, big.NewRat(2, 1))
			var image ast.Expr = ast.NewPower(radicand2, ast.NewNumberLiteral(half))
			kappa := tcDiv(cloneExprAST(e), ast.NewPower(ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(big.NewRat(2, 1))), ast.NewNumberLiteral(new(big.Rat).Set(half))))
			// Pull the u-free content C out of the radicand, C*P(u) (P primitive in u): (C*P)^s =
			// kappa3 * C^s * P^s with kappa3^(2q) = 1, folded into the same kappa, which becomes
			// B^p / (C^s * P(kept(theta))^s) -- C*P(kept(theta)) has the value of B^2. A factor
			// P^s next to other powers of P then merges with them (the binomial-product
			// recognizers need (1+u^2)^(1/6)*(1+u^2)^(-1), not (d^2*(1+u^2))^(1/6)*(1+u^2)^(-1)).
			if cImg, pImg, cAST, pTheta, ok := tcSplitRadicandContent(radicand2, b.uVar, kept, theta); ok {
				hAST := func() ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(half)) }
				image = tcMul(cImg(hAST()), ast.NewPower(pImg, hAST()))
				kappa = tcDiv(cloneExprAST(e), tcMul(ast.NewPower(cAST, hAST()), ast.NewPower(pTheta, hAST())))
			}
			if b.override == nil {
				b.override = map[ast.Expr]tangentChartForm{}
			}
			b.override[e] = tangentChartForm{image, 0}
			addKappa(kappa, inDen)
			return
		}
		radicand, ok := b.final(f)
		if !ok || tcPolynomialInU(radicand, b.uVar) {
			return
		}
		// EVEN k with k*p an integer and R polynomial in u, the radicand R*(1+u^2)^(-k/2) itself not
		// polynomial: sqrt(sin(2*theta)) = sqrt(2*u*cos(theta)^2) has the form (2u, 2) and the elliptic-looking
		// tan-chart radicand 2u/(1+u^2). Write B^p = kappa * R^p * w^(k*p) (w = cos(theta) in the tan chart,
		// sin(theta) in the cot chart): R*w^k has the value of B, so the logarithmic derivative of
		// kappa = B^p / (R(kept(theta))^p * w^(k*p)) is p*B'/B - p*R'/R - k*p*w'/w = 0, and with p = r/q,
		// kappa^q = B^r / (R^r * w^(k*r)) = 1: kappa is algebraic over the constants, hence locally
		// constant (Bronstein, Symbolic Integration I, Lemma 3.3.2). The image takes (R^p, k*p) and the
		// parity check of the whole integrand decides as before (RUBI 4.7.1, Ferratica-3pgle).
		if f.k != 0 && tcPolynomialInU(f.r, b.uVar) {
			kp := new(big.Rat).Mul(big.NewRat(int64(f.k), 1), p)
			if kp.IsInt() && kp.Num().IsInt64() && kp.Num().Int64() <= oddParityMaxExponent && kp.Num().Int64() >= -oddParityMaxExponent {
				pAST := func() ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(p)) }
				rExp := tcExpandedRadicand(f.r, b.uVar)
				wName := b.wName()
				rTheta := substituteSymbolAST(cloneExprAST(rExp), b.uVar, ast.NewCall(kept, cloneExprAST(theta)))
				wPow := ast.NewPower(ast.NewCall(wName, cloneExprAST(theta)), ast.NewNumberLiteral(new(big.Rat).Set(kp)))
				kappa := tcDiv(cloneExprAST(e), tcMul(ast.NewPower(rTheta, pAST()), wPow))
				if b.override == nil {
					b.override = map[ast.Expr]tangentChartForm{}
				}
				b.override[e] = tangentChartForm{ast.NewPower(rExp, pAST()), int(kp.Num().Int64())}
				addKappa(kappa, inDen)
				return
			}
		}
		c, ex, ok := tcMonomialInU(radicand, b.uVar)
		if !ok || ex >= 0 {
			b.squarefreeSplitTopLevelRadical(e, radicand, p, theta, kept, inDen, addKappa)
			return
		}
		pAST := func() ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(p)) }
		ep := new(big.Rat).Mul(big.NewRat(int64(ex), 1), p)
		cPow := func() ast.Expr { return ast.NewPower(cloneExprAST(c), pAST()) }
		if lit, isLit := tcLiteral(c); isLit && lit.Cmp(big.NewRat(1, 1)) == 0 {
			cPow = tcOne
		}
		image := tcMul(cPow(), ast.NewPower(b.u(), ast.NewNumberLiteral(ep)))
		keptPow := func(k *big.Rat) ast.Expr {
			return ast.NewPower(ast.NewCall(kept, cloneExprAST(theta)), ast.NewNumberLiteral(k))
		}
		radical := ast.NewPower(tcMul(cloneExprAST(c), keptPow(big.NewRat(int64(ex), 1))), pAST())
		kappa := tcDiv(radical, tcMul(cPow(), keptPow(ep)))
		if b.override == nil {
			b.override = map[ast.Expr]tangentChartForm{}
		}
		b.override[e] = tangentChartForm{image, 0}
		addKappa(kappa, inDen)
	}
	walk(working, false)
	return extras
}

// tcSplitRadicandContent writes a radicand R(u), polynomial in u, as C * P(u) with C its u-free
// content (over Q(params)) and P primitive in u. It returns: cImg(s) building C^s (1 when C = 1), the
// AST of P(u), the AST of C, and P with u replaced by kept(theta). ok=false when the radicand cannot
// be built, has a u-dependent denominator, or when the printed C or P would mention a symbol the
// radicand does not have (the builder renames e and pi to constant-field symbols).
func tcSplitRadicandContent(radicand ast.Expr, uVar, kept string, theta ast.Expr) (func(ast.Expr) ast.Expr, ast.Expr, ast.Expr, ast.Expr, bool) {
	if radicand == nil || theta == nil {
		return nil, nil, nil, nil, false
	}
	params := collectFreeParams(radicand, uVar)
	builder := NewFieldBuilderWithParams(uVar, params)
	rf, err := builder.BuildNormalized(cloneExprAST(radicand))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return nil, nil, nil, nil, false
	}
	rf = rf.Simplify()
	if rf.Den == nil || polyHasVariable(rf.Den, uVar) || !polyHasVariable(rf.Num, uVar) {
		return nil, nil, nil, nil, false
	}
	c := polyMVContentInVar(rf.Num, uVar)
	prim, derr := PolyMVExactDiv(rf.Num, c)
	if derr != nil || prim == nil {
		return nil, nil, nil, nil, false
	}
	cRF := NewRationalFunc(c, rf.Den).Simplify()
	cAST, e1 := parseStandaloneExpr(cRF.String())
	pAST, e2 := parseStandaloneExpr(prim.String())
	if e1 != nil || e2 != nil || cAST == nil || pAST == nil {
		return nil, nil, nil, nil, false
	}
	allowed := map[string]bool{uVar: true}
	for _, n := range params {
		allowed[n] = true
	}
	for _, e := range []ast.Expr{cAST, pAST} {
		for _, n := range collectFreeParams(e, uVar) {
			if !allowed[n] {
				return nil, nil, nil, nil, false
			}
		}
	}
	cImg := func(s ast.Expr) ast.Expr {
		if lit, isLit := tcLiteral(cAST); isLit && lit.Cmp(big.NewRat(1, 1)) == 0 {
			return tcOne()
		}
		return ast.NewPower(cloneExprAST(cAST), s)
	}
	pTheta := substituteSymbolAST(cloneExprAST(pAST), uVar, ast.NewCall(kept, cloneExprAST(theta)))
	return cImg, pAST, cAST, pTheta, true
}

// oddParityTangentImage builds h(u) of the tan chart (cot=false) or the cot chart (cot=true) for the
// sin/cos-normalized integrand `working`, whose only trig argument is the one with text thetaStr and
// whose slope is beta (hyperbolic=true: the tanh / coth chart for the sinh/cosh-normalized integrand).
// ok=false means the integrand is not of the supported form.
func oddParityTangentImage(working ast.Expr, thetaStr string, beta ast.Expr, uVar, variable string, cot, hyperbolic bool) (ast.Expr, bool) {
	image, extras, ok := oddParityTangentImageWithKappa(working, nil, thetaStr, beta, uVar, variable, cot, hyperbolic)
	if !ok || len(extras) > 0 {
		return nil, false
	}
	return image, true
}

// oddParityTangentImageWithKappa is oddParityTangentImage with the top-level monomial radicals
// normalized (normalizeTopLevelMonomialRadicals, needs theta); extras are the locally constant kappa
// factors that multiply the antiderivative of the image.
func oddParityTangentImageWithKappa(working, theta ast.Expr, thetaStr string, beta ast.Expr, uVar, variable string, cot, hyperbolic bool) (ast.Expr, []ast.Expr, bool) {
	image, extras, _, ok := oddParityTangentImagesWithKappa(working, theta, thetaStr, beta, uVar, variable, cot, hyperbolic)
	return image, extras, ok
}

// tangentChartImagePart is one summand of a tan-chart image split into real and imaginary parts: the
// antiderivative of image is multiplied by the extra factors (the imaginary unit for the imaginary part).
type tangentChartImagePart struct {
	image ast.Expr
	extra []ast.Expr
}

// oddParityTangentImagesWithKappa is oddParityTangentImageWithKappa that also returns the image as a
// sum of parts when that is cheaper to integrate (each part carries its own extra factors; parts is nil
// when the image is integrated whole):
//   - a merge of radicals over Q(i) that left complex coefficients outside a real radical is split into
//     its real part and i times its imaginary part (imaginaryImageParts);
//   - an image that still has complex coefficients is split by linearity in its parameters
//     (parameterImageParts).
//
// Every split is checked to reproduce the values of the image.
func oddParityTangentImagesWithKappa(working, theta ast.Expr, thetaStr string, beta ast.Expr, uVar, variable string, cot, hyperbolic bool) (ast.Expr, []ast.Expr, []tangentChartImagePart, bool) {
	b := &tangentChartBuilder{thetaStr: thetaStr, variable: variable, uVar: uVar, cot: cot, hyperbolic: hyperbolic}
	if hyperbolic && astMentionsImaginaryUnit(working) {
		// Not handled: the Q(i) merges below were derived and tested for the circular functions only.
		return nil, nil, nil, false
	}
	var extras []ast.Expr
	if odd, kappa, ok := b.oddParityKappaRewrite(working, theta); ok {
		working = odd
		extras = append(extras, kappa)
	}
	if astMentionsImaginaryUnit(working) {
		extras = append(extras, b.mergeImaginaryRadicals(working, theta)...)
	} else {
		extras = append(extras, b.mergeRealRadicals(working, theta)...)
	}
	extras = append(extras, b.normalizeTopLevelMonomialRadicals(working, theta)...)
	image, ok := b.image(working, beta)
	if !ok {
		return nil, nil, nil, false
	}
	parts := b.imaginaryImageParts(working, beta, image, extras)
	if refined := b.parameterImageParts(working, beta, image, extras, parts); refined != nil {
		parts = refined
	}
	// Constant radical factors leave every image for its extra factors (tcExtractConstantRadicals).
	if rest, consts := tcExtractConstantRadicals(image, uVar); len(consts) > 0 {
		image, extras = rest, tcCombineExtras(extras, consts)
	}
	for j := range parts {
		if rest, consts := tcExtractConstantRadicals(parts[j].image, uVar); len(consts) > 0 {
			parts[j] = tangentChartImagePart{image: rest, extra: tcCombineExtras(parts[j].extra, consts)}
		}
	}
	return image, extras, parts, true
}

// tcCombineExtras multiplies the extra factors and the extracted constants into one factor and cancels
// the factors spelled identically in its numerator and denominator (trigEulerCancelCommonFactors): the
// content (d^2)^(1/6) taken out of the image meets the same root in the kappa of the radical it came from.
func tcCombineExtras(extras, consts []ast.Expr) []ast.Expr {
	var prod ast.Expr
	for _, f := range append(append([]ast.Expr(nil), extras...), consts...) {
		if prod == nil {
			prod = cloneExprAST(f)
		} else {
			prod = ast.NewMul(prod, cloneExprAST(f))
		}
	}
	if prod == nil {
		return nil
	}
	return []ast.Expr{trigEulerCancelCommonFactors(prod)}
}

// oddParityKappaRewrite makes an integrand of ODD total trig parity chartable. The chart maps R * w^k
// (w = cos for the tan chart, sin for the cot chart) to a rational function of u only for even k; for
// odd k it writes w = kappa * (w^2)^(1/2) with kappa = w / (w^2)^(1/2). kappa^2 = 1, so kappa is algebraic
// over the constants and hence locally constant (Bronstein, Symbolic Integration I, section 3.3,
// Lemma 3.3.2): int F dx = kappa * int F * (w^2)^(1/2) / w dx, and F * (w^2)^(1/2) / w has even parity,
// its new radical (w^2)^(1/2) having the rational radicand 1/(1+u^2) (tan chart) in the chart. Applied only
// to integrands with the imaginary unit and a radical, where the merge of mergeImaginaryRadicals then
// collapses the radicals over Q(i): sec(c+d*x)^7/(a+i*a*tan(c+d*x))^(7/2) becomes a linear radical of u,
// integrated in about a second, where the Euler chart took about a minute in the core's Riemann-Roch step
// (RUBI 4.3.1.2 row 387; Ferratica-79ep9). ok = false when the parity is even or the form fails.
func (b *tangentChartBuilder) oddParityKappaRewrite(working, theta ast.Expr) (ast.Expr, ast.Expr, bool) {
	if working == nil || theta == nil || !astMentionsImaginaryUnit(working) || !tcMentionsRadical(working) {
		return nil, nil, false
	}
	probe := &tangentChartBuilder{thetaStr: b.thetaStr, variable: b.variable, uVar: b.uVar, cot: b.cot, hyperbolic: b.hyperbolic}
	f, ok := probe.form(working)
	if !ok || f.k%2 == 0 {
		return nil, nil, false
	}
	own := b.wName()
	w := func() ast.Expr { return ast.NewCall(own, cloneExprAST(theta)) }
	root := func() ast.Expr {
		return ast.NewPower(ast.NewPower(w(), ast.NewNumberLiteral(big.NewRat(2, 1))), ast.NewNumberLiteral(big.NewRat(1, 2)))
	}
	rewritten := tcDiv(tcMul(cloneExprAST(working), root()), w())
	kappa := tcDiv(w(), root())
	return rewritten, kappa, true
}

// imaginaryImageParts writes the image as its real part plus i times its imaginary part when
// mergeImaginaryRadicals recorded such a split (b.mergeParts); nil otherwise or when the parts do not
// reproduce the values of the image.
func (b *tangentChartBuilder) imaginaryImageParts(working, beta, image ast.Expr, extras []ast.Expr) []tangentChartImagePart {
	mp := b.mergeParts
	if mp == nil {
		return nil
	}
	full := b.override[mp.leaf]
	defer func() { b.override[mp.leaf] = full }()
	var parts []tangentChartImagePart
	var sum ast.Expr
	for _, side := range []struct {
		form *tangentChartForm
		imag bool
	}{{mp.re, false}, {mp.im, true}} {
		if side.form == nil {
			continue
		}
		b.override[mp.leaf] = *side.form
		img, imgOK := b.image(working, beta)
		if !imgOK {
			return nil
		}
		extra := append([]ast.Expr(nil), extras...)
		term := img
		if side.imag {
			extra = append(extra, trigEulerImaginaryUnit())
			term = tcMul(trigEulerImaginaryUnit(), img)
		}
		parts = append(parts, tangentChartImagePart{image: img, extra: extra})
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	if len(parts) == 0 || !oddParitySameValues(image, sum, b.uVar) {
		return nil
	}
	return parts
}

// image builds h(u) = (+-1) G / (beta J(u)) from the current overrides, J = 1+u^2 (circular) or 1-u^2
// (hyperbolic, jacobianFactor), the minus sign only for the circular cot chart; a numeric beta is
// folded, beta = 1 dropped.
func (b *tangentChartBuilder) image(working, beta ast.Expr) (ast.Expr, bool) {
	f, ok := b.form(working)
	if !ok {
		return nil, false
	}
	g, ok := b.final(f)
	if !ok {
		return nil, false
	}
	den := b.jacobianFactor()
	if c, isConst := extractNumericConstant(beta); isConst {
		den = tcMul(ast.NewNumberLiteral(c), den)
	} else {
		den = ast.NewMul(cloneExprAST(beta), den)
	}
	if b.cot && !b.hyperbolic {
		g = tcNeg(g)
	}
	return tcDiv(g, den), true
}

// oddParityTangentImageFor is the stand-alone entry point of the builder: it normalizes the integrand
// exactly as the route does and returns the tan- or cot-chart image together with the chart variable.
func oddParityTangentImageFor(expr ast.Expr, variable string, cot bool) (image ast.Expr, uVar string, ok bool) {
	if expr == nil || variable == "" || !containsTrigCall(expr) {
		return nil, "", false
	}
	working, _, thetaStr, beta, ok := oddParityPrepare(expr, variable)
	if !ok {
		return nil, "", false
	}
	uVar = freshVariableName("u", expr)
	image, ok = oddParityTangentImage(working, thetaStr, beta, uVar, variable, cot, false)
	if !ok {
		return nil, "", false
	}
	return image, uVar, true
}

// oddParityPrefersCot reports whether the ORIGINAL integrand has a cot( inside a radical (a sqrt or
// cbrt argument, or the base of a non-integer or symbolic power) and no tan( inside a radical: then
// the cot chart gives the simpler radicand d*u instead of d/u. Both charts are exact; this only
// orders the two candidates.
func oddParityPrefersCot(e ast.Expr, variable string) bool {
	return oddParityPrefersSecondChart(e, variable, "tan", "cot")
}

// oddParityPrefersCoth is oddParityPrefersCot for the hyperbolic charts: a coth( inside a radical and
// no tanh( inside a radical orders the coth chart (radicand d*u instead of d/u) first.
func oddParityPrefersCoth(e ast.Expr, variable string) bool {
	return oddParityPrefersSecondChart(e, variable, "tanh", "coth")
}

// tangentChartReciprocalPartner names, for each tangent-chart function, the reciprocal function whose
// SQUARE is a polynomial in it: sec^2 = 1 + tan^2, csc^2 = 1 + cot^2, sech^2 = 1 - tanh^2,
// csch^2 = coth^2 - 1. A radicand a + b*csc(theta)^2 is the polynomial a + b + b*u^2 in the cot chart
// and the rational function (b + (a+b)*u^2)/u^2 in the tan chart, so it orders the charts as cot
// itself does (Ferratica-m0tq4).
var tangentChartReciprocalPartner = map[string]string{"tan": "sec", "cot": "csc", "tanh": "sech", "coth": "csch"}

// oddParityPrefersSecondChart reports whether the ORIGINAL integrand has a call of secondName (or of
// its reciprocal partner, see tangentChartReciprocalPartner) inside a radical and no call of
// firstName (or of its partner) inside a radical (tan/cot, or tanh/coth).
func oddParityPrefersSecondChart(e ast.Expr, variable, firstName, secondName string) bool {
	hasTan, hasCot := false, false
	var walk func(n ast.Expr, inRadical bool)
	walk = func(n ast.Expr, inRadical bool) {
		switch t := n.(type) {
		case *ast.UnaryExpr:
			walk(t.Expr, inRadical)
		case *ast.CallExpr:
			if t.Callee != nil && len(t.Args) == 1 {
				switch name := strings.ToLower(t.Callee.Name); name {
				case firstName, tangentChartReciprocalPartner[firstName]:
					hasTan = hasTan || inRadical
				case secondName, tangentChartReciprocalPartner[secondName]:
					hasCot = hasCot || inRadical
				case "sqrt", "cbrt":
					walk(t.Args[0], true)
					return
				}
			}
			for _, a := range t.Args {
				walk(a, inRadical)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow && containsVariable(t.Left, variable) {
				if lit, isLit := extractSimpleRationalLiteral(t.Right); !isLit || lit == nil || !lit.IsInt() {
					walk(t.Left, true)
					walk(t.Right, inRadical)
					return
				}
			}
			walk(t.Left, inRadical)
			walk(t.Right, inRadical)
		}
	}
	walk(e, false)
	return hasCot && !hasTan
}

// oddParityTangentCandidates returns the tan-chart and cot-chart candidates whose images exist, the
// chart with the simpler radicands first (the second is only tried if the first declines). `expr` is
// the original integrand, `working` its sin/cos normalization.
func oddParityTangentCandidates(expr, working ast.Expr, thetaStr string, beta ast.Expr, uVar, variable string) []oddParityCandidate {
	return oddParityTangentCandidatesFamily(expr, working, thetaStr, beta, uVar, variable, false)
}

// oddParityHyperbolicTangentCandidates is oddParityTangentCandidates for the tanh and coth charts of
// the hyperbolic route (`working` is the sinh/cosh normalization, coth first when oddParityPrefersCoth).
func oddParityHyperbolicTangentCandidates(expr, working ast.Expr, thetaStr string, beta ast.Expr, uVar, variable string) []oddParityCandidate {
	return oddParityTangentCandidatesFamily(expr, working, thetaStr, beta, uVar, variable, true)
}

func oddParityTangentCandidatesFamily(expr, working ast.Expr, thetaStr string, beta ast.Expr, uVar, variable string, hyperbolic bool) []oddParityCandidate {
	order := []bool{false, true}
	prefersSecond := oddParityPrefersCot(expr, variable)
	if hyperbolic {
		prefersSecond = oddParityPrefersCoth(expr, variable)
	}
	if prefersSecond {
		order = []bool{true, false}
	}
	var out []oddParityCandidate
	theta, _ := parseStandaloneExpr(thetaStr)
	for _, cot := range order {
		image, extras, imageParts, ok := oddParityTangentImagesWithKappa(working, theta, thetaStr, beta, uVar, variable, cot, hyperbolic)
		if !ok {
			continue
		}
		chart := oddParityChartTan
		switch {
		case hyperbolic && cot:
			chart = oddParityChartCoth
		case hyperbolic:
			chart = oddParityChartTanh
		case cot:
			chart = oddParityChartCot
		}
		cand := oddParityCandidate{chart: chart, image: image, extra: extras}
		for _, ip := range imageParts {
			cand.parts = append(cand.parts, oddParityPart{chart: chart, images: []ast.Expr{ip.image}, extra: ip.extra})
		}
		out = append(out, cand)
	}
	return out
}

// chartBackSubstitutionText is the text a chart variable is replaced by in a root-sum inner answer:
// kept(theta) for the tangent charts, exp(i*(theta)) for the Euler chart.
func chartBackSubstitutionText(chart oddParityChart, theta ast.Expr) string {
	t := strings.TrimSpace(formatExpr(theta))
	if chart.euler {
		return "exp(i*(" + t + "))"
	}
	if chart.halfAngle {
		return "tan((" + t + ")/2)"
	}
	if chart.shifted {
		if chart.shiftPlus {
			return "1 + " + chart.kept + "(" + t + ")"
		}
		return "1 - " + chart.kept + "(" + t + ")"
	}
	if chart.squared {
		return chart.kept + "(" + t + ")^2"
	}
	return chart.kept + "(" + t + ")"
}

// chartBackSubstituteText maps a rendered inner answer that parser.Parse cannot read (a root sum
// Sigma_{z: P(z)=0} c(z) log(v(u,z))) back to the integration variable: every standalone token uVar
// becomes (replacement). The replacement is the token-safe verbatim one (the chart variable is a fresh
// name, so no other identifier contains it as a whole word) and the result is parenthesized so that it
// can sit inside a sum or product. renames (original -> inner name) are the case renames of the inner
// call (oddParityCaseRenames); they are undone token by token, which is safe because the inner names
// are fresh ("<name>qcap<k>") and avoid every parameter, the chart variable and the integration
// variable. It declines (ok=false) when the answer mentions the integration variable itself, or when
// uVar does not occur at all (then the answer is not a function of the chart).
func chartBackSubstituteText(answer, uVar, variable, replacement string, renames map[string]string) (string, bool) {
	if replacement == "" {
		return "", false
	}
	if regexp.MustCompile(`\b` + regexp.QuoteMeta(variable) + `\b`).MatchString(answer) {
		return "", false
	}
	uToken := regexp.MustCompile(`\b` + regexp.QuoteMeta(uVar) + `\b`)
	if !uToken.MatchString(answer) {
		return "", false
	}
	text := answer
	for from, to := range renames {
		text = regexp.MustCompile(`\b`+regexp.QuoteMeta(to)+`\b`).ReplaceAllLiteralString(text, from)
	}
	text = uToken.ReplaceAllLiteralString(text, "("+replacement+")")
	return "(" + text + ")", true
}

// oddParityFewerRadicals reports whether the tangent candidate's image needs strictly fewer distinct
// radicals of the chart variable than every candidate in others (Ferratica-3pgle). Each
// radical is an algebraic generator of the image's field, so fewer radicals is a smaller tower over
// Q(params)(u); a single radical of a quadratic is a conic, genus 0. The count is semantic in the
// radicands only (sqrt(B), B^(3/2) and B^p count once for the same B), never in the shape of the
// integrand.
func oddParityFewerRadicals(tangent oddParityCandidate, others []oddParityCandidate, uVar string) bool {
	n := oddParityCandidateRadicalCount(tangent, uVar)
	if n < 0 {
		return false
	}
	for _, c := range others {
		if m := oddParityCandidateRadicalCount(c, uVar); m >= 0 && m <= n {
			return false
		}
	}
	return true
}

// oddParityCandidateRadicalCount is the number of distinct radicands, in the chart variable, of the
// images of every part of the candidate; -1 when an image is missing.
func oddParityCandidateRadicalCount(c oddParityCandidate, uVar string) int {
	radicands := map[string]bool{}
	for _, part := range c.asParts() {
		for _, image := range part.images {
			if image == nil {
				return -1
			}
			collectChartRadicands(image, uVar, radicands)
		}
	}
	return len(radicands)
}

// collectChartRadicands records the text of every radicand containing uVar: the argument of sqrt or
// cbrt, and the base of a power whose exponent is not an integer literal.
func collectChartRadicands(e ast.Expr, uVar string, out map[string]bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			name := strings.ToLower(n.Callee.Name)
			if (name == "sqrt" || name == "cbrt") && containsVariable(n.Args[0], uVar) {
				out[strings.TrimSpace(formatExpr(n.Args[0]))] = true
			}
		}
		for _, a := range n.Args {
			collectChartRadicands(a, uVar, out)
		}
	case *ast.UnaryExpr:
		collectChartRadicands(n.Expr, uVar, out)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Left, uVar) {
			if lit, ok := extractSimpleRationalLiteral(n.Right); !ok || lit == nil || !lit.IsInt() {
				out[strings.TrimSpace(formatExpr(n.Left))] = true
			}
		}
		collectChartRadicands(n.Left, uVar, out)
		collectChartRadicands(n.Right, uVar, out)
	}
}

// squarefreeSplitTopLevelRadical handles a top-level radical factor F = B^p, p = m/2 with m odd, whose
// chart radicand is a RATIONAL function R = N/D of u that is not a polynomial, by the squarefree
// normalization of the radicand (Ferratica-3pgle; Trager's thesis normalizes radicands the
// same way before integrating). Yun's decomposition (squarefreeSquarePart) gives N = Ns^2*Nq and
// D = Ds^2*Dq, so R = T*S^2 with T = Nq*Dq polynomial and squarefree and S = Ns/(Ds*Dq). Then
//
//	F = kappa * T^p * S^m,   kappa = F / (T(kept(theta))^p * S(kept(theta))^m),
//
// and kappa^2 = R^m / (T^m * S^(2m)) = 1: kappa is algebraic over the constants, hence locally
// constant (Bronstein, Symbolic Integration I, Lemma 3.3.2). It is taken only when T has degree at
// most 2 in u (a conic, genus 0), where it turns c*tan(theta)*tan(2*theta) = 2*c*u^2/(1-u^2) into
// sqrt(2*c*(1-u^2)) * u/(1-u^2) (RUBI 4.7.7); a cubic or quartic T would be an elliptic image.
func (b *tangentChartBuilder) squarefreeSplitTopLevelRadical(e, radicand ast.Expr, p *big.Rat, theta ast.Expr, kept string, inDen bool, addKappa func(ast.Expr, bool)) {
	if p == nil || p.Denom().Cmp(big.NewInt(2)) != 0 || !p.Num().IsInt64() || theta == nil {
		return
	}
	m := p.Num().Int64()
	params := collectFreeParams(radicand, b.uVar)
	builder := NewFieldBuilderWithParams(b.uVar, params)
	rf, err := builder.BuildNormalized(cloneExprAST(radicand))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return
	}
	rf = rf.Simplify()
	if rf.Den == nil || !polyHasVariable(rf.Den, b.uVar) {
		return
	}
	nsP, nqP, ok := squarefreeSquarePartOrConst(convertPolyMVToPolyOverField(rf.Num, b.uVar))
	if !ok {
		return
	}
	dsP, dqP, ok := squarefreeSquarePartOrConst(convertPolyMVToPolyOverField(rf.Den, b.uVar))
	if !ok {
		return
	}
	tP := nqP.Mul(dqP)
	if d := tP.Degree(); d < 1 || d > 2 {
		return
	}
	allowed := map[string]bool{b.uVar: true}
	for _, name := range params {
		allowed[name] = true
	}
	toAST := func(q *PolyOverField) (ast.Expr, bool) {
		out, perr := parseStandaloneExpr(q.String())
		if perr != nil || out == nil {
			return nil, false
		}
		for _, name := range collectFreeParams(out, b.uVar) {
			if !allowed[name] {
				return nil, false
			}
		}
		return out, true
	}
	tAST, ok1 := toAST(tP)
	nsAST, ok2 := toAST(nsP)
	dAST, ok3 := toAST(dsP.Mul(dqP))
	if !ok1 || !ok2 || !ok3 {
		return
	}
	tAST = tcExpandedRadicand(tAST, b.uVar)
	sAST := tcDiv(nsAST, dAST)
	pAST := func() ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(p)) }
	mAST := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(m, 1)) }
	image := tcMul(ast.NewPower(tAST, pAST()), ast.NewPower(sAST, mAST()))
	at := func(x ast.Expr) ast.Expr {
		return substituteSymbolAST(cloneExprAST(x), b.uVar, ast.NewCall(kept, cloneExprAST(theta)))
	}
	kappa := tcDiv(cloneExprAST(e), tcMul(ast.NewPower(at(tAST), pAST()), ast.NewPower(at(sAST), mAST())))
	if b.override == nil {
		b.override = map[ast.Expr]tangentChartForm{}
	}
	b.override[e] = tangentChartForm{image, 0}
	addKappa(kappa, inDen)
}
