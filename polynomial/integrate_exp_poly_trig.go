package polynomial

import (
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateExpPolyTrig integrates products  c^x · P(x) · sin(b·x)  and
// c^x · P(x) · cos(b·x)  (and finite sums thereof), where c^x is a hyperexponential
// carrier (exp(k·x), e^(k·x) or base^(k·x)), P is a polynomial in the integration
// variable, and b is a constant trig scale.
//
// Source: Bronstein, "Symbolic Integration I", §5.9 (Hyperexponential Case),
// Theorem 5.9.1 / eq. (5.16): integrating P(x)·t over a hyperexponential monomial
// t with Dt = k·t reduces to solving the coefficient Risch differential equation
// a_i = D(v_i) + i·(Dt/t)·v_i. Complexifying the trig factor (sin(bx),cos(bx) =
// (e^{ibx} ∓ ...) ) makes the carrier e^{(k±ib)x}, so the antiderivative is
//
//	e^{kx}·(A(x)·sin(bx) + B(x)·cos(bx))
//
// with A,B polynomials of the same degree as P. Differentiating and matching the
// sin/cos components gives the coupled polynomial system
//
//	A' + k·A - b·B = P_sin
//	B' + k·B + b·A = P_cos
//
// which is solved degree-by-degree by the regular 2×2 system [[k,-b],[b,k]]
// (determinant k²+b² ≠ 0). This yields the exact elementary primitive directly,
// avoiding the symbolic-coefficient blow-up of the general hypertangent / RDE
// cancellation-verification path for symbolic carriers like d^x. See
// Ferratica-coil.
func tryIntegrateExpPolyTrig(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	// (b^u)^q -> exp(q*u*log b) is exact for an INTEGER q, and for a fractional q only where
	// K(u*log b) = 0 (Corless-Jeffrey 1996 Thm 5: (z^v)^w = z^(v*w)*exp(2*pi*i*w*K(v*ln z))): the two
	// functions differ by eps = exp(2*pi*i*q*K), a root of unity of order dividing the denominator of q
	// that is constant on each region. So a fractional q does NOT use the rewrite as is: the primitive G of
	// the rewritten integrand is multiplied by eps = f/f_rewritten, and (eps*G)' = eps*f_rewritten = f on
	// every region (sign_carrier_repair.go states the same lemma for f^n = D(G)^n; here eps^m = 1 is the
	// theorem itself, not a test).
	//
	// eps = f/f_rewritten is a product of such roots of unity ONLY when every fractional carrier sits in a
	// MULTIPLICATIVE position: the path from the root to it passes through Mul, Div, a unary minus and Pow
	// with an INTEGER exponent (carrier in the base). Then f = (prod eps_i^k_i)*f_rewritten exactly. For f =
	// (2^x)^(1/2) + x the quotient f/f_rewritten is NOT locally constant, and the same holds for a carrier
	// inside a sum or a function argument; such an expression is handled TERM by TERM when it is a
	// top-level sum (each addend gets its own eps) and declines otherwise. Ferratica-23vv.
	if hasFractionalNestedConstantPowerCarrier(expr, variable) {
		var addends []signedExpPolyTrigTerm
		collectSignedAddends(expr, 1, &addends)
		if len(addends) > 1 {
			var combined strings.Builder
			for i, term := range addends {
				out, ok := tryIntegrateExpPolyTrig(term.expr, variable)
				if !ok {
					return "", false
				}
				switch {
				case i == 0 && term.sign < 0:
					combined.WriteString("-(" + out + ")")
				case i == 0:
					combined.WriteString("(" + out + ")")
				case term.sign < 0:
					combined.WriteString(" - (" + out + ")")
				default:
					combined.WriteString(" + (" + out + ")")
				}
			}
			return combined.String(), true
		}
		if !fractionalCarriersAreMultiplicative(expr, variable) {
			return "", false
		}
		if rewritten, changed := rewritePositiveConstantNestedPowerCarriers(expr, variable); changed {
			if out, ok := tryIntegrateExpPolyTrig(rewritten, variable); ok {
				eps := signCarrierQuotient(expr, rewritten)
				return "(" + formatExpr(eps) + ")*(" + out + ")", true
			}
		}
		return "", false
	}
	if rewritten, changed := rewritePositiveConstantNestedPowerCarriers(expr, variable); changed {
		if out, ok := tryIntegrateExpPolyTrig(rewritten, variable); ok {
			return out, true
		}
	}
	if rewritten, changed := rewriteReciprocalExpCarriers(expr); changed {
		if out, ok := tryIntegrateExpPolyTrig(rewritten, variable); ok {
			return out, true
		}
	}
	if rewritten, changed := rewriteEulerPowerToExp(expr); changed {
		if out, ok := tryIntegrateExpPolyTrig(rewritten, variable); ok {
			return out, true
		}
	}

	// Split a top-level sum and integrate each addend independently (linearity).
	var addends []signedExpPolyTrigTerm
	collectSignedAddends(expr, 1, &addends)
	var anti ast.Expr
	if len(addends) > 1 {
		var combined ast.Expr
		for _, term := range addends {
			part, ok := integrateExpPolyTrigProduct(term.expr, variable)
			if !ok || part == nil {
				return "", false
			}
			if term.sign < 0 {
				part = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: part}
			}
			if combined == nil {
				combined = part
			} else {
				combined = ast.NewAdd(combined, part)
			}
		}
		anti = combined
	} else {
		single, ok := integrateExpPolyTrigProduct(expr, variable)
		if !ok || single == nil {
			return "", false
		}
		anti = single
	}
	if anti == nil {
		return "", false
	}
	// Certify D(anti) == expr by an exact finite-difference numeric check. The ansatz
	// is mathematically exact, but the symbolic verifier blows up on the deeply nested
	// symbolic-rate coefficients (the very hang this fix avoids), so we use a fast and
	// robust numeric certificate instead.
	if !verifyDerivativeNumeric(anti, expr, variable) {
		return "", false
	}
	return formatExpr(rewriteNeutralElements(simplifyKnownConstantCallsAST(anti))), true
}

// verifyDerivativeNumeric checks that d/dx(anti) ≈ integrand at several sample points
// using a centered finite difference, binding every non-integration free symbol to a
// fixed positive value (so logs/powers stay real). Returns true only if all sample
// points agree within tolerance.
func verifyDerivativeNumeric(anti, integrand ast.Expr, variable string) bool {
	syms := map[string]bool{}
	collectFreeSymbols(anti, syms)
	collectFreeSymbols(integrand, syms)

	base := map[string]float64{}
	idx := 0
	for name := range syms {
		lname := name
		if lname == variable || lname == "pi" || lname == "e" {
			continue
		}
		// Distinct positive constants in (1,2) keep d^x, log(d), etc. real and tame.
		base[lname] = 1.3 + 0.17*float64(idx%5)
		idx++
	}

	const h = 1e-6
	samples := []float64{0.3, 0.85, 1.4, -0.6}
	checked := 0
	for _, x0 := range samples {
		bplus := cloneFloatBindings(base)
		bminus := cloneFloatBindings(base)
		bmid := cloneFloatBindings(base)
		bplus[variable] = x0 + h
		bminus[variable] = x0 - h
		bmid[variable] = x0

		fp, e1 := evalNumericExprFloat64(anti, bplus)
		fm, e2 := evalNumericExprFloat64(anti, bminus)
		g, e3 := evalNumericExprFloat64(integrand, bmid)
		if e1 != nil || e2 != nil || e3 != nil {
			continue // skip samples that hit a singularity/non-real value
		}
		deriv := (fp - fm) / (2 * h)
		scale := 1.0 + math.Abs(g)
		if math.Abs(deriv-g) > 1e-4*scale {
			return false
		}
		checked++
	}
	return checked > 0
}

func cloneFloatBindings(m map[string]float64) map[string]float64 {
	out := make(map[string]float64, len(m)+1)
	for k, v := range m {
		out[k] = v
	}
	return out
}

// collectFreeSymbols records the names of all symbols in expr.
func collectFreeSymbols(expr ast.Expr, out map[string]bool) {
	switch e := expr.(type) {
	case nil:
		return
	case *ast.Symbol:
		if e != nil {
			out[e.Name] = true
		}
	case *ast.UnaryExpr:
		if e != nil {
			collectFreeSymbols(e.Expr, out)
		}
	case *ast.BinaryExpr:
		if e != nil {
			collectFreeSymbols(e.Left, out)
			collectFreeSymbols(e.Right, out)
		}
	case *ast.CallExpr:
		if e != nil {
			for _, a := range e.Args {
				collectFreeSymbols(a, out)
			}
		}
	}
}

type signedExpPolyTrigTerm struct {
	expr ast.Expr
	sign int
}

// collectSignedAddends flattens a top-level sum/difference into signed addends.
func collectSignedAddends(expr ast.Expr, sign int, out *[]signedExpPolyTrigTerm) {
	if expr == nil {
		return
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil {
		switch b.Op {
		case ast.BinaryAdd:
			collectSignedAddends(b.Left, sign, out)
			collectSignedAddends(b.Right, sign, out)
			return
		case ast.BinarySub:
			collectSignedAddends(b.Left, sign, out)
			collectSignedAddends(b.Right, -sign, out)
			return
		}
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		collectSignedAddends(u.Expr, -sign, out)
		return
	}
	*out = append(*out, signedExpPolyTrigTerm{expr: expr, sign: sign})
}

// integrateExpPolyTrigProduct integrates a single product term and returns the
// antiderivative as an AST expression.
func integrateExpPolyTrigProduct(expr ast.Expr, variable string) (ast.Expr, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return nil, false
	}

	var carrier ast.Expr // the matched hyperexponential factor (kept for output)
	var kExpr ast.Expr   // its logarithmic derivative D(carrier)/carrier (a constant)
	var trigFn string
	var bExpr ast.Expr
	var polyFactors []ast.Expr
	var constFactors []ast.Expr

	for _, f := range factors {
		if k, c, ok := matchHyperexpCarrier(f, variable); ok {
			if carrier != nil {
				return nil, false // more than one carrier
			}
			carrier, kExpr = c, k
			continue
		}
		if fn, arg, ok := isTrigCall(f); ok && (fn == "sin" || fn == "cos") {
			if trigFn != "" {
				return nil, false
			}
			b, okb := extractConstantLinearScaleExpr(arg, variable)
			if !okb {
				return nil, false
			}
			trigFn, bExpr = fn, b
			continue
		}
		if isConstantWrtVar(f, variable) {
			constFactors = append(constFactors, f)
			continue
		}
		// Otherwise the factor must be a polynomial in the integration variable.
		polyFactors = append(polyFactors, f)
	}

	if carrier == nil || trigFn == "" {
		return nil, false
	}

	// P(x) = product of the polynomial factors, with numeric (constant) coefficients.
	pExpr := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	if len(polyFactors) > 0 {
		pExpr = buildMulFromFactors(polyFactors)
	}
	pAST, ok := astPolyCoeffsInVar(pExpr, variable)
	if !ok || len(pAST) == 0 {
		return nil, false
	}
	pCoeffs := make([]*big.Rat, len(pAST))
	for i, c := range pAST {
		r, okc := extractNumericConstant(c)
		if !okc || r == nil {
			return nil, false // non-numeric polynomial coefficient: out of scope here
		}
		pCoeffs[i] = r
	}
	if len(pCoeffs) == 1 {
		// The degree-zero RDE has the closed 2x2 solution with one shared
		// determinant k^2+b^2. Keep that determinant factored rather than
		// distributing it into the sine/cosine coefficients; this is both the
		// natural field solution and the established canonical presentation.
		arg := buildScaledVarExpr(bExpr, variable)
		sinTerm := ast.NewCall("sin", cloneExprAST(arg))
		cosTerm := ast.NewCall("cos", cloneExprAST(arg))
		den := ast.NewAdd(squareConstantExpr(cloneExprAST(kExpr)), squareConstantExpr(cloneExprAST(bExpr)))
		var numer ast.Expr
		if trigFn == "sin" {
			numer = ast.NewSub(ast.NewMul(cloneExprAST(kExpr), sinTerm), ast.NewMul(cloneExprAST(bExpr), cosTerm))
		} else {
			numer = ast.NewAdd(ast.NewMul(cloneExprAST(kExpr), cosTerm), ast.NewMul(cloneExprAST(bExpr), sinTerm))
		}
		result := ast.NewMul(carrier, ast.NewDiv(numer, den))
		if pCoeffs[0].Cmp(big.NewRat(1, 1)) != 0 {
			result = ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(pCoeffs[0])), result)
		}
		// The x-free factors (a symbol, 2, log(a), ...) multiply the primitive, exactly as they do
		// in the polynomial branch below. They were dropped here, so a*exp(x)*sin(x) built
		// exp(x)*(sin(x)-cos(x))/2 and relied on the finite-difference gate to decline it
		// (Ferratica-23vv review of exp-poly-trig).
		if len(constFactors) > 0 {
			result = ast.NewMul(buildMulFromFactors(constFactors), result)
		}
		return rewriteNeutralElements(simplifyKnownConstantCallsAST(result)), true
	}
	aCoeffs, bCoeffs, ok := solveExpPolyTrigSystem(kExpr, bExpr, pCoeffs, trigFn)
	if !ok {
		return nil, false
	}

	sinArg := buildScaledVarExpr(bExpr, variable)
	aPoly := buildPolyFromCoeffs(aCoeffs, variable)
	bPoly := buildPolyFromCoeffs(bCoeffs, variable)

	trigCombo := ast.NewAdd(
		ast.NewMul(aPoly, ast.NewCall("sin", sinArg)),
		ast.NewMul(bPoly, ast.NewCall("cos", sinArg)),
	)

	result := ast.NewMul(carrier, trigCombo)
	if len(constFactors) > 0 {
		result = ast.NewMul(buildMulFromFactors(constFactors), result)
	}
	return result, true
}

// matchHyperexpCarrier recognises exp(k·x) or base^(k·x) (base constant w.r.t. the
// variable) and returns the logarithmic-derivative constant k together with the
// carrier expression to keep in the output. For base^(m·x), k = m·log(base).
func matchHyperexpCarrier(f ast.Expr, variable string) (kExpr ast.Expr, carrier ast.Expr, ok bool) {
	if call, isExp := isUnaryCallNamed(f, "exp"); isExp {
		m, okm := extractConstantLinearScaleExpr(call.Args[0], variable)
		if !okm {
			return nil, nil, false
		}
		return m, f, true
	}
	bin, isBin := f.(*ast.BinaryExpr)
	if !isBin || bin == nil || bin.Op != ast.BinaryPow {
		return nil, nil, false
	}
	// base^(exponent): carrier requires the exponent to carry the variable and the
	// base to be constant. (x^n, with the variable in the base, is a polynomial factor.)
	if !isConstantWrtVar(bin.Left, variable) {
		return nil, nil, false
	}
	m, okm := extractConstantLinearScaleExpr(bin.Right, variable)
	if !okm {
		return nil, nil, false
	}
	if sym, isSym := bin.Left.(*ast.Symbol); isSym && sym.Name == "e" {
		return m, ast.NewCall("exp", buildScaledVarExpr(m, variable)), true
	}
	k := ast.NewMul(m, ast.NewLog(bin.Left))
	return k, f, true
}

// expPolyTrigRateVar / expPolyTrigScaleVar are the placeholder parameter names used
// to carry the (possibly symbolic) carrier rate k and trig scale b through exact
// RationalFunc arithmetic; they are substituted back to the real expressions when the
// reduced coefficients are converted to AST.
const (
	expPolyTrigRateVar  = "__exp_poly_trig_rate"
	expPolyTrigScaleVar = "__exp_poly_trig_scale"
)

// solveExpPolyTrigSystem solves the coupled polynomial system
//
//	A' + k·A - b·B = P_sin
//	B' + k·B + b·A = P_cos
//
// degree-by-degree (high to low) and returns the reduced coefficient lists of A and B
// as AST expressions (with the parameters substituted back to kExpr/bExpr). For a
// sin(bx) integrand P_sin = P, P_cos = 0; for cos(bx), P_sin = 0, P_cos = P.
//
// All coefficient arithmetic is done with exact RationalFunc operations over the
// parameters k and b, so each coefficient is fully reduced (avoiding the exponential
// expression nesting that would otherwise blow up both the output and verification).
func solveExpPolyTrigSystem(kExpr, bExpr ast.Expr, pCoeffs []*big.Rat, trigFn string) (aCoeffs, bCoeffs []ast.Expr, ok bool) {
	n := len(pCoeffs) - 1

	// k and b as RationalFuncs: a numeric constant when known, else an opaque parameter.
	subst := map[string]ast.Expr{}
	asRF := func(e ast.Expr, varName string) *RationalFunc {
		if r, isNum := extractNumericConstant(e); isNum && r != nil {
			return NewRationalConst(r)
		}
		subst[varName] = e
		return NewRationalFunc(NewPolyVar(varName), polyOne)
	}
	kRF := asRF(kExpr, expPolyTrigRateVar)
	bRF := asRF(bExpr, expPolyTrigScaleVar)

	// den = k² + b² must be nonzero for the regular 2×2 system to be solvable.
	den := kRF.Mul(kRF).Add(bRF.Mul(bRF)).Simplify()
	if den == nil || den.IsZero() {
		return nil, nil, false
	}

	aRF := make([]*RationalFunc, n+1)
	bRF2 := make([]*RationalFunc, n+1)

	pRF := func(j int, want string) *RationalFunc {
		if trigFn == want {
			return NewRationalConst(pCoeffs[j])
		}
		return rationalZero
	}

	for j := n; j >= 0; j-- {
		r1 := pRF(j, "sin")
		r2 := pRF(j, "cos")
		if j < n {
			jp1 := NewRationalFuncFromInt(j + 1)
			r1 = r1.Sub(jp1.Mul(aRF[j+1]))
			r2 = r2.Sub(jp1.Mul(bRF2[j+1]))
		}
		// Solve [[k,-b],[b,k]] [a;b] = [r1;r2]:
		//   a = (k·r1 + b·r2)/den,  b = (k·r2 - b·r1)/den.
		aRF[j] = kRF.Mul(r1).Add(bRF.Mul(r2)).Div(den).Simplify()
		bRF2[j] = kRF.Mul(r2).Sub(bRF.Mul(r1)).Div(den).Simplify()
	}

	aCoeffs = make([]ast.Expr, n+1)
	bCoeffs = make([]ast.Expr, n+1)
	for j := 0; j <= n; j++ {
		aCoeffs[j] = rationalFuncToASTSubst(aRF[j], subst)
		bCoeffs[j] = rationalFuncToASTSubst(bRF2[j], subst)
	}
	return aCoeffs, bCoeffs, true
}

// rationalFuncToASTSubst converts a RationalFunc to an AST expression, substituting
// each parameter variable name found in subst with its real AST expression.
func rationalFuncToASTSubst(r *RationalFunc, subst map[string]ast.Expr) ast.Expr {
	if r == nil || r.IsZero() {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	num := polyMVToASTSubst(r.Num, subst)
	if r.Den == nil || r.Den.IsOne() {
		return num
	}
	den := polyMVToASTSubst(r.Den, subst)
	return ast.NewDiv(num, den)
}

// polyMVToASTSubst converts a PolyMV to an AST expression, replacing each variable by
// subst[var] when present (otherwise a plain symbol).
func polyMVToASTSubst(p *PolyMV, subst map[string]ast.Expr) ast.Expr {
	if p == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	if p.Var == "" {
		if p.Const == nil {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		return ast.NewNumberLiteral(new(big.Rat).Set(p.Const))
	}
	varAST, found := subst[p.Var]
	if !found {
		varAST = &ast.Symbol{Name: p.Var}
	}
	var sum ast.Expr
	for t := p.Head; t != nil; t = t.Next {
		coeffAST := polyMVToASTSubst(t.Coeff, subst)
		var term ast.Expr
		switch t.Exp {
		case 0:
			term = coeffAST
		case 1:
			term = ast.NewMul(coeffAST, varAST)
		default:
			term = ast.NewMul(coeffAST, ast.NewPower(varAST, ast.NewNumberLiteral(big.NewRat(int64(t.Exp), 1))))
		}
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	if sum == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	return sum
}

// buildPolyFromCoeffs builds Σ coeffs[j]·x^j as an AST expression.
func buildPolyFromCoeffs(coeffs []ast.Expr, variable string) ast.Expr {
	var sum ast.Expr
	for j := 0; j < len(coeffs); j++ {
		c := coeffs[j]
		if c == nil {
			continue
		}
		var term ast.Expr
		switch j {
		case 0:
			term = c
		case 1:
			term = ast.NewMul(c, &ast.Symbol{Name: variable})
		default:
			term = ast.NewMul(c, ast.NewPower(&ast.Symbol{Name: variable}, ast.NewNumberLiteral(big.NewRat(int64(j), 1))))
		}
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	if sum == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	return sum
}

// astPolyCoeffsInVar returns the coefficient list (index = power of variable) of an
// AST expression that is a polynomial in the given variable. Each coefficient is an
// AST expression constant with respect to the variable. Returns ok=false if expr is
// not a polynomial in the variable.
func astPolyCoeffsInVar(expr ast.Expr, variable string) ([]ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	if isConstantWrtVar(expr, variable) {
		return []ast.Expr{expr}, true
	}
	if sym, ok := expr.(*ast.Symbol); ok {
		if sym.Name == variable {
			return []ast.Expr{ast.NewNumberLiteral(big.NewRat(0, 1)), ast.NewNumberLiteral(big.NewRat(1, 1))}, true
		}
		return nil, false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op != ast.UnaryMinus {
			return nil, false
		}
		inner, ok := astPolyCoeffsInVar(e.Expr, variable)
		if !ok {
			return nil, false
		}
		out := make([]ast.Expr, len(inner))
		for i, c := range inner {
			out[i] = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: c}
		}
		return out, true
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, okl := astPolyCoeffsInVar(e.Left, variable)
			right, okr := astPolyCoeffsInVar(e.Right, variable)
			if !okl || !okr {
				return nil, false
			}
			return addPolyCoeffs(left, right, e.Op == ast.BinarySub), true
		case ast.BinaryMul:
			left, okl := astPolyCoeffsInVar(e.Left, variable)
			right, okr := astPolyCoeffsInVar(e.Right, variable)
			if !okl || !okr {
				return nil, false
			}
			return mulPolyCoeffs(left, right), true
		case ast.BinaryPow:
			// variable^n for a nonnegative integer n.
			if sym, ok := e.Left.(*ast.Symbol); ok && sym.Name == variable {
				nRat, ok := extractNumericConstant(e.Right)
				if !ok || nRat == nil || !nRat.IsInt() || nRat.Sign() < 0 {
					return nil, false
				}
				n := int(nRat.Num().Int64())
				coeffs := make([]ast.Expr, n+1)
				for i := 0; i < n; i++ {
					coeffs[i] = ast.NewNumberLiteral(big.NewRat(0, 1))
				}
				coeffs[n] = ast.NewNumberLiteral(big.NewRat(1, 1))
				return coeffs, true
			}
			return nil, false
		}
	}
	return nil, false
}

func addPolyCoeffs(a, b []ast.Expr, sub bool) []ast.Expr {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]ast.Expr, n)
	for i := 0; i < n; i++ {
		var ai, bi ast.Expr
		if i < len(a) {
			ai = a[i]
		}
		if i < len(b) {
			bi = b[i]
		}
		switch {
		case ai == nil && bi == nil:
			out[i] = ast.NewNumberLiteral(big.NewRat(0, 1))
		case ai == nil:
			if sub {
				out[i] = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: bi}
			} else {
				out[i] = bi
			}
		case bi == nil:
			out[i] = ai
		default:
			if sub {
				out[i] = ast.NewSub(ai, bi)
			} else {
				out[i] = ast.NewAdd(ai, bi)
			}
		}
	}
	return out
}

func mulPolyCoeffs(a, b []ast.Expr) []ast.Expr {
	out := make([]ast.Expr, len(a)+len(b)-1)
	for i := range out {
		out[i] = ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	for i, ai := range a {
		if ai == nil {
			continue
		}
		for j, bj := range b {
			if bj == nil {
				continue
			}
			out[i+j] = ast.NewAdd(out[i+j], ast.NewMul(ai, bj))
		}
	}
	return out
}

// hasFractionalNestedConstantPowerCarrier reports whether expr contains (b^u)^q with u depending on
// the variable and q a non-integer rational constant.
func hasFractionalNestedConstantPowerCarrier(expr ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if inner, ok := n.Left.(*ast.BinaryExpr); ok && inner != nil && inner.Op == ast.BinaryPow &&
					exprDependsOnVariable(inner.Right, variable) {
					q, qOK := evalNumericRationalConstant(n.Right)
					if !qOK || q == nil || !q.IsInt() {
						found = true
						return
					}
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	return found
}

// fractionalCarrierIsNested reports whether e is itself a fractional nested constant-power carrier
// (b^u)^q: a power with a non-integer exponent whose base is a power of a numeric constant with an
// exponent depending on the variable.
func fractionalCarrierIsNested(e ast.Expr, variable string) bool {
	outer, ok := e.(*ast.BinaryExpr)
	if !ok || outer.Op != ast.BinaryPow {
		return false
	}
	inner, ok := outer.Left.(*ast.BinaryExpr)
	if !ok || inner.Op != ast.BinaryPow || !exprDependsOnVariable(inner.Right, variable) {
		return false
	}
	q, qOK := evalNumericRationalConstant(outer.Right)
	return !qOK || q == nil || !q.IsInt()
}

// fractionalCarriersAreMultiplicative reports whether every fractional nested carrier of e is reached from
// the root through multiplicative positions only (Mul, Div, a unary minus, Pow with an integer exponent
// with the carrier in the base), so that e/e_rewritten is a product of locally constant roots of unity.
func fractionalCarriersAreMultiplicative(e ast.Expr, variable string) bool {
	if e == nil {
		return true
	}
	if fractionalCarrierIsNested(e, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return fractionalCarriersAreMultiplicative(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			return fractionalCarriersAreMultiplicative(n.Left, variable) && fractionalCarriersAreMultiplicative(n.Right, variable)
		case ast.BinaryPow:
			if k, ok := evalNumericRationalConstant(n.Right); ok && k != nil && k.IsInt() {
				return fractionalCarriersAreMultiplicative(n.Left, variable)
			}
		}
		return !hasFractionalNestedConstantPowerCarrier(n, variable)
	case *ast.CallExpr:
		return !hasFractionalNestedConstantPowerCarrier(n, variable)
	}
	return true
}
