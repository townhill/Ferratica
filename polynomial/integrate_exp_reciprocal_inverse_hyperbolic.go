package polynomial

// Exponentials of the reciprocal inverse hyperbolic functions (RUBI 7.5.2, 7.6.2, batch 18):
//
//	e^asech(a*x)/x^2,   x^3/e^asech(a*x),   e^(2*acsch(a*x))/x^5.
//
// With w = 1/u, the principal branches are arcsech u = arccosh w = ln(w + sqrt(w-1)*sqrt(w+1)) and
// arccsch u = arcsinh w = ln(w + sqrt(1+w^2)) (NIST Handbook 4.37.7, 4.37.8, 4.37.19, 4.37.20), so
//
//	exp(asech u) = w + s,  exp(-asech u) = w - s,    s = sqrt(w-1)*sqrt(w+1),  s^2 = w^2 - 1,
//	exp(acsch u) = w + r,  exp(-acsch u) = r - w,    r = sqrt(1+w^2),          r^2 = w^2 + 1,
//
// as values, on the whole plane; the inverses come from (w+s)*(w-s) = 1 and (r+w)*(r-w) = 1. An integer power
// expands by the last identities into A(w) + B(w)*s, an algebraic integrand in the radicals of the
// principal branch. A rational non-integer k is left alone: it needs a root of w + s.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// integrateByRewritingExpOfReciprocalInverseHyperbolic rewrites the integrand when it has such an exponential.
func integrateByRewritingExpOfReciprocalInverseHyperbolic(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error, bool) {
	if !strings.Contains(expr, "asech") && !strings.Contains(expr, "acsch") &&
		!strings.Contains(expr, "arcsech") && !strings.Contains(expr, "arccsch") {
		return nil, nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, nil, false
	}
	text := strings.TrimSpace(formatExpr(parsed))
	rewritten := strings.TrimSpace(formatExpr(rewriteExpOfReciprocalInverseHyperbolic(parsed)))
	if rewritten == text {
		return nil, nil, false
	}
	outcome, err := integrateExprPipeline(rewritten, variable, opts, tracers...)
	if outcome != nil {
		outcome.Expr = expr
	}
	if err != nil || outcomeHasNoAntiderivative(outcome) {
		if image, ok := expReciprocalImageOutcome(expr, rewritten, variable, opts, tracers...); ok {
			return image, nil, true
		}
		// The rewritten integrand as binomial power products in 2F1 / Appell F1 (integrate_bppf_power_product.go).
		if product, ok := bppfReciprocalExpOutcome(expr, variable, outcome, opts, tracers...); ok {
			return product, nil, true
		}
	}
	return outcome, err, true
}

// expReciprocalImageOutcome integrates the rewritten integrand in w = 1/u for an affine u: every radical is
// then one of w, and x = (1/w - alpha)/beta, dx = -dw/(beta*w^2) leave the parameters of u in rational
// coefficients. sqrt(1+1/(a^2*x^2))/x^2 is sqrt(1+w^2) up to a constant there, and a decline in x.
func expReciprocalImageOutcome(expr, rewritten, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork {
		return nil, false
	}
	original, errs := parser.Parse(expr)
	if len(errs) > 0 || original == nil {
		return nil, false
	}
	var u ast.Expr
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if _, arg, _, ok := integerMultipleOfReciprocalCallArg(n); ok && u == nil {
				u = arg
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(original)
	if u == nil {
		return nil, false
	}
	params := append([]string(nil), opts.Params...)
	var kept []string
	for _, p := range params {
		if p != "e" {
			kept = append(kept, p)
		}
	}
	engine := &sfbpEngine{variable: variable, params: kept, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	du, ok := sfbpParse(computeDerivative(u, variable))
	if !ok {
		return nil, false
	}
	beta := engine.tidy(du)
	if containsVariable(beta, variable) || sfbpIsZero(beta) {
		return nil, false
	}
	alpha := engine.tidy(substituteSymbolAST(cloneExprAST(u), variable, sfbpZero()))
	w := freshVariableName("w", original)
	inW := &sfbpEngine{variable: w, params: kept, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	body, errs := parser.Parse(rewritten)
	if len(errs) > 0 || body == nil {
		return nil, false
	}
	wSym := ast.NewVar(w)
	xOfW := ast.NewDiv(ast.NewSub(ast.NewDiv(sfbpOne(), wSym), cloneExprAST(alpha)), cloneExprAST(beta))
	jacobian := sfbpNegate(ast.NewDiv(sfbpOne(), ast.NewMul(cloneExprAST(beta), ast.NewPower(wSym, ast.NewInteger(big.NewInt(2))))))
	image := inW.sfbpTidyArguments(ast.NewMul(substituteSymbolAST(body, variable, xOfW), jacobian))
	answer, okA := inW.elementary(inW.tidy(image))
	if !okA {
		return nil, false
	}
	text := engine.display(substituteSymbolAST(answer, w, ast.NewDiv(sfbpOne(), cloneExprAST(u))))
	ver, accepted := inverseTrigSubstitutionCheck(expr, text, variable)
	if !accepted {
		return nil, false
	}
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	reason := "exp(k*asech(u)) and exp(k*acsch(u)) in w = 1/u; the answer was checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, text, ver, "exp-reciprocal-inverse-hyperbolic-image", "Exponential of a Reciprocal Inverse Hyperbolic Function", reason), true
}

// integerMultipleOfReciprocalCallArg reads asech(u) or acsch(u).
func integerMultipleOfReciprocalCallArg(c *ast.CallExpr) (int64, ast.Expr, string, bool) {
	k, name, u, ok := integerMultipleOfReciprocalCall(c)
	return k, u, name, ok
}

func rewriteExpOfReciprocalInverseHyperbolic(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteExpOfReciprocalInverseHyperbolic(a)
		}
		if strings.EqualFold(e.Callee.Name, "exp") && len(args) == 1 {
			if out, ok := expOfReciprocalInverseHyperbolic(args[0]); ok {
				return out
			}
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := rewriteExpOfReciprocalInverseHyperbolic(e.Left)
		right := rewriteExpOfReciprocalInverseHyperbolic(e.Right)
		if e.Op == ast.BinaryPow && isEulerSymbolExpr(left) {
			if out, ok := expOfReciprocalInverseHyperbolic(right); ok {
				return out
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteExpOfReciprocalInverseHyperbolic(e.Expr)}
	}
	return expr
}

// expReciprocalMaxPower is the largest |k| expanded. The identity holds for every integer k, so this chooses
// a form and proves nothing. A(w) and B(w) have degree k, and from about here on the integrand they make costs
// the core minutes and its answer is not certified: exp(32*asech(x)) took up to 146 s for an unverified formula
// and exp(64*acsch(x)) more than 200 s. Left alone, the same integrands get answers in exp(k*asech(u)) from the
// routes of the pipeline, certified, in about 30 s up to k = 128 (TestExpOfReciprocalLargePowersAreAnswered).
const expReciprocalMaxPower = 16

// expOfReciprocalInverseHyperbolic writes exp(k*asech(u)) or exp(k*acsch(u)), k a nonzero integer, as
// A(w) + B(w)*radical, with A and B collected: the size is polynomial in k.
func expOfReciprocalInverseHyperbolic(exponent ast.Expr) (ast.Expr, bool) {
	k, name, u, ok := integerMultipleOfReciprocalCall(exponent)
	if !ok || k == 0 || k > expReciprocalMaxPower || k < -expReciprocalMaxPower {
		return nil, false
	}
	w := func() ast.Expr { return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(u)) }
	num := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	var radical ast.Expr
	squareConstant := int64(1) // s^2 = w^2 + squareConstant
	if name == "asech" {
		radical = ast.NewMul(ast.NewCall("sqrt", ast.NewSub(w(), num(1))), ast.NewCall("sqrt", ast.NewAdd(w(), num(1))))
		squareConstant = -1
	} else {
		radical = ast.NewCall("sqrt", ast.NewAdd(num(1), ast.NewPower(w(), num(2))))
	}
	// The unit is p + q*s with p = pSign*w and q = qSign.
	pSign, qSign := int64(1), int64(1)
	if k < 0 {
		if name == "asech" {
			qSign = -1
		} else {
			pSign = -1
		}
		k = -k
	}
	a, b := reciprocalUnitPower(k, pSign, qSign, squareConstant)
	return ast.NewAdd(polynomialInW(a, w), ast.NewMul(polynomialInW(b, w), radical)), true
}

// reciprocalUnitPower returns the coefficients in w of A and B with (p + q*s)^k = A + B*s, by
// (A + B*s)*(p + q*s) = (A*p + B*q*s^2) + (A*q + B*p)*s.
func reciprocalUnitPower(k, pSign, qSign, squareConstant int64) (a, b []*big.Int) {
	a, b = []*big.Int{big.NewInt(0), big.NewInt(pSign)}, []*big.Int{big.NewInt(qSign)}
	for i := int64(1); i < k; i++ {
		bq := wPolyScale(b, qSign)
		nextA := wPolyAdd(wPolyAdd(wPolyShift(wPolyScale(a, pSign), 1), wPolyShift(bq, 2)), wPolyScale(bq, squareConstant))
		nextB := wPolyAdd(wPolyScale(a, qSign), wPolyShift(wPolyScale(b, pSign), 1))
		a, b = nextA, nextB
	}
	return a, b
}

func wPolyScale(p []*big.Int, c int64) []*big.Int {
	out := make([]*big.Int, len(p))
	for i, v := range p {
		out[i] = new(big.Int).Mul(v, big.NewInt(c))
	}
	return out
}

func wPolyShift(p []*big.Int, by int) []*big.Int {
	out := make([]*big.Int, by, by+len(p))
	for i := range out {
		out[i] = big.NewInt(0)
	}
	return append(out, p...)
}

func wPolyAdd(p, q []*big.Int) []*big.Int {
	if len(p) < len(q) {
		p, q = q, p
	}
	out := make([]*big.Int, len(p))
	for i, v := range p {
		out[i] = new(big.Int).Set(v)
		if i < len(q) {
			out[i].Add(out[i], q[i])
		}
	}
	return out
}

// polynomialInW prints the sum of c_j*w^j, highest degree first.
func polynomialInW(coefficients []*big.Int, w func() ast.Expr) ast.Expr {
	var out ast.Expr
	for j := len(coefficients) - 1; j >= 0; j-- {
		c := coefficients[j]
		if c.Sign() == 0 {
			continue
		}
		var term ast.Expr
		coefficient := ast.NewNumberLiteral(new(big.Rat).SetInt(c))
		switch {
		case j == 0:
			term = coefficient
		case j == 1 && c.IsInt64() && c.Int64() == 1:
			term = w()
		case j == 1:
			term = ast.NewMul(coefficient, w())
		default:
			term = ast.NewMul(coefficient, ast.NewPower(w(), ast.NewNumberLiteral(big.NewRat(int64(j), 1))))
		}
		if out == nil {
			out = term
		} else {
			out = ast.NewAdd(out, term)
		}
	}
	if out == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	return out
}

// reciprocalMultipleLimit keeps the product of two multiples inside int64.
const reciprocalMultipleLimit = 1 << 31

// integerMultipleOfReciprocalCall reads k*F(u), F(u)*k, -F(u) or F(u) with F one of asech, acsch.
func integerMultipleOfReciprocalCall(e ast.Expr) (int64, string, ast.Expr, bool) {
	call := func(n ast.Expr) (string, ast.Expr, bool) {
		c, ok := n.(*ast.CallExpr)
		if !ok || c == nil || c.Callee == nil || len(c.Args) != 1 {
			return "", nil, false
		}
		switch strings.ToLower(c.Callee.Name) {
		case "asech", "arcsech", "arsech":
			return "asech", c.Args[0], true
		case "acsch", "arccsch", "arcsch":
			return "acsch", c.Args[0], true
		}
		return "", nil, false
	}
	if name, u, ok := call(e); ok {
		return 1, name, u, true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			if k, name, u, ok := integerMultipleOfReciprocalCall(n.Expr); ok {
				return -k, name, u, true
			}
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryMul {
			return 0, "", nil, false
		}
		for _, pair := range [][2]ast.Expr{{n.Left, n.Right}, {n.Right, n.Left}} {
			r, isConst := evalNumericRationalConstant(pair[0])
			if !isConst || !r.IsInt() || !r.Num().IsInt64() || r.Num().Int64() > reciprocalMultipleLimit || r.Num().Int64() < -reciprocalMultipleLimit {
				continue
			}
			if k, name, u, ok := integerMultipleOfReciprocalCall(pair[1]); ok && k <= reciprocalMultipleLimit && k >= -reciprocalMultipleLimit {
				return k * r.Num().Int64(), name, u, true
			}
		}
	}
	return 0, "", nil, false
}
