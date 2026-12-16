package polynomial

// The inverse hyperbolic rows of the inverse-function substitution (RUBI 7.1-7.4; the theorem and the
// shape are those of integrate_inverse_trig_substitution.go):
//
//	x^3*(a+b*asinh(c*x))^2,   x^2/(a+b*acosh(c*x))^3,   (d+c^2*d*x^2)^(3/2)*(a+b*asinh(c*x))/x^2,
//	(f+g*x)*(d-c^2*d*x^2)^(5/2)*(a+b*acosh(c*x)),   x/((1-a^2*x^2)^2*atanh(a*x)).
//
// THEOREM. theta = F(u) on the principal branch, u affine in x. Then u = U(theta) and the radical
// r of F' has the value R(theta):
//
//	F         U       r                     R(theta)       sinh(theta)    cosh(theta)
//	arcsinh   sinh    sqrt(1+u^2)           cosh(theta)    u              r
//	arccosh   cosh    sqrt(u-1)*sqrt(u+1)   sinh(theta)    r              u
//	arctanh   tanh    sqrt(1-u^2)           1/cosh(theta)  u/r            1/r
//	arccoth   coth    sqrt(1-1/u^2)         1/cosh(theta)  1/(u*r)        1/r
//	arcsech   sech    sqrt(1/u-1)*sqrt(1/u+1) sinh(theta)  r              1/u
//	arccsch   csch    sqrt(1+1/u^2)         cosh(theta)    1/u            r
//
// On the principal range these are identities of values, on the whole cut plane:
//   - arcsinh, arctanh: |Im theta| <= pi/2 (NIST Handbook 4.37.1, 4.37.3, Figure 4.37.1), so
//     Re cosh(theta) = cosh(Re theta)*cos(Im theta) >= 0 and the principal root of cosh^2 is cosh.
//   - arccosh: NIST Handbook 4.37.21 reads exp(theta/2) = ((u+1)/2)^(1/2) + ((u-1)/2)^(1/2). With
//     Re theta >= 0 and |Im theta/2| <= pi/2, cosh(theta/2) and sinh(theta/2) have nonnegative real
//     parts, so they ARE those two principal roots, and sinh(theta) = 2*sinh(theta/2)*cosh(theta/2) =
//     sqrt(u-1)*sqrt(u+1). The single root sqrt(u^2-1) is a different function for Re u < 0, so it
//     is carried like any other radicand, by the locally constant unit kappa = sqrt(u^2-1)/r.
//   - arccoth: arccoth u = arctanh(1/u) (NIST Handbook 4.37.9), the arctanh row at 1/u.
//   - arcsech, arccsch: arcsech u = arccosh(1/u), arccsch u = arcsinh(1/u) (NIST Handbook 4.37.7, 4.37.8),
//     the arccosh and arcsinh rows at 1/u, by definition of the principal branch used here.
//
// Everything else is the circular route read through cosh^2 - sinh^2 = 1 (NIST Handbook 4.32.1): the
// image h(theta) is a rational function of sinh(theta), cosh(theta) and theta, integrated term by term
// by the full pipeline; and cosh(k*theta), sinh(k*theta) are written back through
// (cosh + sinh)^k = cosh(k*theta) + sinh(k*theta) (NIST Handbook 4.35.2 inductively).

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func itsSinh(t ast.Expr) ast.Expr { return ast.NewCall("sinh", cloneExprAST(t)) }
func itsCosh(t ast.Expr) ast.Expr { return ast.NewCall("cosh", cloneExprAST(t)) }

var invHyperbolicFamilies = map[string]*invTrigFamily{
	"arcsinh": {
		canon:      "arcsinh",
		hyperbolic: true,
		forward:    itsSinh,
		dforward:   itsCosh,
		rho:        func(u ast.Expr) ast.Expr { return ast.NewAdd(itsNum(1), itsSq(u)) },
		rTheta:     itsCosh,
		s0:         itsID, sPow: 0,
		c0: itsOne, cPow: 1,
	},
	"arccosh": {
		canon:      "arccosh",
		hyperbolic: true,
		forward:    itsCosh,
		dforward:   itsSinh,
		rho:        func(u ast.Expr) ast.Expr { return ast.NewSub(itsSq(u), itsNum(1)) },
		root: func(u ast.Expr) ast.Expr {
			return ast.NewMul(
				ast.NewCall("sqrt", ast.NewSub(cloneExprAST(u), itsNum(1))),
				ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(u), itsNum(1))))
		},
		rTheta: itsSinh,
		s0:     itsOne, sPow: 1,
		c0: itsID, cPow: 0,
	},
	"arctanh": {
		canon:      "arctanh",
		hyperbolic: true,
		forward:    func(t ast.Expr) ast.Expr { return ast.NewDiv(itsSinh(t), itsCosh(t)) },
		dforward:   func(t ast.Expr) ast.Expr { return itsRecip(ast.NewPower(itsCosh(t), itsNum(2))) },
		rho:        func(u ast.Expr) ast.Expr { return ast.NewSub(itsNum(1), itsSq(u)) },
		rTheta:     func(t ast.Expr) ast.Expr { return itsRecip(itsCosh(t)) },
		s0:         itsID, sPow: -1,
		c0: itsOne, cPow: -1,
	},
	"arccoth": {
		canon:      "arccoth",
		hyperbolic: true,
		forward:    func(t ast.Expr) ast.Expr { return ast.NewDiv(itsCosh(t), itsSinh(t)) },
		dforward: func(t ast.Expr) ast.Expr {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: itsRecip(ast.NewPower(itsSinh(t), itsNum(2)))}
		},
		rho:    func(u ast.Expr) ast.Expr { return ast.NewSub(itsNum(1), itsRecip(itsSq(u))) },
		rTheta: func(t ast.Expr) ast.Expr { return itsRecip(itsCosh(t)) },
		recip:  true,
		s0:     itsRecip, sPow: -1,
		c0: itsOne, cPow: -1,
	},
	// arcsech u = arccosh(1/u) (NIST Handbook 4.37.7): the arccosh row at 1/u, so the radical of the
	// principal branch is sqrt(1/u-1)*sqrt(1/u+1) (RUBI 7.5, batch 18).
	"arcsech": {
		canon:      "arcsech",
		hyperbolic: true,
		forward:    func(t ast.Expr) ast.Expr { return itsRecip(itsCosh(t)) },
		dforward: func(t ast.Expr) ast.Expr {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(itsSinh(t), ast.NewPower(itsCosh(t), itsNum(2)))}
		},
		rho: func(u ast.Expr) ast.Expr { return ast.NewSub(itsRecip(itsSq(u)), itsNum(1)) },
		root: func(u ast.Expr) ast.Expr {
			return ast.NewMul(
				ast.NewCall("sqrt", ast.NewSub(itsRecip(u), itsNum(1))),
				ast.NewCall("sqrt", ast.NewAdd(itsRecip(u), itsNum(1))))
		},
		rTheta: itsSinh,
		recip:  true,
		s0:     itsOne, sPow: 1,
		c0: itsRecip, cPow: 0,
	},
	// arccsch u = arcsinh(1/u) (NIST Handbook 4.37.8): the arcsinh row at 1/u (RUBI 7.6, batch 18).
	"arccsch": {
		canon:      "arccsch",
		hyperbolic: true,
		forward:    func(t ast.Expr) ast.Expr { return itsRecip(itsSinh(t)) },
		dforward: func(t ast.Expr) ast.Expr {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(itsCosh(t), ast.NewPower(itsSinh(t), itsNum(2)))}
		},
		rho:    func(u ast.Expr) ast.Expr { return ast.NewAdd(itsNum(1), itsRecip(itsSq(u))) },
		rTheta: itsCosh,
		recip:  true,
		s0:     itsRecip, sPow: 0,
		c0: itsOne, cPow: 1,
	},
}

// invHyperbolicCanonicalName maps a callee spelling to its family key, or "".
func invHyperbolicCanonicalName(name string) string {
	switch strings.ToLower(name) {
	case "arcsinh", "asinh", "arsinh":
		return "arcsinh"
	case "arccosh", "acosh", "arcosh":
		return "arccosh"
	case "arctanh", "atanh", "artanh":
		return "arctanh"
	case "arccoth", "acoth", "arcoth":
		return "arccoth"
	case "arcsech", "asech", "arsech":
		return "arcsech"
	case "arccsch", "acsch", "arcsch":
		return "arccsch"
	}
	return ""
}

func isHyperbolicName(name string) bool {
	switch strings.ToLower(name) {
	case "sinh", "cosh", "tanh", "coth", "sech", "csch":
		return true
	}
	return false
}

// hasHyperbolicOf reports a hyperbolic call whose argument depends on v anywhere inside e.
func hasHyperbolicOf(e ast.Expr, v string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && isHyperbolicName(n.Callee.Name) && containsVariable(n.Args[0], v) {
			return true
		}
		for _, a := range n.Args {
			if hasHyperbolicOf(a, v) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return hasHyperbolicOf(n.Left, v) || hasHyperbolicOf(n.Right, v)
	case *ast.UnaryExpr:
		return hasHyperbolicOf(n.Expr, v)
	}
	return false
}

// integrateHyperbolicImage integrates h(theta) for the hyperbolic families. Scope, as in integrateImage:
// theta in a denominator or under a fractional power goes with a POLYNOMIAL in sinh(theta), cosh(theta)
// only (Chi, Shi, erf, erfi); otherwise the terms are tried once as a whole, when they are all
// monomials, and the route declines. Deciding the shape first keeps the RUBI-unintegrable rows cheap.
func (s *invTrigSubstitution) integrateHyperbolicImage(img ast.Expr, params []string) (string, bool) {
	all := append(append([]string(nil), params...), s.kappas...)
	img = itsHyperbolicPythagorean(img)
	products, ok := expandProductOverSums(img, func(x ast.Expr) bool { return hasHyperbolicOf(x, s.theta) })
	if !ok || len(products) == 0 {
		products = []ast.Expr{img}
	}
	whole := func() (string, bool) {
		if len(products) < 2 {
			return "", false
		}
		ans, err := trigLinInner(img, s.theta, all)
		return ans, err == nil
	}
	for _, prod := range products {
		inScope, monomial := s.hyperbolicTermShape(prod)
		if inScope {
			continue
		}
		if !monomial {
			return "", false
		}
		return whole()
	}
	answers := make([]string, 0, len(products))
	for _, prod := range products {
		// sinh(t)*t^n/cosh(t)*cosh(t), the arcsinh image of x*asinh(x)^n/sqrt(1+x^2), as t^n*sinh(t): the nested
		// request does not cancel cosh(t)/cosh(t) itself (hyperbolic_term_net_form.go, Ferratica-69lb9).
		prod = s.hyperbolicNetForm(prod)
		constant, rest := pullConstantFactors(prod, s.theta)
		if rest == nil {
			rest = itsNum(1)
		}
		ans, err := trigLinInner(rest, s.theta, all)
		if err != nil {
			return whole()
		}
		if constant != nil {
			ans = "(" + strings.TrimSpace(formatExpr(constant)) + ")*(" + ans + ")"
		}
		answers = append(answers, "("+ans+")")
	}
	return strings.Join(answers, " + "), true
}

// hyperbolicTermShape reads one product term. monomial: it is a constant times a power of theta times
// powers of sinh(theta), cosh(theta), with no hyperbolic sum in a cofactor. inScope: theta is polynomial
// outside the hyperbolic calls, or those calls form a polynomial in sinh and cosh.
func (s *invTrigSubstitution) hyperbolicTermShape(prod ast.Expr) (inScope, monomial bool) {
	term := s.readHyperbolicTerm(prod)
	if term.hasSum {
		// A polynomial in theta times a rational function of sinh, cosh (theta*cosh(t)/(c*d + e*sinh(t)) from
		// asinh(c*x)/(d+e*x), RUBI 7.1.2, batch 25) is the class of the exponential polylogarithm ladder
		// (integrate_exp_polylog.go), answered in a second; theta in a denominator or beside the calls of a sum
		// keeps the old decline (those ran for minutes, egnyy).
		return !term.nonPoly, false
	}
	sinhN, coshN := term.totalExponents()
	return !term.nonPoly || (sinhN >= 0 && coshN >= 0), true
}

// thetaOutsideHyperbolic reports theta occurring in e other than inside a hyperbolic call.
func (s *invTrigSubstitution) thetaOutsideHyperbolic(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name == s.theta
	case *ast.CallExpr:
		if n.Callee != nil && isHyperbolicName(n.Callee.Name) {
			return false
		}
		for _, a := range n.Args {
			if s.thetaOutsideHyperbolic(a) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return s.thetaOutsideHyperbolic(n.Left) || s.thetaOutsideHyperbolic(n.Right)
	case *ast.UnaryExpr:
		return s.thetaOutsideHyperbolic(n.Expr)
	}
	return false
}

// addHyperbolicExponents records name(theta)^n as sinh^a*cosh^b.
func addHyperbolicExponents(name string, n int, sinhN, coshN *int) {
	switch name {
	case "sinh":
		*sinhN += n
	case "cosh":
		*coshN += n
	case "tanh":
		*sinhN += n
		*coshN -= n
	case "coth":
		*coshN += n
		*sinhN -= n
	case "sech":
		*coshN -= n
	case "csch":
		*sinhN -= n
	}
}

// itsHyperbolicPythagorean rewrites a + b*sinh(u)^2 with a = b as a*cosh(u)^2, and a + b*cosh(u)^2 with
// a = -b as b*sinh(u)^2 (cosh^2 - sinh^2 = 1, NIST Handbook 4.32.1). Linearity in the square and the
// coefficient relation are exact zero tests; anything else is left as it is.
func itsHyperbolicPythagorean(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		out := &ast.BinaryExpr{Op: n.Op, Left: itsHyperbolicPythagorean(n.Left), Right: itsHyperbolicPythagorean(n.Right)}
		if n.Op != ast.BinaryAdd && n.Op != ast.BinarySub {
			return out
		}
		for _, sq := range itsSquaresOfCalls(out, "sinh", "cosh") {
			key := strings.TrimSpace(formatExpr(sq.square))
			at := func(v int64) ast.Expr { return ddReplace(out, key, ast.NewNumberLiteral(big.NewRat(v, 1))) }
			a0, a1, a2 := strings.TrimSpace(formatExpr(at(0))), strings.TrimSpace(formatExpr(at(1))), strings.TrimSpace(formatExpr(at(2)))
			if strings.Contains(a0, key) || !radicalStringIsZero("("+a2+")-2*("+a1+")+("+a0+")") {
				continue
			}
			two := ast.NewNumberLiteral(big.NewRat(2, 1))
			if sq.name == "sinh" {
				// a + b*sinh^2 with a - b = 0: 2*a0 - a1 is a - b.
				if radicalStringIsZero("2*(" + a0 + ")-(" + a1 + ")") {
					return ast.NewMul(at(0), ast.NewPower(ast.NewCall("cosh", cloneExprAST(sq.arg)), two))
				}
				continue
			}
			// a + b*cosh^2 with a + b = 0: a1 is a + b, and the value is -a*sinh^2.
			if radicalStringIsZero(a1) {
				return ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: at(0)}, ast.NewPower(ast.NewCall("sinh", cloneExprAST(sq.arg)), two))
			}
		}
		return out
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: itsHyperbolicPythagorean(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = itsHyperbolicPythagorean(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// backSubstituteHyperbolic writes a call f(arg) with f hyperbolic or exp and arg = k*theta + phi (k a
// nonzero integer) in x; ok=false leaves the call to the generic walk.
func (s *invTrigSubstitution) backSubstituteHyperbolic(n *ast.CallExpr, cache map[int64][2]ast.Expr) (ast.Expr, bool) {
	name := strings.ToLower(n.Callee.Name)
	arg := n.Args[0]
	if name == "exp" {
		// exp(k*theta + phi) = exp(phi)*(cosh(k*theta) + sinh(k*theta)).
		kRat, isInt := s.thetaMultiple(arg)
		if !isInt {
			return nil, false
		}
		ck, sk, okA := s.angle(ast.NewMul(ast.NewNumberLiteral(kRat), ast.NewVar(s.theta)), cache)
		if !okA {
			return nil, false
		}
		out := ast.Expr(ast.NewAdd(ck, sk))
		phi := substituteSymbolAST(cloneExprAST(arg), s.theta, itsNum(0))
		if !radicalStringIsZero(strings.TrimSpace(formatExpr(phi))) {
			out = ast.NewMul(ast.NewCall("exp", phi), out)
		}
		return out, true
	}
	// tanh(m*theta/2) = sinh(m*theta)/(1 + cosh(m*theta)) for odd m (the half-angle tangent of an
	// exponential answer; an identity wherever cosh(m*theta/2) != 0).
	if name == "tanh" || name == "coth" {
		if _, isInt := s.thetaMultiple(arg); !isInt {
			doubled := ast.NewMul(itsNum(2), cloneExprAST(arg))
			if ck, sk, okA := s.angle(doubled, cache); okA {
				onePlus := ast.NewAdd(itsNum(1), ck)
				if name == "tanh" {
					return ast.NewDiv(sk, onePlus), true
				}
				return ast.NewDiv(onePlus, sk), true
			}
		}
	}
	ck, sk, okA := s.angle(arg, cache)
	if !okA {
		return nil, false
	}
	switch name {
	case "sinh":
		return sk, true
	case "cosh":
		return ck, true
	case "tanh":
		return ast.NewDiv(sk, ck), true
	case "coth":
		return ast.NewDiv(ck, sk), true
	case "sech":
		return itsRecip(ck), true
	case "csch":
		return itsRecip(sk), true
	}
	return nil, false
}

// gaussianParts writes e as re + i*im with re and im free of the imaginary unit i, by the field operations
// of Q(i); ok=false when i occurs anywhere else (under a call or a non-integer power).
func gaussianParts(e ast.Expr) (re, im ast.Expr, ok bool) {
	zero := func() ast.Expr { return itsNum(0) }
	if !astMentionsImaginaryUnit(e) {
		return cloneExprAST(e), zero(), true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return zero(), itsNum(1), true
	case *ast.ComplexLiteral:
		if n.Real == nil || n.Imag == nil {
			return nil, nil, false
		}
		realPart, _ := n.Real.Rat(nil)
		imagPart, _ := n.Imag.Rat(nil)
		if realPart == nil || imagPart == nil {
			return nil, nil, false
		}
		return ast.NewNumberLiteral(realPart), ast.NewNumberLiteral(imagPart), true
	case *ast.UnaryExpr:
		if n.Op != ast.UnaryMinus {
			return nil, nil, false
		}
		r, m, okIn := gaussianParts(n.Expr)
		if !okIn {
			return nil, nil, false
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: r}, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: m}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return gaussianPower(n)
		}
		lr, lm, okL := gaussianParts(n.Left)
		rr, rm, okR := gaussianParts(n.Right)
		if !okL || !okR {
			return nil, nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return ast.NewAdd(lr, rr), ast.NewAdd(lm, rm), true
		case ast.BinarySub:
			return ast.NewSub(lr, rr), ast.NewSub(lm, rm), true
		case ast.BinaryMul:
			r, m := gaussianMul(lr, lm, rr, rm)
			return r, m, true
		case ast.BinaryDiv:
			r, m := gaussianQuo(lr, lm, rr, rm)
			return r, m, true
		}
	}
	return nil, nil, false
}

func gaussianMul(ar, am, br, bm ast.Expr) (ast.Expr, ast.Expr) {
	re := ast.NewSub(ast.NewMul(cloneExprAST(ar), cloneExprAST(br)), ast.NewMul(cloneExprAST(am), cloneExprAST(bm)))
	im := ast.NewAdd(ast.NewMul(cloneExprAST(ar), cloneExprAST(bm)), ast.NewMul(cloneExprAST(am), cloneExprAST(br)))
	return re, im
}

// gaussianQuo is (ar + i*am)/(br + i*bm) = (ar + i*am)*(br - i*bm)/(br^2 + bm^2).
func gaussianQuo(ar, am, br, bm ast.Expr) (ast.Expr, ast.Expr) {
	norm := ast.NewAdd(itsSq(br), itsSq(bm))
	re, im := gaussianMul(ar, am, br, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(bm)})
	return ast.NewDiv(re, norm), ast.NewDiv(im, cloneExprAST(norm))
}

// gaussianMaxPower bounds the integer powers gaussianPower expands: the radicand tests see small ones.
const gaussianMaxPower = 16

func gaussianPower(n *ast.BinaryExpr) (ast.Expr, ast.Expr, bool) {
	lit, ok := extractSimpleRationalLiteral(n.Right)
	if !ok || lit == nil || !lit.IsInt() || !lit.Num().IsInt64() {
		return nil, nil, false
	}
	p := lit.Num().Int64()
	if p > gaussianMaxPower || p < -gaussianMaxPower {
		return nil, nil, false
	}
	br, bm, okB := gaussianParts(n.Left)
	if !okB {
		return nil, nil, false
	}
	abs := p
	if abs < 0 {
		abs = -abs
	}
	re, im := ast.Expr(itsNum(1)), ast.Expr(itsNum(0))
	for k := int64(0); k < abs; k++ {
		re, im = gaussianMul(re, im, br, bm)
	}
	if p < 0 {
		re, im = gaussianQuo(itsNum(1), itsNum(0), re, im)
	}
	return re, im, true
}

// radicalStringIsZeroOverGaussian is radicalStringIsZero with i^2 = -1: radicalStringIsZero reads i as a free
// symbol, and (d+i*c*d*x)*(f-i*c*f*x) = d*f*(1+c^2*x^2) only modulo i^2 + 1. A text with i outside the
// field operations is "not known to vanish".
func radicalStringIsZeroOverGaussian(text string) bool {
	parsed, err := parseStandaloneExpr(text)
	if err != nil || parsed == nil {
		return false
	}
	if !astMentionsImaginaryUnit(parsed) {
		return radicalStringIsZero(text)
	}
	re, im, ok := gaussianParts(parsed)
	if !ok {
		return false
	}
	return radicalStringIsZero(strings.TrimSpace(formatExpr(re))) && radicalStringIsZero(strings.TrimSpace(formatExpr(im)))
}

// pullConstantFactors writes prod = constant * rest with rest the factors that depend on v (nil when there
// are none), so that a term goes to the pipeline without its constants: the integral is linear in them, and
// over Q(i)(params) they are the costly part of every gcd.
func pullConstantFactors(prod ast.Expr, v string) (constant, rest ast.Expr) {
	mul := func(a, b ast.Expr) ast.Expr {
		if a == nil {
			return b
		}
		if b == nil {
			return a
		}
		return ast.NewMul(a, b)
	}
	var walk func(x ast.Expr) (ast.Expr, ast.Expr)
	walk = func(x ast.Expr) (ast.Expr, ast.Expr) {
		if !containsVariable(x, v) {
			return cloneExprAST(x), nil
		}
		switch n := x.(type) {
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				c, r := walk(n.Expr)
				if c == nil {
					return itsNum(-1), r
				}
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: c}, r
			}
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				lc, lr := walk(n.Left)
				rc, rr := walk(n.Right)
				return mul(lc, rc), mul(lr, rr)
			case ast.BinaryDiv:
				lc, lr := walk(n.Left)
				rc, rr := walk(n.Right)
				c := lc
				if rc != nil {
					if c == nil {
						c = itsNum(1)
					}
					c = ast.NewDiv(c, rc)
				}
				r := lr
				if rr != nil {
					if r == nil {
						r = itsNum(1)
					}
					r = ast.NewDiv(r, rr)
				}
				return c, r
			}
		}
		return nil, cloneExprAST(x)
	}
	return walk(prod)
}

// inverseHyperbolicImaginaryPreCoreOutcome runs the substitution before the core for an integrand that mentions i
// and has one inverse hyperbolic call. ok=false is "not handled".
func inverseHyperbolicImaginaryPreCoreOutcome(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !astMentionsImaginaryUnit(parsed) {
		return nil, false
	}
	fam, _, ok := invTrigFindCall(parsed, variable)
	if !ok || invHyperbolicFamilies[fam] == nil {
		return nil, false
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	return inverseTrigSubstitutionFallbackOutcome(expr, variable, nil, opts, user)
}

// HALF-ANGLE MODE for the inverse hyperbolic families (RUBI 7.1.6, 7.2.6): x only through F(u), and u minus a
// constant is alpha*x^2. With c = cosh(theta/2), s = sinh(theta/2) (NIST Handbook 4.35.20-4.35.21, and
// c^2 - s^2 = 1, 2*s*c = sinh(theta)):
//
//	arccosh, u = 1+alpha*x^2:   cosh(theta) - 1 = 2*s^2,        T = s
//	arccosh, u = -1+alpha*x^2:  cosh(theta) + 1 = 2*c^2,        T = c
//	arcsinh, u = i+alpha*x^2:   sinh(theta) - i = i*(s-i*c)^2,  T = s - i*c
//	arcsinh, u = -i+alpha*x^2:  sinh(theta) + i = -i*(s+i*c)^2, T = s + i*c
//
// so x^2 is a constant times T^2 and lambda = x/T(theta(x)) is LOCALLY CONSTANT, as in the circular mode.

// inverseHyperbolicHalfAngleRealCase is arccosh of +-1 + alpha*x^2.
func inverseHyperbolicHalfAngleRealCase(beta *big.Rat) (*invTrigHalfAngle, bool) {
	half := func(e ast.Expr) ast.Expr { return ast.NewDiv(e, itsNum(2)) }
	switch {
	case beta.Cmp(big.NewRat(1, 1)) == 0:
		return &invTrigHalfAngle{t: itsSinh, tPrime: func(h ast.Expr) ast.Expr { return half(itsCosh(h)) }}, true
	case beta.Cmp(big.NewRat(-1, 1)) == 0:
		return &invTrigHalfAngle{t: itsCosh, tPrime: func(h ast.Expr) ast.Expr { return half(itsSinh(h)) }}, true
	}
	return nil, false
}

// inverseHyperbolicHalfAngleImaginaryCase is arcsinh of +-i + alpha*x^2; it also returns beta.
func inverseHyperbolicHalfAngleImaginaryCase(betaAST ast.Expr) (*invTrigHalfAngle, ast.Expr, bool) {
	re, im, ok := gaussianParts(betaAST)
	if !ok || !radicalStringIsZero(strings.TrimSpace(formatExpr(re))) {
		return nil, nil, false
	}
	imag := strings.TrimSpace(formatExpr(im))
	unit := ast.Expr(ast.NewVar("i"))
	half := func(e ast.Expr) ast.Expr { return ast.NewDiv(e, itsNum(2)) }
	times := func(e ast.Expr) ast.Expr { return ast.NewMul(cloneExprAST(unit), e) }
	switch {
	case radicalStringIsZero("(" + imag + ")-1"):
		return &invTrigHalfAngle{
			t:      func(h ast.Expr) ast.Expr { return ast.NewSub(itsSinh(h), times(itsCosh(h))) },
			tPrime: func(h ast.Expr) ast.Expr { return half(ast.NewSub(itsCosh(h), times(itsSinh(h)))) },
		}, cloneExprAST(unit), true
	case radicalStringIsZero("(" + imag + ")+1"):
		return &invTrigHalfAngle{
			t:      func(h ast.Expr) ast.Expr { return ast.NewAdd(itsSinh(h), times(itsCosh(h))) },
			tPrime: func(h ast.Expr) ast.Expr { return half(ast.NewAdd(itsCosh(h), times(itsSinh(h)))) },
		}, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(unit)}, true
	}
	return nil, nil, false
}
