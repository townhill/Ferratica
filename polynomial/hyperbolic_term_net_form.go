package polynomial

// One product term of an inverse hyperbolic substitution image, read as cofactors times sinh(arg)^p*cosh(arg)^q
// per hyperbolic argument (integrate_inverse_hyperbolic_substitution.go). The same reading decides the term's
// shape (hyperbolicTermShape) and, when a sinh or cosh of one argument occurs both in the numerator and in the
// denominator, writes the term with the NET exponents (hyperbolicNetForm, Ferratica-69lb9):
//
//	x*asinh(x)^n/sqrt(1+x^2):  theta = asinh(x), x = sinh(theta), sqrt(1+x^2) = cosh(theta), dx = cosh(theta)*dtheta,
//	                           image sinh(theta)*theta^n/cosh(theta)*cosh(theta) = theta^n*sinh(theta).
//
// The nested request reads theta^n*sinh(theta) as a sum of exponentials (two incomplete gamma functions) but does
// not cancel cosh(theta)/cosh(theta) itself. Cancelling equal factors, and writing tanh = sinh/cosh,
// coth = cosh/sinh, sech = 1/cosh, csch = 1/sinh (NIST Handbook of Mathematical Functions 4.28.4-4.28.7), are
// identities of values wherever both sides are defined, i.e. off the zeros of the cancelled factors, which are
// isolated points of the theta plane: the two sides have the same antiderivatives.

import (
	"strings"

	"ferratica/ast"
)

// hyperbolicPowers is sinh(arg)^sinhN * cosh(arg)^coshN, and the signs of the contributions that were combined.
type hyperbolicPowers struct {
	arg                  ast.Expr
	sinhN, coshN         int
	sinhSigns, coshSigns [2]bool // [0]: a positive contribution, [1]: a negative one
}

func (p *hyperbolicPowers) add(name string, n int) {
	var ds, dc int
	addHyperbolicExponents(name, n, &ds, &dc)
	p.sinhN += ds
	p.coshN += dc
	markExponentSign(&p.sinhSigns, ds)
	markExponentSign(&p.coshSigns, dc)
}

func markExponentSign(signs *[2]bool, n int) {
	switch {
	case n > 0:
		signs[0] = true
	case n < 0:
		signs[1] = true
	}
}

// cancels reports a sinh or a cosh with contributions of both signs, which the net exponent combines.
func (p *hyperbolicPowers) cancels() bool {
	return (p.sinhSigns[0] && p.sinhSigns[1]) || (p.coshSigns[0] && p.coshSigns[1])
}

// hyperbolicTerm is one product term: num/den are the other factors (constants and the theta part), powers the
// hyperbolic calls per argument text in order of first appearance. hasSum: a factor holds a hyperbolic call of
// theta inside a sum or under a non-integer power; nonPoly: theta is not polynomial outside the hyperbolic calls.
type hyperbolicTerm struct {
	num, den        []ast.Expr
	args            []string
	powers          map[string]*hyperbolicPowers
	nonPoly, hasSum bool
}

func (t *hyperbolicTerm) addCall(name string, arg ast.Expr, n int) {
	key := strings.TrimSpace(formatExpr(arg))
	p := t.powers[key]
	if p == nil {
		p = &hyperbolicPowers{arg: cloneExprAST(arg)}
		t.powers[key] = p
		t.args = append(t.args, key)
	}
	p.add(name, n)
}

// totalExponents sums the net sinh and cosh exponents over all arguments.
func (t *hyperbolicTerm) totalExponents() (sinhN, coshN int) {
	for _, key := range t.args {
		sinhN += t.powers[key].sinhN
		coshN += t.powers[key].coshN
	}
	return sinhN, coshN
}

// readHyperbolicTerm reads prod as a product and quotient of factors.
func (s *invTrigSubstitution) readHyperbolicTerm(prod ast.Expr) *hyperbolicTerm {
	term := &hyperbolicTerm{powers: map[string]*hyperbolicPowers{}}
	other := func(x ast.Expr, sign int) {
		if sign < 0 {
			term.den = append(term.den, cloneExprAST(x))
		} else {
			term.num = append(term.num, cloneExprAST(x))
		}
	}
	var walk func(x ast.Expr, sign int)
	walk = func(x ast.Expr, sign int) {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				walk(n.Left, sign)
				walk(n.Right, sign)
				return
			case ast.BinaryDiv:
				walk(n.Left, sign)
				walk(n.Right, -sign)
				return
			case ast.BinaryPow:
				if c, isCall := n.Left.(*ast.CallExpr); isCall && c.Callee != nil && isHyperbolicName(c.Callee.Name) && len(c.Args) == 1 {
					if lit, okL := extractSimpleRationalLiteral(n.Right); okL && lit != nil && lit.IsInt() && lit.Num().IsInt64() {
						term.addCall(strings.ToLower(c.Callee.Name), c.Args[0], sign*int(lit.Num().Int64()))
						return
					}
				}
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				term.num = append(term.num, itsNum(-1))
			}
			walk(n.Expr, sign)
			return
		case *ast.CallExpr:
			if n.Callee != nil && isHyperbolicName(n.Callee.Name) && len(n.Args) == 1 && containsVariable(n.Args[0], s.theta) {
				term.addCall(strings.ToLower(n.Callee.Name), n.Args[0], sign)
				return
			}
		}
		other(x, sign)
		if !containsVariable(x, s.theta) {
			return
		}
		if hasHyperbolicOf(x, s.theta) {
			term.hasSum = true
			if s.thetaOutsideHyperbolic(x) {
				term.nonPoly = true // theta beside the hyperbolic calls inside a sum: not a polynomial in theta
			}
			return
		}
		if sign < 0 || s.thetaNonPolynomial(x) {
			term.nonPoly = true
		}
	}
	walk(prod, 1)
	return term
}

// hyperbolicNetForm returns prod with the sinh and cosh of each argument combined into net integer powers, when
// some of them cancel and no cofactor holds a hyperbolic sum; otherwise prod itself, so every term without such a
// cancellation reaches the nested request exactly as before.
func (s *invTrigSubstitution) hyperbolicNetForm(prod ast.Expr) ast.Expr {
	term := s.readHyperbolicTerm(prod)
	if term.hasSum {
		return prod
	}
	cancels := false
	for _, key := range term.args {
		cancels = cancels || term.powers[key].cancels()
	}
	if !cancels {
		return prod
	}
	num := term.num
	den := term.den
	appendPower := func(name string, arg ast.Expr, n int) {
		switch {
		case n > 0:
			num = append(num, hyperbolicIntegerPower(name, arg, n))
		case n < 0:
			den = append(den, hyperbolicIntegerPower(name, arg, -n))
		}
	}
	for _, key := range term.args {
		p := term.powers[key]
		appendPower("sinh", p.arg, p.sinhN)
		appendPower("cosh", p.arg, p.coshN)
	}
	out := productOrOne(num)
	if len(den) > 0 {
		out = ast.NewDiv(out, productOrOne(den))
	}
	return out
}

// hyperbolicIntegerPower is name(arg)^n for n >= 1.
func hyperbolicIntegerPower(name string, arg ast.Expr, n int) ast.Expr {
	call := ast.NewCall(name, cloneExprAST(arg))
	if n == 1 {
		return call
	}
	return ast.NewPower(call, itsNum(int64(n)))
}

// productOrOne multiplies the factors left to right, 1 for none.
func productOrOne(factors []ast.Expr) ast.Expr {
	if len(factors) == 0 {
		return itsNum(1)
	}
	out := factors[0]
	for _, f := range factors[1:] {
		out = ast.NewMul(out, f)
	}
	return out
}
