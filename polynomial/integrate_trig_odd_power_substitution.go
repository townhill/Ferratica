package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateOddPowerTrigSubstitution integrates a product
//
//	c · sin(u)^m · cos(u)^n        (u = a + b·x affine in the variable, b a nonzero rational)
//
// — where the trig factors may be written with any of sin/cos/tan/cot/sec/csc raised to rational
// powers — when ONE of the accumulated sine/cosine exponents m, n is a positive ODD integer. The
// classic substitution then applies: an odd sine power uses t = cos(u), an odd cosine power uses
// t = sin(u). Crucially the OTHER exponent may be any rational, including fractional or negative
// (e.g. sec(x)^(3/2) = cos(x)^(-3/2)), so this routes algebraic-trig integrands such as
// sec(x)^(3/2)·tan(x)^5 = sin(x)^5·cos(x)^(-13/2) away from the heavy parallel-Risch tower search
// (which builds a sqrt-of-trig algebraic extension and blows up in dense multivariate GCD).
//
// After substitution the integral is exactly elementary by the power rule:
//
//	odd sin power (t=cos):  ∫ sin^m cos^n dx = -(1/b) ∫ (1-t²)^k t^n dt,  k=(m-1)/2
//	odd cos power (t=sin):  ∫ sin^m cos^n dx =  (1/b) ∫ (1-t²)^k t^m dt,  k=(n-1)/2
//
// expanding (1-t²)^k binomially into a sum of power-rule terms (a ∫t^{-1} term, if any, gives a log).
func tryIntegrateOddPowerTrigSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	// Accumulate the net sine (m) and cosine (n) exponents over a single shared affine argument,
	// across products AND quotients (a denominator factor contributes a negated exponent).
	coeff := big.NewRat(1, 1)
	m := new(big.Rat)
	n := new(big.Rat)
	argStr := ""
	sawTrig := false
	if !accumulateTrigMonomial(expr, big.NewRat(1, 1), variable, coeff, m, n, &argStr, &sawTrig) {
		return "", false
	}
	if coeff.Sign() == 0 || !sawTrig {
		return "", false
	}

	// The argument must be affine with a nonzero rational slope b (the chain-rule factor 1/b);
	// affineTrigRationalScale accepts any variable-free offset, including symbolic phases.
	b, ok := affineTrigRationalScale(argStr, variable)
	if !ok || b == nil || b.Sign() == 0 {
		return "", false
	}

	mOdd, mIsOddPos := oddPositiveInteger(m)
	nOdd, nIsOddPos := oddPositiveInteger(n)

	var subFn string      // the trig function we substitute t = subFn(arg)
	var otherExp *big.Rat // exponent of t in the integrand after pulling out the odd factor's differential
	var k int             // (oddPower-1)/2
	var sign int          // overall sign from the differential
	switch {
	case mIsOddPos:
		// t = cos(u); sin^m dx contributes sin·(1-t²)^k and sin·dx = -dt/b.
		subFn, otherExp, k, sign = "cos", n, (mOdd-1)/2, -1
	case nIsOddPos:
		// t = sin(u); cos^n dx contributes cos·(1-t²)^k and cos·dx = +dt/b.
		subFn, otherExp, k, sign = "sin", m, (nOdd-1)/2, +1
	default:
		return "", false
	}

	// Scope: only the ALGEBRAIC case — where the complementary exponent is non-integer (e.g.
	// sec(x)^(3/2) ⇒ cos exponent -3/2). That is exactly the integrand that otherwise becomes a
	// sqrt-of-trig algebraic tower and blows up the parallel-Risch search. Pure integer-power trig
	// monomials (sin^3*cos^4, tan^3, …) are already integrated by the dedicated reduction handlers
	// in their canonical forms, so leave those untouched to avoid changing established output.
	if otherExp.IsInt() {
		return "", false
	}

	// result = sign·(coeff/b) · Σ_{j=0}^k C(k,j)·(-1)^j · ∫ t^{otherExp+2j} dt
	base := new(big.Rat).Quo(coeff, b)
	if sign < 0 {
		base.Neg(base)
	}
	var terms []string
	for j := 0; j <= k; j++ {
		bin := binomialRat(k, j) // C(k,j) ≥ 0
		if j%2 == 1 {
			bin = new(big.Rat).Neg(bin)
		}
		// integrand power of t: p = otherExp + 2j
		p := new(big.Rat).Add(otherExp, big.NewRat(int64(2*j), 1))
		c := new(big.Rat).Mul(base, bin)
		if c.Sign() == 0 {
			continue
		}
		if p.Cmp(big.NewRat(-1, 1)) == 0 {
			// ∫ t^{-1} dt = log(t)
			terms = append(terms, renderCoeffTimes(c, "log("+subFn+"("+argStr+"))"))
			continue
		}
		q := new(big.Rat).Add(p, big.NewRat(1, 1)) // ∫ t^p dt = t^{p+1}/(p+1)
		c.Quo(c, q)
		terms = append(terms, renderTrigPowerTerm(c, subFn, argStr, q))
	}
	out := joinSignedTerms(filterEmptyStrings(terms))
	if strings.TrimSpace(out) == "" {
		return "", false
	}
	return out, true
}

// accumulateTrigMonomial walks a product/quotient of circular-trig powers (and numeric constants),
// accumulating the net sine exponent m and cosine exponent n over a single shared affine argument.
// expSign is +1 in a numerator and -1 in a denominator (so a denominator factor contributes a
// negated exponent / a reciprocal coefficient). Returns false if any factor is not a circular-trig
// power of the shared argument or a numeric constant.
func accumulateTrigMonomial(e ast.Expr, expSign *big.Rat, variable string, coeff, m, n *big.Rat, argStr *string, sawTrig *bool) bool {
	switch node := e.(type) {
	case *ast.UnaryExpr:
		switch node.Op {
		case ast.UnaryMinus:
			coeff.Neg(coeff)
			return accumulateTrigMonomial(node.Expr, expSign, variable, coeff, m, n, argStr, sawTrig)
		case ast.UnaryPlus:
			return accumulateTrigMonomial(node.Expr, expSign, variable, coeff, m, n, argStr, sawTrig)
		}
		return false
	case *ast.BinaryExpr:
		switch node.Op {
		case ast.BinaryMul:
			return accumulateTrigMonomial(node.Left, expSign, variable, coeff, m, n, argStr, sawTrig) &&
				accumulateTrigMonomial(node.Right, expSign, variable, coeff, m, n, argStr, sawTrig)
		case ast.BinaryDiv:
			neg := new(big.Rat).Neg(expSign)
			return accumulateTrigMonomial(node.Left, expSign, variable, coeff, m, n, argStr, sawTrig) &&
				accumulateTrigMonomial(node.Right, neg, variable, coeff, m, n, argStr, sawTrig)
		}
	}
	if fn, arg, e2, ok := matchTrigRationalPower(e); ok {
		as := strings.TrimSpace(stripOuterParens(formatExpr(arg)))
		if as == "" {
			return false
		}
		if *argStr == "" {
			*argStr = as
		} else if *argStr != as {
			return false // mixed arguments: not a single-argument trig monomial
		}
		eff := new(big.Rat).Mul(e2, expSign)
		switch fn {
		case "sin":
			m.Add(m, eff)
		case "cos":
			n.Add(n, eff)
		case "tan":
			m.Add(m, eff)
			n.Sub(n, eff)
		case "cot":
			m.Sub(m, eff)
			n.Add(n, eff)
		case "sec":
			n.Sub(n, eff)
		case "csc":
			m.Sub(m, eff)
		default:
			return false
		}
		*sawTrig = true
		return true
	}
	// A numeric constant factor (free of the variable): fold into the coefficient.
	if val, ok := extractNumericConstant(e); ok && val != nil {
		if expSign.Sign() > 0 {
			coeff.Mul(coeff, val)
		} else {
			if val.Sign() == 0 {
				return false
			}
			coeff.Quo(coeff, val)
		}
		return true
	}
	return false
}

// matchTrigRationalPower matches a single circular-trig factor raised to a rational power:
// fn(arg) or fn(arg)^r with fn ∈ {sin,cos,tan,cot,sec,csc} and r a rational literal.
func matchTrigRationalPower(expr ast.Expr) (fn string, arg ast.Expr, exp *big.Rat, ok bool) {
	isTrig := func(name string) bool {
		switch name {
		case "sin", "cos", "tan", "cot", "sec", "csc":
			return true
		}
		return false
	}
	if call, isCall := expr.(*ast.CallExpr); isCall && call != nil && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if isTrig(name) {
			return name, call.Args[0], big.NewRat(1, 1), true
		}
		// sqrt(trig(arg)) = trig(arg)^(1/2); cbrt(trig(arg)) = trig(arg)^(1/3).
		if name == "sqrt" || name == "cbrt" {
			if inner, isInner := call.Args[0].(*ast.CallExpr); isInner && inner != nil && inner.Callee != nil && len(inner.Args) == 1 {
				innerName := strings.ToLower(strings.TrimSpace(inner.Callee.Name))
				if isTrig(innerName) {
					if name == "sqrt" {
						return innerName, inner.Args[0], big.NewRat(1, 2), true
					}
					return innerName, inner.Args[0], big.NewRat(1, 3), true
				}
			}
		}
		return "", nil, nil, false
	}
	pow, isPow := expr.(*ast.BinaryExpr)
	if !isPow || pow == nil || pow.Op != ast.BinaryPow {
		return "", nil, nil, false
	}
	call, isCall := pow.Left.(*ast.CallExpr)
	if !isCall || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if !isTrig(name) {
		return "", nil, nil, false
	}
	r, okR := extractSimpleRationalLiteral(pow.Right)
	if !okR || r == nil {
		return "", nil, nil, false
	}
	return name, call.Args[0], r, true
}

// oddPositiveInteger reports whether r is a positive odd integer and returns its int value.
func oddPositiveInteger(r *big.Rat) (int, bool) {
	if r == nil || !r.IsInt() || r.Sign() <= 0 {
		return 0, false
	}
	num := r.Num()
	if !num.IsInt64() {
		return 0, false
	}
	v := num.Int64()
	if v%2 == 0 || v > 64 {
		return 0, false
	}
	return int(v), true
}

// renderTrigPowerTerm renders c · fn(arg)^q, using the reciprocal function for a negative exponent
// (cos^{-q} → sec^q, sin^{-q} → csc^q) so the output stays in standard form.
func renderTrigPowerTerm(c *big.Rat, fn, argStr string, q *big.Rat) string {
	if c == nil || c.Sign() == 0 {
		return ""
	}
	if q.Sign() == 0 {
		return renderCoeffTimes(c, "1")
	}
	useFn := fn
	e := new(big.Rat).Set(q)
	if e.Sign() < 0 {
		e.Neg(e)
		switch fn {
		case "cos":
			useFn = "sec"
		case "sin":
			useFn = "csc"
		}
	}
	base := useFn + "(" + argStr + ")"
	var factor string
	if e.Cmp(big.NewRat(1, 1)) == 0 {
		factor = base
	} else if e.IsInt() {
		factor = base + "^" + e.Num().String()
	} else {
		factor = base + "^(" + e.RatString() + ")"
	}
	return renderCoeffTimes(c, factor)
}

// renderCoeffTimes renders c·factor with tidy signs for c = ±1.
func renderCoeffTimes(c *big.Rat, factor string) string {
	switch {
	case c.Cmp(big.NewRat(1, 1)) == 0:
		return factor
	case c.Cmp(big.NewRat(-1, 1)) == 0:
		return "-" + factor
	}
	cs := c.RatString()
	if c.IsInt() {
		return cs + "*" + factor
	}
	return "(" + cs + ")*" + factor
}
