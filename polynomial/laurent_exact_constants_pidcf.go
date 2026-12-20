package polynomial

// Exact constants for the Laurent commands (Ferratica-pidcf, Ferratica-utlly).
//
// residue, pole_order, singularity_type and series decide "is this coefficient 0 at the point"
// on elements of the field the builder makes for the constants of the request. That field is the
// true field of constants only when its generators are independent. This file
//
//   - writes the constants whose value is known exactly in radicals (sin, cos and exp at multiples
//     of pi/12, square roots of rationals), so that i, sqrt(2), exp(2*pi*i/3) and cos(pi/2) meet
//     in one multiquadratic field Q(i, sqrt(2), sqrt(3), ...), and
//   - certifies that a reduced, formally nonzero element is a nonzero NUMBER, or reports that it
//     cannot (laurentCertifiedNonzero). An uncertified element makes the caller decline.
//
// Nothing here uses a floating-point value.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// piLinear is the exact constant a + b*pi + c*i + d*i*pi with rational a, b, c, d.
type piLinear struct{ a, b, c, d *big.Rat }

func newPiLinear() piLinear {
	return piLinear{new(big.Rat), new(big.Rat), new(big.Rat), new(big.Rat)}
}

func (p piLinear) hasPi() bool { return p.b.Sign() != 0 || p.d.Sign() != 0 }

func (p piLinear) add(q piLinear, sign int64) piLinear {
	s := big.NewRat(sign, 1)
	term := func(x, y *big.Rat) *big.Rat { return new(big.Rat).Add(x, new(big.Rat).Mul(s, y)) }
	return piLinear{term(p.a, q.a), term(p.b, q.b), term(p.c, q.c), term(p.d, q.d)}
}

// mul multiplies p by q when one of them is free of pi (the product stays linear in pi).
func (p piLinear) mul(q piLinear) (piLinear, bool) {
	if p.hasPi() && q.hasPi() {
		return piLinear{}, false
	}
	if p.hasPi() {
		p, q = q, p
	}
	prod := func(x, y *big.Rat) *big.Rat { return new(big.Rat).Mul(x, y) }
	return piLinear{
		a: new(big.Rat).Sub(prod(p.a, q.a), prod(p.c, q.c)),
		b: new(big.Rat).Sub(prod(p.a, q.b), prod(p.c, q.d)),
		c: new(big.Rat).Add(prod(p.a, q.c), prod(p.c, q.a)),
		d: new(big.Rat).Add(prod(p.a, q.d), prod(p.c, q.b)),
	}, true
}

// inverse is 1/p for a nonzero Gaussian rational p.
func (p piLinear) inverse() (piLinear, bool) {
	if p.hasPi() {
		return piLinear{}, false
	}
	norm := new(big.Rat).Add(new(big.Rat).Mul(p.a, p.a), new(big.Rat).Mul(p.c, p.c))
	if norm.Sign() == 0 {
		return piLinear{}, false
	}
	out := newPiLinear()
	out.a.Quo(p.a, norm)
	out.c.Quo(new(big.Rat).Neg(p.c), norm)
	return out, true
}

const piLinearMaxPower = 64

// evalPiLinear reads a constant expression as a + b*pi + c*i + d*i*pi. It fails on anything else
// (another symbol, a function call, pi^2).
func evalPiLinear(expr ast.Expr) (piLinear, bool) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return piLinear{}, false
		}
		out := newPiLinear()
		out.a.Set(n.Value)
		return out, true
	case *ast.ComplexLiteral:
		// The parser reads 2*i as a complex literal. Only integer parts are exact.
		if n == nil || n.Real == nil || n.Imag == nil || !n.Real.IsInt() || !n.Imag.IsInt() {
			return piLinear{}, false
		}
		out := newPiLinear()
		n.Real.Rat(out.a)
		n.Imag.Rat(out.c)
		return out, true
	case *ast.Symbol:
		return evalPiLinearSymbol(n)
	case *ast.UnaryExpr:
		if n == nil {
			return piLinear{}, false
		}
		inner, ok := evalPiLinear(n.Expr)
		if !ok {
			return piLinear{}, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return inner, true
		case ast.UnaryMinus:
			return newPiLinear().add(inner, -1), true
		}
	case *ast.BinaryExpr:
		return evalPiLinearBinary(n)
	}
	return piLinear{}, false
}

func evalPiLinearSymbol(n *ast.Symbol) (piLinear, bool) {
	if n == nil {
		return piLinear{}, false
	}
	out := newPiLinear()
	switch n.Name {
	case "pi", "π":
		out.b.SetInt64(1)
	case "i", "I":
		out.c.SetInt64(1)
	default:
		return piLinear{}, false
	}
	return out, true
}

func evalPiLinearBinary(n *ast.BinaryExpr) (piLinear, bool) {
	if n == nil {
		return piLinear{}, false
	}
	left, ok := evalPiLinear(n.Left)
	if !ok {
		return piLinear{}, false
	}
	if n.Op == ast.BinaryPow {
		exponent, ok := evalNumericRationalConstant(n.Right)
		if !ok || !exponent.IsInt() || !exponent.Num().IsInt64() {
			return piLinear{}, false
		}
		return left.power(exponent.Num().Int64())
	}
	right, ok := evalPiLinear(n.Right)
	if !ok {
		return piLinear{}, false
	}
	switch n.Op {
	case ast.BinaryAdd:
		return left.add(right, 1), true
	case ast.BinarySub:
		return left.add(right, -1), true
	case ast.BinaryMul:
		return left.mul(right)
	case ast.BinaryDiv:
		inv, ok := right.inverse()
		if !ok {
			return piLinear{}, false
		}
		return left.mul(inv)
	}
	return piLinear{}, false
}

func (p piLinear) power(k int64) (piLinear, bool) {
	if k < 0 {
		inv, ok := p.inverse()
		if !ok {
			return piLinear{}, false
		}
		p, k = inv, -k
	}
	if k > piLinearMaxPower {
		return piLinear{}, false
	}
	out := newPiLinear()
	out.a.SetInt64(1)
	for ; k > 0; k-- {
		var ok bool
		if out, ok = out.mul(p); !ok {
			return piLinear{}, false
		}
	}
	return out, true
}

func pidcfRat(num, den int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(num, den)) }

func pidcfSqrt(n int64) ast.Expr { return ast.NewCall("sqrt", pidcfRat(n, 1)) }

// cosTwelfthFirstQuadrant is cos(k*pi/12) for k = 0..6: 1, (sqrt(6)+sqrt(2))/4, sqrt(3)/2,
// sqrt(2)/2, 1/2, (sqrt(6)-sqrt(2))/4, 0. These are the angles whose cosine lies in a
// multiquadratic field: exp(2*pi*i/N) does for exactly the N dividing 24.
func cosTwelfthFirstQuadrant(k int64) ast.Expr {
	quarter := func(e ast.Expr) ast.Expr { return ast.NewDiv(e, pidcfRat(4, 1)) }
	half := func(e ast.Expr) ast.Expr { return ast.NewDiv(e, pidcfRat(2, 1)) }
	switch k {
	case 0:
		return pidcfRat(1, 1)
	case 1:
		return quarter(ast.NewAdd(pidcfSqrt(6), pidcfSqrt(2)))
	case 2:
		return half(pidcfSqrt(3))
	case 3:
		return half(pidcfSqrt(2))
	case 4:
		return pidcfRat(1, 2)
	case 5:
		return quarter(ast.NewSub(pidcfSqrt(6), pidcfSqrt(2)))
	}
	return pidcfRat(0, 1)
}

// exactCosPiMultiple is cos(r*pi) in radicals when 12*r is an integer.
func exactCosPiMultiple(r *big.Rat) (ast.Expr, bool) {
	twelve := new(big.Rat).Mul(r, big.NewRat(12, 1))
	if !twelve.IsInt() {
		return nil, false
	}
	k := new(big.Int).Mod(twelve.Num(), big.NewInt(24)).Int64() // 0..23
	if k > 12 {
		k = 24 - k // cos(2*pi - t) = cos(t)
	}
	if k > 6 {
		// cos(pi - t) = -cos(t)
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cosTwelfthFirstQuadrant(12 - k)}, true
	}
	return cosTwelfthFirstQuadrant(k), true
}

// exactSinPiMultiple is sin(r*pi) = cos((r - 1/2)*pi).
func exactSinPiMultiple(r *big.Rat) (ast.Expr, bool) {
	return exactCosPiMultiple(new(big.Rat).Sub(r, big.NewRat(1, 2)))
}

func isZeroLiteralAST(e ast.Expr) bool {
	r, ok := evalNumericRationalConstant(e)
	return ok && r.Sign() == 0
}

// exactTrigAtPiMultiple is name(r*pi) in radicals, for the six circular functions, when 12*r is an
// integer and r*pi is not a pole of the function.
func exactTrigAtPiMultiple(name string, r *big.Rat) (ast.Expr, bool) {
	sinValue, okSin := exactSinPiMultiple(r)
	cosValue, okCos := exactCosPiMultiple(r)
	if !okSin || !okCos {
		return nil, false
	}
	one := pidcfRat(1, 1)
	var num, den ast.Expr
	switch name {
	case "sin":
		return sinValue, true
	case "cos":
		return cosValue, true
	case "tan":
		num, den = sinValue, cosValue
	case "cot":
		num, den = cosValue, sinValue
	case "sec":
		num, den = one, cosValue
	case "csc":
		num, den = one, sinValue
	default:
		return nil, false
	}
	if isZeroLiteralAST(den) {
		return nil, false
	}
	return ast.NewDiv(num, den), true
}

// exactUnitExponential is exp(i*d*pi) = cos(d*pi) + i*sin(d*pi) in radicals when 12*d is an integer.
func exactUnitExponential(d *big.Rat) (ast.Expr, bool) {
	cosValue, okCos := exactCosPiMultiple(d)
	sinValue, okSin := exactSinPiMultiple(d)
	if !okCos || !okSin {
		return nil, false
	}
	if isZeroLiteralAST(sinValue) {
		return cosValue, true
	}
	imag := ast.NewMul(ast.NewVariable("i"), sinValue)
	if isZeroLiteralAST(cosValue) {
		return imag, true
	}
	return ast.NewAdd(cosValue, imag), true
}

// squarefreeTrialLimit bounds the trial division of squarefreeSplit. An integer whose cofactor
// after the division is at most squarefreeTrialLimit^2 is completely factored.
const squarefreeTrialLimit = 1000000

// squarefreeSplit writes the positive integer n as s^2*m with m squarefree, and lists the primes of
// m. It fails when n is too large to factor by trial division.
func squarefreeSplit(n *big.Int) (s *big.Int, primes []*big.Int, ok bool) {
	if n == nil || n.Sign() <= 0 {
		return nil, nil, false
	}
	rest := new(big.Int).Set(n)
	s = big.NewInt(1)
	p := big.NewInt(2)
	limit := big.NewInt(squarefreeTrialLimit)
	q, r := new(big.Int), new(big.Int)
	for p.Cmp(limit) <= 0 && new(big.Int).Mul(p, p).Cmp(rest) <= 0 {
		count := 0
		for q.QuoRem(rest, p, r); r.Sign() == 0; q.QuoRem(rest, p, r) {
			rest.Set(q)
			count++
		}
		for j := 0; j < count/2; j++ {
			s.Mul(s, p)
		}
		if count%2 == 1 {
			primes = append(primes, new(big.Int).Set(p))
		}
		p.Add(p, big.NewInt(1))
	}
	if rest.Cmp(big.NewInt(1)) == 0 {
		return s, primes, true
	}
	if new(big.Int).Mul(p, p).Cmp(rest) <= 0 {
		return nil, nil, false // the cofactor is not known to be prime
	}
	return s, append(primes, rest), true
}

// exactSqrtOfRational writes the principal sqrt(q) as c*sqrt(m) or c*i*sqrt(m) with m a squarefree
// integer > 1, or without the radical when q is plus or minus a square.
func exactSqrtOfRational(q *big.Rat) (ast.Expr, bool) {
	if q.Sign() == 0 {
		return pidcfRat(0, 1), true
	}
	// sqrt(a/b) = sqrt(a*b)/b for b > 0.
	product := new(big.Int).Mul(new(big.Int).Abs(q.Num()), q.Denom())
	s, primes, ok := squarefreeSplit(product)
	if !ok {
		return nil, false
	}
	m := big.NewInt(1)
	for _, p := range primes {
		m.Mul(m, p)
	}
	var out ast.Expr = ast.NewNumberLiteral(new(big.Rat).SetFrac(s, q.Denom()))
	if q.Sign() < 0 {
		out = ast.NewMul(out, ast.NewVariable("i"))
	}
	if m.Cmp(big.NewInt(1)) != 0 {
		out = ast.NewMul(out, ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).SetInt(m))))
	}
	return out, true
}

// laurentFoldExactConstants rewrites, bottom-up, the constant calls whose value is known exactly:
// the circular functions at multiples of pi/12 (away from their poles), exp at i times such a
// multiple, and the square root of a rational. Every rewrite is an identity of principal values.
func laurentFoldExactConstants(expr ast.Expr) ast.Expr {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: laurentFoldExactConstants(n.Expr)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		return &ast.BinaryExpr{Op: n.Op, Left: laurentFoldExactConstants(n.Left), Right: laurentFoldExactConstants(n.Right)}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = laurentFoldExactConstants(arg)
		}
		if len(args) == 1 {
			if value, ok := exactConstantCallValue(strings.ToLower(strings.TrimSpace(n.Callee.Name)), args[0]); ok {
				return value
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return expr
}

func exactConstantCallValue(name string, arg ast.Expr) (ast.Expr, bool) {
	switch name {
	case "sqrt":
		if q, ok := evalNumericRationalConstant(arg); ok {
			return exactSqrtOfRational(q)
		}
		return nil, false
	case "sin", "cos", "tan", "cot", "sec", "csc":
		lin, ok := evalPiLinear(arg)
		if !ok || lin.a.Sign() != 0 || lin.c.Sign() != 0 || lin.d.Sign() != 0 {
			return nil, false
		}
		return exactTrigAtPiMultiple(name, lin.b)
	case "exp":
		lin, ok := evalPiLinear(arg)
		if !ok || lin.d.Sign() == 0 {
			return nil, false
		}
		unit, ok := exactUnitExponential(lin.d)
		if !ok {
			return nil, false
		}
		rest := piLinear{a: lin.a, b: lin.b, c: lin.c, d: new(big.Rat)}
		if rest.a.Sign() == 0 && rest.b.Sign() == 0 && rest.c.Sign() == 0 {
			return unit, true
		}
		return ast.NewMul(unit, ast.NewCall("exp", rest.toAST())), true
	}
	return nil, false
}

// toAST writes a + b*pi + c*i + d*i*pi.
func (p piLinear) toAST() ast.Expr {
	var out ast.Expr
	add := func(coeff *big.Rat, unit ast.Expr) {
		if coeff.Sign() == 0 {
			return
		}
		var term ast.Expr = ast.NewNumberLiteral(new(big.Rat).Set(coeff))
		if unit != nil {
			term = ast.NewMul(term, unit)
		}
		if out == nil {
			out = term
			return
		}
		out = ast.NewAdd(out, term)
	}
	add(p.a, nil)
	add(p.b, ast.NewVariable("pi"))
	add(p.c, ast.NewVariable("i"))
	add(p.d, ast.NewMul(ast.NewVariable("i"), ast.NewVariable("pi")))
	if out == nil {
		return pidcfRat(0, 1)
	}
	return out
}
