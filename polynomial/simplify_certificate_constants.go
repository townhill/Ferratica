package polynomial

import (
	"errors"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// Algebraic constants, constant logarithms and constant inverse functions in the simplify certificate.
//
// The kernels of simplifyCertifier are independent indeterminates, which constants are not: sqrt(2)*sqrt(3) = sqrt(6) and
// log(6) = log(2) + log(3). For them the certificate has exact relations instead.
//
//   - All algebraic constants are elements of one number field K = Q(g) (constant_field.go), written as polynomials in the single
//     generator g with the relation min(g) = 0. Which roots are meant, on principal branches, is decided there with balls. i is
//     an element of K, or K is real and i a root of z^2 + 1 over it, so the constants form a field in both cases, and a
//     constant is 0 exactly when its coefficients are.
//   - A constant logarithm V = log(w), w algebraic, is a new kernel only when no relation n*V + sum n_j*V_j = m*i*pi with integers
//     holds between it and the constant logarithms before it. A relation is a guess of the lattice reduction (LLL) until it is
//     proved: w^n * prod w_j^(n_j) = (-1)^m exactly in the field, so that the difference of both sides is a multiple of 2*pi*i,
//     and a ball for the difference that lies inside the unit disc, so that the multiple is 0. That is the branch correction
//     2*pi*i*K of Corless and Jeffrey (1996, p. 30), computed. Positive rational numbers are split into primes first.
//   - 2*i*arctan(t) = log((1 + i*t)/(1 - i*t)) for real t, i*arcsin(t) = log(i*t + sqrt(1 - t^2)) for -1 <= t <= 1,
//     arcsinh(t) = log(t + sqrt(t^2 + 1)) for real t, arccosh(t) = log(t + sqrt(t^2 - 1)) for t >= 1 and
//     2*arctanh(t) = log((1 + t)/(1 - t)) for -1 < t < 1, all of them on principal branches (NIST Handbook 4.23(iv), 4.37(iv)).
//
// When no relation is found a kernel stays independent. The certificate is then incomplete, not wrong.

// constantFieldName is the generator of K. No identifier of the input has this form.
const constantFieldName = "⟨g⟩"

// constantLog is a kernel for a constant V with exp(V) = w. The kernel is V/unit.
type constantLog struct {
	w      *spFraction
	unit   *spFraction
	kernel *spFraction
	value  func(c ball.Ctx) ball.Complex // V
	prime  bool                          // w is a prime number
}

const (
	constantLogMaxBasis = 7
	// constantLogMaxPower bounds the exponents of a relation that is checked exactly.
	constantLogMaxPower = 2000
)

// holdsInverseConstant reports a logarithm or an inverse function of a constant in e.
func holdsInverseConstant(constants *algebraicConstants, e ast.Expr) bool {
	found := false
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if ast.IsRootNumber(n) {
				return
			}
			if n.Callee != nil && len(n.Args) == 1 && constantInverses[certificateName(n)] && constants.is[n.Args[0]] {
				found = true
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// constantInverses are the functions whose values at algebraic numbers are logarithms of algebraic numbers.
var constantInverses = map[string]bool{
	"log": true, "arctan": true, "arcsin": true, "arccos": true, "arcsinh": true, "arccosh": true, "arctanh": true,
}

// inverseRadicand is the number under the square root of the logarithm of an inverse function, 0 for none.
func inverseRadicand(name string, k *constantField, t []*big.Rat) []*big.Rat {
	square := k.mul(t, t)
	switch name {
	case "arcsin", "arccos":
		return k.sub(dsRPInt(1), square)
	case "arcsinh":
		return dsRPTrim(dsRPAdd(square, dsRPInt(1)))
	case "arccosh":
		return k.sub(square, dsRPInt(1))
	}
	return nil
}

func inverseRootKey(name string, arg ast.Expr) string {
	if name == "arccos" {
		name = "arcsin"
	}
	return name + " root of " + ast.Format(arg)
}

// adjoinInverseRoots brings the square roots for the inverse functions of real algebraic constants into the field. A root that does
// not fit is left out, and the function stays a kernel of its own.
func (k *constantField) adjoinInverseRoots(constants *algebraicConstants, e ast.Expr) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		k.adjoinInverseRoots(constants, n.Expr)
	case *ast.BinaryExpr:
		k.adjoinInverseRoots(constants, n.Left)
		k.adjoinInverseRoots(constants, n.Right)
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			return
		}
		for _, a := range n.Args {
			k.adjoinInverseRoots(constants, a)
		}
		name := certificateName(n)
		if len(n.Args) != 1 || !constants.is[n.Args[0]] || inverseRadicand(name, k, dsRPInt(2)) == nil {
			return
		}
		key := inverseRootKey(name, n.Args[0])
		if _, known := k.values[key]; known {
			return
		}
		t, err := k.eval(n.Args[0])
		if err != nil {
			return
		}
		u := inverseRadicand(name, k, t)
		inside := len(u) == 0
		if !inside && ballDecide(func(c ball.Ctx) {
			v := k.branchValue(c, u)
			sign, known := v.Re.Sign()
			if !known {
				ball.Fail(ball.Precision, "the sign of a radicand is not decided")
			}
			inside = v.IsReal() && sign > 0 && k.branchValue(c, t).IsReal()
		}) != nil {
			return
		}
		if !inside {
			return
		}
		if root, err := k.adjoinPrincipalRoot(u, 2); err == nil {
			k.values[key] = root
		}
	}
}

// ---- the field in the ring of the certificate ----

// withField lets the certifier write constants in the field.
func (c *simplifyCertifier) withField(k *constantField, constants *algebraicConstants) error {
	gi, err := c.g.intern(constantFieldName, false, true)
	if err != nil {
		return err
	}
	c.field, c.fieldGen, c.constants, c.logKnown = k, gi, constants, map[string]*spFraction{}
	return nil
}

// element is an element of the field as a polynomial in the generator.
func (c *simplifyCertifier) element(a []*big.Rat) *spFraction {
	terms := map[string]*big.Rat{}
	for i, q := range a {
		if q.Sign() == 0 {
			continue
		}
		key := ""
		if i > 0 {
			key = spKey([]int{c.fieldGen}, []int{i})
		}
		terms[key] = q
	}
	return &spFraction{spFromRatTerms(terms), simplifyOne()}
}

// imaginary is i: an element of the field, or a generator of its own.
func (c *simplifyCertifier) imaginary() (*spFraction, error) {
	if c.field != nil {
		if v, ok := c.field.values["i"]; ok {
			return c.element(v), nil
		}
	}
	gi, err := c.g.intern("i", false, true)
	if err != nil {
		return nil, err
	}
	return &spFraction{spGen(gi), simplifyOne()}, nil
}

// complexConstant reads p as a + b*i with a, b in the field.
func (c *simplifyCertifier) complexConstant(p *spPoly) (a, b []*big.Rat, ok bool) {
	gi, hasUnit := c.g.index["i"]
	put := func(v []*big.Rat, at int, q *big.Rat) []*big.Rat {
		return dsRPTrim(dsRPAdd(v, dsRPMonomial(q, at)))
	}
	for key, n := range p.terms {
		idx, exp := spKeyPairs(key)
		power, unit := 0, false
		for j, g := range idx {
			switch {
			case g == c.fieldGen && c.field != nil:
				power = exp[j]
			case hasUnit && g == gi && exp[j] == 1:
				unit = true
			default:
				return nil, nil, false
			}
		}
		q := new(big.Rat).SetFrac(n, p.den)
		if unit {
			b = put(b, power, q)
		} else {
			a = put(a, power, q)
		}
	}
	return dsRPRem(a, c.field.min), dsRPRem(b, c.field.min), true
}

// constant reads a fraction that is a number of the field, or of the field with i.
func (c *simplifyCertifier) constant(f *spFraction) (a, b []*big.Rat, ok bool) {
	if c.field == nil {
		return nil, nil, false
	}
	f = c.fold(f)
	if len(f.den.terms) != 1 || f.den.terms[""] == nil {
		return nil, nil, false
	}
	a, b, ok = c.complexConstant(f.num)
	if !ok {
		return nil, nil, false
	}
	scale := new(big.Rat).SetFrac(f.den.den, f.den.terms[""])
	return dsRPMul(a, []*big.Rat{scale}), dsRPMul(b, []*big.Rat{scale}), true
}

func (c *simplifyCertifier) complexElement(a, b []*big.Rat) (*spFraction, error) {
	if len(b) == 0 {
		return c.element(a), nil
	}
	unit, err := c.imaginary()
	if err != nil {
		return nil, err
	}
	im, err := c.mul(c.element(b), unit)
	if err != nil {
		return nil, err
	}
	return c.add(c.element(a), im, 1)
}

// reduceField writes the powers of the generator below its degree.
func (c *simplifyCertifier) reduceField(p *spPoly) *spPoly {
	n := c.field.degree()
	high := false
	for key := range p.terms {
		idx, exp := spKeyPairs(key)
		for j, g := range idx {
			high = high || g == c.fieldGen && exp[j] >= n
		}
	}
	if !high {
		return p
	}
	coefficients, _ := spCoefficientsIn(p, c.fieldGen)
	out := spZero()
	for e, coefficient := range coefficients {
		if e < n {
			power, err := spGen(c.fieldGen).pow(e)
			if err == nil {
				power, err = power.mul(coefficient)
			}
			if err != nil {
				return p
			}
			out = out.add(power, 1)
			continue
		}
		power, err := c.element(dsRPRem(dsRPMonomial(big.NewRat(1, 1), e), c.field.min)).num.mul(coefficient)
		if err != nil {
			return p
		}
		out = out.add(power, 1)
	}
	out.normalize()
	return out
}

// foldField reduces a fraction and divides by a denominator that is a number other than 0.
func (c *simplifyCertifier) foldField(f *spFraction) *spFraction {
	f = &spFraction{c.reduceField(f.num), c.reduceField(f.den)}
	if len(f.den.terms) == 1 && f.den.terms[""] != nil {
		return f
	}
	a, b, ok := c.complexConstant(f.den)
	if !ok {
		return f
	}
	k := c.field
	norm := dsRPTrim(dsRPAdd(k.mul(a, a), k.mul(b, b)))
	inverse, err := k.inverse(norm)
	if err != nil {
		return f // 0, which denominatorNotZero reports
	}
	times, err := c.complexNumerator(k.mul(a, inverse), dsRPNeg(k.mul(b, inverse)))
	if err != nil {
		return f
	}
	num, err := f.num.mul(times)
	if err != nil {
		return f
	}
	if gi, ok := c.g.index["i"]; ok {
		num = num.reduceImaginaryUnit(gi)
	}
	num = c.reduceField(num)
	num.normalize()
	return &spFraction{num, simplifyOne()}
}

func (c *simplifyCertifier) complexNumerator(a, b []*big.Rat) (*spPoly, error) {
	out := c.element(a).num
	if len(b) == 0 {
		return out, nil
	}
	gi, ok := c.g.index["i"]
	if !ok {
		return nil, errSimplifyNoCertificate
	}
	im, err := c.element(b).num.mul(spGen(gi))
	if err != nil {
		return nil, err
	}
	return out.add(im, 1), nil
}

// constantLeaf writes the irrational numbers of the expression in the field. ok is false for any other expression.
func (c *simplifyCertifier) constantLeaf(e ast.Expr) (f *spFraction, ok bool, err error) {
	if c.field == nil {
		return nil, false, nil
	}
	number := func(v []*big.Rat, err error) (*spFraction, bool, error) {
		if err != nil {
			return nil, true, errSimplifyNoCertificate
		}
		return c.element(v), true, nil
	}
	if s, isSymbol := e.(*ast.Symbol); isSymbol {
		if !isUnitName(s.Name) {
			return nil, false, nil
		}
		f, err = c.imaginary()
		return f, true, err
	}
	if literal, isComplex := e.(*ast.ComplexLiteral); isComplex {
		z, _, isNumber := evalGaussianConstant(literal)
		if !isNumber {
			return nil, true, errSimplifyNoCertificate
		}
		f, err = c.complexElement(dsRPTrim([]*big.Rat{z.re}), dsRPTrim([]*big.Rat{z.im}))
		return f, true, err
	}
	if _, _, isCircular := circularConstant(e); isCircular {
		return number(c.field.eval(e))
	}
	if r, isTurn := rootOfUnity(e); isTurn {
		f, err = c.unitCircle(r)
		return f, true, err
	}
	if ast.IsRootNumber(e) {
		return number(c.field.eval(e))
	}
	if _, _, _, isRoot := constantRoot(e); isRoot && c.constants.is[e] {
		return number(c.field.eval(e))
	}
	return nil, false, nil
}

// unitCircle is exp(i*r*pi) = cos(r*pi) + i*sin(r*pi).
func (c *simplifyCertifier) unitCircle(r *big.Rat) (*spFraction, error) {
	co, err := c.field.cosine(r)
	if err != nil {
		return nil, errSimplifyNoCertificate
	}
	si, err := c.field.sine(r)
	if err != nil {
		return nil, errSimplifyNoCertificate
	}
	return c.complexElement(co, si)
}

// takeTurn splits exp(arg) into exp(i*r*pi), a number of the field, and the exponential of the rest.
func (c *simplifyCertifier) takeTurn(arg *spFraction) (rest, turn *spFraction, err error) {
	one := c.rational(big.NewRat(1, 1))
	gpi, ok := c.g.index["pi"]
	if c.field == nil || !ok || len(arg.den.terms) != 1 || arg.den.terms[""] == nil {
		return arg, one, nil
	}
	coefficients, _ := spCoefficientsIn(arg.num, gpi)
	linear := coefficients[1]
	if linear == nil {
		return arg, one, nil
	}
	numbers := &spPoly{terms: map[string]*big.Int{}, den: linear.den}
	unitGen, hasUnit := c.g.index["i"]
	for key, n := range linear.terms {
		idx, _ := spKeyPairs(key)
		if !slices.ContainsFunc(idx, func(g int) bool { return g != c.fieldGen && !(hasUnit && g == unitGen) }) {
			numbers.terms[key] = n
		}
	}
	a, b, ok := c.complexConstant(numbers)
	if !ok {
		return arg, one, nil
	}
	if unit, inField := c.field.values["i"]; inField {
		// a = r*i
		inverse, err := c.field.inverse(unit)
		if err != nil {
			return nil, nil, errSimplifyNoCertificate
		}
		b = c.field.mul(a, inverse)
	}
	if len(b) != 1 {
		return arg, one, nil
	}
	r := new(big.Rat).Mul(b[0], new(big.Rat).SetFrac(arg.den.den, arg.den.terms[""]))
	if turn, err = c.unitCircle(r); err != nil {
		return nil, nil, err
	}
	angle, err := c.imaginary()
	if err != nil {
		return nil, nil, err
	}
	if angle, err = c.mul(angle, &spFraction{spGen(gpi), simplifyOne()}); err != nil {
		return nil, nil, err
	}
	if angle, err = c.mul(angle, c.rational(r)); err != nil {
		return nil, nil, err
	}
	rest, err = c.add(arg, angle, -1)
	return rest, turn, err
}

// ---- constant logarithms ----

// constantBall encloses a number of the field with i. A real number has the imaginary part 0 exactly.
func (c *simplifyCertifier) constantBall(ctx ball.Ctx, a, b []*big.Rat) ball.Complex {
	if _, inField := c.field.values["i"]; inField {
		return c.field.branchValue(ctx, a)
	}
	re, im := c.field.value(ctx, a), c.field.value(ctx, b) // both real
	return ball.Complex{Re: re.Re, Im: im.Re}
}

// inverseConstant is the value of a logarithm or an inverse function of a constant. ok is false when the argument is no constant, or
// one where the function has no logarithm in the field.
func (c *simplifyCertifier) inverseConstant(name string, argument ast.Expr, u *spFraction) (f *spFraction, ok bool, err error) {
	if c.field == nil || !constantInverses[name] {
		return nil, false, nil
	}
	a, b, isConstant := c.constant(u)
	if !isConstant {
		return nil, false, nil
	}
	if name == "log" {
		if len(a) == 0 && len(b) == 0 {
			return nil, true, errSimplifyNoCertificate
		}
		f, err = c.constantLog(a, b)
		return f, true, err
	}
	// Reality and the interval of t.
	var real, belowOne, aboveOne bool
	if ballDecide(func(ctx ball.Ctx) {
		v := c.constantBall(ctx, a, b)
		real = v.IsReal()
		if !real {
			if v.Im.HasZero() {
				ball.Fail(ball.Precision, "whether a constant is real is not decided")
			}
			return
		}
		square := ctx.Sub(ctx.Mul(v, v), ball.FromInt(1))
		sign, known := square.Re.Sign()
		one := c.field.sub(c.field.mul(a, a), dsRPInt(1))
		if len(one) == 0 {
			sign, known = 0, true
		}
		if !known {
			ball.Fail(ball.Precision, "the size of a constant is not decided")
		}
		positive, _ := v.Re.Sign()
		belowOne, aboveOne = sign < 0 || sign == 0, sign >= 0 && positive > 0
	}) != nil || !real {
		return nil, false, nil
	}
	half := big.NewRat(1, 2)
	t := c.element(a)
	one := c.rational(big.NewRat(1, 1))
	quotient := func(factor *spFraction) (*spFraction, error) { // (1 + factor*t)/(1 - factor*t)
		x, err := c.mul(factor, t)
		if err != nil {
			return nil, err
		}
		num, err := c.add(one, x, 1)
		if err != nil {
			return nil, err
		}
		den, err := c.add(one, x, -1)
		if err != nil {
			return nil, err
		}
		if den, err = c.pow(den, -1); err != nil {
			return nil, err
		}
		return c.mul(num, den)
	}
	valueOf := func(g func(ball.Ctx, ball.Complex) ball.Complex, unit ball.Complex) func(ball.Ctx) ball.Complex {
		return func(ctx ball.Ctx) ball.Complex { return ctx.Mul(unit, g(ctx, c.constantBall(ctx, a, b))) }
	}
	text := c.text(t)
	switch name {
	case "arctan":
		unit, err := c.imaginary()
		if err != nil {
			return nil, true, err
		}
		w, err := quotient(unit)
		if err != nil {
			return nil, true, err
		}
		if unit, err = c.mul(unit, c.rational(big.NewRat(2, 1))); err != nil {
			return nil, true, err
		}
		twice := ball.I()
		twice.Im = ball.Int(2)
		f, err = c.logKernel("arctan("+text+")", w, unit, valueOf(ball.Ctx.Atan, twice), false)
		return f, true, err
	case "arcsin", "arccos":
		root, known := c.field.values[inverseRootKey(name, argument)]
		if !known || !belowOne {
			return nil, false, nil
		}
		unit, err := c.imaginary()
		if err != nil {
			return nil, true, err
		}
		w, err := c.mul(unit, t)
		if err == nil {
			w, err = c.add(w, c.element(root), 1)
		}
		if err == nil {
			f, err = c.logKernel("arcsin("+text+")", w, unit, valueOf(ball.Ctx.Asin, ball.I()), false)
		}
		if err == nil && name == "arccos" {
			f, err = c.quarterTurnMinus(f)
		}
		return f, true, err
	case "arctanh":
		if !belowOne || len(c.field.sub(c.field.mul(a, a), dsRPInt(1))) == 0 {
			return nil, false, nil
		}
		w, err := quotient(one)
		if err != nil {
			return nil, true, err
		}
		if f, err = c.constantLogOf(w); err == nil {
			f, err = c.mul(f, c.rational(half))
		}
		return f, true, err
	case "arcsinh", "arccosh":
		root, known := c.field.values[inverseRootKey(name, argument)]
		if !known || name == "arccosh" && !aboveOne {
			return nil, false, nil
		}
		f, err = c.constantLog(dsRPTrim(dsRPAdd(a, root)), nil)
		return f, true, err
	}
	return nil, false, nil
}

// quarterTurnMinus is pi/2 - f.
func (c *simplifyCertifier) quarterTurnMinus(f *spFraction) (*spFraction, error) {
	gpi, err := c.g.intern("pi", false, true)
	if err != nil {
		return nil, err
	}
	quarter := &spFraction{spGen(gpi), simplifyOne()}
	if quarter, err = c.mul(quarter, c.rational(big.NewRat(1, 2))); err != nil {
		return nil, err
	}
	return c.add(quarter, f, -1)
}

func (c *simplifyCertifier) constantLogOf(w *spFraction) (*spFraction, error) {
	a, b, ok := c.constant(w)
	if !ok {
		return nil, errSimplifyNoCertificate
	}
	return c.constantLog(a, b)
}

// constantLog is log(a + b*i).
func (c *simplifyCertifier) constantLog(a, b []*big.Rat) (*spFraction, error) {
	one := c.rational(big.NewRat(1, 1))
	if len(b) == 0 && len(a) == 1 && a[0].Sign() > 0 {
		out := &spFraction{spZero(), simplifyOne()}
		for i, n := range []*big.Int{a[0].Num(), a[0].Denom()} {
			if n.Cmp(big.NewInt(1)) == 0 {
				continue
			}
			if n.BitLen() > exactRootFactorBits {
				return nil, errSimplifyNoCertificate
			}
			factors, err := FactorIntMCA(n)
			if err != nil {
				return nil, errSimplifyNoCertificate
			}
			for _, p := range factors {
				prime := new(big.Rat).SetInt(p.Prime)
				value := func(ctx ball.Ctx) ball.Complex { return ctx.Log(ball.FromReal(ctx.Rat(prime))) }
				f, err := c.logKernel("log("+p.Prime.String()+")", c.rational(prime), one, value, true)
				if err == nil {
					f, err = c.mul(f, c.rational(big.NewRat(int64(p.Exp)*int64(1-2*i), 1)))
				}
				if err == nil {
					out, err = c.add(out, f, 1)
				}
				if err != nil {
					return nil, err
				}
			}
		}
		return out, nil
	}
	w, err := c.complexElement(a, b)
	if err != nil {
		return nil, err
	}
	value := func(ctx ball.Ctx) ball.Complex { return ctx.Log(c.constantBall(ctx, a, b)) }
	return c.logKernel("log("+c.text(w)+")", w, one, value, false)
}

// logKernel is V/unit for the constant V with exp(V) = w: a combination of the kernels there are and of i*pi, or a new kernel.
func (c *simplifyCertifier) logKernel(name string, w, unit *spFraction, value func(ball.Ctx) ball.Complex, prime bool) (*spFraction, error) {
	if known := c.logKnown[name]; known != nil {
		return known, nil
	}
	out, err := c.logRelation(w, value, prime)
	if err != nil {
		return nil, err
	}
	if out != nil {
		inverse, err := c.pow(unit, -1)
		if err != nil {
			return nil, err
		}
		if out, err = c.mul(out, inverse); err != nil {
			return nil, err
		}
	} else {
		var gi int
		if out, gi, err = c.generator(name); err != nil {
			return nil, err
		}
		if strings.HasPrefix(name, "log(") {
			c.logs[gi] = w
		}
		c.logBasis = append(c.logBasis, constantLog{w: w, unit: unit, kernel: out, value: value, prime: prime})
	}
	c.logKnown[name] = out
	return out, nil
}

// logRelation writes V, exp(V) = w, by the constant logarithms before it and i*pi. It is nil when no relation is found.
func (c *simplifyCertifier) logRelation(w *spFraction, value func(ball.Ctx) ball.Complex, prime bool) (*spFraction, error) {
	if prime && !slices.ContainsFunc(c.logBasis, func(l constantLog) bool { return !l.prime }) {
		return nil, nil // the logarithms of different primes and i*pi are independent: unique factorization
	}
	if len(c.logBasis) > constantLogMaxBasis {
		return nil, nil
	}
	values := []func(ball.Ctx) ball.Complex{value}
	for _, l := range c.logBasis {
		values = append(values, l.value)
	}
	values = append(values, func(ctx ball.Ctx) ball.Complex { return ball.Complex{Re: ball.Int(0), Im: ctx.Pi()} })
	for _, n := range integerRelations(values) {
		if n[0] == 0 {
			continue
		}
		proved, err := c.provedLogRelation(w, values, n)
		if err != nil {
			return nil, err
		}
		if !proved {
			continue
		}
		// V = -(sum n_j*V_j + m*i*pi)/n_0
		out, err := c.imaginary()
		if err != nil {
			return nil, err
		}
		gpi, err := c.g.intern("pi", false, true)
		if err != nil {
			return nil, err
		}
		last := len(n) - 1
		if out, err = c.mul(out, &spFraction{spGen(gpi), simplifyOne()}); err != nil {
			return nil, err
		}
		if out, err = c.mul(out, c.rational(big.NewRat(-n[last], n[0]))); err != nil {
			return nil, err
		}
		for j, l := range c.logBasis {
			term, err := c.mul(l.kernel, l.unit)
			if err == nil {
				term, err = c.mul(term, c.rational(big.NewRat(-n[j+1], n[0])))
			}
			if err == nil {
				out, err = c.add(out, term, 1)
			}
			if err != nil {
				return nil, err
			}
		}
		return out, nil
	}
	return nil, nil
}

// provedLogRelation proves sum n_j*V_j = 0, with V_0 = V and i*pi as the last one.
func (c *simplifyCertifier) provedLogRelation(w *spFraction, values []func(ball.Ctx) ball.Complex, n []int64) (bool, error) {
	for _, e := range n {
		if absInt64(e) > constantLogMaxPower {
			return false, nil
		}
	}
	near := false
	if ballDecide(func(ctx ball.Ctx) {
		sum := ball.FromInt(0)
		for j, v := range values {
			sum = ctx.Add(sum, ctx.Mul(ball.FromInt(n[j]), v(ctx)))
		}
		size := ctx.Abs(sum)
		sign, known := ctx.Sub(ball.FromReal(size), ball.FromInt(1)).Re.Sign()
		if !known {
			ball.Fail(ball.Precision, "the size of a sum of logarithms is not decided")
		}
		near = sign < 0
	}) != nil || !near {
		return false, nil
	}
	product, err := c.pow(w, int(n[0]))
	if err != nil {
		return false, err
	}
	for j, l := range c.logBasis {
		if n[j+1] == 0 {
			continue
		}
		power, err := c.pow(l.w, int(n[j+1]))
		if err != nil {
			return false, err
		}
		if product, err = c.mul(product, power); err != nil {
			return false, err
		}
	}
	sign := int64(1)
	if n[len(n)-1]%2 != 0 {
		sign = -1
	}
	a, b, ok := c.constant(product)
	return ok && len(b) == 0 && len(a) == 1 && a[0].Cmp(big.NewRat(sign, 1)) == 0, nil
}

// integerRelations are candidates for integers n with sum n_j*values_j = 0, from the lattice of the vectors
// (n, 2^p*sum n_j*Re(v_j), 2^p*sum n_j*Im(v_j)) reduced by LLL (Modern Computer Algebra, Ch. 16). None of them is proved.
func integerRelations(values []func(ball.Ctx) ball.Complex) [][]int64 {
	dim := len(values)
	if dim < 2 {
		return nil
	}
	bits := uint(48 + 24*dim)
	rows := make([][]*big.Int, dim)
	if ballDecide(func(c ball.Ctx) {
		if c.Prec < bits+64 {
			ball.Fail(ball.Precision, "more bits for the lattice")
		}
		for j, v := range values {
			z := v(c)
			rows[j] = make([]*big.Int, dim+2)
			for i := range rows[j] {
				rows[j][i] = new(big.Int)
			}
			rows[j][j].SetInt64(1)
			for i, part := range []*big.Float{z.Re.Mid(), z.Im.Mid()} {
				scaled := new(big.Float).SetPrec(c.Prec+32).SetMantExp(part, int(bits))
				rows[j][dim+i], _ = scaled.Int(nil)
			}
		}
	}) != nil {
		return nil
	}
	reduced := integralLLL(rows)
	var out [][]int64
	for _, row := range reduced {
		n := make([]int64, dim)
		small, largest := true, int64(1)
		for j := range n {
			if row[j].BitLen() > 24 {
				small = false
				break
			}
			n[j] = row[j].Int64()
			if size := absInt64(n[j]); size > largest {
				largest = size
			}
		}
		if !small {
			continue
		}
		limit := big.NewInt(4 * int64(dim) * largest)
		if row[dim].CmpAbs(limit) > 0 || row[dim+1].CmpAbs(limit) > 0 {
			continue
		}
		out = append(out, n)
	}
	return out
}

// equalOverConstants is the comparison of simplifyCertified with the constants of both expressions in one number field. decided is false
// when the field, or a kernel in it, could not be made.
func equalOverConstants(a, b ast.Expr) (equal, decided bool) {
	constants := newAlgebraicConstants()
	constants.scan(a)
	constants.scan(b)
	inverse := holdsInverseConstant(constants, a) || holdsInverseConstant(constants, b)
	circular := constants.index.Cmp(big.NewInt(1)) > 0
	if !constants.nested && constants.irrational < 2 && !circular && !inverse && !holdsRootNumber(a) && !holdsRootNumber(b) {
		return false, false // at most one root: the kernels are independent as they are
	}
	k, err := constantFieldOf(constants, false, a, b)
	if err != nil {
		return false, errors.Is(err, errCvUndefined) // a division by 0
	}
	k.adjoinInverseRoots(constants, a)
	k.adjoinInverseRoots(constants, b)
	if !k.near.IsReal() && k.degree() > 1 {
		if err := k.adjoinImaginaryUnit(); err != nil {
			return false, false
		}
	}
	c := newSimplifyCertifier()
	if err := c.withField(k, constants); err != nil {
		return false, false
	}
	equal, err = c.equal(a, b)
	if err != nil {
		return false, errors.Is(err, errZeroDenominator)
	}
	return equal, equal
}
