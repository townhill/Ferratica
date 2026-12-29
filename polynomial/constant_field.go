package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// One number field for the algebraic constants of an expression: radicals on principal branches, i, the circular functions at
// rational multiples of pi, and algebraic numbers RootOf(P, k).
//
// The field is K = Q(g), given by the minimal polynomial of g over Q and a ball that holds g and no other root of it. An element
// is a polynomial in g of a degree below [K:Q], so an equality between constants is decided by comparing coefficients. What
// distinguishes K from the abstract field Q[z]/(min) is the ball: it says which embedding into the complex numbers is meant.
//
// ADJOINING. The principal root u^(1/q) = exp(log(u)/q) is one root of T^q - u, whose factorization over K tells the roots apart as
// far as algebra can. With gamma = T + s*g for an integer s, the norm
//
//	N(z) = Res_t(min(t), f(z - s*t))
//
// of f(T) = T^q - u is squarefree for all but finitely many s, and its irreducible factors over Q are the norms of the
// irreducible factors of f over K (Trager 1976; Lang, Algebra, Ch. V-VI for the field theory). The factor that vanishes at
// the number meant is found with balls: every other one is proved to be different from 0 there. gcd(f(T), factor(T + s*g))
// is then the minimal polynomial of the number over K. When it is linear the number lies in K already, and otherwise K
// becomes Q(gamma). So sqrt(6) is recognized as sqrt(2)*sqrt(3), and cbrt(2+sqrt(5)) as (1+sqrt(5))/2, on the branch meant.
//
// LIMITS (CLAUDE.md §7: the mathematics has none). The degree of K and that of the norms are bounded. Beyond them, or when a
// factorization is not certified, the field is not built and the caller has to do without it.

const (
	constantFieldMaxDegree = 24
	constantNormMaxDegree  = 48
	// constantFieldMaxBits bounds the numbers of a radicand, in bits.
	constantFieldMaxBits = 4096
)

var errConstantField = errors.New("the constants are not in a number field of small degree")

// constantField is the field. Its elements are reduced and without zeros at the end; nil is 0.
type constantField struct {
	min    []*big.Rat   // monic and irreducible; z for K = Q
	near   ball.Complex // the generator, isolated
	values map[string][]*big.Rat
	at     map[uint]ball.Complex // the generator at a precision
	// turn is M when 2*pi/M is the angle whose cosine is in values, 0 for none.
	turn int
	// root is set as long as the generator is one algebraic number RootOf(P, k).
	root *rootNumber
}

func newConstantField() *constantField {
	return &constantField{min: dsRPMonomial(big.NewRat(1, 1), 1), near: ball.FromInt(0), values: map[string][]*big.Rat{}, at: map[uint]ball.Complex{}}
}

func (k *constantField) degree() int { return len(k.min) - 1 }

func (k *constantField) mul(a, b []*big.Rat) []*big.Rat { return dsRPRem(dsRPMul(a, b), k.min) }

func (k *constantField) sub(a, b []*big.Rat) []*big.Rat { return dsRPTrim(dsRPAdd(a, dsRPNeg(b))) }

func (k *constantField) inverse(a []*big.Rat) ([]*big.Rat, error) {
	if len(a) == 0 {
		return nil, errCvUndefined
	}
	inverse, ok := dsRPInverse(a, k.min)
	if !ok {
		return nil, errConstantField
	}
	return inverse, nil
}

func (k *constantField) pow(a []*big.Rat, n int64) ([]*big.Rat, error) {
	if n < 0 {
		inverse, err := k.inverse(a)
		if err != nil {
			return nil, err
		}
		a, n = inverse, -n
	}
	out := dsRPInt(1)
	for ; n > 0; n >>= 1 {
		if n&1 == 1 {
			out = k.mul(out, a)
		}
		if n > 1 {
			a = k.mul(a, a)
		}
	}
	return out, nil
}

// ---- values ----

func (k *constantField) generator(c ball.Ctx) ball.Complex {
	if k.degree() == 1 {
		return ball.FromReal(c.Rat(new(big.Rat).Neg(k.min[0])))
	}
	if g, ok := k.at[c.Prec]; ok {
		return g
	}
	g := rootBallNear(c, k.min, k.near)
	k.at[c.Prec] = g
	return g
}

// ballHorner is the value of p at x.
func ballHorner(c ball.Ctx, p []*big.Rat, x ball.Complex) ball.Complex {
	v := ball.FromInt(0)
	for i := len(p) - 1; i >= 0; i-- {
		v = c.Add(c.Mul(v, x), ball.FromReal(c.Rat(p[i])))
	}
	if x.IsReal() {
		v.Im = ball.Int(0)
	}
	return v
}

// value encloses an element. A real number of a field that is not real has an imaginary part around 0.
func (k *constantField) value(c ball.Ctx, a []*big.Rat) ball.Complex {
	switch len(a) {
	case 0:
		return ball.FromInt(0)
	case 1:
		return ball.FromReal(c.Rat(a[0]))
	}
	return ballHorner(c, a, k.generator(c))
}

// branchValue encloses an element so that a branch can be chosen by it: a real number has the imaginary part 0 exactly. Its
// minimal polynomial over Q has real coefficients, and ball.Roots knows the real roots of such a polynomial.
func (k *constantField) branchValue(c ball.Ctx, a []*big.Rat) ball.Complex {
	v := k.value(c, a)
	if v.IsReal() {
		return v
	}
	p := k.minimalPolynomial(a)
	if len(p) == 2 {
		return ball.FromReal(c.Rat(new(big.Rat).Neg(p[0])))
	}
	return rootBallNear(c, p, v)
}

// minimalPolynomial is the monic minimal polynomial of an element over Q: the first linear relation between its powers.
func (k *constantField) minimalPolynomial(a []*big.Rat) []*big.Rat {
	type row struct{ vector, powers []*big.Rat }
	pivots := map[int]row{}
	power := dsRPInt(1)
	for n := 0; ; n++ {
		r := row{power, dsRPMonomial(big.NewRat(1, 1), n)}
		for len(r.vector) > 0 {
			lead := len(r.vector) - 1
			p, ok := pivots[lead]
			if !ok {
				break
			}
			factor := []*big.Rat{new(big.Rat).Neg(new(big.Rat).Quo(r.vector[lead], p.vector[lead]))}
			r.vector = dsRPTrim(dsRPAdd(r.vector, dsRPMul(factor, p.vector)))
			r.powers = dsRPTrim(dsRPAdd(r.powers, dsRPMul(factor, p.powers)))
		}
		if len(r.vector) == 0 {
			return dsRPMonic(r.powers)
		}
		pivots[len(r.vector)-1] = r
		power = k.mul(power, a)
	}
}

// ballDecide runs f with growing precision until it does not ask for more.
func ballDecide(f func(c ball.Ctx)) error {
	var last *ball.Stop
	for _, prec := range rootPrecisions {
		if prec > 8192 {
			break
		}
		if last = ball.Catch(func() { f(ball.NewCtx(prec, rootWork)) }); last == nil {
			return nil
		}
		if last.Kind != ball.Precision {
			break
		}
	}
	return fmt.Errorf("%w: %s", errConstantField, last.Reason)
}

// factorAt is the one of the factors that vanishes at the number: all others are proved to be different from 0 there.
func factorAt(factors [][]*big.Rat, number func(c ball.Ctx) ball.Complex) (int, error) {
	if len(factors) == 1 {
		return 0, nil
	}
	found := -1
	err := ballDecide(func(c ball.Ctx) {
		found = -1
		x := number(c)
		for i, f := range factors {
			if !ballHorner(c, f, x).HasZero() {
				continue
			}
			if found >= 0 {
				ball.Fail(ball.Precision, "two factors may vanish")
			}
			found = i
		}
		if found < 0 {
			ball.Fail(ball.Unsupported, "no factor vanishes at the number")
		}
	})
	return found, err
}

// isolated is a ball that holds the root of p at the number and no other one.
func isolated(p []*big.Rat, number func(c ball.Ctx) ball.Complex) (near ball.Complex, err error) {
	err = ballDecide(func(c ball.Ctx) { near = rootBallNear(c, p, number(c)) })
	return near, err
}

// ---- polynomials over K, lowest degree first ----

func (k *constantField) trim(p [][]*big.Rat) [][]*big.Rat {
	for len(p) > 0 && len(p[len(p)-1]) == 0 {
		p = p[:len(p)-1]
	}
	return p
}

// remainder is a mod b for a monic b.
func (k *constantField) remainder(a, b [][]*big.Rat) [][]*big.Rat {
	a = k.trim(slices.Clone(a))
	for len(a) >= len(b) {
		lead, shift := a[len(a)-1], len(a)-len(b)
		for i := range b {
			a[i+shift] = k.sub(a[i+shift], k.mul(lead, b[i]))
		}
		a = k.trim(a[:len(a)-1])
	}
	return a
}

func (k *constantField) monic(p [][]*big.Rat) ([][]*big.Rat, error) {
	inverse, err := k.inverse(p[len(p)-1])
	if err != nil {
		return nil, err
	}
	out := make([][]*big.Rat, len(p))
	for i, c := range p {
		out[i] = k.mul(c, inverse)
	}
	return out, nil
}

// gcd is the monic greatest common divisor of a != 0 and b.
func (k *constantField) gcd(a, b [][]*big.Rat) ([][]*big.Rat, error) {
	a, b = k.trim(a), k.trim(b)
	for len(b) > 0 {
		m, err := k.monic(b)
		if err != nil {
			return nil, err
		}
		if len(a) < len(m) {
			a, b = m, a
			continue
		}
		a, b = m, k.remainder(a, m)
	}
	return k.monic(a)
}

// compose is p(constant + factor*z) modulo the monic m, for p over K and factor in K.
func (k *constantField) compose(p [][]*big.Rat, constant, factor []*big.Rat, m [][]*big.Rat) [][]*big.Rat {
	var out [][]*big.Rat
	for i := len(p) - 1; i >= 0; i-- {
		next := make([][]*big.Rat, len(out)+1)
		for j, c := range out {
			next[j] = dsRPTrim(dsRPAdd(next[j], k.mul(c, constant)))
			next[j+1] = dsRPTrim(dsRPAdd(next[j+1], k.mul(c, factor)))
		}
		next[0] = dsRPTrim(dsRPAdd(next[0], p[i]))
		out = k.remainder(next, m)
	}
	return out
}

func overConstants(p []*big.Rat) [][]*big.Rat {
	out := make([][]*big.Rat, len(p))
	for i, c := range p {
		if c.Sign() != 0 {
			out[i] = []*big.Rat{c}
		}
	}
	return out
}

// ratResultant is Res(a, b) by the Euclidean algorithm (Modern Computer Algebra, §6.3 and §11.2).
func ratResultant(a, b []*big.Rat) *big.Rat {
	out := big.NewRat(1, 1)
	a, b = dsRPTrim(a), dsRPTrim(b)
	power := func(q *big.Rat, n int) {
		for range n {
			out.Mul(out, q)
		}
	}
	for {
		if len(a) == 0 || len(b) == 0 {
			return new(big.Rat)
		}
		if len(b) == 1 {
			power(b[0], len(a)-1)
			return out
		}
		r := dsRPRem(a, b)
		if len(r) == 0 {
			return new(big.Rat)
		}
		if (len(a)-1)*(len(b)-1)%2 == 1 {
			out.Neg(out)
		}
		power(b[len(b)-1], len(a)-len(r))
		a, b = b, r
	}
}

// norm is N(z) = Res_t(min(t), f(z - s*t)) for a monic f, from its values at deg N + 1 integers.
func (k *constantField) norm(f [][]*big.Rat, s int64) []*big.Rat {
	degree := (len(f) - 1) * k.degree()
	values := make([]*big.Rat, degree+1)
	for z := range values {
		// f(z - s*g) by Horner's rule
		x := []*big.Rat{big.NewRat(int64(z), 1), big.NewRat(-s, 1)}
		var v []*big.Rat
		for i := len(f) - 1; i >= 0; i-- {
			v = dsRPTrim(dsRPAdd(k.mul(v, x), f[i]))
		}
		values[z] = ratResultant(k.min, v)
	}
	// Newton's interpolation at 0, 1, ..., degree
	for order := 1; order <= degree; order++ {
		for i := degree; i >= order; i-- {
			values[i].Sub(values[i], values[i-1])
			values[i].Quo(values[i], big.NewRat(int64(order), 1))
		}
	}
	var out []*big.Rat
	for i := degree; i >= 0; i-- {
		out = dsRPMul(out, []*big.Rat{big.NewRat(-int64(i), 1), big.NewRat(1, 1)})
		out = dsRPTrim(dsRPAdd(out, []*big.Rat{values[i]}))
	}
	return out
}

// adjoin brings the root of f that number encloses into the field and returns it. f is a polynomial over K.
func (k *constantField) adjoin(f [][]*big.Rat, number func(c ball.Ctx) ball.Complex) ([]*big.Rat, error) {
	f, err := k.monic(k.trim(f))
	if err != nil {
		return nil, err
	}
	switch {
	case len(f) < 2:
		return nil, errConstantField
	case len(f) == 2:
		return dsRPNeg(f[0]), nil
	case k.degree() == 1:
		return k.adjoinOverRationals(f, number)
	case (len(f)-1)*k.degree() > constantNormMaxDegree:
		return nil, errConstantField
	}
	for _, s := range []int64{1, -1, 2, -2, 3, -3, 4, 5, 7} {
		norm := k.norm(f, s)
		if len(dsRPGCD(norm, dsRPDeriv(norm))) > 1 {
			continue // not squarefree
		}
		factors, err := cvFactorQ(norm)
		if err != nil {
			return nil, err
		}
		shift := big.NewRat(s, 1)
		gamma := func(c ball.Ctx) ball.Complex {
			return c.Add(number(c), c.Mul(ball.FromReal(c.Rat(shift)), k.generator(c)))
		}
		at, err := factorAt(factors, gamma)
		if err != nil {
			return nil, err
		}
		factor := factors[at]
		one := dsRPInt(1)
		shiftedGenerator := k.mul([]*big.Rat{shift}, []*big.Rat{new(big.Rat), big.NewRat(1, 1)})
		h, err := k.gcd(f, k.compose(overConstants(factor), shiftedGenerator, one, f))
		if err != nil {
			return nil, err
		}
		if len(h) == 2 {
			return dsRPNeg(h[0]), nil
		}
		return k.extend(f, factor, shift, gamma)
	}
	return nil, errConstantField
}

func (k *constantField) adjoinOverRationals(f [][]*big.Rat, number func(c ball.Ctx) ball.Complex) ([]*big.Rat, error) {
	p := make([]*big.Rat, len(f))
	for i, c := range f {
		p[i] = dsRPAt(c, 0)
	}
	factors, err := cvFactorQ(p)
	if err != nil {
		return nil, err
	}
	at, err := factorAt(factors, number)
	if err != nil {
		return nil, err
	}
	factor := factors[at]
	if len(factor) == 2 {
		return dsRPTrim([]*big.Rat{new(big.Rat).Neg(factor[0])}), nil
	}
	if len(factor)-1 > constantFieldMaxDegree {
		return nil, errConstantField
	}
	near, err := isolated(factor, number)
	if err != nil {
		return nil, err
	}
	k.min, k.near, k.at, k.root = factor, near, map[uint]ball.Complex{}, nil
	return []*big.Rat{new(big.Rat), big.NewRat(1, 1)}, nil
}

// extend replaces K by Q(gamma), gamma = T + s*g with the minimal polynomial min, and returns T in it. The old generator is the
// only common root of its minimal polynomial and of f(gamma - s*t), whose coefficients are polynomials in t as well.
func (k *constantField) extend(f [][]*big.Rat, min []*big.Rat, s *big.Rat, gamma func(c ball.Ctx) ball.Complex) ([]*big.Rat, error) {
	if len(min)-1 > constantFieldMaxDegree {
		return nil, errConstantField
	}
	near, err := isolated(min, gamma)
	if err != nil {
		return nil, err
	}
	l := &constantField{min: min}
	g := []*big.Rat{new(big.Rat), big.NewRat(1, 1)} // gamma in the new field
	minusS := []*big.Rat{new(big.Rat).Neg(s)}
	old := overConstants(k.min)
	var image [][]*big.Rat
	for i := len(f) - 1; i >= 0; i-- {
		next := make([][]*big.Rat, max(len(image)+1, len(f[i])))
		for j, c := range image {
			next[j] = dsRPTrim(dsRPAdd(next[j], l.mul(c, g)))
			next[j+1] = dsRPTrim(dsRPAdd(next[j+1], l.mul(c, minusS)))
		}
		for j, c := range f[i] {
			next[j] = dsRPTrim(dsRPAdd(next[j], []*big.Rat{c}))
		}
		image = l.remainder(next, old)
	}
	common, err := l.gcd(old, image)
	if err != nil {
		return nil, err
	}
	if len(common) != 2 {
		return nil, errConstantField
	}
	generator := dsRPNeg(common[0])
	embed := func(a []*big.Rat) []*big.Rat {
		var v []*big.Rat
		for i := len(a) - 1; i >= 0; i-- {
			v = dsRPTrim(dsRPAdd(l.mul(v, generator), []*big.Rat{a[i]}))
		}
		return v
	}
	if len(embed(k.min)) != 0 {
		return nil, errConstantField // cannot happen: the generator is a root of its minimal polynomial
	}
	for name, v := range k.values {
		k.values[name] = embed(v)
	}
	k.min, k.near, k.at, k.root = min, near, map[uint]ball.Complex{}, nil
	return dsRPTrim(dsRPAdd(g, l.mul(minusS, generator))), nil
}

// ---- constants of an expression ----

func (k *constantField) adjoinImaginaryUnit() error {
	if _, ok := k.values["i"]; ok {
		return nil
	}
	v, err := k.adjoin(overConstants([]*big.Rat{big.NewRat(1, 1), new(big.Rat), big.NewRat(1, 1)}), func(ball.Ctx) ball.Complex { return ball.I() })
	if err != nil {
		return err
	}
	k.values["i"] = v
	return nil
}

// adjoinPrincipalRoot brings u^(1/q) = exp(log(u)/q) into the field.
func (k *constantField) adjoinPrincipalRoot(u []*big.Rat, q int64) ([]*big.Rat, error) {
	if len(u) == 0 {
		return nil, nil
	}
	if q < 1 || q > constantNormMaxDegree {
		return nil, errConstantField
	}
	for _, c := range u {
		if c.Num().BitLen()+c.Denom().BitLen() > constantFieldMaxBits {
			return nil, errConstantField
		}
	}
	f := make([][]*big.Rat, q+1)
	f[0], f[q] = dsRPNeg(u), dsRPInt(1)
	exponent := big.NewRat(1, q)
	return k.adjoin(f, func(c ball.Ctx) ball.Complex {
		v := k.branchValue(c, u)
		if v.HasZero() {
			ball.Fail(ball.Precision, "a radicand cannot be told from 0")
		}
		if q == 2 {
			return c.Sqrt(v)
		}
		return c.Exp(c.Mul(ball.FromReal(c.Rat(exponent)), c.Log(v)))
	})
}

// adjoinCosine brings cos(2*pi/m) into the field, from which every cos(2*pi*j/m) is computed.
func (k *constantField) adjoinCosine(m int) error {
	k.turn = m
	if m <= 2 {
		k.values["cos"] = dsRPInt(int64(3 - 2*m)) // cos(2*pi) and cos(pi)
		return nil
	}
	phi, err := eulerPhiBig(big.NewInt(int64(m)))
	if err != nil || phi.Cmp(big.NewInt(2*constantFieldMaxDegree)) > 0 {
		return errConstantField
	}
	p, err := cvCosMinPoly(m)
	if err != nil {
		return err
	}
	angle := big.NewRat(2, int64(m))
	v, err := k.adjoin(overConstants(p), func(c ball.Ctx) ball.Complex {
		return c.Cos(c.Mul(ball.FromReal(c.Rat(angle)), ball.FromReal(c.Pi())))
	})
	if err != nil {
		return err
	}
	k.values["cos"] = v
	return nil
}

// cosine is cos(r*pi), by T_(j+1) = 2*x*T_j - T_(j-1).
func (k *constantField) cosine(r *big.Rat) ([]*big.Rat, error) {
	if k.turn == 0 {
		return nil, errConstantField
	}
	turns := new(big.Rat).Mul(r, big.NewRat(int64(k.turn), 2))
	if !turns.IsInt() {
		return nil, errConstantField
	}
	j := int(new(big.Int).Mod(turns.Num(), big.NewInt(int64(k.turn))).Int64())
	j = min(j, k.turn-j)
	x := k.values["cos"]
	before, at := x, dsRPInt(1) // T_(-1) = T_1
	twice := k.mul(dsRPInt(2), x)
	for range j {
		before, at = at, k.sub(k.mul(twice, at), before)
	}
	return at, nil
}

func (k *constantField) sine(r *big.Rat) ([]*big.Rat, error) {
	return k.cosine(new(big.Rat).Sub(big.NewRat(1, 2), r))
}

// constantRoot reads a root with a rational exponent: base^(p/q) in lowest terms with q > 1.
func constantRoot(e ast.Expr) (base ast.Expr, p, q int64, ok bool) {
	var r *big.Rat
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, 0, 0, false
		}
		switch n.Callee.Name {
		case "sqrt":
			r = big.NewRat(1, 2)
		case "cbrt":
			r = big.NewRat(1, 3)
		default:
			return nil, 0, 0, false
		}
		base = n.Args[0]
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return nil, 0, 0, false
		}
		z, _, isNumber := evalGaussianConstant(n.Right)
		if !isNumber || z.im.Sign() != 0 || z.re.IsInt() {
			return nil, 0, 0, false
		}
		base, r = n.Left, z.re
	default:
		return nil, 0, 0, false
	}
	if !r.Num().IsInt64() || !r.Denom().IsInt64() || r.Denom().Int64() > constantNormMaxDegree || new(big.Int).Abs(r.Num()).Cmp(big.NewInt(1<<12)) > 0 {
		return nil, 0, 0, false
	}
	return base, r.Num().Int64(), r.Denom().Int64(), true
}

func constantRootKey(base ast.Expr, q int64) string {
	return fmt.Sprintf("(%s)^(1/%d)", ast.Format(base), q)
}

var constantCirculars = map[string]bool{"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true}

// circularConstant reads a circular function at a rational multiple r*pi.
func circularConstant(e ast.Expr) (name string, r *big.Rat, ok bool) {
	c, isCall := e.(*ast.CallExpr)
	if !isCall || c.Callee == nil || len(c.Args) != 1 || !constantCirculars[c.Callee.Name] {
		return "", nil, false
	}
	c0, c1, ok := cvLinearInPi(c.Args[0])
	if !ok || c0.Sign() != 0 {
		return "", nil, false
	}
	return c.Callee.Name, c1, true
}

// rootOfUnity reads exp(i*r*pi) or e^(i*r*pi) with a rational r.
func rootOfUnity(e ast.Expr) (*big.Rat, bool) {
	var arg ast.Expr
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || n.Callee.Name != "exp" || len(n.Args) != 1 {
			return nil, false
		}
		arg = n.Args[0]
	case *ast.BinaryExpr:
		s, isSymbol := n.Left.(*ast.Symbol)
		if n.Op != ast.BinaryPow || !isSymbol || s.Name != "e" {
			return nil, false
		}
		arg = n.Right
	default:
		return nil, false
	}
	return imaginaryTurn(arg)
}

// imaginaryTurn reads r from i*r*pi.
func imaginaryTurn(arg ast.Expr) (*big.Rat, bool) {
	factors, inverse := []ast.Expr{}, []bool{}
	var split func(e ast.Expr, inv bool)
	split = func(e ast.Expr, inv bool) {
		if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryMul || b.Op == ast.BinaryDiv) {
			split(b.Left, inv)
			split(b.Right, inv != (b.Op == ast.BinaryDiv))
			return
		}
		if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
			factors, inverse = append(factors, ast.NewInteger(big.NewInt(-1))), append(inverse, false)
			split(u.Expr, inv)
			return
		}
		factors, inverse = append(factors, e), append(inverse, inv)
	}
	split(arg, false)
	z, pis := gaussianInt(1, 0), 0
	for i, f := range factors {
		if s, ok := f.(*ast.Symbol); ok && s.Name == "pi" && !inverse[i] {
			pis++
			continue
		}
		v, _, ok := evalGaussianConstant(f)
		if !ok {
			return nil, false
		}
		if inverse[i] {
			if v.isZero() {
				return nil, false
			}
			norm := v.norm()
			v = gaussianRat{new(big.Rat).Quo(v.re, norm), new(big.Rat).Neg(new(big.Rat).Quo(v.im, norm))}
		}
		z = z.mul(v)
	}
	if pis != 1 || z.re.Sign() != 0 {
		return nil, false
	}
	return z.im, true
}

func isUnitName(name string) bool { return name == "i" }

// algebraicConstants marks the parts of an expression that are algebraic numbers by their form.
type algebraicConstants struct {
	is         map[ast.Expr]bool
	irrational int // the number of parts that are not built from rational numbers alone: roots, i, circular values, RootOf
	nested     bool
	index      *big.Int // cos(2*pi/index) gives all circular values
}

func newAlgebraicConstants() *algebraicConstants {
	return &algebraicConstants{is: map[ast.Expr]bool{}, index: big.NewInt(1)}
}

func (a *algebraicConstants) needCosine(r *big.Rat) {
	n := cvCosIndex(r)
	g := new(big.Int).GCD(nil, nil, a.index, n)
	a.index = new(big.Int).Mul(a.index, new(big.Int).Quo(n, g))
}

func (a *algebraicConstants) needTurn(r *big.Rat) {
	a.needCosine(r)
	a.needCosine(new(big.Rat).Sub(big.NewRat(1, 2), r))
}

func (a *algebraicConstants) scan(e ast.Expr) bool {
	if known, ok := a.is[e]; ok {
		return known
	}
	out := a.scanNode(e)
	a.is[e] = out
	return out
}

func (a *algebraicConstants) scanNode(e ast.Expr) bool {
	if name, r, ok := circularConstant(e); ok {
		a.irrational++
		switch name {
		case "cos", "sec":
			a.needCosine(r)
		case "sin", "csc":
			a.needCosine(new(big.Rat).Sub(big.NewRat(1, 2), r))
		default:
			a.needTurn(r)
		}
		return true
	}
	if r, ok := rootOfUnity(e); ok {
		a.irrational++
		a.needTurn(r)
		return true
	}
	if base, _, _, ok := constantRoot(e); ok {
		before := a.irrational
		if !a.scan(base) {
			return false
		}
		a.nested = a.nested || a.irrational > before
		a.irrational++
		return true
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n.Value != nil
	case *ast.ComplexLiteral:
		_, _, ok := evalGaussianConstant(n)
		return ok
	case *ast.Symbol:
		return isUnitName(n.Name)
	case *ast.UnaryExpr:
		return a.scan(n.Expr)
	case *ast.BinaryExpr:
		l, r := a.scan(n.Left), a.scan(n.Right)
		if n.Op == ast.BinaryPow {
			_, small := spSmallInteger(n.Right)
			return l && small
		}
		return l && r
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			a.irrational++
			return true
		}
		turns := n.Callee != nil && (constantCirculars[n.Callee.Name] || n.Callee.Name == "exp")
		for _, arg := range n.Args {
			a.scan(arg)
			if turns {
				a.scanTurns(arg, n.Callee.Name == "exp")
			}
		}
	}
	return false
}

// scanTurns asks for the values at the terms r*pi (or i*r*pi) of an angle such as x + pi/3.
func (a *algebraicConstants) scanTurns(e ast.Expr, exponential bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		a.scanTurns(n.Expr, exponential)
		return
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			a.scanTurns(n.Left, exponential)
			a.scanTurns(n.Right, exponential)
			return
		}
	}
	if exponential {
		if r, ok := imaginaryTurn(e); ok {
			a.irrational++
			a.needTurn(r)
		}
		return
	}
	if c0, c1, ok := cvLinearInPi(e); ok && c1.Sign() != 0 && c0.Sign() == 0 {
		a.irrational++
		a.needTurn(c1)
	}
}

// constantFieldOf builds the field of the irrational numbers in the expressions. constants are the marks of their parts. i is adjoined
// where it occurs under a root, with withUnit wherever it occurs, and otherwise only to a field that is not real: over a real field
// z^2 + 1 stays irreducible, so that the caller may keep i as a separate root of it.
func constantFieldOf(constants *algebraicConstants, withUnit bool, exprs ...ast.Expr) (*constantField, error) {
	k := newConstantField()
	if constants.index.Cmp(big.NewInt(1)) > 0 {
		if !constants.index.IsInt64() || constants.index.Int64() > 1<<20 {
			return nil, errConstantField
		}
		if err := k.adjoinCosine(int(constants.index.Int64())); err != nil {
			return nil, err
		}
	} else if err := k.adjoinCosine(1); err != nil {
		return nil, err
	}
	for _, e := range exprs {
		if err := k.collect(constants, e, withUnit); err != nil {
			return nil, err
		}
	}
	if k.degree() > 1 && !k.near.IsReal() {
		if err := k.adjoinImaginaryUnit(); err != nil {
			return nil, err
		}
	}
	return k, nil
}

// collect adjoins the irrational numbers of e, the inner ones first.
func (k *constantField) collect(constants *algebraicConstants, e ast.Expr, withUnit bool) error {
	if base, _, q, ok := constantRoot(e); ok && constants.is[e] {
		if err := k.collect(constants, base, true); err != nil {
			return err
		}
		key := constantRootKey(base, q)
		if _, known := k.values[key]; known {
			return nil
		}
		u, err := k.eval(base)
		if err != nil {
			return err
		}
		v, err := k.adjoinPrincipalRoot(u, q)
		if err != nil {
			return err
		}
		k.values[key] = v
		return nil
	}
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		if withUnit {
			return k.adjoinImaginaryUnit()
		}
	case *ast.Symbol:
		if withUnit && isUnitName(n.Name) {
			return k.adjoinImaginaryUnit()
		}
	case *ast.UnaryExpr:
		return k.collect(constants, n.Expr, withUnit)
	case *ast.BinaryExpr:
		if err := k.collect(constants, n.Left, withUnit); err != nil {
			return err
		}
		return k.collect(constants, n.Right, withUnit)
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			return k.adjoinRootNumber(n)
		}
		if _, ok := rootOfUnity(n); ok {
			if withUnit {
				return k.adjoinImaginaryUnit()
			}
			return nil
		}
		for _, a := range n.Args {
			if err := k.collect(constants, a, withUnit); err != nil {
				return err
			}
		}
	}
	return nil
}

func (k *constantField) adjoinRootNumber(e ast.Expr) error {
	r, err := readRootNumber(e)
	if err != nil {
		return err
	}
	key := "root " + r.key()
	if _, known := k.values[key]; known {
		return nil
	}
	first := k.degree() == 1
	v, err := k.adjoin(overConstants(r.poly), r.at)
	if err != nil {
		return err
	}
	if first && k.degree() > 1 {
		k.root = &r
	}
	k.values[key] = v
	return nil
}

// eval is the element that an algebraic part denotes. Its irrational numbers have been collected.
func (k *constantField) eval(e ast.Expr) ([]*big.Rat, error) {
	known := func(key string) ([]*big.Rat, error) {
		if v, ok := k.values[key]; ok {
			return v, nil
		}
		return nil, errConstantField
	}
	complexNumber := func(z gaussianRat) ([]*big.Rat, error) {
		re := dsRPTrim([]*big.Rat{z.re})
		if z.im.Sign() == 0 {
			return re, nil
		}
		unit, err := known("i")
		if err != nil {
			return nil, err
		}
		return dsRPTrim(dsRPAdd(re, k.mul([]*big.Rat{z.im}, unit))), nil
	}
	if name, r, ok := circularConstant(e); ok {
		return k.circular(name, r)
	}
	if r, ok := rootOfUnity(e); ok {
		return k.turnOf(r)
	}
	if base, p, q, ok := constantRoot(e); ok {
		v, err := known(constantRootKey(base, q))
		if err != nil {
			return nil, err
		}
		return k.pow(v, p)
	}
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		z, _, ok := evalGaussianConstant(n)
		if !ok {
			return nil, errConstantField
		}
		return complexNumber(z)
	case *ast.Symbol:
		if isUnitName(n.Name) {
			return known("i")
		}
	case *ast.UnaryExpr:
		v, err := k.eval(n.Expr)
		if err == nil && n.Op == ast.UnaryMinus {
			v = dsRPNeg(v)
		}
		return v, err
	case *ast.BinaryExpr:
		a, err := k.eval(n.Left)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.BinaryPow {
			m, ok := spSmallInteger(n.Right)
			if !ok {
				return nil, errConstantField
			}
			return k.pow(a, int64(m))
		}
		b, err := k.eval(n.Right)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return dsRPTrim(dsRPAdd(a, b)), nil
		case ast.BinarySub:
			return k.sub(a, b), nil
		case ast.BinaryMul:
			return k.mul(a, b), nil
		case ast.BinaryDiv:
			inverse, err := k.inverse(b)
			if err != nil {
				return nil, err
			}
			return k.mul(a, inverse), nil
		}
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			r, err := readRootNumber(n)
			if err != nil {
				return nil, err
			}
			return known("root " + r.key())
		}
	}
	return nil, errConstantField
}

func (k *constantField) circular(name string, r *big.Rat) ([]*big.Rat, error) {
	quotient := func(num, den func(*big.Rat) ([]*big.Rat, error)) ([]*big.Rat, error) {
		d, err := den(r)
		if err != nil {
			return nil, err
		}
		inverse, err := k.inverse(d)
		if err != nil || num == nil {
			return inverse, err
		}
		v, err := num(r)
		if err != nil {
			return nil, err
		}
		return k.mul(v, inverse), nil
	}
	switch name {
	case "cos":
		return k.cosine(r)
	case "sin":
		return k.sine(r)
	case "tan":
		return quotient(k.sine, k.cosine)
	case "cot":
		return quotient(k.cosine, k.sine)
	case "sec":
		return quotient(nil, k.cosine)
	case "csc":
		return quotient(nil, k.sine)
	}
	return nil, errConstantField
}

// turnOf is exp(i*r*pi). It takes i in the field.
func (k *constantField) turnOf(r *big.Rat) ([]*big.Rat, error) {
	co, err := k.cosine(r)
	if err != nil {
		return nil, err
	}
	si, err := k.sine(r)
	if err != nil {
		return nil, err
	}
	if len(si) == 0 {
		return co, nil
	}
	unit, ok := k.values["i"]
	if !ok {
		return nil, errConstantField
	}
	return dsRPTrim(dsRPAdd(co, k.mul(si, unit))), nil
}

// algebraicConstantField is the field of one expression that is an algebraic number, with its value in it.
func algebraicConstantField(e ast.Expr) (*constantField, []*big.Rat, error) {
	constants := newAlgebraicConstants()
	if !constants.scan(e) {
		return nil, nil, errConstantField
	}
	k, err := constantFieldOf(constants, true, e)
	if err != nil {
		return nil, nil, err
	}
	v, err := k.eval(e)
	return k, v, err
}

// describe is for error messages and tests.
func (k *constantField) describe() string {
	return "Q[z]/(" + strings.TrimSpace(cvPolyString(k.min)) + ")"
}
