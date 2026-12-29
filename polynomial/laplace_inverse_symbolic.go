package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// The inverse Laplace transform with symbols in it, of
//
//	F(s) = sum_j R_j(s)*exp(-c_j*s),
//
// where every R_j is a rational function of s over K = Q(the symbols), and the c_j are free of s.
// Constants that are not rational functions (sqrt(a), pi, exp(b)) count as further symbols, so an
// identity found here holds for their values wherever nothing in it is divided by zero.
//
// Method: partial fractions over K (Debnath and Bhatta, Integral Transforms and Their
// Applications, ch. 3) for a denominator whose irreducible factors over Q have degree 1 or
// 2 in s, with any multiplicities. A factor s - r gives t^k*exp(r*t). A factor (s - r)^2 + d gives
// exp(r*t) times polynomials in t times
//
//	C(t) = cos(w*t),   S(t) = sin(w*t)/w,   w^2 = d,
//
// which are even in w: any root of d serves, real or not, and no branch matters. With u = s - r,
//
//	L[C] = u/(u^2 + d),  L[S] = 1/(u^2 + d),  C' = -d*S,  S' = C,
//
// and the inverse transforms f_k of (u^2 + d)^-k and g_k of u*(u^2 + d)^-k follow from
// L[t*h] = -H' (derivations of this file):
//
//	g_(k+1) = t*f_k/(2*k),   f_(k+1) = ((2*k - 1)*f_k - t*g_k)/(2*k*d).
//
// All of this is arithmetic in K; w appears only when the answer is printed
// (laplace_inverse_symbolic_print.go). The transform of the answer is computed again and compared with
// R_j exactly before anything is printed.
//
// A factor exp(-c*s) delays the function by c, for c >= 0 only: with a c whose sign is not known the
// transform is declined.

// ilFrac is an element num/den of K(s) in lowest terms. den is primitive with a positive leading term.
type ilFrac struct{ num, den *spPoly }

// ilField is the arithmetic of K(s) and what is known about the symbols.
type ilField struct {
	g     *spGens
	env   *dfEnv
	s     int       // the generator s
	sName string    // its name
	given []*spPoly // irreducible polynomials the input divides by, so that they are not zero
	known []*spPoly // irreducible polynomials in s that denominators are likely to contain
	// factored names in a reason what could not be factored; "" is a denominator.
	factored string

	factorings map[string]ilFactored // what irreducibles found
	splits     map[string]ilFactored // what splitByKnown found
	hints      []*spPoly             // irreducible polynomials that others are likely to contain
	thorough   bool                  // factor without the limit for display
	plain      *spGens               // a variable name for each generator of g
}

func newIlField(env *dfEnv, sName string) *ilField {
	k := &ilField{g: newSpGens(), env: env, sName: sName}
	k.s, _ = k.g.intern(sName, false, true)
	return k
}

func (k *ilField) must(p *spPoly, err error) *spPoly {
	if err != nil {
		k.env.fail(err.Error())
	}
	return p
}

func (k *ilField) mulPoly(a, b *spPoly) *spPoly {
	k.env.tick(len(a.terms)*len(b.terms) + 1)
	return k.must(a.mul(b))
}

func (k *ilField) rat(q *big.Rat) ilFrac { return ilFrac{spConst(q), spConst(dfOneRat)} }
func (k *ilField) int(n int64) ilFrac    { return k.rat(big.NewRat(n, 1)) }

func (k *ilField) name(name string, atomic bool) ilFrac {
	i, err := k.g.intern(name, false, atomic)
	if err != nil {
		k.env.fail(err.Error())
	}
	return ilFrac{spGen(i), spConst(dfOneRat)}
}

func (x ilFrac) isZero() bool { return x.num.isZero() }

// frac is num/den in lowest terms.
func (k *ilField) frac(num, den *spPoly) ilFrac {
	if den.isZero() {
		k.env.fail("division by zero")
	}
	if num.isZero() {
		return k.int(0)
	}
	if _, constant := spRationalConstant(den); !constant {
		num, den = k.cancel(num, den)
	}
	scale := new(big.Rat).Inv(spPrimitiveScale(den, k.g))
	num, den = num.clone(), den.clone()
	num.scaleBy(scale)
	den.scaleBy(scale)
	return ilFrac{num, den}
}

// cancel divides num and den by their common factors. The denominators are nearly always products of
// the few irreducible polynomials found so far, and then the numerator is divided by these in turn;
// a greatest common divisor is computed only for the others.
func (k *ilField) cancel(num, den *spPoly) (*spPoly, *spPoly) {
	factors, ok := k.splitByKnown(den)
	if !ok {
		g := k.gcd(num, den)
		n, ok1 := k.quotient(num, g)
		d, ok2 := k.quotient(den, g)
		if ok1 && ok2 {
			return n, d
		}
		return num, den
	}
	for _, f := range factors {
		for range f.mult {
			n, ok := k.quotient(num, f.poly)
			if !ok {
				break
			}
			d, ok := k.quotient(den, f.poly)
			if !ok {
				break
			}
			num, den = n, d
		}
	}
	return num, den
}

func (k *ilField) add(x, y ilFrac) ilFrac {
	if x.isZero() {
		return y
	}
	if y.isZero() {
		return x
	}
	if spEqual(x.den, y.den) {
		return k.frac(x.num.add(y.num, 1), x.den)
	}
	return k.frac(k.mulPoly(x.num, y.den).add(k.mulPoly(y.num, x.den), 1), k.mulPoly(x.den, y.den))
}

func (k *ilField) neg(x ilFrac) ilFrac    { return ilFrac{x.num.neg(), x.den} }
func (k *ilField) sub(x, y ilFrac) ilFrac { return k.add(x, k.neg(y)) }

func (k *ilField) mul(x, y ilFrac) ilFrac {
	if x.isZero() || y.isZero() {
		return k.int(0)
	}
	return k.frac(k.mulPoly(x.num, y.num), k.mulPoly(x.den, y.den))
}

func (k *ilField) inv(x ilFrac) ilFrac    { return k.frac(x.den, x.num) }
func (k *ilField) div(x, y ilFrac) ilFrac { return k.mul(x, k.inv(y)) }

func (k *ilField) pow(x ilFrac, n int) ilFrac {
	if n < 0 {
		return k.pow(k.inv(x), -n)
	}
	if n > dfPowerLimit {
		k.env.fail("an exponent is too large")
	}
	out := k.int(1)
	for ; n > 0; n-- {
		out = k.mul(out, x)
	}
	return out
}

func (k *ilField) equal(x, y ilFrac) bool { return k.sub(x, y).isZero() }

// gcd is a common divisor of two nonzero polynomials, primitive: the greatest one unless the search
// for it was given up.
func (k *ilField) gcd(a, b *spPoly) *spPoly {
	if g, ok := k.decidedGCD(a, b); ok {
		return g
	}
	return spConst(dfOneRat)
}

func (k *ilField) primitive(p *spPoly) *spPoly {
	p = p.clone()
	p.scaleBy(new(big.Rat).Inv(spPrimitiveScale(p, k.g)))
	return p
}

func (k *ilField) degree(p *spPoly) int {
	_, d := spCoefficientsIn(p, k.s)
	return d
}

func (k *ilField) freeOfS(x ilFrac) bool { return k.degree(x.num) == 0 && k.degree(x.den) == 0 }

// splitContent writes p as the product of a polynomial free of s and one without such a factor.
func (k *ilField) splitContent(p *spPoly) (content, rest *spPoly) {
	coeffs, deg := spCoefficientsIn(p, k.s)
	if deg == 0 {
		return p, spConst(dfOneRat)
	}
	for d := deg; d >= 0; d-- { // in a fixed order
		c := coeffs[d]
		if c == nil {
			continue
		}
		if content == nil {
			content = k.primitive(c)
		} else {
			content = k.gcd(content, c)
		}
	}
	rest, ok := k.quotient(p, content)
	if !ok {
		return spConst(dfOneRat), p
	}
	return content, rest
}

// factorText writes a polynomial in s with the sign that makes its leading coefficient positive.
func (k *ilField) factorText(p *spPoly) string {
	coeffs, deg := spCoefficientsIn(p, k.s)
	if spPrimitiveScale(coeffs[deg].clone(), k.g).Sign() < 0 {
		p = p.neg()
	}
	return k.polyText(p)
}

// remember keeps the irreducible factors of a polynomial that divides a denominator. Factoring the
// parts of a product one by one is far cheaper than factoring the product.
func (k *ilField) remember(p *spPoly) {
	content, rest := k.splitContent(p)
	if factors, ok := k.irreducibles(content); ok {
		for _, f := range factors {
			k.given = appendNewPoly(k.given, f.poly)
		}
	}
	if k.degree(rest) == 0 {
		return
	}
	if factors, ok := k.allIrreducibles(rest); ok {
		for _, f := range factors {
			k.known = appendNewPoly(k.known, f.poly)
		}
	}
}

func appendNewPoly(list []*spPoly, p *spPoly) []*spPoly {
	for _, q := range list {
		if spEqual(p, q) {
			return list
		}
	}
	return append(list, p)
}

// factorsInS are the irreducible factors of p that contain s.
func (k *ilField) factorsInS(p *spPoly) []spPolyFactor {
	_, rest := k.splitContent(p)
	var out []spPolyFactor
	for _, f := range k.known {
		n := 0
		for k.degree(rest) > 0 {
			q, ok := k.quotient(rest, f)
			if !ok {
				break
			}
			rest = q
			n++
		}
		if n > 0 {
			out = append(out, spPolyFactor{f, n})
		}
	}
	if k.degree(rest) > 0 {
		factors, ok := k.allIrreducibles(rest)
		if !ok {
			what := k.factored
			if what == "" {
				what = "denominator"
			}
			k.env.fail(fmt.Sprintf("the %s %s could not be factored over the rational numbers", what, k.factorText(rest)))
		}
		for _, f := range factors {
			if k.degree(f.poly) > 0 {
				out = append(out, f)
			}
		}
	}
	return out
}

// ---- reading ----

// ilPart is R(s)*exp(-delay*s).
type ilPart struct{ delay, r ilFrac }

const ilNotRational = "the transform is not a rational function of "

func (k *ilField) read(e ast.Expr) []ilPart {
	k.env.tick(1)
	if !containsVariable(e, k.sName) {
		return []ilPart{{k.int(0), k.constant(e)}}
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return []ilPart{{k.int(0), k.name(k.sName, true)}}
	case *ast.UnaryExpr:
		parts := k.read(n.Expr)
		if n.Op == ast.UnaryMinus {
			for i := range parts {
				parts[i].r = k.neg(parts[i].r)
			}
		}
		return parts
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			parts, right := k.read(n.Left), k.read(n.Right)
			for _, p := range right {
				if n.Op == ast.BinarySub {
					p.r = k.neg(p.r)
				}
				parts = k.addPart(parts, p)
			}
			return parts
		case ast.BinaryMul:
			return k.product(k.read(n.Left), k.read(n.Right))
		case ast.BinaryDiv:
			k.rememberDivisor(n.Right)
			return k.product(k.read(n.Left), k.reciprocal(k.read(n.Right)))
		case ast.BinaryPow:
			if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == "e" {
				return k.exponential(n.Right)
			}
			if m, ok := spSmallInteger(n.Right); ok && m <= dfPowerLimit && m >= -dfPowerLimit {
				base := k.read(n.Left)
				if m < 0 {
					k.rememberDivisor(n.Left)
					base, m = k.reciprocal(base), -m
				}
				out := []ilPart{{k.int(0), k.int(1)}}
				for ; m > 0; m-- {
					out = k.product(out, base)
				}
				return out
			}
		}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "exp" && len(n.Args) == 1 {
			return k.exponential(n.Args[0])
		}
	}
	k.env.fail(ilNotRational + k.sName + " times exponentials exp(-a*" + k.sName + "): " + ast.Format(e))
	return nil
}

func (k *ilField) exponential(argument ast.Expr) []ilPart {
	u := k.read(argument)
	if len(u) == 1 && u[0].delay.isZero() && k.degree(u[0].r.den) == 0 && k.degree(u[0].r.num) <= 1 {
		c := k.inS(u[0].r)
		part := ilPart{k.int(0), k.int(1)}
		if len(c) > 1 {
			part.delay = k.neg(c[1])
		}
		if len(c) > 0 && !c[0].isZero() {
			part.r = k.name("exp("+k.text(c[0])+")", true)
		}
		return []ilPart{part}
	}
	k.env.fail(fmt.Sprintf("the exponent %s is not linear in %s", ast.Format(argument), k.sName))
	return nil
}

func (k *ilField) addPart(parts []ilPart, p ilPart) []ilPart {
	for i := range parts {
		if k.equal(parts[i].delay, p.delay) {
			parts[i].r = k.add(parts[i].r, p.r)
			return parts
		}
	}
	return append(parts, p)
}

func (k *ilField) product(a, b []ilPart) []ilPart {
	var out []ilPart
	for _, x := range a {
		for _, y := range b {
			out = k.addPart(out, ilPart{k.add(x.delay, y.delay), k.mul(x.r, y.r)})
		}
	}
	return out
}

func (k *ilField) reciprocal(parts []ilPart) []ilPart {
	var kept []ilPart
	for _, p := range parts {
		if !p.r.isZero() {
			kept = append(kept, p)
		}
	}
	switch len(kept) {
	case 0:
		k.env.fail("division by zero")
	case 1:
		return []ilPart{{k.neg(kept[0].delay), k.inv(kept[0].r)}}
	}
	k.env.fail("a denominator contains an exponential of " + k.sName + " in a sum")
	return nil
}

// rememberDivisor remembers the factors of a divisor as it was written.
func (k *ilField) rememberDivisor(e ast.Expr) {
	if n, ok := e.(*ast.BinaryExpr); ok && n.Op == ast.BinaryMul {
		k.rememberDivisor(n.Left)
		k.rememberDivisor(n.Right)
		return
	} else if ok && n.Op == ast.BinaryPow {
		if m, ok := spSmallInteger(n.Right); ok && m > 0 {
			k.rememberDivisor(n.Left)
			return
		}
	}
	for _, p := range k.read(e) {
		if !p.r.isZero() {
			k.remember(p.r.num)
		}
	}
}

// constant reads an expression that is free of s. What is not a rational function of symbols becomes
// a symbol of its own: u^(p/q) is (u^(1/q))^p, an identity of the principal values.
func (k *ilField) constant(e ast.Expr) ilFrac {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return k.rat(n.Value)
	case *ast.Symbol:
		return k.name(n.Name, true)
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return k.neg(k.constant(n.Expr))
		}
		return k.constant(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return k.add(k.constant(n.Left), k.constant(n.Right))
		case ast.BinarySub:
			return k.sub(k.constant(n.Left), k.constant(n.Right))
		case ast.BinaryMul:
			return k.mul(k.constant(n.Left), k.constant(n.Right))
		case ast.BinaryDiv:
			d := k.constant(n.Right)
			if d.isZero() {
				k.env.fail("division by zero")
			}
			k.remember(d.num)
			return k.mul(k.constant(n.Left), k.inv(d))
		case ast.BinaryPow:
			if q, ok := evalNumericRat(n.Right); ok && q != nil && q.Num().IsInt64() && q.Denom().IsInt64() {
				p, r := q.Num().Int64(), q.Denom().Int64()
				if p >= -dfPowerLimit && p <= dfPowerLimit {
					var base ilFrac
					switch r {
					case 1:
						base = k.constant(n.Left)
					case 2:
						base = k.name("sqrt("+ast.Format(n.Left)+")", true)
					default:
						base = k.name(fmt.Sprintf("%s^(1/%d)", spParen(ast.Format(n.Left)), r), false)
					}
					if p < 0 {
						if base.isZero() {
							k.env.fail("division by zero")
						}
						k.remember(base.num)
					}
					return k.pow(base, int(p))
				}
			}
		}
	case *ast.ComplexLiteral:
		if z, ok := complexLiteralExact(n); ok {
			return k.add(k.rat(z.re), k.mul(k.rat(z.im), k.name("i", true)))
		}
	}
	if _, call := e.(*ast.CallExpr); call {
		text, err := spExpandedText(e)
		if err != nil {
			text = ast.Format(e)
		}
		return k.name(text, true)
	}
	return k.name(ast.Format(e), false)
}

// ---- polynomials in s over K, by ascending powers ----

// inS are the coefficients of x, whose denominator is free of s.
func (k *ilField) inS(x ilFrac) []ilFrac {
	coeffs, deg := spCoefficientsIn(x.num, k.s)
	out := make([]ilFrac, deg+1)
	for d := range out {
		out[d] = k.int(0)
		if c := coeffs[d]; c != nil {
			out[d] = k.frac(c, x.den)
		}
	}
	return ilTrim(out)
}

func ilTrim(p []ilFrac) []ilFrac {
	for len(p) > 0 && p[len(p)-1].isZero() {
		p = p[:len(p)-1]
	}
	return p
}

func (k *ilField) polyMul(p, q []ilFrac) []ilFrac {
	if len(p) == 0 || len(q) == 0 {
		return nil
	}
	out := make([]ilFrac, len(p)+len(q)-1)
	for i := range out {
		out[i] = k.int(0)
	}
	for i := range p {
		for j := range q {
			out[i+j] = k.add(out[i+j], k.mul(p[i], q[j]))
		}
	}
	return ilTrim(out)
}

func (k *ilField) polySub(p, q []ilFrac) []ilFrac {
	out := make([]ilFrac, max(len(p), len(q)))
	for i := range out {
		out[i] = k.int(0)
		if i < len(p) {
			out[i] = p[i]
		}
		if i < len(q) {
			out[i] = k.sub(out[i], q[i])
		}
	}
	return ilTrim(out)
}

func (k *ilField) polyDivMod(p, q []ilFrac) (quo, rem []ilFrac) {
	rem = append([]ilFrac(nil), p...)
	if len(p) < len(q) {
		return nil, rem
	}
	quo = make([]ilFrac, len(p)-len(q)+1)
	lead := k.inv(q[len(q)-1])
	for d := len(quo) - 1; d >= 0; d-- {
		quo[d] = k.mul(rem[d+len(q)-1], lead)
		for j := range q {
			rem[d+j] = k.sub(rem[d+j], k.mul(quo[d], q[j]))
		}
	}
	return ilTrim(quo), ilTrim(rem)
}

// polyInverse is the inverse of p modulo m, for coprime p and m (extended Euclidean algorithm).
func (k *ilField) polyInverse(p, m []ilFrac) []ilFrac {
	_, r1 := k.polyDivMod(p, m)
	r0 := m
	var t0 []ilFrac
	t1 := []ilFrac{k.int(1)}
	for len(r1) > 1 {
		quo, rem := k.polyDivMod(r0, r1)
		r0, r1 = r1, rem
		t0, t1 = t1, k.polySub(t0, k.polyMul(quo, t1))
	}
	if len(r1) == 0 {
		k.env.fail("the partial fractions could not be computed")
	}
	_, out := k.polyDivMod(k.polyMul(t1, []ilFrac{k.inv(r1[0])}), m)
	return out
}

// ---- functions of t ----

// ilMode is exp(r*t)*(sum c[j]*t^j) for a linear factor s - r, and
// exp(r*t)*(C(t)*sum c[j]*t^j + S(t)*sum q[j]*t^j) for a quadratic factor (s - r)^2 + d.
type ilMode struct {
	quadratic bool
	r, d      ilFrac
	c, q      []ilFrac
	factor    *spPoly // the irreducible factor of the denominator that it belongs to
}

func (k *ilField) modeKeyEqual(a, b ilMode) bool {
	return a.quadratic == b.quadratic && k.equal(a.r, b.r) && (!a.quadratic || k.equal(a.d, b.d))
}

func (k *ilField) polyAdd(p, q []ilFrac) []ilFrac {
	return k.polySub(p, k.polyMul(q, []ilFrac{k.int(-1)}))
}

// addModes is f + c*h.
func (k *ilField) addModes(f []ilMode, c ilFrac, h []ilMode) []ilMode {
	if c.isZero() {
		return f
	}
	out := append([]ilMode(nil), f...)
	for _, m := range h {
		m.c, m.q = k.polyMul(m.c, []ilFrac{c}), k.polyMul(m.q, []ilFrac{c})
		found := false
		for i := range out {
			if k.modeKeyEqual(out[i], m) {
				out[i].c, out[i].q = k.polyAdd(out[i].c, m.c), k.polyAdd(out[i].q, m.q)
				found = true
				break
			}
		}
		if !found {
			out = append(out, m)
		}
	}
	kept := out[:0]
	for _, m := range out {
		if len(m.c)+len(m.q) > 0 {
			kept = append(kept, m)
		}
	}
	return kept
}

func (k *ilField) polyDerivative(p []ilFrac) []ilFrac {
	var out []ilFrac
	for j := 1; j < len(p); j++ {
		out = append(out, k.mul(k.int(int64(j)), p[j]))
	}
	return ilTrim(out)
}

// derivative is f' with respect to t.
func (k *ilField) derivative(f []ilMode) []ilMode {
	out := make([]ilMode, 0, len(f))
	for _, m := range f {
		c := k.polyAdd(k.polyDerivative(m.c), k.polyMul(m.c, []ilFrac{m.r}))
		q := k.polyAdd(k.polyDerivative(m.q), k.polyMul(m.q, []ilFrac{m.r}))
		if m.quadratic {
			c, q = k.polyAdd(c, m.q), k.polySub(q, k.polyMul(m.c, []ilFrac{m.d}))
		}
		m.c, m.q = c, q
		if len(c)+len(q) > 0 {
			out = append(out, m)
		}
	}
	return out
}

// atZero is f(0).
func (k *ilField) atZero(f []ilMode) ilFrac {
	sum := k.int(0)
	for _, m := range f {
		if len(m.c) > 0 {
			sum = k.add(sum, m.c[0])
		}
	}
	return sum
}

// derivativeInS is dx/ds.
func (k *ilField) derivativeInS(x ilFrac) ilFrac {
	num := k.mulPoly(k.derivativeIn(x.num, k.s), x.den).add(k.mulPoly(x.num, k.derivativeIn(x.den, k.s)), -1)
	return k.frac(num, k.mulPoly(x.den, x.den))
}

// derivativeIn is dp/dv.
func (k *ilField) derivativeIn(p *spPoly, v int) *spPoly {
	coeffs, deg := spCoefficientsIn(p, v)
	out := spZero()
	for j := 1; j <= deg; j++ {
		if c := coeffs[j]; c != nil {
			c = c.clone()
			c.scaleBy(big.NewRat(int64(j), 1))
			out = out.add(k.mulPoly(c, k.must(spGen(v).pow(j-1))), 1)
		}
	}
	return out
}

// transform is the Laplace transform of f.
func (k *ilField) transform(f []ilMode) ilFrac {
	total := k.int(0)
	add := func(coefficients []ilFrac, h ilFrac) {
		for j, c := range coefficients {
			if j > 0 {
				h = k.neg(k.derivativeInS(h))
			}
			total = k.add(total, k.mul(c, h))
		}
	}
	for _, m := range f {
		u := k.sub(k.name(k.sName, true), m.r)
		if !m.quadratic {
			add(m.c, k.inv(u))
			continue
		}
		den := k.inv(k.add(k.mul(u, u), m.d))
		add(m.c, k.mul(u, den))
		add(m.q, den)
	}
	return total
}

// inverse is the inverse transform of a rational function: the coefficients of delta(t), delta'(t),
// ..., and a function on t > 0, whose
// transform is recomputed and compared with x.
func (k *ilField) inverse(x ilFrac) (impulses []ilFrac, f []ilMode) {
	if x.isZero() {
		return nil, nil
	}
	one := spConst(dfOneRat)
	den := k.inS(ilFrac{x.den, one})
	lead := []ilFrac{k.inv(den[len(den)-1])}
	den = k.polyMul(den, lead)
	impulses, num := k.polyDivMod(k.polyMul(k.inS(ilFrac{x.num, one}), lead), den)
	var factors []spPolyFactor
	if len(den) > 1 {
		factors = k.factorsInS(x.den)
	}
	k.rememberDifferences(factors)
	degree := 0
	for _, factor := range factors {
		base := k.inS(ilFrac{factor.poly, one})
		if len(base) > 3 {
			k.env.fail(fmt.Sprintf("the denominator has the irreducible factor %s of degree %d in %s: only factors of degree 1 and 2 are inverted",
				k.factorText(factor.poly), len(base)-1, k.sName))
		}
		base = k.polyMul(base, []ilFrac{k.inv(base[len(base)-1])})
		power := []ilFrac{k.int(1)}
		for range factor.mult {
			power = k.polyMul(power, base)
		}
		others, remainder := k.polyDivMod(den, power)
		if len(remainder) > 0 {
			k.env.fail("internal check failed: a factor does not divide the denominator")
		}
		degree += len(power) - 1
		_, part := k.polyDivMod(k.polyMul(num, k.polyInverse(others, power)), power)
		mode := ilMode{quadratic: len(base) == 3, factor: factor.poly}
		half := big.NewRat(1, 2)
		var fk, gk [2][]ilFrac // the inverse transforms of (u^2 + d)^-j and u*(u^2 + d)^-j
		if mode.quadratic {
			mode.r = k.neg(k.mul(k.rat(half), base[1]))
			mode.d = k.sub(base[0], k.mul(mode.r, mode.r))
			fk[1], gk[0] = []ilFrac{k.int(1)}, []ilFrac{k.int(1)}
		} else {
			mode.r = k.neg(base[0])
		}
		// part = sum_j a_j*base^j, and a_j/base^(mult-j) is inverted for j = mult-1, ..., 0.
		digits := make([][]ilFrac, factor.mult)
		for j := range digits {
			part, digits[j] = k.polyDivMod(part, base)
		}
		factorial := big.NewRat(1, 1)
		t := []ilFrac{k.int(0), k.int(1)}
		for n := 1; n <= factor.mult; n++ {
			a := digits[factor.mult-n]
			if !mode.quadratic {
				if n > 1 {
					factorial.Mul(factorial, big.NewRat(int64(n-1), 1))
				}
				if len(a) > 0 {
					term := make([]ilFrac, n)
					for i := range term {
						term[i] = k.int(0)
					}
					term[n-1] = k.mul(a[0], k.rat(new(big.Rat).Inv(factorial)))
					mode.c = k.polyAdd(mode.c, term)
				}
				continue
			}
			if n > 1 {
				j := int64(n - 1)
				step := []ilFrac{k.rat(big.NewRat(1, 2*j))}
				odd := []ilFrac{k.int(2*j - 1)}
				over := []ilFrac{k.inv(k.mul(k.int(2*j), mode.d))}
				var fn, gn [2][]ilFrac
				for i := range fn {
					gn[i] = k.polyMul(step, k.polyMul(t, fk[i]))
					fn[i] = k.polyMul(over, k.polySub(k.polyMul(odd, fk[i]), k.polyMul(t, gk[i])))
				}
				fk, gk = fn, gn
			}
			// b1*s + b0 = b1*u + (b0 + b1*r)
			b0, b1 := k.int(0), k.int(0)
			if len(a) > 0 {
				b0 = a[0]
			}
			if len(a) > 1 {
				b1 = a[1]
			}
			b0 = k.add(b0, k.mul(b1, mode.r))
			for i, side := range []*[]ilFrac{&mode.c, &mode.q} {
				*side = k.polyAdd(*side, k.polyAdd(k.polyMul([]ilFrac{b0}, fk[i]), k.polyMul([]ilFrac{b1}, gk[i])))
			}
		}
		if !k.isPart(mode, num, power, others) {
			k.env.fail("internal check failed: a partial fraction does not match its inverse transform")
		}
		if len(mode.c)+len(mode.q) > 0 {
			f = append(f, mode)
		}
	}
	if degree != len(den)-1 {
		k.env.fail("internal check failed: the factors do not make up the denominator")
	}
	return impulses, f
}

// rememberDifferences remembers the factors of what the partial fractions divide by: the resultants
// of the factors in pairs, and the d of a repeated quadratic (s - r)^2 + d.
func (k *ilField) rememberDifferences(factors []spPolyFactor) {
	monic := make([][]ilFrac, len(factors))
	for i, f := range factors {
		base := k.inS(ilFrac{f.poly, spConst(dfOneRat)})
		if len(base) > 3 {
			return
		}
		monic[i] = k.polyMul(base, []ilFrac{k.inv(base[len(base)-1])})
	}
	hint := func(x ilFrac) {
		if x.isZero() {
			return
		}
		if factors, ok := k.irreducibles(x.num); ok {
			for _, f := range factors {
				k.hints = appendNewPoly(k.hints, f.poly)
			}
		}
	}
	for i, p := range monic {
		if len(p) == 3 && factors[i].mult > 1 {
			hint(k.sub(k.mul(k.int(4), p[0]), k.mul(p[1], p[1])))
		}
		for _, q := range monic[:i] {
			if len(p) > len(q) {
				p, q = q, p
			}
			switch {
			case len(q) == 2:
				hint(k.sub(p[0], q[0]))
			case len(p) == 2: // q(-p0)
				hint(k.add(k.sub(k.mul(p[0], p[0]), k.mul(q[1], p[0])), q[0]))
			default: // (p0 - q0)^2 + (p1 - q1)*(p1*q0 - p0*q1)
				u, v := k.sub(p[0], q[0]), k.sub(p[1], q[1])
				hint(k.add(k.mul(u, u), k.mul(v, k.sub(k.mul(p[1], q[0]), k.mul(p[0], q[1])))))
			}
			p = monic[i]
		}
	}
}

// isPart reports whether the transform of the mode is P/power with deg P < deg power and
// P*others = num modulo power. When this holds for every one of the coprime powers whose product is
// the denominator, the sum of the transforms is num/denominator modulo polynomials (Chinese
// remainder theorem) and, both being proper fractions, exactly.
func (k *ilField) isPart(mode ilMode, num, power, others []ilFrac) bool {
	image := k.transform([]ilMode{mode})
	one := spConst(dfOneRat)
	p, rest := k.polyDivMod(k.polyMul(k.inS(ilFrac{image.num, one}), power), k.inS(ilFrac{image.den, one}))
	if len(rest) > 0 || len(p) >= len(power) {
		return false
	}
	_, difference := k.polyDivMod(k.polySub(k.polyMul(p, others), num), power)
	return len(difference) == 0
}

// ---- the command ----

// InverseLaplaceResult is an inverse Laplace transform and the conditions on the symbols under which
// it holds.
type InverseLaplaceResult struct {
	Result     string
	Conditions []string
}

// InverseLaplaceWithConditions is InverseLaplaceString for transforms with symbols as well. What
// InverseLaplaceString answers keeps its answer. The rest is tried as a sum of rational functions
// times exponentials whose coefficients hold symbols, and the answer states what it needs of them:
// a != b when it divides by a - b. What the assumptions in force settle is not stated.
func InverseLaplaceWithConditions(expr, transformVar, timeVar string) (InverseLaplaceResult, error) {
	res, err := inverseLaplaceOlderRoutes(expr, transformVar, timeVar)
	if err == nil {
		return res, nil
	}
	transformVar = normalizeStandaloneVariable(transformVar, "s")
	timeVar, nameErr := transformOutputVariable("inverse_laplace", "time variable", timeVar, "t", transformVar, expr)
	parsed, parseErr := parseStandaloneExpr(expr)
	if nameErr != nil || parseErr != nil || exprRationalInVariable(parsed, transformVar) {
		return InverseLaplaceResult{}, err
	}
	if byRules, ok := inverseLaplaceByRules(parsed, transformVar, timeVar); ok {
		return byRules, nil
	}
	return InverseLaplaceResult{}, err
}

// inverseLaplaceOlderRoutes is the inverse by the tables of laplace_transform.go or by partial fractions with symbols.
func inverseLaplaceOlderRoutes(expr, transformVar, timeVar string) (InverseLaplaceResult, error) {
	res, err := inverseLaplaceTables(expr, transformVar, timeVar, "auto")
	if err == nil {
		return InverseLaplaceResult{Result: TidyDisplayString(res)}, nil
	}
	transformVar = normalizeStandaloneVariable(transformVar, "s")
	timeVar, nameErr := transformOutputVariable("inverse_laplace", "time variable", timeVar, "t", transformVar, expr)
	if nameErr != nil {
		return InverseLaplaceResult{}, err
	}
	parsed, parseErr := parseStandaloneExpr(expr)
	if parseErr != nil {
		return InverseLaplaceResult{}, err
	}
	out, why, ok := inverseLaplaceSymbolic(parsed, transformVar, timeVar)
	if ok {
		return out, nil
	}
	if strings.HasPrefix(why, ilNotRational) {
		return InverseLaplaceResult{}, err // it is of another kind; the first reason describes the kinds
	}
	return InverseLaplaceResult{}, errors.New("inverse_laplace: " + why)
}

func inverseLaplaceSymbolic(parsed ast.Expr, transformVar, timeVar string) (out InverseLaplaceResult, why string, ok bool) {
	why, ok = dfTry(func() {
		env := newAssumptionEnv()
		env.knowAssumptions()
		k := newIlField(env, transformVar)
		p := &ilPrinter{ilField: k}
		var items, plain []ilItem
		for _, part := range k.read(parsed) {
			if part.r.isZero() {
				continue
			}
			delay := k.delayText(part.delay)
			impulses, f := k.inverse(part.r)
			at := ilTime{name: timeVar}
			if delay != "" {
				at = ilTime{name: timeVar, minus: part.delay, shifted: true}
			}
			for j, c := range impulses {
				if c.isZero() {
					continue
				}
				body := impulseHead + "(" + p.timeText(at) + ")"
				if j > 0 {
					body = fmt.Sprintf("diff(%s, %s, %d)", body, timeVar, j)
				}
				items = append(items, ilItem{c: c, body: []string{body}})
			}
			own := p.items(f, at)
			if len(own) == 0 {
				continue
			}
			p.checkText(own, timeVar)
			if delay == "" {
				items = append(items, own...)
				continue
			}
			one := p.single(own)
			one.body = append([]string{"heaviside(" + p.timeText(at) + ")"}, one.body...)
			if one.exp != "" { // it is not to be joined with the undelayed exponentials
				one.body = append(one.body[:1:1], append([]string{one.exp}, one.body[1:]...)...)
				one.exp = ""
			}
			plain = append(plain, one)
		}
		out.Result = p.sum(append(items, plain...))
		out.Conditions = p.conditions()
	})
	return out, why, ok
}

// delayText is "" for no delay, and declines a delay that may be negative.
func (k *ilField) delayText(delay ilFrac) string {
	if delay.isZero() {
		return ""
	}
	text := k.text(delay)
	signs := k.signs(k.mulPoly(delay.num, delay.den))
	switch {
	case signs&dfNeg == 0:
		return text
	case signs == dfNeg:
		k.env.fail(fmt.Sprintf("the factor exp(%s) grows with %s: it is not part of the transform of a function on t > 0",
			k.text(k.neg(k.mul(delay, k.name(k.sName, true)))), k.sName))
	}
	k.env.fail(fmt.Sprintf("the factor exp(%s) is a delay only when %s is not negative, and its sign is not known: state it with --assume \"%s > 0\"",
		k.text(k.neg(k.mul(delay, k.name(k.sName, true)))), text, text))
	return ""
}
