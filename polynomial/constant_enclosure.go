package polynomial

// Rigorous enclosures of real constant expressions (Ferratica-gfzjs).
//
// The sequence commands decide "the limit equals the target" and "the sequence differs from the
// target" for constants such as pi, e, 1/sqrt(2), sin(1) and (1+1/n)^n's limit exp(1). An exact
// zero test (CertifyZeroInField) can only prove EQUALITY. To prove two constants DIFFERENT without
// leaning on a transcendence theorem, this file evaluates both sides by interval arithmetic and
// reports "differ" exactly when the two enclosures are disjoint.
//
// Every operation is rounded OUTWARD: lower endpoints with big.ToNegativeInf and upper endpoints
// with big.ToPositiveInf (big.Float.Add, Mul and Quo round their result according to the rounding
// mode of the receiver), so the true value always lies in the computed interval. The elementary
// functions are enclosed by Taylor or atanh series whose remainder is bounded explicitly:
//
//   - exp x:  x = 2^m y with |y| <= 1/2, exp y = sum_{k<N} y^k/k! + R with |R| <= 2|y|^N/N!
//     (because |y|/(N+1) <= 1/2 sums the tail as a geometric series), then m interval squarings;
//   - log x:  x = 2^k r with r in [3/4, 3/2), log r = 2 atanh z with z = (r-1)/(r+1), |z| <= 1/5,
//     atanh z = sum_{j<J} z^(2j+1)/(2j+1) + R with |R| <= |z|^(2J+1)/((2J+1)(1-z^2)); log 2 = 2 atanh(1/3);
//   - pi:     Machin's formula pi = 16 atan(1/5) - 4 atan(1/239);
//   - atan t: alternating series for |t| <= 1/4 (error below the first omitted term), reduced by
//     atan x = 2 atan(x / (1 + sqrt(1 + x^2))) otherwise;
//   - sin, cos: Taylor series, |R| <= |x|^M/M! (all derivatives are bounded by 1), for |x| <= 64;
//   - sinh, cosh, tanh from exp; tan = sin/cos; roots by integer k-th roots rounded outward.
//
// An expression the evaluator does not cover (a free symbol, a complex value, a radical of a
// negative number, a division by an interval containing 0, a function outside the list) is
// "not enclosed", which is never a verdict: callers treat it as undecided.
//
// Sources. The series are NIST Handbook of Mathematical Functions (Olver, Lozier, Boisvert, Clark;
// repo copy in CAS New Math Sources/Advanced special-function universe/NIST) 4.2.19 (exp), 4.19.1 and
// 4.19.2 (sin, cos), 4.24.3 (arctan, |z| <= 1) and 4.6.6 (ln(z + a) = ln a + 2 atanh(z/(2a + z)),
// which is the atanh series used here with a = 1 and z = r - 1). The outward-rounded interval
// operations are the validated arithmetic of Handbook section 3.1(ii), Interval Arithmetic. Machin's identity
// pi/4 = 4 atan(1/5) - atan(1/239) (J. Machin, 1706) is checked against reference digits in
// constant_enclosure_gfzjs_test.go.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// fiv is a closed interval [lo, hi] of big.Float endpoints.
type fiv struct{ lo, hi *big.Float }

type ivAbort struct{ why string }

// ivWorkLimit bounds the number of primitive operations of one enclosure, so that a pathological
// input ends in "not enclosed" instead of a long computation.
const ivWorkLimit = 400000

// ivMaxExponent bounds the integer powers and roots the evaluator forms.
const ivMaxExponent = 1 << 12

// ivMaxExpArgument bounds |x| in exp(x); ivMaxTrigArgument bounds |x| in sin(x) and cos(x).
const (
	ivMaxExpArgument  = 1 << 12
	ivMaxTrigArgument = 64
)

type ivCtx struct {
	p    uint
	work int
	ln2  *fiv
	pi   *fiv
	// box gives symbols a range of values instead of a number (boxEnclosure in definite_critical.go).
	box map[string]fiv
}

func (c *ivCtx) fail(why string) { panic(ivAbort{why}) }

func (c *ivCtx) tick() {
	c.work++
	if c.work > ivWorkLimit {
		c.fail("the enclosure needs too many operations")
	}
}

func (c *ivCtx) fl(mode big.RoundingMode) *big.Float {
	c.tick()
	return new(big.Float).SetPrec(c.p).SetMode(mode)
}

func (c *ivCtx) finite(f *big.Float) *big.Float {
	if f.IsInf() {
		c.fail("the enclosure overflowed")
	}
	return f
}

func (c *ivCtx) fromRat(q *big.Rat) fiv {
	return fiv{
		c.finite(c.fl(big.ToNegativeInf).SetRat(q)),
		c.finite(c.fl(big.ToPositiveInf).SetRat(q)),
	}
}

func (c *ivCtx) fromInt(k int64) fiv { return c.fromRat(big.NewRat(k, 1)) }

func floatMin(a, b *big.Float) *big.Float {
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}

func floatMax(a, b *big.Float) *big.Float {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

func floatAbs(a *big.Float) *big.Float { return new(big.Float).Abs(a) }

func (c *ivCtx) add(a, b fiv) fiv {
	return fiv{
		c.finite(c.fl(big.ToNegativeInf).Add(a.lo, b.lo)),
		c.finite(c.fl(big.ToPositiveInf).Add(a.hi, b.hi)),
	}
}

func (c *ivCtx) neg(a fiv) fiv {
	return fiv{new(big.Float).Neg(a.hi), new(big.Float).Neg(a.lo)}
}

func (c *ivCtx) sub(a, b fiv) fiv { return c.add(a, c.neg(b)) }

func (c *ivCtx) mul(a, b fiv) fiv {
	pairs := [4][2]*big.Float{{a.lo, b.lo}, {a.lo, b.hi}, {a.hi, b.lo}, {a.hi, b.hi}}
	var lo, hi *big.Float
	for _, pr := range pairs {
		l := c.finite(c.fl(big.ToNegativeInf).Mul(pr[0], pr[1]))
		h := c.finite(c.fl(big.ToPositiveInf).Mul(pr[0], pr[1]))
		if lo == nil {
			lo, hi = l, h
			continue
		}
		lo, hi = floatMin(lo, l), floatMax(hi, h)
	}
	return fiv{lo, hi}
}

func (c *ivCtx) sqr(a fiv) fiv {
	if a.lo.Sign() < 0 && a.hi.Sign() > 0 {
		m := floatMax(floatAbs(a.lo), a.hi)
		return fiv{new(big.Float), c.finite(c.fl(big.ToPositiveInf).Mul(m, m))}
	}
	return c.mul(a, a)
}

func (c *ivCtx) inv(a fiv) fiv {
	if a.lo.Sign() <= 0 && a.hi.Sign() >= 0 {
		c.fail("division by an interval containing zero")
	}
	one := big.NewFloat(1)
	l1 := c.finite(c.fl(big.ToNegativeInf).Quo(one, a.lo))
	l2 := c.finite(c.fl(big.ToNegativeInf).Quo(one, a.hi))
	h1 := c.finite(c.fl(big.ToPositiveInf).Quo(one, a.lo))
	h2 := c.finite(c.fl(big.ToPositiveInf).Quo(one, a.hi))
	return fiv{floatMin(l1, l2), floatMax(h1, h2)}
}

func (c *ivCtx) div(a, b fiv) fiv { return c.mul(a, c.inv(b)) }

// scale2 multiplies by 2^k exactly.
func (c *ivCtx) scale2(a fiv, k int) fiv {
	return fiv{new(big.Float).SetMantExp(a.lo, k), new(big.Float).SetMantExp(a.hi, k)}
}

// symmetricInterval returns the interval [-b, b] for b >= 0.
func symmetricInterval(b *big.Float) fiv {
	return fiv{new(big.Float).Neg(b), new(big.Float).Set(b)}
}

func absUpper(a fiv) *big.Float { return floatMax(floatAbs(a.lo), floatAbs(a.hi)) }

func (c *ivCtx) powInt(a fiv, k int64) fiv {
	if k > ivMaxExponent || k < -ivMaxExponent {
		c.fail("an integer power is too large to enclose")
	}
	if k < 0 {
		return c.inv(c.powInt(a, -k))
	}
	result := c.fromInt(1)
	base := a
	for k > 0 {
		if k&1 == 1 {
			result = c.mul(result, base)
		}
		k >>= 1
		if k > 0 {
			base = c.sqr(base)
		}
	}
	return result
}

// floorRootInt returns floor(n^(1/k)) for n >= 0.
func floorRootInt(n *big.Int, k int) *big.Int {
	if n.Sign() <= 0 {
		return new(big.Int)
	}
	if k == 1 {
		return new(big.Int).Set(n)
	}
	if k == 2 {
		return new(big.Int).Sqrt(n)
	}
	lo := big.NewInt(0)
	hi := new(big.Int).Lsh(big.NewInt(1), uint(n.BitLen()/k+1))
	kk := big.NewInt(int64(k))
	for lo.Cmp(hi) < 0 {
		mid := new(big.Int).Rsh(new(big.Int).Add(new(big.Int).Add(lo, hi), big.NewInt(1)), 1)
		if new(big.Int).Exp(mid, kk, nil).Cmp(n) <= 0 {
			lo = mid
		} else {
			hi = new(big.Int).Sub(mid, big.NewInt(1))
		}
	}
	return lo
}

func floorDivInt(a, b *big.Int) *big.Int { return new(big.Int).Div(a, b) }

func ceilDivInt(a, b *big.Int) *big.Int {
	q, r := new(big.Int).DivMod(a, b, new(big.Int))
	if r.Sign() != 0 {
		q.Add(q, big.NewInt(1))
	}
	return q
}

// rootFloat returns x^(1/k) for x >= 0 rounded down (up == false) or up to c.p bits.
func (c *ivCtx) rootFloat(x *big.Float, k int, up bool) *big.Float {
	if x.Sign() == 0 {
		return new(big.Float)
	}
	if k < 1 || k > 64 {
		c.fail("a root index is outside the supported range")
	}
	c.tick()
	exp := x.MantExp(nil) // x = mant * 2^exp with 0.5 <= mant < 1
	fl := exp / k
	if exp%k != 0 && exp < 0 {
		fl--
	}
	t := int(c.p) + 2 - fl // y*2^t has about p+2 bits
	r, _ := x.Rat(nil)
	num, den := new(big.Int).Set(r.Num()), new(big.Int).Set(r.Denom())
	if sh := k * t; sh >= 0 {
		num.Lsh(num, uint(sh))
	} else {
		den.Lsh(den, uint(-sh))
	}
	var n *big.Int
	if up {
		n = ceilDivInt(num, den)
	} else {
		n = floorDivInt(num, den)
	}
	y := floorRootInt(n, k)
	if up && new(big.Int).Exp(y, big.NewInt(int64(k)), nil).Cmp(n) < 0 {
		y.Add(y, big.NewInt(1))
	}
	mode := big.ToNegativeInf
	if up {
		mode = big.ToPositiveInf
	}
	f := c.fl(mode).SetInt(y)
	return new(big.Float).SetMantExp(f, -t)
}

func (c *ivCtx) rootIv(a fiv, k int) fiv {
	if a.lo.Sign() < 0 {
		c.fail("a root of a negative interval is not real on the principal branch")
	}
	return fiv{c.rootFloat(a.lo, k, false), c.rootFloat(a.hi, k, true)}
}

func (c *ivCtx) threshold() *big.Float {
	return new(big.Float).SetMantExp(big.NewFloat(1), -int(c.p)-8)
}

// atanhSeries encloses atanh z = sum z^(2j+1)/(2j+1) for an interval z with |z| <= 1/3.
func (c *ivCtx) atanhSeries(z fiv) fiv {
	z2 := c.sqr(z)
	power := z // z^(2j+1)
	sum := z
	thr := c.threshold()
	for j := 1; ; j++ {
		power = c.mul(power, z2)
		if absUpper(power).Cmp(thr) < 0 {
			// tail <= |z|^(2j+1)/((2j+1)(1-z^2)) <= (9/8) |z|^(2j+1)
			bound := c.fl(big.ToPositiveInf).Mul(absUpper(power), big.NewFloat(1.125))
			return c.add(sum, symmetricInterval(bound))
		}
		term := c.div(power, c.fromInt(int64(2*j+1)))
		sum = c.add(sum, term)
		if j > 4*int(c.p)+64 {
			c.fail("the atanh series did not converge")
		}
	}
}

func (c *ivCtx) ln2Iv() fiv {
	if c.ln2 == nil {
		third := c.div(c.fromInt(1), c.fromInt(3))
		v := c.scale2(c.atanhSeries(third), 1)
		c.ln2 = &v
	}
	return *c.ln2
}

// atanSeries encloses atan t for an interval t with |t| <= 1/4 by the alternating series.
func (c *ivCtx) atanSeries(t fiv) fiv {
	t2 := c.sqr(t)
	power := t
	sum := t
	thr := c.threshold()
	for j := 1; ; j++ {
		power = c.mul(power, t2)
		if absUpper(power).Cmp(thr) < 0 {
			return c.add(sum, symmetricInterval(absUpper(power)))
		}
		term := c.div(power, c.fromInt(int64(2*j+1)))
		if j%2 == 1 {
			term = c.neg(term)
		}
		sum = c.add(sum, term)
		if j > 4*int(c.p)+64 {
			c.fail("the arctangent series did not converge")
		}
	}
}

func (c *ivCtx) piIv() fiv {
	if c.pi == nil {
		a5 := c.atanSeries(c.div(c.fromInt(1), c.fromInt(5)))
		a239 := c.atanSeries(c.div(c.fromInt(1), c.fromInt(239)))
		v := c.sub(c.scale2(a5, 4), c.scale2(a239, 2))
		c.pi = &v
	}
	return *c.pi
}

// atanPoint encloses atan x for the exact value x of a big.Float.
func (c *ivCtx) atanPoint(x *big.Float) fiv {
	xi := fiv{x, x}
	if floatAbs(x).Cmp(big.NewFloat(0.25)) <= 0 {
		return c.atanSeries(xi)
	}
	s := c.rootIv(c.add(c.fromInt(1), c.sqr(xi)), 2)
	t := c.div(xi, c.add(c.fromInt(1), s))
	return c.scale2(c.atanIv(t), 1)
}

func (c *ivCtx) atanIv(a fiv) fiv {
	return fiv{c.atanPoint(a.lo).lo, c.atanPoint(a.hi).hi}
}

// expPoint encloses exp x for the exact value x of a big.Float.
func (c *ivCtx) expPoint(x *big.Float) fiv {
	if x.Sign() == 0 {
		return c.fromInt(1)
	}
	if floatAbs(x).Cmp(big.NewFloat(ivMaxExpArgument)) > 0 {
		c.fail("the argument of exp is too large to enclose")
	}
	m := 0
	for y := floatAbs(x); y.Cmp(big.NewFloat(0.5)) > 0; y = new(big.Float).SetMantExp(y, -1) {
		m++
	}
	// Work with m extra bits: squaring m times doubles the relative width m times.
	cc := *c
	cc.p = c.p + uint(m) + 16
	cc.work = 0
	y := fiv{new(big.Float).SetMantExp(x, -m), new(big.Float).SetMantExp(x, -m)}
	sum := cc.fromInt(1)
	term := cc.fromInt(1)
	thr := cc.threshold()
	for k := 1; ; k++ {
		term = cc.div(cc.mul(term, y), cc.fromInt(int64(k)))
		if absUpper(term).Cmp(thr) < 0 {
			tail := cc.fl(big.ToPositiveInf).Mul(absUpper(term), big.NewFloat(2))
			sum = cc.add(sum, symmetricInterval(tail))
			break
		}
		sum = cc.add(sum, term)
		if k > 4*int(cc.p)+64 {
			c.fail("the exp series did not converge")
		}
	}
	for i := 0; i < m; i++ {
		sum = cc.sqr(sum)
	}
	c.work += cc.work
	return sum
}

func (c *ivCtx) expIv(a fiv) fiv {
	return fiv{c.expPoint(a.lo).lo, c.expPoint(a.hi).hi}
}

// logPoint encloses log x for the exact value x > 0 of a big.Float.
func (c *ivCtx) logPoint(x *big.Float) fiv {
	if x.Sign() <= 0 {
		c.fail("the logarithm of a non-positive number is not real")
	}
	mant := new(big.Float)
	e := x.MantExp(mant) // x = mant * 2^e, mant in [0.5, 1)
	r := mant
	k := e
	if mant.Cmp(big.NewFloat(0.75)) < 0 {
		r = new(big.Float).SetMantExp(mant, 1)
		k = e - 1
	}
	ri := fiv{r, r}
	z := c.div(c.sub(ri, c.fromInt(1)), c.add(ri, c.fromInt(1)))
	logR := c.scale2(c.atanhSeries(z), 1)
	if k == 0 {
		return logR
	}
	kl := c.fromInt(int64(k))
	return c.add(c.mul(kl, c.ln2Iv()), logR)
}

func (c *ivCtx) logIv(a fiv) fiv {
	if a.lo.Sign() <= 0 {
		c.fail("the logarithm of a non-positive number is not real")
	}
	return fiv{c.logPoint(a.lo).lo, c.logPoint(a.hi).hi}
}

// sinCosPoint encloses sin x (sine == true) or cos x for the exact value x of a big.Float.
func (c *ivCtx) sinCosPoint(x *big.Float, sine bool) fiv {
	if floatAbs(x).Cmp(big.NewFloat(ivMaxTrigArgument)) > 0 {
		c.fail("the argument of sin or cos is too large to enclose")
	}
	xf, _ := x.Float64()
	if xf < 0 {
		xf = -xf
	}
	cc := *c
	cc.p = c.p + uint(1.5*xf) + 24 // the terms grow to about e^|x| before they decay
	cc.work = 0
	xi := fiv{x, x}
	x2 := cc.sqr(xi)
	var term fiv
	first := 1
	if sine {
		term, first = xi, 2
	} else {
		term = cc.fromInt(1)
	}
	sum := term
	thr := cc.threshold()
	// Terms: sin has x^(2j+1)/(2j+1)!, cos has x^(2j)/(2j)!; the step from one to the next
	// multiplies by -x^2/(d1*d2) with d1 = first + 2j - 1 ... d2 = d1 + 1.
	d := first
	for j := 0; ; j++ {
		d1, d2 := int64(d), int64(d+1)
		next := cc.neg(cc.div(cc.mul(term, x2), cc.fromInt(d1*d2)))
		// |next| = |x|^M/M! with M the degree of the next omitted term, a bound of the remainder.
		if absUpper(next).Cmp(thr) < 0 && float64(d) > xf {
			sum = cc.add(sum, symmetricInterval(absUpper(next)))
			break
		}
		sum = cc.add(sum, next)
		term = next
		d += 2
		if j > 8*int(cc.p)+256 {
			c.fail("the trigonometric series did not converge")
		}
	}
	c.work += cc.work
	return sum
}

// lipschitzTrig encloses sin or cos on an interval by the value at the midpoint and the radius
// (|sin'| <= 1, |cos'| <= 1).
func (c *ivCtx) lipschitzTrig(a fiv, sine bool) fiv {
	mid := c.fl(big.ToNearestEven).Add(a.lo, a.hi)
	mid = new(big.Float).SetMantExp(mid, -1)
	radius := floatMax(
		c.finite(c.fl(big.ToPositiveInf).Sub(a.hi, mid)),
		c.finite(c.fl(big.ToPositiveInf).Sub(mid, a.lo)),
	)
	v := c.sinCosPoint(mid, sine)
	return c.add(v, symmetricInterval(radius))
}

func (c *ivCtx) ratIsSmallInt(q *big.Rat) (int64, bool) {
	if !q.IsInt() || !q.Num().IsInt64() {
		return 0, false
	}
	k := q.Num().Int64()
	if k > ivMaxExponent || k < -ivMaxExponent {
		return 0, false
	}
	return k, true
}

// eval encloses the real principal-branch value of expr; env gives exact rational values of free
// symbols. It panics with ivAbort when the expression is outside the supported class.
func (c *ivCtx) eval(expr ast.Expr, env map[string]*big.Rat) fiv {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			c.fail("an empty number")
		}
		return c.fromRat(n.Value)
	case *ast.Symbol:
		if n == nil {
			c.fail("an empty symbol")
		}
		if q, ok := env[n.Name]; ok {
			return c.fromRat(q)
		}
		if iv, ok := c.box[n.Name]; ok {
			return iv
		}
		switch strings.ToLower(n.Name) {
		case "pi":
			return c.piIv()
		case "e":
			return c.expIv(c.fromInt(1))
		}
		c.fail("the symbol " + n.Name + " has no value")
	case *ast.UnaryExpr:
		if n == nil {
			c.fail("an empty expression")
		}
		inner := c.eval(n.Expr, env)
		switch n.Op {
		case ast.UnaryPlus:
			return inner
		case ast.UnaryMinus:
			return c.neg(inner)
		}
		c.fail("an unsupported unary operator")
	case *ast.BinaryExpr:
		if n == nil {
			c.fail("an empty expression")
		}
		switch n.Op {
		case ast.BinaryAdd:
			return c.add(c.eval(n.Left, env), c.eval(n.Right, env))
		case ast.BinarySub:
			return c.sub(c.eval(n.Left, env), c.eval(n.Right, env))
		case ast.BinaryMul:
			return c.mul(c.eval(n.Left, env), c.eval(n.Right, env))
		case ast.BinaryDiv:
			return c.div(c.eval(n.Left, env), c.eval(n.Right, env))
		case ast.BinaryPow:
			return c.evalPow(n, env)
		}
		c.fail("an unsupported operator")
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			return c.rootNumberIv(n)
		}
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			c.fail("an unsupported function application")
		}
		return c.evalCall(strings.ToLower(n.Callee.Name), c.eval(n.Args[0], env))
	}
	c.fail("an unsupported expression")
	return fiv{}
}

func (c *ivCtx) evalPow(n *ast.BinaryExpr, env map[string]*big.Rat) fiv {
	base := c.eval(n.Left, env)
	if constantExactCostIsModest(n.Right) {
		if q, ok := evalNumericRationalConstant(n.Right); ok {
			if k, ok := c.ratIsSmallInt(q); ok {
				return c.powInt(base, k)
			}
			if q.Denom().IsInt64() && q.Denom().Int64() <= 64 && q.Num().IsInt64() {
				root := c.rootIv(base, int(q.Denom().Int64()))
				return c.powInt(root, q.Num().Int64())
			}
			c.fail("a rational exponent is outside the supported range")
		}
	}
	exponent := c.eval(n.Right, env)
	if base.lo.Sign() <= 0 {
		c.fail("a power with a base that is not positive and an exponent that is not a rational number")
	}
	return c.expIv(c.mul(exponent, c.logIv(base)))
}

func (c *ivCtx) evalCall(name string, arg fiv) fiv {
	switch name {
	case "sqrt":
		return c.rootIv(arg, 2)
	case "cbrt":
		return c.rootIv(arg, 3)
	case "exp":
		return c.expIv(arg)
	case "log", "ln":
		return c.logIv(arg)
	case "sin":
		return c.lipschitzTrig(arg, true)
	case "cos":
		return c.lipschitzTrig(arg, false)
	case "tan":
		return c.div(c.lipschitzTrig(arg, true), c.lipschitzTrig(arg, false))
	case "atan", "arctan":
		return c.atanIv(arg)
	case "sinh", "cosh", "tanh":
		e := c.expIv(arg)
		ei := c.inv(e)
		switch name {
		case "sinh":
			return c.scale2(c.sub(e, ei), -1)
		case "cosh":
			return c.scale2(c.add(e, ei), -1)
		}
		e2 := c.sqr(e)
		return c.div(c.sub(e2, c.fromInt(1)), c.add(e2, c.fromInt(1)))
	case "abs":
		switch {
		case arg.lo.Sign() >= 0:
			return arg
		case arg.hi.Sign() <= 0:
			return c.neg(arg)
		}
		return fiv{new(big.Float), absUpper(arg)}
	}
	c.fail("the function " + name + " is not enclosed")
	return fiv{}
}

// constantEnclosure encloses the real value of expr at c.p bits of working precision. ok is false
// when the expression is outside the supported class (see the file comment).
func constantEnclosure(expr ast.Expr, env map[string]*big.Rat, prec uint) (enclosure fiv, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if _, abort := r.(ivAbort); abort {
				enclosure, ok = fiv{}, false
				return
			}
			panic(r)
		}
	}()
	if expr == nil || !constantExactCostIsModest(expr) {
		return fiv{}, false
	}
	c := &ivCtx{p: prec}
	return c.eval(expr, env), true
}

func (a fiv) disjointFrom(b fiv) bool {
	return a.hi.Cmp(b.lo) < 0 || b.hi.Cmp(a.lo) < 0
}

// constantEnclosurePrecisions are the working precisions (in bits) tried in turn.
var constantEnclosurePrecisions = []uint{96, 384, 1536}

// constantsProvablyDiffer reports whether the real principal-branch values of a and b are
// certified different: some precision gives disjoint enclosures. env gives rational values of free
// symbols for the two expressions (nil when there are none).
func constantsProvablyDiffer(a, b ast.Expr, env map[string]*big.Rat) bool {
	for _, prec := range constantEnclosurePrecisions {
		ea, okA := constantEnclosure(a, env, prec)
		eb, okB := constantEnclosure(b, env, prec)
		if !okA || !okB {
			return false
		}
		if ea.disjointFrom(eb) {
			return true
		}
	}
	return false
}
