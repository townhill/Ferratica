package polynomial

import (
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// The functions of the digits evaluator (answer_digits.go). Every function that AnswerEvaluator knows is here, with the
// same conventions on branch cuts, besides binomial, atan2, zeta(s) and the Bessel functions.

// digitsFunction evaluates a function whose arguments are numbers.
type digitsFunction func(c ball.Ctx, a []ball.Complex) ball.Complex

func ofOne(f func(ball.Ctx, ball.Complex) ball.Complex) digitsFunction {
	return func(c ball.Ctx, a []ball.Complex) ball.Complex { return f(c, a[0]) }
}

func ofTwo(f func(ball.Ctx, ball.Complex, ball.Complex) ball.Complex) digitsFunction {
	return func(c ball.Ctx, a []ball.Complex) ball.Complex { return f(c, a[0], a[1]) }
}

// ofReciprocal is z -> f(1/z), the reading of arccot, arcsec, arccsc and their hyperbolic counterparts (NIST Handbook
// 4.23.7-4.23.9, 4.37.7-4.37.9).
func ofReciprocal(f func(ball.Ctx, ball.Complex) ball.Complex) digitsFunction {
	return func(c ball.Ctx, a []ball.Complex) ball.Complex {
		if a[0].IsZero() {
			fail(ball.Undefined, "undefined: the reciprocal of 0")
		}
		return f(c, c.Div(ball.FromInt(1), a[0]))
	}
}

// fresnelOf is one of the two Fresnel integrals.
func fresnelOf(sine bool) digitsFunction {
	return func(c ball.Ctx, a []ball.Complex) ball.Complex {
		cosine, s := c.Fresnel(a[0])
		if sine {
			return s
		}
		return cosine
	}
}

// digitsFunctions are the functions by their key in ast/functions.go, for each number of arguments.
var digitsFunctions = [5]map[string]digitsFunction{
	1: {
		"sqrt": ofOne(ball.Ctx.Sqrt), "log": ofOne(ball.Ctx.Log),
		"arcsin": ofOne(ball.Ctx.Asin), "arccos": ofOne(ball.Ctx.Acos), "arctan": ofOne(ball.Ctx.Atan),
		"arccot": ofReciprocal(ball.Ctx.Atan), "arcsec": ofReciprocal(ball.Ctx.Acos), "arccsc": ofReciprocal(ball.Ctx.Asin),
		"arcsinh": ofOne(ball.Ctx.Asinh), "arccosh": ofOne(ball.Ctx.Acosh), "arctanh": ofOne(ball.Ctx.Atanh),
		"arccoth": ofReciprocal(ball.Ctx.Atanh), "arcsech": ofReciprocal(ball.Ctx.Acosh), "arccsch": ofReciprocal(ball.Ctx.Asinh),
		"erf": ofOne(ball.Ctx.Erf), "erfc": ofOne(ball.Ctx.Erfc), "erfi": ofOne(ball.Ctx.Erfi),
		"fresnels": fresnelOf(true), "fresnelc": fresnelOf(false),
		"ei": ofOne(ball.Ctx.Ei), "li": ofOne(ball.Ctx.Li),
		"si": ofOne(ball.Ctx.Si), "ci": ofOne(ball.Ctx.Ci), "shi": ofOne(ball.Ctx.Shi), "chi": ofOne(ball.Ctx.Chi),
		"gamma": ofOne(ball.Ctx.Gamma), "loggamma": ofOne(ball.Ctx.LogGamma), "digamma": ofOne(ball.Ctx.Digamma),
		"factorial": ofOne(func(c ball.Ctx, z ball.Complex) ball.Complex { return c.Gamma(c.Add(z, ball.FromInt(1))) }),
		"zeta":      ofOne(ball.Ctx.Zeta), "lambertw": ofOne(ball.Ctx.LambertW), "dilog": ofOne(dilogBall),
		"elliptick": func(c ball.Ctx, a []ball.Complex) ball.Complex {
			return c.EllipticF(wholeElliptic(a[0], ball.FromInt(0)))
		},
		"completeelliptice": func(c ball.Ctx, a []ball.Complex) ball.Complex {
			return c.EllipticE(wholeElliptic(a[0], ball.FromInt(0)))
		},
		"trigamma": ofOne(func(c ball.Ctx, z ball.Complex) ball.Complex { return c.Polygamma(1, z) }),
		"clausen2": ofOne(ball.Ctx.Clausen2), "ti2": ofOne(ball.Ctx.ArctanIntegral), "harmonic": ofOne(ball.Ctx.Harmonic),
		"erfinv": ofOne(ball.Ctx.ErfInv), "erfcinv": ofOne(ball.Ctx.ErfcInv),
		"airyai": ofOne(ball.Ctx.AiryAi), "airybi": ofOne(ball.Ctx.AiryBi),
		"airyaiprime": ofOne(ball.Ctx.AiryAiPrime), "airybiprime": ofOne(ball.Ctx.AiryBiPrime),
	},
	2: {
		"polylog": ofTwo(ball.Ctx.Polylog), "expintegrale": ofTwo(ball.Ctx.ExpIntegralE), "gammainc": ofTwo(ball.Ctx.GammaUpper),
		"hurwitzzeta": ofTwo(ball.Ctx.HurwitzZeta), "polygamma": polygammaBall,
		"besselj": ofTwo(ball.Ctx.BesselJ), "bessely": ofTwo(ball.Ctx.BesselY),
		"besseli": ofTwo(ball.Ctx.BesselI), "besselk": ofTwo(ball.Ctx.BesselK),
		"besselj_zero": ofTwo(ball.Ctx.BesselJZero), "bessely_zero": ofTwo(ball.Ctx.BesselYZero), // of an order and an index
		"completeellipticpi": func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.EllipticPi(wholeElliptic(a[1], a[0])) },
		"beta":               ofTwo(ball.Ctx.Beta), "lambertw": lambertBall, "struveh": ofTwo(ball.Ctx.StruveH),
		"jacobisn": ofTwo(ball.Ctx.JacobiSN), "jacobicn": ofTwo(ball.Ctx.JacobiCN), "jacobidn": ofTwo(ball.Ctx.JacobiDN),
		"legendrep": ofTwo(ball.Ctx.LegendreP), "hermiteh": ofTwo(ball.Ctx.HermiteH),
		"chebyshevt": ofTwo(ball.Ctx.ChebyshevT), "chebyshevu": ofTwo(ball.Ctx.ChebyshevU),
		"laguerrel":          func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.LaguerreL(a[0], ball.FromInt(0), a[1]) },
		"paraboliccylinderu": ofTwo(ball.Ctx.ParabolicU), "paraboliccylinderv": ofTwo(ball.Ctx.ParabolicV),
		"paraboliccylinderd": ofTwo(ball.Ctx.ParabolicD),
	},
	3: {
		"hypergeometric1f1": kummerBall,
		"hypergeometricu":   func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.HypergeometricU(a[0], a[1], a[2]) },
		"laguerrel":         func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.LaguerreL(a[0], a[1], a[2]) },
		"gegenbauerc":       func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.GegenbauerC(a[0], a[1], a[2]) },
	},
	4: {
		"hypergeometric2f1": gaussBall,
		"jacobip":           func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.JacobiP(a[0], a[1], a[2], a[3]) },
	},
}

// wholeElliptic are the arguments of a complete elliptic integral.
func wholeElliptic(m, n ball.Complex) ball.EllipticArgs {
	return ball.EllipticArgs{T: ball.FromInt(1), M: m, N: n}
}

func dilogBall(c ball.Ctx, z ball.Complex) ball.Complex { return c.Polylog(ball.FromInt(2), z) }

func kummerBall(c ball.Ctx, a []ball.Complex) ball.Complex {
	return c.Hypergeometric(a[:1], a[1:2], a[2])
}

func gaussBall(c ball.Ctx, a []ball.Complex) ball.Complex {
	return c.Hypergeometric(a[:2], a[2:3], a[3])
}

func polygammaBall(c ball.Ctx, a []ball.Complex) ball.Complex {
	return c.Polygamma(integerBall(a[0], "order of a polygamma function", -1000, 100000), a[1])
}

func lambertBall(c ball.Ctx, a []ball.Complex) ball.Complex {
	return c.LambertWn(integerBall(a[0], "branch of Lambert's function", -1<<30, 1<<30), a[1])
}

// integerBall is the integer a ball is, from least to largest. what names it in the reason of a failure.
func integerBall(v ball.Complex, what string, least, largest int64) int {
	if !v.IsReal() || !v.Re.Exact() {
		if n, holds := v.Re.Nearest(); holds && n.IsInt64() && v.Im.HasZero() {
			fail(ball.Precision, "whether the %s is an integer is not decided", what)
		}
		fail(ball.Unsupported, "the %s is not an integer", what)
	}
	x := v.Re.Mid()
	n, _ := x.Int64()
	if !x.IsInt() || n > largest || n < least {
		fail(ball.Unsupported, "the %s is not an integer, or too large", what)
	}
	return int(n)
}

// digitsEntire are the functions of one argument without a branch cut: a real argument gives a real value.
var digitsEntire = map[string]bool{
	"exp": true, "sin": true, "cos": true, "tan": true, "sec": true, "csc": true, "cot": true, "sinh": true, "cosh": true,
	"tanh": true, "coth": true, "sech": true, "csch": true, "erf": true, "erfc": true, "erfi": true, "fresnels": true,
	"fresnelc": true, "si": true, "shi": true, "gamma": true, "digamma": true, "factorial": true, "trigamma": true, "harmonic": true,
	"airyai": true, "airybi": true, "airyaiprime": true, "airybiprime": true,
}

// digitsRealOnly are the functions for which safeCall answers for real values only: conjugation changes the branch of
// lambertw(n, z), and the cuts of Cl_2 are lines Re z = 2*pi*k.
var digitsRealOnly = map[string]bool{"clausen2": true, "erfinv": true, "erfcinv": true}

// digitsImaginaryCuts are the functions with a branch cut on the imaginary axis.
var digitsImaginaryCuts = map[string]bool{
	"arctan": true, "arccot": true, "arcsinh": true, "arccsch": true, "ti2": true,
}

// call evaluates a function.
func (d *digitsRun) call(n *digitsNode) (digitsNumber, bool) {
	name := ast.FunctionKey(n.name, len(n.kids))
	if v, ok := d.stepCall(n, name); ok {
		return v, safeOperands(n)
	}
	if n.partCall != "" {
		return d.part(n), true // its keys hold on a cut: setKeys
	}
	switch name {
	case "ellipticf", "elliptice", "ellipticpi", "elliptick", "completeelliptice", "completeellipticpi":
		if v, ok := d.elliptic(n, name); ok {
			return v, false
		}
	case "omega":
		if len(n.kids) == 2 {
			degree, ok1 := d.value(n.kids[0]).rat()
			k, ok2 := d.value(n.kids[1]).rat()
			if ok1 && ok2 && degree.IsInt() && k.IsInt() && degree.Sign() > 0 {
				turn := new(big.Rat).Quo(k, degree)
				sin, cos := d.sinCosPi(turn.Add(turn, turn))
				return d.add(cos, d.mul(sin, d.exact(digitsLinear{gaussianInt(0, 1), gaussianInt(0, 0)})), false), false
			}
		}
	case "hypergeometricpfq", "hypergeometric":
		if len(n.kids) == 3 && n.kids[0].op == digitsList && n.kids[1].op == digitsList {
			return d.hypergeometric(n)
		}
	}
	for _, k := range n.kids {
		if k.op == digitsList {
			fail(ball.Unsupported, "unsupported call shape: %s with a list", n.name)
		}
	}
	args := make([]digitsNumber, len(n.kids))
	for i, k := range n.kids {
		args[i] = d.value(k)
	}
	if v, ok := d.elementary(n, name, args); ok {
		return v, d.safeCall(n, name, v.b)
	}
	var f digitsFunction
	switch {
	case name == "appellf1" && len(args) == 6:
		if !d.differsByOne(n.kids[3], n.kids[0], args[3], args[0]) {
			fail(ball.Unsupported, "AppellF1(a, b, c, d, x, y) has a numeric value only for d = a + 1")
		}
		f = func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.AppellF1(a[0], a[1], a[2], a[4], a[5]) }
	case name == "gammalower" && len(args) == 2:
		fail(ball.Unsupported, "unsupported call shape: the incomplete gamma function is GammaInc(s, z)")
	case name == "lambertw" && len(args) == 2:
		if n1, ok := args[0].rat(); ok && n1.Cmp(big.NewRat(-1, 1)) == 0 && d.atLambertEdge(n.kids[1].e, args[1]) {
			return d.integer(-1), true
		}
		f = lambertBall
	case name == "clausen2" && len(args) == 1 && isMultipleOfPi(args[0]):
		return d.integer(0), true
	case name == "binomial" && len(args) == 2:
		return d.binomial(n, args), false
	case name == "atan2" && len(args) == 2:
		return d.atan2(n, args), safeOperands(n)
	case len(args) < len(digitsFunctions):
		f = digitsFunctions[len(args)][name]
	}
	if f == nil {
		for count, table := range digitsFunctions {
			if table[ast.FunctionKey(n.name, count)] != nil {
				fail(ball.Unsupported, "unsupported call shape: %s with %d arguments", n.name, len(args))
			}
		}
		fail(ball.Unsupported, "unsupported function %s", n.name)
	}
	v := inexact(d.apply(n.kids, args, f))
	return v, d.safeCall(n, name, v.b)
}

// safeOperands reports that no operand was evaluated on a branch cut. A real value does not make up for one that was:
// -i*log(-1) is pi, and its conjugate expression i*log(-1) is not pi, but -pi.
func safeOperands(n *digitsNode) bool {
	return !slices.ContainsFunc(n.kids, func(k *digitsNode) bool { return !k.safe })
}

// safeCall reports that f(conj z) = conj f(z) holds at the arguments: they are off the branch cuts.
func (d *digitsRun) safeCall(n *digitsNode, name string, v ball.Complex) bool {
	real, entire := true, digitsEntire[name] && len(n.kids) == 1 // GAMMA(s, z) has a cut
	realOnly := digitsRealOnly[name] || name == "lambertw" && len(n.kids) == 2
	for _, k := range n.kids {
		if !k.safe {
			return false
		}
		z := k.v.b
		if !z.IsReal() {
			if realOnly {
				return false
			}
			real = false
			if s, known := z.Im.Sign(); !entire && (!known || s == 0) {
				return false
			}
			if s, known := z.Re.Sign(); digitsImaginaryCuts[name] && (!known || s == 0) {
				return false
			}
		}
	}
	if entire {
		return true
	}
	if real {
		return v.IsReal()
	}
	// of several arguments, one off the real line does not keep another off a cut
	return len(n.kids) == 1 || !slices.ContainsFunc(n.kids, func(k *digitsNode) bool {
		return k.v.b.IsReal() && k.op != digitsNumberOp
	})
}

// apply evaluates a function. Where the balls do not decide a branch, a pole or an integer order, the exact side
// is asked what the arguments are.
func (d *digitsRun) apply(kids []*digitsNode, args []digitsNumber, f digitsFunction) ball.Complex {
	balls := make([]ball.Complex, len(args))
	for i, a := range args {
		balls[i] = a.b
	}
	var v ball.Complex
	stopped := ball.Catch(func() { v = f(d.c, balls) })
	if stopped == nil {
		return v
	}
	if stopped.Kind != ball.Precision || d.round < 2 {
		panic(stopped)
	}
	changed := false
	for i, k := range kids {
		if b, ok := d.settle(k.e, args[i]); ok {
			balls[i], changed = b, true
		}
	}
	if !changed {
		panic(stopped)
	}
	return f(d.c, balls)
}

// settle is the value of e as the exact side knows it, where that says more than the ball: an integer, a real number or
// an imaginary one.
func (d *digitsRun) settle(e ast.Expr, v digitsNumber) (ball.Complex, bool) {
	b := v.b
	if e == nil || b.Exact() {
		return b, false
	}
	if n, holds := b.Re.Nearest(); holds && b.Im.HasZero() {
		if d.isInteger(e, n) {
			return ball.FromReal(ball.BigInt(n)), true
		}
	}
	if !b.IsReal() && b.Im.HasZero() && d.isReal(e) {
		return ball.FromReal(b.Re), true
	}
	if !b.Re.IsZero() && b.Re.HasZero() && d.isReal(ast.NewMul(imaginaryUnit(), e)) {
		return ball.Complex{Re: ball.Int(0), Im: b.Im}, true
	}
	return b, false
}

func imaginaryUnit() ast.Expr { return ast.NewComplex(new(big.Float), big.NewFloat(1)) }

func callOf(name string, args ...ast.Expr) ast.Expr {
	if slices.Contains(args, nil) {
		return nil
	}
	return ast.NewCall(name, args...)
}

// differsByOne reports that the value of a is that of b plus 1.
func (d *digitsRun) differsByOne(a, b *digitsNode, x, y digitsNumber) bool {
	gap := d.add(d.add(x, y, true), d.integer(1), true)
	if z, ok := gap.number(); ok {
		return z.isZero()
	}
	if !gap.b.HasZero() {
		return false
	}
	if a.e == nil || b.e == nil {
		fail(ball.Unsupported, "AppellF1(a, b, c, d, x, y) has a numeric value only for d = a + 1")
	}
	if d.isZero(ast.NewSub(ast.NewSub(a.e, b.e), ast.NewNumberLiteral(big.NewRat(1, 1)))) {
		return true
	}
	fail(ball.Precision, "whether d = a + 1 holds in AppellF1(a, b, c, d, x, y) is not decided")
	return false
}

// ---- powers, exponentials and circular functions ----

func (d *digitsRun) power(n *digitsNode) (digitsNumber, bool) {
	base, exponent := n.kids[0], n.kids[1]
	w := d.value(exponent)
	if base.op == digitsE {
		return d.exponential(w), exponent.safe
	}
	u := d.value(base)
	safe := base.safe && exponent.safe
	q, isRat := w.rat()
	if isRat && q.IsInt() {
		if q.Sign() == 0 {
			return d.integer(1), true
		}
		if q.Sign() < 0 {
			d.checkDivisor(base.e, u.b)
		}
		if !q.Num().IsInt64() || q.Num().BitLen() > 40 {
			if z, ok := u.rat(); ok && z.IsInt() && new(big.Int).Abs(z.Num()).Cmp(big.NewInt(1)) <= 0 {
				if q.Num().Bit(0) == 0 {
					return d.mul(u, u), safe
				}
				return u, safe
			}
			return inexact(d.c.Pow(u.b, w.b)), false
		}
		k := q.Num().Int64()
		if z, ok := u.number(); ok && fitsPower(z, k) {
			return d.exact(digitsLinear{gaussianPowerInt(z, k), gaussianInt(0, 0)}), safe
		}
		return inexact(d.c.PowInt(u.b, k)), safe
	}
	if u.b.IsZero() || u.b.HasZero() && d.isZero(base.e) {
		return d.powerOfZero(exponent.e, w), safe
	}
	if isRat && q.Denom().Cmp(big.NewInt(2)) == 0 {
		if root, ok := d.exactRoot(u); ok && q.Num().IsInt64() {
			if z, _ := root.number(); fitsPower(z, q.Num().Int64()) {
				return d.exact(digitsLinear{gaussianPowerInt(z, q.Num().Int64()), gaussianInt(0, 0)}), false
			}
		}
	}
	v := d.apply(n.kids, []digitsNumber{u, w}, func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.Pow(a[0], a[1]) })
	// u^w is analytic in w, and in u off the negative axis
	onCut := true
	if s, known := u.b.Im.Sign(); known && s != 0 {
		onCut = false
	} else if s, known := u.b.Re.Sign(); u.b.IsReal() && known && s > 0 {
		onCut = false
	}
	return inexact(v), safe && !onCut
}

// powerOfZero is 0^w for a w that is not written as an integer: 0 where its real part is positive, and 1 where w is
// proved to be 0, as 0^0 is.
func (d *digitsRun) powerOfZero(e ast.Expr, w digitsNumber) digitsNumber {
	sign, known := w.b.Re.Sign()
	switch {
	case known && sign > 0:
		return d.integer(0)
	case w.b.HasZero() && d.isZero(e):
		return d.integer(1)
	case !known:
		fail(ball.Precision, "the sign of an exponent of 0 is not decided")
	}
	fail(ball.Undefined, "undefined: 0 to a power that is not positive")
	return digitsNumber{}
}

// fitsPower reports that z^k is small enough to be kept exactly.
func fitsPower(z gaussianRat, k int64) bool {
	if k < 0 {
		k = -k
	}
	return k <= maxLinearBits && gaussianBits(z)*int(k) <= maxLinearBits
}

func gaussianPowerInt(z gaussianRat, k int64) gaussianRat {
	if k < 0 {
		norm := z.norm()
		z = gaussianRat{new(big.Rat).Quo(z.re, norm), new(big.Rat).Neg(new(big.Rat).Quo(z.im, norm))}
		k = -k
	}
	out := gaussianInt(1, 0)
	for ; k > 0; k >>= 1 {
		if k&1 == 1 {
			out = out.mul(z)
		}
		z = z.mul(z)
	}
	return out
}

// exactRoot is the square root of the square of a rational number, or of minus that.
func (d *digitsRun) exactRoot(u digitsNumber) (digitsNumber, bool) {
	q, ok := u.rat()
	if !ok {
		return digitsNumber{}, false
	}
	num, den := new(big.Int).Abs(q.Num()), q.Denom()
	a, b := new(big.Int).Sqrt(num), new(big.Int).Sqrt(den)
	if new(big.Int).Mul(a, a).Cmp(num) != 0 || new(big.Int).Mul(b, b).Cmp(den) != 0 {
		return digitsNumber{}, false
	}
	root := new(big.Rat).SetFrac(a, b)
	if q.Sign() < 0 {
		return d.exact(digitsLinear{gaussianRat{new(big.Rat), root}, gaussianInt(0, 0)}), true
	}
	return d.rational(root), true
}

// exponential is e^w. A rational multiple of i*pi in w turns the value by a known angle.
func (d *digitsRun) exponential(w digitsNumber) digitsNumber {
	c := d.turned(w.b.Im)
	if w.lin == nil {
		return inexact(c.Exp(w.b))
	}
	if w.lin.one.isZero() && w.lin.pi.isZero() {
		return d.integer(1)
	}
	turn := w.lin.pi.im
	if turn.Sign() == 0 {
		return inexact(c.Exp(w.b))
	}
	sin, cos := d.sinCosPi(turn)
	unit := d.add(cos, d.mul(sin, d.exact(digitsLinear{gaussianInt(0, 1), gaussianInt(0, 0)})), false)
	rest := d.exact(digitsLinear{w.lin.one, gaussianRat{w.lin.pi.re, new(big.Rat)}})
	if rest.b.IsZero() {
		return unit
	}
	return d.mul(unit, inexact(c.Exp(rest.b)))
}

// sinCosPi is sin(q*pi) and cos(q*pi). They are rational only at the multiples of 1/6 and 1/2 (Niven's theorem).
func (d *digitsRun) sinCosPi(q *big.Rat) (sin, cos digitsNumber) {
	two := big.NewRat(2, 1)
	turns, _ := new(big.Float).SetRat(new(big.Rat).Quo(q, two)).Int(nil)
	q = new(big.Rat).Sub(q, new(big.Rat).Mul(two, new(big.Rat).SetInt(turns)))
	angle := d.exact(digitsLinear{gaussianInt(0, 0), gaussianRat{q, new(big.Rat)}})
	sin, cos = inexact(d.c.Sin(angle.b)), inexact(d.c.Cos(angle.b))
	if sixths := new(big.Rat).Mul(q, big.NewRat(6, 1)); sixths.IsInt() {
		k := int(((sixths.Num().Int64() % 12) + 12) % 12)
		half := func(n int64) digitsNumber { return d.rational(big.NewRat(n, 2)) }
		twice := map[int]int64{0: 0, 1: 1, 3: 2, 5: 1, 6: 0, 7: -1, 9: -2, 11: -1} // of the sine
		if n, ok := twice[k]; ok {
			sin = half(n)
		}
		if n, ok := twice[(k+3)%12]; ok {
			cos = half(n)
		}
	}
	return sin, cos
}

// turned raises the precision that is tried to what an angle of this size takes, as its whole turns are subtracted, and
// returns the precision that is left after that.
func (d *digitsRun) turned(angle ball.Real) ball.Ctx {
	const longest = 1 << 20
	if size := angle.Mid().MantExp(nil); size > longest {
		fail(ball.Unsupported, "an angle is too large")
	} else if size > 64 {
		d.turns = max(d.turns, size)
		c := d.c
		c.Prec = uint(max(int(c.Prec)-size, 64))
		return c
	}
	return d.c
}

func (d *digitsRun) sinCos(u digitsNumber) (sin, cos digitsNumber) {
	c := d.turned(u.b.Re)
	if u.lin != nil && u.lin.pi.im.Sign() == 0 {
		q := u.lin.pi.re
		if u.lin.one.isZero() {
			return d.sinCosPi(q)
		}
		if halves := new(big.Rat).Mul(q, big.NewRat(2, 1)); q.Sign() != 0 && halves.IsInt() {
			// sin(a + k*pi/2)
			a := d.gaussianBall(u.lin.one)
			s, c := c.Sin(a), c.Cos(a)
			switch new(big.Int).And(halves.Num(), big.NewInt(3)).Int64() {
			case 0:
				return inexact(s), inexact(c)
			case 1:
				return inexact(c), inexact(s.Neg())
			case 2:
				return inexact(s.Neg()), inexact(c.Neg())
			}
			return inexact(c.Neg()), inexact(s)
		}
	}
	return inexact(c.Sin(u.b)), inexact(c.Cos(u.b))
}

// elementary evaluates the functions that keep exact numbers exact.
func (d *digitsRun) elementary(n *digitsNode, name string, args []digitsNumber) (digitsNumber, bool) {
	if len(args) != 1 {
		return digitsNumber{}, false
	}
	u, e := args[0], n.kids[0].e
	i := d.exact(digitsLinear{gaussianInt(0, 1), gaussianInt(0, 0)})
	quotient := func(a, b digitsNumber, below ast.Expr) (digitsNumber, bool) {
		d.checkDivisor(below, b.b)
		return d.div(a, b), true
	}
	one := d.integer(1)
	z, isRat := u.rat()
	piTimes := func(k *big.Rat) (digitsNumber, bool) {
		return d.exact(digitsLinear{gaussianInt(0, 0), gaussianRat{k, new(big.Rat)}}), true
	}
	switch name {
	case "exp":
		return d.exponential(u), true
	case "sin", "cos", "tan", "sec", "csc", "cot":
		sin, cos := d.sinCos(u)
		switch name {
		case "sin":
			return sin, true
		case "cos":
			return cos, true
		case "tan":
			d.checkDivisor(callOf("cos", e), cos.b)
			if sin.lin == nil || cos.lin == nil {
				return inexact(d.c.Tan(u.b)), true
			}
			return d.div(sin, cos), true
		case "sec":
			return quotient(one, cos, callOf("cos", e))
		case "csc":
			return quotient(one, sin, callOf("sin", e))
		}
		return quotient(cos, sin, callOf("sin", e))
	case "sinh", "cosh", "tanh", "coth", "sech", "csch":
		// sinh u = -i*sin(i*u), cosh u = cos(i*u)
		sin, cos := d.sinCos(d.mul(i, u))
		sinh := d.mul(d.exact(digitsLinear{gaussianInt(0, -1), gaussianInt(0, 0)}), sin)
		switch name {
		case "sinh":
			return sinh, true
		case "cosh":
			return cos, true
		case "tanh":
			d.checkDivisor(callOf("cosh", e), cos.b)
			if sin.lin == nil || cos.lin == nil {
				return inexact(d.c.Tanh(u.b)), true
			}
			return d.div(sinh, cos), true
		case "sech":
			return quotient(one, cos, callOf("cosh", e))
		case "csch":
			return quotient(one, sinh, callOf("sinh", e))
		}
		return quotient(cos, sinh, callOf("sinh", e))
	case "sqrt":
		if root, ok := d.exactRoot(u); ok {
			return root, true
		}
		if u.b.HasZero() && d.isZero(e) {
			return d.integer(0), true
		}
	case "cbrt":
		if u.b.IsZero() || u.b.HasZero() && d.isZero(e) {
			return d.integer(0), true
		}
		third := d.rational(big.NewRat(1, 3))
		return inexact(d.apply(n.kids, args, func(c ball.Ctx, a []ball.Complex) ball.Complex { return c.Pow(a[0], third.b) })), true
	case "log":
		if u.b.IsZero() || u.b.HasZero() && d.isZero(e) {
			fail(ball.Undefined, "log at zero")
		}
		if n, holds := u.b.Re.Nearest(); d.round > 1 && !isRat && holds && u.b.Im.HasZero() && new(big.Int).Abs(n).Cmp(big.NewInt(1)) == 0 {
			// the real part of the logarithm is 0 at 1 and -1
			if d.isInteger(e, n) {
				z, isRat = new(big.Rat).SetInt(n), true
			}
		}
		if isRat && new(big.Rat).Abs(z).Cmp(big.NewRat(1, 1)) == 0 {
			turn := gaussianInt(0, 0)
			if z.Sign() < 0 {
				turn = gaussianInt(0, 1)
			}
			return d.exact(digitsLinear{gaussianInt(0, 0), turn}), true
		}
	case "arcsin", "arccos", "arctan":
		if !isRat {
			break
		}
		// the rational values of the sine and the tangent at rational multiples of pi
		twice := new(big.Rat).Add(z, z)
		if !twice.IsInt() || !twice.Num().IsInt64() || twice.Num().BitLen() > 2 {
			break
		}
		k := twice.Num().Int64()
		if name == "arctan" {
			if k%2 == 0 && k >= -2 && k <= 2 {
				return piTimes(big.NewRat(k, 8))
			}
			break
		}
		angle, ok := map[int64]int64{-2: -3, -1: -1, 0: 0, 1: 1, 2: 3}[k] // sixths of pi
		if !ok {
			break
		}
		if name == "arccos" {
			angle = 3 - angle
		}
		return piTimes(big.NewRat(angle, 6))
	case "loggamma", "zeta":
		if name == "zeta" {
			if q, ok := ball.ZetaRat(u.b); ok {
				return d.rational(q), true
			}
		}
		if name == "loggamma" {
			if isRat && (z.Cmp(big.NewRat(1, 1)) == 0 || z.Cmp(big.NewRat(2, 1)) == 0) {
				return d.integer(0), true
			}
		}
	case "lambertw":
		if d.atLambertEdge(e, u) {
			return d.integer(-1), true
		}
	}
	return digitsNumber{}, false
}

// atLambertEdge reports that u, the value of e, is proved to be -1/e, where the branches 0 and -1 of Lambert's function
// are both -1.
func (d *digitsRun) atLambertEdge(e ast.Expr, u digitsNumber) bool {
	edge := d.c.Add(d.c.Mul(u.b, ball.FromReal(d.c.E())), ball.FromInt(1))
	return e != nil && edge.HasZero() &&
		d.isZero(ast.NewAdd(ast.NewMul(e, &ast.Symbol{Name: "e"}), ast.NewNumberLiteral(big.NewRat(1, 1))))
}

// isMultipleOfPi reports a number that is known to be an integer times pi.
func isMultipleOfPi(u digitsNumber) bool {
	return u.lin != nil && u.lin.one.isZero() && u.lin.pi.im.Sign() == 0 && u.lin.pi.re.IsInt()
}

// ---- functions with steps ----

func (d *digitsRun) realArgument(n *digitsNode, name string) (digitsNumber, bool) {
	v := d.value(n)
	if v.b.IsReal() {
		return v, true
	}
	if d.isReal(n.e) {
		return inexact(ball.FromReal(v.b.Re)), true
	}
	if s, known := v.b.Im.Sign(); known && s != 0 {
		fail(ball.Undefined, "%s of a number that is not real", name)
	}
	fail(ball.Precision, "whether %s is real is not decided", argumentText(n))
	return v, false
}

func argumentText(n *digitsNode) string {
	if n.e == nil {
		return "an argument"
	}
	return shortText(n.e)
}

// signOf is the sign of a real number.
func (d *digitsRun) signOf(e ast.Expr, v digitsNumber) int {
	if q, ok := v.rat(); ok {
		return q.Sign()
	}
	if s, known := v.b.Re.Sign(); known {
		return s
	}
	if !d.isZero(e) {
		text := "an argument"
		if e != nil {
			text = shortText(e)
		}
		fail(ball.Precision, "the sign of %s is not decided", text)
	}
	return 0
}

// floorOf is the floor of the real part of a value.
func (d *digitsRun) floorOf(e ast.Expr, v digitsNumber) *big.Int {
	if z, ok := v.number(); ok {
		return new(big.Int).Div(z.re.Num(), z.re.Denom())
	}
	if n, known := v.b.Re.Floor(); known {
		return n
	}
	if n, holds := v.b.Re.Nearest(); holds {
		if d.isInteger(e, n) {
			return n
		}
	}
	fail(ball.Precision, "the integer part of an argument is not decided")
	return nil
}

func negated(e ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
}

// stepCall evaluates the functions with steps, and abs, max and min. ok is false for another function.
func (d *digitsRun) stepCall(n *digitsNode, name string) (digitsNumber, bool) {
	name = stepFunctionName(&ast.CallExpr{Callee: &ast.Symbol{Name: name}, Args: make([]ast.Expr, len(n.kids))})
	if name == "" {
		return digitsNumber{}, false
	}
	whole := func(n *big.Int) (digitsNumber, bool) { return d.rational(new(big.Rat).SetInt(n)), true }
	arg := n.kids[0]
	half := func(n *digitsNode, v digitsNumber) (ast.Expr, digitsNumber) { // v + 1/2
		q := big.NewRat(1, 2)
		if n.e == nil {
			return nil, d.add(v, d.rational(q), false)
		}
		return ast.NewAdd(n.e, ast.NewNumberLiteral(q)), d.add(v, d.rational(q), false)
	}
	switch name {
	case "abs":
		u := d.value(arg)
		if q, ok := u.rat(); ok {
			return d.rational(new(big.Rat).Abs(q)), true
		}
		return inexact(ball.FromReal(d.c.Abs(u.b))), true
	case "floor":
		return whole(d.floorOf(arg.e, d.value(arg)))
	case "ceiling":
		m := d.floorOf(negated(arg.e), d.mul(d.integer(-1), d.value(arg)))
		return whole(m.Neg(m))
	}
	if len(n.kids) == 1 && (name == "max" || name == "min") {
		return d.value(arg), true // the one argument, real or not
	}
	u, _ := d.realArgument(arg, name)
	switch name {
	case "sign":
		return d.integer(int64(d.signOf(arg.e, u))), true
	case "heaviside":
		s := d.signOf(arg.e, u)
		if s == 0 {
			fail(ball.Undefined, "heaviside(0) has no value")
		}
		return d.integer(int64((s + 1) / 2)), true
	case "round":
		if q, ok := u.rat(); ok {
			return whole(roundHalfEven(q))
		}
		e, v := half(arg, u)
		m := d.floorOf(e, v)
		if m.Bit(0) == 1 && d.isInteger(e, m) {
			m.Sub(m, big.NewInt(1)) // halfway: the even neighbour
		}
		return whole(m)
	case "trunc", "frac":
		var m *big.Int
		if d.signOf(arg.e, u) >= 0 {
			m = d.floorOf(arg.e, u)
		} else {
			m = d.floorOf(negated(arg.e), d.mul(d.integer(-1), u))
			m.Neg(m)
		}
		if name == "trunc" {
			return whole(m)
		}
		return d.add(u, d.rational(new(big.Rat).SetInt(m)), true), true
	case "mod":
		by, _ := d.realArgument(n.kids[1], name)
		d.checkDivisor(n.kids[1].e, by.b)
		var e ast.Expr
		if arg.e != nil && n.kids[1].e != nil {
			e = ast.NewDiv(arg.e, n.kids[1].e)
		}
		m := d.floorOf(e, d.div(u, by))
		return d.add(u, d.mul(by, d.rational(new(big.Rat).SetInt(m))), true), true
	case "max", "min":
		best := arg
		for _, k := range n.kids[1:] {
			v, _ := d.realArgument(k, name)
			var gap ast.Expr
			if k.e != nil && best.e != nil {
				gap = ast.NewSub(k.e, best.e)
			}
			if s := d.signOf(gap, d.add(v, u, true)); s > 0 && name == "max" || s < 0 && name == "min" {
				best, u = k, v
			}
		}
		return u, true
	}
	return digitsNumber{}, false
}

// ---- functions with conditions on their arguments ----

// binomial is Gamma(n+1)/(Gamma(k+1)*Gamma(n-k+1)), and its limit in n where n is a negative integer and k an integer
// that is not negative: n*(n-1)*...*(n-k+1)/k!. It is 0 for a negative integer k, unless n is one too.
func (d *digitsRun) binomial(node *digitsNode, args []digitsNumber) digitsNumber {
	for i := range args {
		if _, ok := args[i].number(); !ok {
			if b, settled := d.settle(node.kids[i].e, args[i]); settled {
				args[i] = inexact(b)
				if n, holds := b.Re.Nearest(); holds && b.Exact() {
					args[i] = d.rational(new(big.Rat).SetInt(n))
				}
			}
		}
	}
	n, k := args[0], args[1]
	negative := func(q *big.Rat, ok bool) bool { return ok && q.IsInt() && q.Sign() < 0 }
	qn, nRat := n.rat()
	qk, kRat := k.rat()
	const longest = 100000
	if negative(qk, kRat) {
		if negative(qn, nRat) {
			fail(ball.Undefined, "undefined: binomial of two negative integers")
		}
		return d.integer(0)
	}
	if nRat && kRat && qn.IsInt() && qk.IsInt() && qn.Sign() >= 0 {
		if qk.Cmp(qn) > 0 {
			return d.integer(0)
		}
		if other := new(big.Rat).Sub(qn, qk); other.Cmp(qk) < 0 {
			qk = other
			k = d.rational(qk)
		}
	}
	if kRat && qk.IsInt() && qk.Num().IsInt64() && qk.Num().Int64() <= longest {
		v := d.integer(1)
		for j := int64(1); j <= qk.Num().Int64(); j++ {
			v = d.div(d.mul(v, d.add(n, d.integer(j-1), true)), d.integer(j))
		}
		return v
	}
	if negative(qn, nRat) {
		fail(ball.Undefined, "undefined: binomial of a negative integer")
	}
	one := ball.FromInt(1)
	return inexact(d.apply(nil, args, func(c ball.Ctx, a []ball.Complex) ball.Complex {
		above := c.Gamma(c.Add(a[0], one))
		below := c.Mul(c.RGamma(c.Add(a[1], one)), c.RGamma(c.Add(c.Sub(a[0], a[1]), one)))
		v := c.Mul(above, below)
		if a[0].IsReal() && c.Sub(c.Add(a[1], a[1]), a[0]).Re.IsZero() {
			v.Im = ball.Int(0) // k and n-k are conjugate
		}
		return v
	}))
}

// atan2 is atan2(y, x), the argument of x + i*y in (-pi, pi].
func (d *digitsRun) atan2(n *digitsNode, args []digitsNumber) digitsNumber {
	y, _ := d.realArgument(n.kids[0], "atan2")
	x, _ := d.realArgument(n.kids[1], "atan2")
	if x.b.Re.HasZero() || y.b.Re.HasZero() {
		// on an axis, or not decided
		sx, sy := d.signOf(n.kids[1].e, x), d.signOf(n.kids[0].e, y)
		quarter := func(k int64) digitsNumber {
			return d.exact(digitsLinear{gaussianInt(0, 0), gaussianRat{big.NewRat(k, 2), new(big.Rat)}})
		}
		switch {
		case sx == 0 && sy == 0:
			fail(ball.Undefined, "undefined: atan2(0, 0)")
		case sx == 0:
			return quarter(int64(sy))
		case sy == 0 && sx > 0:
			return d.integer(0)
		case sy == 0:
			return quarter(2)
		}
	}
	return inexact(ball.FromReal(d.c.Log(ball.Complex{Re: x.b.Re, Im: y.b.Re}).Im))
}

func (d *digitsRun) hypergeometric(n *digitsNode) (digitsNumber, bool) {
	upper, lower := slices.Clone(n.kids[0].kids), slices.Clone(n.kids[1].kids)
	// equal parameters cancel, unless they are 0, -1, ...
	for i := 0; i < len(upper); i++ {
		for j, b := range lower {
			if upper[i].self != b.self {
				continue
			}
			if v := d.value(b).b; v.IsReal() {
				if s, known := v.Re.Sign(); !known || s <= 0 {
					continue
				}
			}
			upper, lower = slices.Delete(upper, i, i+1), slices.Delete(lower, j, j+1)
			i--
			break
		}
	}
	kids := append(append(upper, lower...), n.kids[2])
	args := make([]digitsNumber, len(kids))
	for i, k := range kids {
		args[i] = d.value(k)
	}
	p := len(upper)
	return inexact(d.apply(kids, args, func(c ball.Ctx, a []ball.Complex) ball.Complex {
		return c.Hypergeometric(a[:p], a[p:len(a)-1], a[len(a)-1])
	})), false
}

// ---- elliptic integrals ----

// elliptic evaluates F(phi | m), E(phi | m) and Pi(n; phi | m). With the integer k for which phi - k*pi is in the strip
// -pi/2 < Re <= pi/2, F(phi | m) = F(phi - k*pi | m) + 2*k*F(pi/2 | m) (NIST Handbook 19.2.10), and likewise for the others.
func (d *digitsRun) elliptic(n *digitsNode, name string) (digitsNumber, bool) {
	whole := map[string]string{"elliptick": "ellipticf", "completeelliptice": "elliptice", "completeellipticpi": "ellipticpi"}
	incomplete, complete := whole[name]
	if complete {
		name = incomplete
	}
	third := name == "ellipticpi"
	count := 2 // the arguments of the incomplete integral
	if third {
		count = 3
	}
	if complete {
		count--
	}
	if len(n.kids) != count {
		return digitsNumber{}, false
	}
	parameter := n.kids[len(n.kids)-1]
	args := ball.EllipticArgs{M: d.parameter(parameter), N: ball.FromInt(0)}
	if third {
		args.N = d.parameter(n.kids[0])
	}
	f := map[string]func(ball.Ctx, ball.EllipticArgs) ball.Complex{
		"ellipticf": ball.Ctx.EllipticF, "elliptice": ball.Ctx.EllipticE, "ellipticpi": ball.Ctx.EllipticPi}[name]
	if complete {
		args.T = ball.FromInt(1)
		return inexact(d.ellipticAt(f, args, nil, parameter)), true
	}
	phi := n.kids[len(n.kids)-2]
	periods := d.amplitude(phi, &args)
	v := d.ellipticAt(f, args, phi, parameter)
	if periods.Sign() != 0 {
		complete := ball.EllipticArgs{T: ball.FromInt(1), M: args.M, N: args.N}
		twice := new(big.Int).Lsh(periods, 1)
		v = d.c.Add(v, d.c.Mul(ball.FromReal(ball.BigInt(twice)), d.ellipticAt(f, complete, nil, parameter)))
	}
	return inexact(v), true
}

// parameter is the value of a parameter, real where the exact side knows it.
func (d *digitsRun) parameter(n *digitsNode) ball.Complex {
	v := d.value(n)
	if b, ok := d.settle(n.e, v); ok {
		return b
	}
	return v.b
}

func (d *digitsRun) ellipticAt(f func(ball.Ctx, ball.EllipticArgs) ball.Complex, args ball.EllipticArgs, phi, m *digitsNode) ball.Complex {
	var v ball.Complex
	stopped := ball.Catch(func() { v = f(d.c, args) })
	if stopped == nil {
		return v
	}
	if stopped.Kind == ball.Precision && m.e != nil && !args.RootZero {
		// 1 - m*sin(phi)^2 may be 0
		square := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
		if phi != nil && phi.e != nil {
			sine := ast.Expr(ast.NewCall("sin", phi.e))
			if isArcsine(phi) {
				sine = phi.kids[0].e
			}
			square = ast.NewPower(sine, ast.NewNumberLiteral(big.NewRat(2, 1)))
		}
		if d.isZero(ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewMul(m.e, square))) {
			args.RootZero = true
			return f(d.c, args)
		}
	}
	panic(stopped)
}

func isArcsine(n *digitsNode) bool {
	return n.op == digitsCall && len(n.kids) == 1 && (strings.EqualFold(n.name, "arcsin") || strings.EqualFold(n.name, "asin"))
}

// amplitude finds sin(phi - k*pi) and the edge of the strip, and returns k.
func (d *digitsRun) amplitude(phi *digitsNode, args *ball.EllipticArgs) *big.Int {
	edge := func(size ball.Complex, above bool) {
		args.T, args.OnEdge, args.AboveEdge = size, true, above
	}
	one := ball.FromInt(1)
	if isArcsine(phi) {
		u := d.value(phi.kids[0]).b
		if b, ok := d.settle(phi.kids[0].e, digitsNumber{b: u}); ok {
			u = b
		}
		if !u.IsReal() {
			if s, known := u.Im.Sign(); !known || s == 0 {
				fail(ball.Precision, "the side of the branch cut of arcsin is not decided")
			}
			args.T = u
			return new(big.Int)
		}
		size := d.c.Sub(ball.FromReal(d.c.Abs(u)), one)
		s, known := size.Re.Sign()
		if !known {
			fail(ball.Precision, "whether arcsin is on its branch cut is not decided")
		}
		if s <= 0 {
			args.T = u
			return new(big.Int)
		}
		side, _ := d.c.Asin(u).Im.Sign()
		negative, _ := u.Re.Sign()
		edge(ball.FromReal(d.c.Abs(u)), side > 0)
		if negative < 0 {
			return big.NewInt(-1) // the line Re phi = -pi/2 belongs to the strip on its left
		}
		return new(big.Int)
	}
	v := d.value(phi)
	pi := ball.FromReal(d.c.Pi())
	// k = ceil(Re phi/pi - 1/2)
	turns := d.c.Sub(d.c.Div(ball.FromReal(v.b.Re), pi), ball.FromReal(ball.Float(0.5)))
	k, onEdge := new(big.Int), false
	if v.lin != nil && v.lin.one.re.Sign() == 0 {
		q := new(big.Rat).Sub(v.lin.pi.re, big.NewRat(1, 2))
		k.Neg(new(big.Int).Div(new(big.Int).Neg(q.Num()), q.Denom()))
		onEdge = q.IsInt()
	} else if below, known := turns.Neg().Re.Floor(); known {
		k.Neg(below)
	} else {
		n, _ := turns.Re.Nearest()
		if n == nil || phi.e == nil {
			fail(ball.Precision, "the period of an elliptic integral is not decided")
		}
		line := ast.NewMul(ast.NewNumberLiteral(new(big.Rat).SetFrac(new(big.Int).Add(new(big.Int).Lsh(n, 1), big.NewInt(1)), big.NewInt(2))), &ast.Symbol{Name: "pi"})
		gap := ast.NewSub(phi.e, line)
		if !(v.b.IsReal() && d.isZero(gap)) && !d.isReal(ast.NewMul(imaginaryUnit(), gap)) {
			fail(ball.Precision, "the period of an elliptic integral is not decided")
		}
		k.Set(n)
		onEdge = true
	}
	if onEdge {
		tau := ball.FromReal(v.b.Im)
		if v.b.IsReal() || v.b.Im.HasZero() && d.isReal(phi.e) {
			args.T = one
			return k
		}
		s, known := v.b.Im.Sign()
		if !known {
			fail(ball.Precision, "the side of a branch cut is not decided")
		}
		edge(d.c.Cosh(tau), s > 0)
		return k
	}
	args.T = d.c.Sin(v.b)
	if k.Bit(0) == 1 {
		args.T = args.T.Neg()
	}
	return k
}
