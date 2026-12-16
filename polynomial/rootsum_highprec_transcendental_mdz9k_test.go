package polynomial

// Ferratica-mdz9k: the 256-bit arbiter (rootsum_highprec_eval.go) computes the VALUES of
// exp, log, sin, cos, tan, sinh, cosh and tanh at rsBigPrec bits instead of lifting them from
// complex128. These tests pin
//
//   - the real and complex kernels against math/cmplx (2e-15) and against identities that only an
//     exact value can satisfy to 1e-70 (sin^2 + cos^2 = 1, exp(z)*exp(-z) = 1, ...);
//   - the bookkeeping: an exact value is not jittered and does not advance liftSeq, an out-of-range
//     argument and atan/atanh/asin/arccos are still lifted;
//   - the end-to-end verdicts on two correct answers that the lifted evaluator could not decide
//     (the lift-sensitivity guard called one sample ambiguous and the whole verdict Decline).

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// Reference constants, from Machin's formula and from the series for ln 2 in 120-digit decimal
// arithmetic (python decimal), cross-checked against the 100 published decimals of pi.
const (
	mdz9kPi  = "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798"
	mdz9kLn2 = "0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996418687542"
)

func mdz9kBig(re, im float64) rsBigComplex {
	c, ok := rsBigFromComplex(complex(re, im))
	if !ok {
		panic("mdz9kBig: not finite")
	}
	return c
}

// mdz9kDist is |a - b| as a float64.
func mdz9kDist(a, b rsBigComplex) float64 {
	d, _ := rsBigAbs(rsBigSub(a, b)).Float64()
	return d
}

func mdz9kMag(a rsBigComplex) float64 {
	m, _ := rsBigAbs(a).Float64()
	return m
}

var mdz9kCoords = []float64{-20, -7.3, -1.5, -0.3, -1e-3, 0, 1e-5, 0.4, 2.2, 9.1, 20}

func mdz9kGrid() []complex128 {
	var out []complex128
	for _, re := range mdz9kCoords {
		for _, im := range mdz9kCoords {
			out = append(out, complex(re, im))
		}
	}
	return out
}

// The exact complex functions agree with math/cmplx to 2e-15 relative to |value| (plus an
// absolute 4e-16, math/cmplx's own error in log near |z| = 1 where Re log z -> 0) on a grid with
// |Re|, |Im| up to 20, small arguments and negative real parts.
func TestRsBigExactKernelsMatchComplex128(t *testing.T) {
	type fn struct {
		name  string
		exact func(a rsBigComplex) (rsBigComplex, bool)
		ref   func(complex128) complex128
		skip  func(z complex128) bool
	}
	pair := func(pick func(s, c rsBigComplex) rsBigComplex) func(rsBigComplex) (rsBigComplex, bool) {
		return func(a rsBigComplex) (rsBigComplex, bool) {
			s, c, ok := rsBigExactSinCos(a)
			if !ok {
				return rsBigComplex{}, false
			}
			return pick(s, c), true
		}
	}
	hpair := func(pick func(s, c rsBigComplex) (rsBigComplex, bool)) func(rsBigComplex) (rsBigComplex, bool) {
		return func(a rsBigComplex) (rsBigComplex, bool) {
			s, c, ok := rsBigExactSinhCosh(a)
			if !ok {
				return rsBigComplex{}, false
			}
			return pick(s, c)
		}
	}
	never := func(complex128) bool { return false }
	// math/cmplx loses digits close to a pole of tan and tanh (tanh(-1.5i) = -i tan 1.5 is
	// -14.101419947171719i, which the exact kernel returns and cmplx.Tanh misses at 4e-15), so
	// those points are not compared.
	const nearPole = 0.1
	fns := []fn{
		{"exp", func(a rsBigComplex) (rsBigComplex, bool) { return rsBigExactExp(a) }, cmplx.Exp, never},
		{"log", rsBigExactLog, cmplx.Log, func(z complex128) bool { return z == 0 }},
		{"sin", pair(func(s, c rsBigComplex) rsBigComplex { return s }), cmplx.Sin, never},
		{"cos", pair(func(s, c rsBigComplex) rsBigComplex { return c }), cmplx.Cos, never},
		{"tan", pair(func(s, c rsBigComplex) rsBigComplex { v, _ := rsBigDiv(s, c); return v }), cmplx.Tan,
			func(z complex128) bool { return cmplx.Abs(cmplx.Cos(z)) < nearPole }},
		{"sinh", hpair(func(s, c rsBigComplex) (rsBigComplex, bool) { return s, true }), cmplx.Sinh, never},
		{"cosh", hpair(func(s, c rsBigComplex) (rsBigComplex, bool) { return c, true }), cmplx.Cosh, never},
		{"tanh", hpair(func(s, c rsBigComplex) (rsBigComplex, bool) { return rsBigDiv(s, c) }), cmplx.Tanh,
			func(z complex128) bool { return cmplx.Abs(cmplx.Cosh(z)) < nearPole }},
	}
	pts := mdz9kGrid()
	// Just above and below the negative real axis, and a point on it, for log.
	pts = append(pts, complex(-2, 1e-3), complex(-2, -1e-3), complex(-1e-8, 3e-9), complex(-1e-8, -3e-9),
		complex(-3, 0), complex(1e3, -1e-3), complex(-5e-5, 7e-3))
	for _, f := range fns {
		n := 0
		for _, z := range pts {
			if f.skip(z) {
				continue
			}
			got, ok := f.exact(mdz9kBig(real(z), imag(z)))
			if !ok {
				t.Errorf("%s(%v): exact kernel declined", f.name, z)
				continue
			}
			want := f.ref(z)
			if cmplx.IsInf(want) {
				continue // beyond complex128 (e^1000): the exact kernel has no such limit
			}
			gc, okc := got.c128()
			if !okc {
				t.Errorf("%s(%v): result does not fit complex128", f.name, z)
				continue
			}
			if err := cmplx.Abs(gc - want); err > 2e-15*cmplx.Abs(want)+4e-16 {
				t.Errorf("%s(%v) = %v, math/cmplx %v (error %.3g, relative %.3g)", f.name, z, gc, want, err, err/cmplx.Abs(want))
			}
			n++
		}
		if n < 100 {
			t.Errorf("%s: only %d points compared", f.name, n)
		}
	}
}

// pi and ln 2 agree with their published decimals to 1e-70 (they are computed to about 2^-300).
func TestRsTransConstantsAgainstKnownDecimals(t *testing.T) {
	c := rsTransConsts()
	for _, k := range []struct {
		name, dec string
		got       *big.Float
	}{{"pi", mdz9kPi, c.pi}, {"ln2", mdz9kLn2, c.ln2}} {
		want, ok := new(big.Float).SetPrec(512).SetString(k.dec)
		if !ok {
			t.Fatalf("%s: bad reference decimal", k.name)
		}
		d, _ := new(big.Float).SetPrec(512).Sub(k.got, want).Float64()
		if math.Abs(d) > 1e-70 {
			t.Errorf("%s: error %.3g against the reference decimals", k.name, d)
		}
	}
	if hp, _ := new(big.Float).SetPrec(512).Sub(c.halfPi, new(big.Float).SetPrec(512).Quo(c.pi, big.NewFloat(2))).Float64(); hp != 0 {
		t.Errorf("halfPi is not pi/2: difference %g", hp)
	}
}

const mdz9kTol = 1e-70

// Identities that only an exact value satisfies to 1e-70: a value lifted from complex128 would
// miss them by 1e-16.
func TestRsBigExactIdentities(t *testing.T) {
	one := rsBigOne()
	// scaled is the error relative to max(1, magnitude of the quantities involved).
	check := func(what string, z complex128, a, b rsBigComplex, mag float64) {
		t.Helper()
		if d := mdz9kDist(a, b); d > mdz9kTol*math.Max(1, mag) {
			t.Errorf("%s at %v: |difference| = %.3g (scale %.3g)", what, z, d, mag)
		}
	}
	for _, z := range mdz9kGrid() {
		a := mdz9kBig(real(z), imag(z))

		// sin^2 + cos^2 = 1
		s, c, ok := rsBigExactSinCos(a)
		if !ok {
			t.Fatalf("sincos(%v) declined", z)
		}
		sum := rsBigAdd(rsBigMul(s, s), rsBigMul(c, c))
		check("sin^2 + cos^2 = 1", z, sum, one, mdz9kMag(rsBigMul(s, s))+mdz9kMag(rsBigMul(c, c)))

		// cosh^2 - sinh^2 = 1
		sh, ch, ok := rsBigExactSinhCosh(a)
		if !ok {
			t.Fatalf("sinhcosh(%v) declined", z)
		}
		diff := rsBigSub(rsBigMul(ch, ch), rsBigMul(sh, sh))
		check("cosh^2 - sinh^2 = 1", z, diff, one, mdz9kMag(rsBigMul(ch, ch))+mdz9kMag(rsBigMul(sh, sh)))

		// exp(z)*exp(-z) = 1
		ez, ok1 := rsBigExactExp(a)
		emz, ok2 := rsBigExactExp(rsBigNeg(a))
		if !ok1 || !ok2 {
			t.Fatalf("exp(%v) declined", z)
		}
		check("exp(z)*exp(-z) = 1", z, rsBigMul(ez, emz), one, 1)

		// exp(i z) = cos z + i sin z for the same z: Euler through two independent kernels.
		iz := rsBigComplex{rsBFloat().Neg(a.im), rsBFloat().Set(a.re)}
		eiz, ok := rsBigExactExp(iz)
		if !ok {
			t.Fatalf("exp(iz) at %v declined", z)
		}
		euler := rsBigAdd(c, rsBigMul(rsBigComplex{rsBFloat(), rsBFloat().SetInt64(1)}, s))
		check("exp(iz) = cos z + i sin z", z, eiz, euler, mdz9kMag(c)+mdz9kMag(s))

		// exp(log z) = z, for every z != 0 (including the negative real axis).
		if z != 0 {
			lg, ok := rsBigExactLog(a)
			if !ok {
				t.Fatalf("log(%v) declined", z)
			}
			back, ok := rsBigExactExp(lg)
			if !ok {
				t.Fatalf("exp(log %v) declined", z)
			}
			check("exp(log z) = z", z, back, a, mdz9kMag(a))
			// and the argument lies in (-pi, pi].
			if arg, _ := lg.im.Float64(); arg <= -math.Pi || arg > math.Pi {
				t.Errorf("Im log(%v) = %v is outside (-pi, pi]", z, arg)
			}
		}

		// tan(z/2) = sin z/(1 + cos z), away from the poles of both sides.
		if cmplx.Abs(cmplx.Cos(z/2)) > 0.05 && cmplx.Abs(1+cmplx.Cos(z)) > 0.05 {
			half := rsBigScale(a, rsBFloat().SetFloat64(0.5))
			sh2, ch2, ok := rsBigExactSinCos(half)
			if !ok {
				t.Fatalf("sincos(z/2) declined")
			}
			lhs, ok1 := rsBigDiv(sh2, ch2)
			rhs, ok2 := rsBigDiv(s, rsBigAdd(one, c))
			if !ok1 || !ok2 {
				t.Fatalf("tan half-angle identity: division failed at %v", z)
			}
			check("tan(z/2) = sin z/(1 + cos z)", z, lhs, rhs, mdz9kMag(lhs)+mdz9kMag(rhs))
		}
	}

	// log(z1 z2) = log z1 + log z2 where the arguments add without wrapping (|arg| < pi/2 each).
	zs := []complex128{complex(0.3, 0.2), complex(2.5, -1.1), complex(1e-3, 0.4), complex(7, 5), complex(0.01, -0.02),
		complex(1, 0), complex(3, 0), complex(1e5, 2e4), complex(2e-6, 1e-6)}
	for _, z1 := range zs {
		for _, z2 := range zs {
			a1, a2 := mdz9kBig(real(z1), imag(z1)), mdz9kBig(real(z2), imag(z2))
			l1, _ := rsBigExactLog(a1)
			l2, _ := rsBigExactLog(a2)
			lp, ok := rsBigExactLog(rsBigMul(a1, a2))
			if !ok {
				t.Fatalf("log(%v*%v) declined", z1, z2)
			}
			check("log(z1 z2) = log z1 + log z2", z1*z2, lp, rsBigAdd(l1, l2), mdz9kMag(lp)+1)
		}
	}
}

// The branch convention of log: the principal value, closed on the top of the cut, and a zero
// imaginary part is +0 whatever sign the big.Float carried (rsBigComplex.c128).
func TestRsBigExactLogBranchConvention(t *testing.T) {
	pi := rsTransConsts().pi
	for _, im := range []float64{0, math.Copysign(0, -1)} {
		lg, ok := rsBigExactLog(mdz9kBig(-2, im))
		if !ok {
			t.Fatalf("log(-2) declined")
		}
		if d, _ := new(big.Float).SetPrec(512).Sub(lg.im, pi).Float64(); math.Abs(d) > 1e-70 {
			t.Errorf("Im log(-2 + (%v)i) differs from +pi by %g", im, d)
		}
		if lr, _ := lg.re.Float64(); math.Abs(lr-math.Ln2) > 1e-15 {
			t.Errorf("Re log(-2) = %v, want ln 2", lr)
		}
	}
	// Just above the cut is close to +pi, just below close to -pi.
	up, _ := rsBigExactLog(mdz9kBig(-2, 1e-30))
	dn, _ := rsBigExactLog(mdz9kBig(-2, -1e-30))
	if u, _ := up.im.Float64(); math.Abs(u-math.Pi) > 1e-15 {
		t.Errorf("arg just above the cut = %v", u)
	}
	if d, _ := dn.im.Float64(); math.Abs(d+math.Pi) > 1e-15 {
		t.Errorf("arg just below the cut = %v", d)
	}
	// The imaginary axis, the positive axis, and the origin.
	for _, c := range []struct {
		re, im float64
		arg    float64
	}{{0, 3, math.Pi / 2}, {0, -3, -math.Pi / 2}, {5, 0, 0}, {1, 1, math.Pi / 4}, {-1, -1, -3 * math.Pi / 4}, {-1, 1, 3 * math.Pi / 4}} {
		lg, ok := rsBigExactLog(mdz9kBig(c.re, c.im))
		if !ok {
			t.Fatalf("log(%v+%vi) declined", c.re, c.im)
		}
		if a, _ := lg.im.Float64(); math.Abs(a-c.arg) > 1e-15 {
			t.Errorf("arg(%v+%vi) = %v, want %v", c.re, c.im, a, c.arg)
		}
	}
	if _, ok := rsBigExactLog(rsBigZero()); ok {
		t.Errorf("log 0 must decline")
	}
	// A huge or tiny magnitude is no obstacle for log (its cost does not depend on it).
	big300, _ := rsBFloat().SetString("1e300")
	lg, ok := rsBigExactLog(rsBigReal(big300))
	if !ok {
		t.Fatalf("log(1e300) declined")
	}
	if v, _ := lg.re.Float64(); math.Abs(v-300*math.Ln10) > 1e-11 {
		t.Errorf("log(1e300) = %v", v)
	}
}

func mdz9kEval(t *testing.T, src string, x complex128, extended bool) (*rsBigEnv, rsBigDual) {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", src, errs)
	}
	env, _ := newRsBigEnv(nil)
	env.extended = extended
	xb, ok := rsBigFromComplex(x)
	if !ok {
		t.Fatalf("bad x %v", x)
	}
	env.syms["x"] = rsBigDual{xb, rsBigOne()}
	out, ok := env.evalTop(e)
	if !ok {
		t.Fatalf("%q at %v declined", src, x)
	}
	return env, out
}

// An exact value is not lifted: no jitter, no liftSeq. A value that is still lifted (atan, atanh,
// asin, arccos, and an argument beyond rsBigTransMax) is counted and jittered.
func TestRsBigEnvExactValuesAreNotLifted(t *testing.T) {
	x := complex(0.37, 0.21)
	for _, src := range []string{"exp(x)", "log(x)", "sin(x)", "cos(x)", "tan(x)", "sec(x)", "csc(x)", "cot(x)",
		"x^x", "exp(x*x)*log(x+1)"} {
		env, _ := mdz9kEval(t, src, x, true)
		if env.liftSeq != 0 {
			t.Errorf("%q advanced liftSeq to %d: its values must be exact", src, env.liftSeq)
		}
	}
	// The inverse hyperbolic values are exact logarithms (NIST Handbook 4.37.16, 4.37.21, 4.37.24), and so are asin
	// and acos off their cuts since RUBI batch 24 (NIST 4.23.19; rootsum_highprec_inverse_cuts.go).
	for _, src := range []string{"sinh(x)", "cosh(x)", "tanh(x)", "asinh(x)", "acosh(x)", "atanh(x)", "acoth(x)", "asin(x)", "arccos(x)"} {
		env, _ := mdz9kEval(t, src, x, true)
		if env.liftSeq != 0 {
			t.Errorf("%q advanced liftSeq to %d: its values must be exact", src, env.liftSeq)
		}
	}
	for _, c := range []struct {
		src  string
		x    complex128
		want int
	}{
		{"atan(x)", x, 1},
		{"atan(x)+sin(x)", x, 1},
		// out of range: sin and cos are both lifted; exp lifted once
		{"sin(x)", complex(2e4+0.5, 0), 2}, {"exp(x)", complex(0.5, 2e4), 1}, {"tan(x)", complex(-3e4, 0.25), 2},
		{"sinh(x)", complex(0.3, 2e4), 2},
	} {
		env, _ := mdz9kEval(t, c.src, c.x, true)
		if env.liftSeq != c.want {
			t.Errorf("%q at %v: liftSeq = %d, want %d", c.src, c.x, env.liftSeq, c.want)
		}
	}
	// The jitter reaches only lifted values: an exact-only expression is bit-identical under it.
	for _, src := range []string{"exp(x)*log(x)", "tan(x/2)+sin(x)^2+cos(x)^2"} {
		e, _ := parser.Parse(src)
		var vals [3]rsBigComplex
		for i, jit := range []float64{0, rsLiftJitter, rsLiftJitter} {
			env, _ := newRsBigEnv(nil)
			xb, _ := rsBigFromComplex(x)
			env.syms["x"] = rsBigDual{xb, rsBigOne()}
			env.jitter, env.jitterPattern = jit, i&1
			out, ok := env.evalTop(e)
			if !ok {
				t.Fatalf("%q declined", src)
			}
			vals[i] = out.v
		}
		if mdz9kDist(vals[0], vals[1]) != 0 || mdz9kDist(vals[0], vals[2]) != 0 {
			t.Errorf("%q moves under the lift jitter although every value is exact", src)
		}
	}
	// Whereas a lifted value does move.
	e, _ := parser.Parse("atan(x)")
	env0, _ := newRsBigEnv(nil)
	envJ, _ := newRsBigEnv(nil)
	xb, _ := rsBigFromComplex(x)
	env0.syms["x"] = rsBigDual{xb, rsBigOne()}
	envJ.syms["x"] = rsBigDual{xb, rsBigOne()}
	envJ.jitter = rsLiftJitter
	v0, _ := env0.evalTop(e)
	vj, _ := envJ.evalTop(e)
	if mdz9kDist(v0.v, vj.v) == 0 {
		t.Errorf("atan must still be a lifted (jittered) value")
	}
}

// The evaluator's functions through the environment: values to 2e-15 against cdEval-style
// complex128 references, derivative factors against closed forms at 1e-70, and the identities
// the lifted evaluator could not hold.
func TestRsBigEnvExactFunctionsAndDerivatives(t *testing.T) {
	pts := []complex128{complex(0.37, 0.21), complex(-1.2, 0.8), complex(2.4, -1.7), complex(-0.6, -0.3), complex(5.5, 0)}
	cases := []struct {
		f, df string
		ref   func(complex128) complex128
	}{
		{"exp(x)", "exp(x)", cmplx.Exp},
		{"log(x)", "1/x", cmplx.Log},
		{"sin(x)", "cos(x)", cmplx.Sin},
		{"cos(x)", "-sin(x)", cmplx.Cos},
		{"tan(x)", "1/cos(x)^2", cmplx.Tan},
		{"sinh(x)", "cosh(x)", cmplx.Sinh},
		{"cosh(x)", "sinh(x)", cmplx.Cosh},
		{"tanh(x)", "1/cosh(x)^2", cmplx.Tanh},
		{"sec(x)", "sin(x)/cos(x)^2", func(z complex128) complex128 { return 1 / cmplx.Cos(z) }},
		{"csc(x)", "-cos(x)/sin(x)^2", func(z complex128) complex128 { return 1 / cmplx.Sin(z) }},
		{"cot(x)", "-1/sin(x)^2", func(z complex128) complex128 { return cmplx.Cos(z) / cmplx.Sin(z) }},
		{"exp(sin(x))", "cos(x)*exp(sin(x))", func(z complex128) complex128 { return cmplx.Exp(cmplx.Sin(z)) }},
		{"log(cos(x)+3)", "-sin(x)/(cos(x)+3)", func(z complex128) complex128 { return cmplx.Log(cmplx.Cos(z) + 3) }},
	}
	for _, c := range cases {
		df, _ := parser.Parse(c.df)
		for _, x := range pts {
			_, got := mdz9kEval(t, c.f, x, true)
			env2, _ := newRsBigEnv(nil)
			xb, _ := rsBigFromComplex(x)
			env2.syms["x"] = rsBigDual{xb, rsBigOne()}
			env2.extended = true
			want, ok := env2.evalTop(df)
			if !ok {
				t.Fatalf("%q at %v declined", c.df, x)
			}
			if d, scale := mdz9kDist(got.d, want.v), mdz9kMag(want.v); d > 1e-70*math.Max(1, scale) {
				t.Errorf("d/dx %s at %v: %v away from %s (scale %g)", c.f, x, d, c.df, scale)
			}
			gc, _ := got.v.c128()
			if r := c.ref(x); cmplx.Abs(gc-r) > 2e-15*cmplx.Abs(r)+4e-16 {
				t.Errorf("%s at %v = %v, math/cmplx %v", c.f, x, gc, r)
			}
		}
	}
	// Identities as the verifier sees them: zero to 1e-70 inside the evaluator.
	for _, src := range []string{"sin(x)^2+cos(x)^2-1", "exp(x)*exp(-x)-1", "tan(x/2)-sin(x)/(1+cos(x))",
		"cosh(x)^2-sinh(x)^2-1", "exp(log(x))-x", "1000000000000*(sin(x)^2+cos(x)^2-1)"} {
		for _, x := range pts {
			_, v := mdz9kEval(t, src, x, true)
			if m := mdz9kMag(v.v); m > 1e-60 {
				t.Errorf("%s at %v = %g, want 0 to 1e-60", src, x, m)
			}
		}
	}
}

// --- end to end ------------------------------------------------------------------------------------

const mdz9kCosIntegrand = "(b*cos(c+d*x))^(1/2)/cos(c+d*x)^(3/2)"

const mdz9kCosAnswer = `(sqrt(cos(c + x*d))*sqrt(b*cos(c + x*d))*tan((1/2)*c + (1/2)*x*d)^2 + sqrt(cos(c + x*d))*sqrt(b*cos(c + x*d)))/((tan((1/2)*c + (1/2)*x*d)^2 - 1)*d)*log(tan((1/2)*c + (1/2)*x*d) - 1) + ((-sqrt(cos(c + x*d)))*sqrt(b*cos(c + x*d))*tan((1/2)*c + (1/2)*x*d)^2 - sqrt(cos(c + x*d))*sqrt(b*cos(c + x*d)))/((tan((1/2)*c + (1/2)*x*d)^2 - 1)*d)*log(1 + tan((1/2)*c + (1/2)*x*d))`

// atanh(sin u)*sqrt(b cos u)/(d sqrt(cos u)) is the same antiderivative; it never needed the exact
// values (its only transcendental identities are algebraic) and matched before.
const mdz9kCosAtanhAnswer = `atanh(sin(c+d*x))*sqrt(b*cos(c+d*x))/(d*sqrt(cos(c+d*x)))`

const mdz9kCotIntegrand = "cot(e+f*x)^6*sqrt(a-a*sin(e+f*x)^2)"

// mdz9kCotQuoted is the answer exactly as it was handed over. It is NOT an antiderivative: it is
// the NUMERATOR of one. With t = tan(u/2), u = e + f*x, s = sin u = 2t/(1+t^2):
//
//	int cos^7/sin^6 du = -1/(5 s^5) + 1/s^3 - 3/s - s
//	                   = (-t^12 + 14 t^10 - 175 t^8 - 700 t^6 - 175 t^4 + 14 t^2 - 1) / (160 t^5 (1 + t^2)),
//
// so the quoted string lacks the divisor 160*f*t^5*(1 + t^2) (f from dx = du/f).
const mdz9kCotQuoted = `(sqrt(a - a*sin(e + f*x)^2)/cos(e + f*x)*(14*(sin(e + x*f)/(1 + cos(e + x*f)))^10 - (sin(e + x*f)/(1 + cos(e + x*f)))^12 - 175*(sin(e + x*f)/(1 + cos(e + x*f)))^8 - 700*(sin(e + x*f)/(1 + cos(e + x*f)))^6 - 175*(sin(e + x*f)/(1 + cos(e + x*f)))^4 + 14*(sin(e + x*f)/(1 + cos(e + x*f)))^2 - 1))`

// mdz9kCotAnswer is the complete antiderivative.
const mdz9kCotAnswer = mdz9kCotQuoted + `/(160*f*(sin(e + x*f)/(1 + cos(e + x*f)))^5*(1 + (sin(e + x*f)/(1 + cos(e + x*f)))^2))`

// mdz9kScaled is "(k)*(answer)" for a rational k.
func mdz9kScaled(k, answer string) string { return "(" + k + ")*(" + answer + ")" }

// The quoted cot^6 answer is not an antiderivative, and the complete one is: central differences
// in plain float64 at a = 2, e = 0.3, f = 1.7 (independent of every evaluator in the package).
func TestMdz9kCotAnswerByCentralDifferences(t *testing.T) {
	const a, e, f = 2.0, 0.3, 1.7
	tOf := func(x float64) float64 { return math.Sin(e+x*f) / (1 + math.Cos(e+x*f)) }
	num := func(x float64) float64 {
		t := tOf(x)
		t2 := t * t
		return math.Sqrt(a-a*math.Pow(math.Sin(e+f*x), 2)) / math.Cos(e+f*x) *
			(14*math.Pow(t, 10) - math.Pow(t, 12) - 175*math.Pow(t, 8) - 700*math.Pow(t, 6) - 175*math.Pow(t, 4) + 14*t2 - 1)
	}
	full := func(x float64) float64 { t := tOf(x); return num(x) / (160 * f * math.Pow(t, 5) * (1 + t*t)) }
	integrand := func(x float64) float64 {
		return math.Pow(math.Cos(e+f*x)/math.Sin(e+f*x), 6) * math.Sqrt(a-a*math.Pow(math.Sin(e+f*x), 2))
	}
	const h = 1e-5
	quotedOff := false
	for _, x := range []float64{0.1, 0.2, 0.35, 0.5, 0.9} {
		d := (full(x+h) - full(x-h)) / (2 * h)
		if want := integrand(x); math.Abs(d-want) > 1e-5*math.Max(1, math.Abs(want)) {
			t.Errorf("complete answer: D = %v, integrand %v at x = %v", d, want, x)
		}
		dq := (num(x+h) - num(x-h)) / (2 * h)
		if math.Abs(dq-integrand(x)) > 1e-3*math.Max(1, math.Abs(integrand(x))) {
			quotedOff = true
		}
	}
	if !quotedOff {
		t.Errorf("the quoted (numerator-only) answer unexpectedly differentiates to the integrand")
	}
}

// The decisive checks. Each correct answer used to be Decline: float64 disagreed at one sample, the
// 256-bit evaluator lifted the trig values, and the lift-sensitivity guard called the sample
// ambiguous. With exact values it is Match, and a wrong answer is Mismatch.
func TestMdz9kRenderedVerifierExactTranscendentals(t *testing.T) {
	cases := []struct {
		name, integrand, answer string
		want                    renderedVerdict
	}{
		{"cos match", mdz9kCosIntegrand, mdz9kCosAnswer, renderedMatch},
		{"cos atanh form matches", mdz9kCosIntegrand, mdz9kCosAtanhAnswer, renderedMatch},
		{"cos wrong by 10%", mdz9kCosIntegrand, mdz9kScaled("11/10", mdz9kCosAnswer), renderedMismatch},
		{"cos wrong by 2%", mdz9kCosIntegrand, mdz9kScaled("102/100", mdz9kCosAnswer), renderedMismatch},
		{"cos wrong by 2x", mdz9kCosIntegrand, mdz9kScaled("2", mdz9kCosAnswer), renderedMismatch},
		{"cos wrong sign", mdz9kCosIntegrand, mdz9kScaled("-1", mdz9kCosAnswer), renderedMismatch},
		{"cot^6 complete answer matches", mdz9kCotIntegrand, mdz9kCotAnswer, renderedMatch},
		{"cot^6 wrong by 10%", mdz9kCotIntegrand, mdz9kScaled("11/10", mdz9kCotAnswer), renderedMismatch},
		{"cot^6 wrong by 2x", mdz9kCotIntegrand, mdz9kScaled("2", mdz9kCotAnswer), renderedMismatch},
		{"cot^6 quoted numerator is no antiderivative", mdz9kCotIntegrand, mdz9kCotQuoted, renderedMismatch},
	}
	for _, c := range cases {
		if got := verifyRenderedAnswerNumeric(c.integrand, c.answer, "x"); got != c.want {
			t.Errorf("%s: verdict %v, want %v", c.name, got, c.want)
		}
	}
	// A 1% error sits exactly ON rsMismatchTol (1e-2). With exact values the relative error is 0.01
	// to 70 digits, which is not "> 1e-2": it is the verifier's documented grey zone, so it must
	// never be Match (it was Mismatch before only through the lifting noise).
	for _, ans := range []string{mdz9kCosAnswer} {
		if got := verifyRenderedAnswerNumeric(mdz9kCosIntegrand, mdz9kScaled("101/100", ans), "x"); got == renderedMatch {
			t.Errorf("an answer 1%% off must not Match")
		}
	}
}

// Every sample of the correct cos answer is decided: none ambiguous, hundreds agreeing.
func TestMdz9kCosAnswerHasNoAmbiguousSample(t *testing.T) {
	integrand, errs := parser.Parse(mdz9kCosIntegrand)
	if len(errs) > 0 {
		t.Fatalf("parse integrand: %v", errs)
	}
	answer, errs := parser.Parse(mdz9kCosAnswer)
	if len(errs) > 0 {
		t.Fatalf("parse answer: %v", errs)
	}
	bindings := rsVerifyBindings(rsVerifyParams(integrand, "x"))
	res, err := rsAgreementOn(integrand, answer, nil, "x", bindings, rsVerifySamples)
	if err != nil {
		t.Fatalf("rsAgreementOn: %v", err)
	}
	agree, ambiguous := 0, 0
	for _, r := range res {
		if r.mismatch {
			t.Fatalf("correct answer reported a mismatch")
		}
		agree += r.agree
		ambiguous += r.ambiguous
	}
	if ambiguous != 0 {
		t.Errorf("%d ambiguous samples remain (agree %d)", ambiguous, agree)
	}
	if agree < 400 {
		t.Errorf("only %d agreeing samples", agree)
	}
	// The recorded offender: b = 1.9, c = -0.45, d = 2.6 (every x of the sweep).
	b := map[string]complex128{"b": 1.9, "c": -0.45, "d": 2.6}
	bad := 0
	for _, x := range rsVerifySamples {
		if st, _ := rsClassifySample(answer, integrand, nil, nil, b, "x", x); st == rsSampleAmbiguous || st == rsSampleMismatch {
			bad++
		}
	}
	if bad != 0 {
		t.Errorf("%d samples at b=1.9, c=-0.45, d=2.6 are ambiguous or mismatched", bad)
	}
	if !strings.Contains(mdz9kCosAnswer, "tan(") {
		t.Fatalf("test answer lost its tan values")
	}
}
