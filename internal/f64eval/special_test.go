package f64eval

import (
	"errors"
	"math"
	"math/big"
	"math/rand"
	"testing"
	"time"
)

// The comparison of the special functions with evalf at random points is TestCompileAgreesWithEvalf in cmd,
// because evalf's evaluator is in a package that imports this one. Here are the tables, exact values, and the
// arguments where evalf has no value or is not accurate.

func sameFloat(a, b float64) bool { return a == b || math.IsNaN(a) && math.IsNaN(b) }

// A fused subtraction of the quotient times the divisor can count the
// product's rounding error twice. Check both words against exact rationals.
func TestDDDivDProductResidual(t *testing.T) {
	for _, pair := range [][2]int64{{1, 3}, {-1, 7}, {5, -11}, {37, 19}, {9, 8}} {
		a, b := pair[0], pair[1]
		q := big.NewRat(a, b)
		hi, _ := q.Float64()
		lo, _ := q.Sub(q, new(big.Rat).SetFloat64(hi)).Float64()
		got := ddDivD(dd{hi: float64(a)}, float64(b))
		if got.hi != hi || got.lo != lo {
			t.Errorf("%d/%d = (%g, %g), want (%g, %g)", a, b, got.hi, got.lo, hi, lo)
		}
	}
}

func relativeError(got, want float64) float64 {
	if sameFloat(got, want) {
		return 0
	}
	return math.Abs(got-want) / math.Abs(want)
}

func evalAt(t *testing.T, expr string, x float64) float64 {
	t.Helper()
	p, err := CompileString(expr, []string{"x"})
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	return p.Eval([]float64{x})
}

// TestEulerGammaDigits: the digits of eulerGamma, from (5.11.2) at z = 2^10, where psi(z) = H_(z-1) - gamma:
// gamma = H_(z-1) - ln z + 1/(2z) + sum B_2k/(2k z^2k), with ln z = 10 ln 2 and ln 2 = sum 1/(k 2^k).
func TestEulerGammaDigits(t *testing.T) {
	const prec = 200
	number := func(n int64) *big.Float { return new(big.Float).SetPrec(prec).SetInt64(n) }
	quotient := func(a, b *big.Float) *big.Float { return new(big.Float).SetPrec(prec).Quo(a, b) }
	sum := quotient(number(1), number(2*1024))
	for k := int64(1); k < 1024; k++ {
		sum.Add(sum, quotient(number(1), number(k)))
	}
	ln2 := number(0)
	for k := int64(1); k < 180; k++ {
		term := quotient(number(1), number(k))
		ln2.Add(ln2, term.SetMantExp(term, -int(k)))
	}
	sum.Sub(sum, ln2.Mul(ln2, number(10)))
	for k, b := range []*big.Rat{big.NewRat(1, 6), big.NewRat(-1, 30), big.NewRat(1, 42), big.NewRat(-1, 30), big.NewRat(5, 66)} {
		term := new(big.Float).SetPrec(prec).SetRat(b)
		term.Quo(term, number(int64(2*k+2)))
		sum.Add(sum, term.SetMantExp(term, -20*(k+1)))
	}
	written := new(big.Float).SetPrec(prec).SetFloat64(ddGamma.hi)
	written.Add(written, new(big.Float).SetFloat64(ddGamma.lo))
	if d, _ := sum.Sub(sum, written).Float64(); math.Abs(d) > 1e-26 {
		t.Errorf("gamma is off by %v", d)
	}
}

// TestSpecialTables: values of the tables that have a closed form.
func TestSpecialTables(t *testing.T) {
	tab := tables()
	for _, c := range []struct {
		name      string
		got, want float64
	}{
		{"zeta(2)", tab.zetaPos[2], math.Pi * math.Pi / 6},
		{"zeta(4)", tab.zetaPos[4], math.Pow(math.Pi, 4) / 90},
		{"zeta(12)", tab.zetaPos[12], 691 * math.Pow(math.Pi, 12) / 638512875},
		{"zeta(-1)", tab.zetaNeg[1], -1.0 / 12},
		{"zeta(-3)", tab.zetaNeg[3], 1.0 / 120},
		{"B_12", tab.bernoulli[6], -691.0 / 2730},
		{"c_4 of W", tab.lambert[4], 1.0 / 270}, // -c_4, c_4 = -1/270 (4.13.7)
		{"c_3 of W", tab.lambert[3], 1.0 / 36},
		{"10!", tab.factorials[10], 3628800},
	} {
		if relativeError(c.got, c.want) > 1e-15 {
			t.Errorf("%s = %v, want %v", c.name, c.got, c.want)
		}
	}
	for m := 1; m <= eulerianMax; m++ { // the Eulerian numbers of order m sum to m!
		sum := dd{}
		for _, v := range tab.eulerian[m] {
			sum = ddAdd(sum, v)
		}
		if relativeError(sum.value(), tab.factorials[m]) > 1e-15 {
			t.Errorf("the Eulerian numbers of order %d sum to %v", m, sum.value())
		}
	}
}

// TestExpIntegralAgainstBig: E_p(x) for every size of p, where evalf's value is accurate to 1e-5 only at some
// points (p = 70, x = 38), against the even part of the continued fraction
// (8.19.17) in 300 bits.
func TestExpIntegralAgainstBig(t *testing.T) {
	reference := func(p, x float64) float64 {
		const prec, terms = 300, 3000
		number := func(v float64) *big.Float { return new(big.Float).SetPrec(prec).SetFloat64(v) }
		base := number(x)
		base.Add(base, number(p))
		b := func(k int) *big.Float { return new(big.Float).SetPrec(prec).Add(base, number(float64(2*k))) }
		value := b(terms)
		for k := terms; k > 0; k-- {
			a := new(big.Float).SetPrec(prec).Add(number(p), number(float64(k-1)))
			a.Mul(a, number(float64(k)))
			value = b(k-1).Sub(b(k-1), a.Quo(a, value))
		}
		v, _ := value.Float64()
		return math.Exp(-x) / v
	}
	rng := rand.New(rand.NewSource(3))
	worst := 0.0
	for range 400 {
		p, x := 130*rng.Float64()-20, 0.3*math.Exp(rng.Float64()*math.Log(700/0.3))
		if rng.Intn(3) == 0 {
			p = math.Round(p)
		}
		e := relativeError(expIntegral([]float64{p, x}, nil), reference(p, x))
		worst = math.Max(worst, e)
		if e > 1e-13 {
			t.Errorf("E_%v(%v) = %v, want %v", p, x, expIntegral([]float64{p, x}, nil), reference(p, x))
		}
	}
	t.Logf("largest relative error %.1e", worst)
}

// TestIncompleteGammaAgainstBig: Gamma(n, x) and E_(1-n)(x) for integers n >= 1 and both signs of x, where
// x^n, e^(-x), Gamma(n) and their products leave the range of float64 and the value does not, against
// (8.4.8) in big.Float: a value in the range is never lost, and one above it is not finite.
func TestIncompleteGammaAgainstBig(t *testing.T) {
	const prec = 8000
	number := func(v float64) *big.Float { return new(big.Float).SetPrec(prec).SetFloat64(v) }
	// e^x is (e^(x 2^-60))^(2^60), whose rounding costs 60 bits.
	exp := func(x float64) *big.Float {
		sum, term, at := number(1), number(1), number(math.Ldexp(x, -60))
		for k := 1.0; k < 120; k++ {
			sum.Add(sum, term.Quo(term.Mul(term, at), number(k)))
		}
		for range 60 {
			sum.Mul(sum, sum)
		}
		return sum
	}
	reference := func(n int, x float64) (gamma, e float64) {
		p, power, at := number(1), number(1), number(x)
		for k := 1; k < n; k++ {
			power.Mul(power, at)
			p.Add(p.Mul(p, number(float64(k))), power)
		}
		p.Mul(p, exp(-x))
		gamma, _ = p.Float64()
		e, _ = p.Quo(p, power.Mul(power, at)).Float64()
		return gamma, e
	}
	rng := rand.New(rand.NewSource(9))
	check := func(name string, n int, x, got, want float64) {
		switch {
		case math.IsInf(want, 0):
			if finite(got) {
				t.Errorf("%s, n = %d, x = %v: %v is above the range", name, n, x, got)
			}
		case math.Abs(want) < 1e-307:
			if !(math.Abs(got) < 1e-306) {
				t.Errorf("%s, n = %d, x = %v: %v, want %v", name, n, x, got, want)
			}
		case !(relativeError(got, want) <= 5e-14):
			t.Errorf("%s, n = %d, x = %v: %v, want %v", name, n, x, got, want)
		}
	}
	orders := []int{1, 2, 3, 5, 20, 60, 100, 150, 170, 171, 172, 173, 200, 300, 700, 1500}
	for range 300 {
		n, x := orders[rng.Intn(len(orders))], 0.1*math.Exp(rng.Float64()*math.Log(7400))
		if rng.Intn(2) == 0 {
			x = -x
		}
		gamma, e := reference(n, x)
		check("Gamma(n,x)", n, x, incompleteGamma([]float64{float64(n), x}, nil), gamma)
		check("E_(1-n)(x)", n, x, expIntegral([]float64{float64(1 - n), x}, nil), e)
	}
}

// betaPower is the integral of t^(a-1) (1-t)^(b-1) from 0 to z in 6,000 bits, for integers a > 0 and b with
// a + b <= 0: z^a (1-z)^b/a 2F1(1, a+b; a+1; z) (DLMF 8.17.7 and 15.8.1), a polynomial times powers.
func betaPower(a, b int, z float64) *big.Float {
	number := func(v float64) *big.Float { return new(big.Float).SetPrec(6000).SetFloat64(v) }
	power := func(x *big.Float, n int) *big.Float {
		value, square := number(1), number(0).Set(x)
		for k := max(n, -n); k > 0; k /= 2 {
			if k%2 == 1 {
				value.Mul(value, square)
			}
			square.Mul(square, square)
		}
		if n < 0 {
			return value.Quo(number(1), value)
		}
		return value
	}
	x := number(z)
	sum, term := number(1), number(1)
	for k := 0; k < -a-b; k++ {
		term.Mul(term, number(float64(a+b+k)))
		term.Quo(term.Mul(term, x), number(float64(a+1+k)))
		sum.Add(sum, term)
	}
	sum.Mul(sum, power(x, a))
	sum.Mul(sum, power(number(0).Sub(number(1), x), b))
	return sum.Quo(sum, number(float64(a)))
}

// TestIncompleteBetaOutOfRangeFactors: z^a/a and the 2F1 of an incomplete beta function are out of the range
// of float64 for large parameters where their product is not. The value is right or comes from elsewhere,
// never an infinity, a NaN or a zero that only a factor caused.
func TestIncompleteBetaOutOfRangeFactors(t *testing.T) {
	asked := false
	elsewhere := func(string, []string) (func([]float64) float64, error) {
		return func([]float64) float64 { asked = true; return math.NaN() }, nil
	}
	beta, err := CompileStringWith("IncompleteBeta(a,b,x)", []string{"a", "b", "x"}, elsewhere)
	if err != nil {
		t.Fatal(err)
	}
	gauss, err := CompileStringWith("Hypergeometric2F1(a,1-b,a+1,x)", []string{"a", "b", "x"}, elsewhere)
	if err != nil {
		t.Fatal(err)
	}
	computed, fallbacks := 0, 0
	for _, a := range []int{1, 3, 40, 300, 601, 1030, 1070, 1100, 1500} {
		for _, over := range []int{0, 1, 20, 300, 1097} { // -(a+b)
			for _, x := range []float64{-3, -0.75, -0.25, 0.125, 0.375, 0.5, 0.625, 0.8125, 0.9375} {
				b := -a - over
				exact := betaPower(a, b, x)
				want, _ := exact.Float64()
				at := []float64{float64(a), float64(b), x}
				asked = false
				got := beta.Eval(at)
				switch {
				case asked:
					fallbacks++
				case math.IsInf(want, 0) || math.Abs(want) < 1e-300:
					if got != want && math.Abs(got-want) > 1e-300 {
						t.Errorf("IncompleteBeta(%d,%d,%v) = %v, want %v", a, b, x, got, want)
					}
				case !(math.Abs(got-want) <= 1e-12*math.Abs(want)):
					t.Errorf("IncompleteBeta(%d,%d,%v) = %v, want %v", a, b, x, got, want)
				default:
					computed++
				}
				// 2F1(a, 1-b; a+1; x) = a x^(-a) times it.
				scale := new(big.Float).SetPrec(6000).SetFloat64(float64(a))
				for range a {
					scale.Quo(scale, new(big.Float).SetFloat64(x))
				}
				want, _ = scale.Mul(scale, exact).Float64()
				asked = false
				if got := gauss.Eval(at); !asked && !math.IsInf(want, 0) && math.Abs(want) > 1e-300 &&
					!(math.Abs(got-want) <= 1e-12*math.Abs(want)) {
					t.Errorf("Hypergeometric2F1(%d,%d,%d,%v) = %v, want %v", a, 1-b, a+1, x, got, want)
				}
			}
		}
	}
	t.Logf("%d values computed here, %d left to elsewhere", computed, fallbacks)
	if computed < 150 {
		t.Errorf("only %d values were computed here", computed)
	}
	// Not real, or no value: that needs no other evaluator.
	for _, at := range [][]float64{{2.5, 2.5, 1.5}, {-3, 2.5, 0.5}, {2, -3, 1}, {0, 2.5, 0.5}} {
		asked = false
		if got := beta.Eval(at); !math.IsNaN(got) || asked {
			t.Errorf("IncompleteBeta(%v) = %v, elsewhere asked: %v", at, got, asked)
		}
	}
}

// TestSpecialValues: exact values, limits, and arguments where the value is not real or infinite.
func TestSpecialValues(t *testing.T) {
	nan, inf := math.NaN(), math.Inf(1)
	for _, c := range []struct {
		expr    string
		x, want float64
	}{
		{"Si(x)", 0, 0}, {"Shi(x)", 0, 0}, {"erfi(x)", 0, 0}, {"FresnelS(x)", 0, 0}, {"FresnelC(x)", 0, 0},
		{"Ei(x)", 0, -inf}, {"Ei(x)", -2, nan}, {"li(x)", 0.5, nan}, {"li(x)", 1, -inf}, {"li(x)", 0, 0},
		{"Ci(x)", -2, nan}, {"Chi(x)", -2, nan}, {"loggamma(x)", -0.5, nan}, {"loggamma(x)", 1, 0},
		{"gamma(x)", 5, 24}, {"gamma(x)", -2, nan}, {"factorial(x)", 20, 2432902008176640000}, {"factorial(x)", -1, nan},
		{"digamma(x)", -3, nan}, {"digamma(x)", 1, -eulerGamma}, {"digamma(x)", 0.5, -eulerGamma - 2*math.Ln2},
		{"dilog(x)", 1, math.Pi * math.Pi / 6}, {"dilog(x)", -1, -math.Pi * math.Pi / 12}, {"dilog(x)", 1.5, nan},
		{"dilog(x)", 0.5, math.Pi*math.Pi/12 - math.Ln2*math.Ln2/2},
		{"polylog(1,x)", 0.5, math.Ln2}, {"polylog(0,x)", 3, -1.5}, {"polylog(-1,x)", 3, 0.75}, {"polylog(-2,x)", 2, -6},
		{"lambert_w(x)", math.E, 1}, {"lambert_w(x)", 0, 0}, {"lambert_w(x)", -0.4, nan}, {"lambert_w(x)", -0.36787944117144228, -1},
		{"GammaInc(2,x)", 0, 1}, {"GammaInc(3,x)", -1, math.E}, {"GammaInc(1/2,x)", -1, nan}, {"GammaInc(-1,x)", -1, nan},
		{"GammaInc(1,x)", 30, math.Exp(-30)}, {"Ei(3,x)", 0, 0.5}, {"Ei(1,x)", -1, nan}, {"Ei(0,x)", 2, math.Exp(-2) / 2},
		// Out of the range on the way only.
		{"GammaInc(172,x)", 200, 2.479851730704797888e307}, {"GammaInc(343/2,x)", 171, 4.789935437444389e307},
		{"GammaInc(1000,x)", 10000, 0}, {"psi(150,x)", 1000, -4.1017783919253752648e-190}, {"zeta(2,x)", 1e300, 1e-300},
		{"zeta(101/100,x)", 1e308, 0.0831763771102665}, {"zeta(3/2,x)", 1e300, 2e-150},
		{"Hypergeometric1F1(50,3,x)", -745, -3.31345778180081902890e-253},
		// Left of a pole, where 1 - (x - floor(x)) would lose digits.
		{"zeta(3,x)", -0.0009765625, -1073741822.7947662851549}, {"psi(1,x)", -0.0009765625, 1048577.6472849346563},
		{"psi(1,x)", 1, math.Pi * math.Pi / 6}, {"psi(1,x)", -0.5, math.Pi*math.Pi/2 + 4}, {"zeta(2,x)", -1, nan},
		{"zeta(4,x)", 0.5, math.Pow(math.Pi, 4) / 6}, {"zeta(5/2,x)", -0.5, nan},
		{"EllipticF(x,0)", 7.5, 7.5}, {"EllipticE(x,0)", -7.5, -7.5}, {"EllipticF(x,2)", 1, nan}, {"EllipticF(x,1)", 2, nan},
		{"EllipticE(x,1)", 1, math.Sin(1)}, {"EllipticE(x,1)", math.Pi, 2},
		{"Hypergeometric1F1(1,1,x)", 3, math.Exp(3)}, {"Hypergeometric1F1(1,2,x)", -500, 1.0 / 500},
		{"Hypergeometric1F1(1/2,-1,x)", 3, nan}, {"Hypergeometric1F1(-2,-3,x)", 3, 4.5},
		{"Hypergeometric2F1(1,1,2,x)", 0.999, -math.Log1p(-0.999) / 0.999}, {"Hypergeometric2F1(1,1,2,x)", 2, nan},
		{"Hypergeometric2F1(1,1,2,x)", -1e8, math.Log(1e8+1) / 1e8}, {"Hypergeometric2F1(1,3,3,x)", 3, -0.5},
		{"Hypergeometric2F1(1/2,1/2,3/2,x)", 1, math.Pi / 2}, {"HypergeometricPFQ([],[],x)", -20, math.Exp(-20)},
		{"HypergeometricPFQ([],[3/2],x)", -400, Sin(40) / 40}, {"HypergeometricPFQ([1],[2],x)", -300, 1.0 / 300},
		{"AppellF1(1,1,1,2,x,x)", 0.5, 2}, {"AppellF1(1,1/2,1,2,x,0)", 2, nan},
		{"omega(4,2)+x", 0, -1}, {"omega(3,6)+x", 0, 1}, {"omega(3,1)+x", 0, nan}, {"EulerGamma+x", 0, eulerGamma},
		{"arccot(x)", 0, nan}, {"arccot(x)", -1, -math.Pi / 4}, {"arcsec(x)", 2, math.Pi / 3}, {"arccsc(x)", 0.5, nan},
	} {
		got := evalAt(t, c.expr, c.x)
		if math.IsInf(c.want, 0) && math.IsInf(got, 0) {
			continue
		}
		if e := math.Abs(got - c.want); !sameFloat(got, c.want) && !(e <= 2e-14*math.Abs(c.want)) && !(e < 1e-7 && c.want == -1) {
			t.Errorf("%s at %v: %v, want %v", c.expr, c.x, got, c.want)
		}
	}
}

// TestRoundTruncFracMod: the values are the exact ones, correctly rounded.
func TestRoundTruncFracMod(t *testing.T) {
	for _, c := range []struct {
		expr string
		want float64
	}{
		{"round(5/2)", 2}, {"round(7/2)", 4}, {"round(-5/2)", -2}, {"round(-0.6)", -1}, {"round(2.4)", 2},
		{"trunc(-2.7)", -2}, {"trunc(2.7)", 2}, {"frac(-2.75)", -0.75}, {"frac(2.75)", 0.75},
		{"mod(7,3)", 1}, {"mod(-7,3)", 2}, {"mod(7,-3)", -2}, {"mod(-7,-3)", -1}, {"mod(6,-3)", 0}, {"mod(1,0)", math.NaN()},
		{"mod(5.5,2)", 1.5},
	} {
		if got := evalAt(t, c.expr, 0); !sameFloat(got, c.want) {
			t.Errorf("%s = %v, want %v", c.expr, got, c.want)
		}
	}
	rng := rand.New(rand.NewSource(5))
	for range 3000 {
		x := (rng.Float64()*2 - 1) * math.Exp(40*rng.Float64()-10)
		m := (rng.Float64()*2 - 1) * math.Exp(20*rng.Float64()-10)
		rx, rm := new(big.Rat).SetFloat64(x), new(big.Rat).SetFloat64(m)
		q := new(big.Rat).Quo(rx, rm)
		floor := new(big.Int).Div(q.Num(), q.Denom()) // Euclidean, so the floor: the denominator is positive
		exact, _ := rx.Sub(rx, rm.Mul(rm, new(big.Rat).SetInt(floor))).Float64()
		if got := realMod(x, m); got != exact {
			t.Fatalf("mod(%v, %v) = %v, want %v", x, m, got, exact)
		}
	}
}

// TestSeveralArgumentErrors: a wrong number of arguments, and calls that have no value in evalf either, are
// declined, and a function that only the other evaluator has needs it.
func TestSeveralArgumentErrors(t *testing.T) {
	for _, expr := range []string{
		"zeta(x)", "GammaInc(x)", "polylog(x)", "gamma(1/2,x)", "gamma(1,2,x)", "EllipticF(x)", "round(x,2)", "mod(x)",
		"Hypergeometric1F1(1,x)", "HypergeometricPFQ(1,2,x)", "EllipticPi(1/2,x,1/3)", "GammaInc(HankelH1(0,x),x)",
	} {
		var unsupported *UnsupportedError
		if _, err := CompileString(expr, []string{"x"}); !errors.As(err, &unsupported) {
			t.Errorf("%s: want an UnsupportedError, got %v", expr, err)
		}
	}
	calls := 0
	elsewhere := func(text string, names []string) (func([]float64) float64, error) {
		if text != "EllipticPi(q1,q2,q3)" || len(names) != 3 {
			t.Errorf("elsewhere got %s, %v", text, names)
		}
		return func(v []float64) float64 { calls++; return v[0] + 10*v[1] + 100*v[2] }, nil
	}
	p, err := CompileStringWith("2*EllipticPi(1,x,3) + EllipticPi(1,2,3)", []string{"x"}, elsewhere)
	if err != nil {
		t.Fatal(err)
	}
	if got := p.Eval([]float64{5}); got != 2*351+321 || calls != 2 {
		t.Errorf("value %v after %d calls", got, calls)
	}
	if got := p.Eval([]float64{math.Inf(1)}); !math.IsNaN(got) {
		t.Errorf("an infinite argument gives %v", got)
	}
}

// TestSpecialFunctionSpeed: 10,000 points of Si(x)*cos(y), of which half take the double-double series, are
// far below a second. The bound is loose for a loaded machine.
func TestSpecialFunctionSpeed(t *testing.T) {
	p, err := CompileString("Si(x)*cos(y)", []string{"x", "y"})
	if err != nil {
		t.Fatal(err)
	}
	started := time.Now()
	for i := range 10000 {
		p.Eval([]float64{float64(i%100) - 50, float64(i/100) / 10})
	}
	elapsed := time.Since(started)
	t.Logf("10,000 points of Si(x)*cos(y): %v", elapsed)
	if elapsed > 5*time.Second {
		t.Errorf("10,000 points took %v", elapsed)
	}
}
