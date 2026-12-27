package cmd

import (
	"fmt"
	"math"
	"math/rand"
	"os"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"
)

// span is an interval of arguments to draw from: uniformly, or, with decades set, with a logarithm that is
// uniform; decades also draws -x for half of them when both is set.
type span struct {
	lo, hi        float64
	decades, both bool
}

func (s span) draw(rng *rand.Rand) float64 {
	if !s.decades {
		return s.lo + rng.Float64()*(s.hi-s.lo)
	}
	x := s.lo * math.Exp(rng.Float64()*math.Log(s.hi/s.lo))
	if s.both && rng.Intn(2) == 0 {
		return -x
	}
	return x
}

func uniform(lo, hi float64) span   { return span{lo: lo, hi: hi} }
func positive(lo, hi float64) span  { return span{lo: lo, hi: hi, decades: true} }
func bothSigns(lo, hi float64) span { return span{lo: lo, hi: hi, decades: true, both: true} }

// compileAccuracyRow compares compile with evalf on one expression in x. The spans cover the domain and,
// closely, the points where the kernel changes its method. reference is another expression of the same
// function, where evalf computes the function itself in float64 only: its value is then the less
// accurate one. floor is the size below which an error is measured against floor rather than the value,
// for a function with zeros: a tenth of its size next to them. other are the names with the same values.
type compileAccuracyRow struct {
	expr      string
	other     []string
	spans     []span
	reference string
	floor     func(x float64) float64
	// cut is set where the function is not real for x < 0. evalf drops an imaginary part that is too small beside
	// the real one, as that of Y_4(x), 2 J_4(|x|), next to 0.
	cut bool
}

// The arguments of the Bessel functions: small and large ones, and closely those where the kernel changes its
// method, 2, 25 and, for the orders 50 and 99/2, the order and nu^2/2.
var (
	besselSpans   = []span{bothSigns(1e-3, 1000), uniform(1.5, 2.5), uniform(20, 30), uniform(40, 60), uniform(1200, 1300)}
	modifiedSpans = []span{bothSigns(1e-3, 700), uniform(1.5, 2.5), uniform(20, 30), uniform(40, 60)}
)

// besselFloorOf is a tenth of the amplitude sqrt(2/(pi x)) of J and Y beyond the order, where they have their zeros.
func besselFloorOf(order float64) func(x float64) float64 {
	return func(x float64) float64 {
		if x = math.Abs(x); x < order {
			return 0
		}
		return 0.1 * math.Min(1, math.Sqrt(2/(math.Pi*x)))
	}
}

var besselFloor = besselFloorOf(0.5)

func constantFloor(f float64) func(float64) float64 { return func(float64) float64 { return f } }

var compileAccuracyRows = []compileAccuracyRow{
	{expr: "Ei(x)", spans: []span{bothSigns(1e-8, 700), uniform(30, 50), uniform(0.3, 0.45)}, floor: constantFloor(0.1)},
	{expr: "li(x)", spans: []span{positive(1e-3, 1e12), uniform(1, 3)}, floor: constantFloor(0.1)},
	{expr: "Si(x)", spans: []span{bothSigns(1e-6, 1e6), uniform(35, 45)}},
	{expr: "Ci(x)", spans: []span{bothSigns(1e-6, 1e6), uniform(35, 45)},
		floor: func(x float64) float64 { return 0.1 * math.Min(1, 1/math.Abs(x)) }},
	{expr: "Shi(x)", spans: []span{bothSigns(1e-6, 700), uniform(35, 45)}},
	{expr: "Chi(x)", spans: []span{bothSigns(1e-6, 700), uniform(35, 45), uniform(0.4, 0.6)}, floor: constantFloor(0.1)},
	{expr: "erf(x)", spans: []span{bothSigns(1e-6, 30)}},
	{expr: "erfc(x)", spans: []span{bothSigns(1e-3, 26)}},
	{expr: "erfi(x)", spans: []span{bothSigns(1e-6, 26), uniform(6, 7)}},
	{expr: "FresnelS(x)", spans: []span{bothSigns(1e-3, 500), uniform(4.5, 5.5)}},
	{expr: "FresnelC(x)", spans: []span{bothSigns(1e-3, 500), uniform(4.5, 5.5)}},
	{expr: "gamma(x)", spans: []span{bothSigns(1e-6, 170)}},
	{expr: "loggamma(x)", other: []string{"lngamma"}, spans: []span{bothSigns(1e-6, 1e6), uniform(0.9, 2.1)}, floor: constantFloor(0.1)},
	{expr: "digamma(x)", other: []string{"psi"}, spans: []span{bothSigns(1e-6, 1e3), uniform(-5, 14)}, floor: constantFloor(0.1)},
	{expr: "factorial(x)", spans: []span{bothSigns(1e-6, 160)}, reference: "gamma(x+1)"},
	{expr: "dilog(x)", other: []string{"Li_2", "li2", "dilogarithm"}, spans: []span{bothSigns(1e-6, 1e6), uniform(-2, 1.1)}, reference: "polylog(2,x)"},
	{expr: "lambert_w(x)", other: []string{"lambertw", "ProductLog"}, spans: []span{bothSigns(1e-8, 1e100), uniform(-0.36, -0.3), uniform(15, 25)}},
	{expr: "arccot(x)", other: []string{"acot"}, spans: []span{bothSigns(1e-3, 1e3)}},
	{expr: "arcsec(x)", other: []string{"asec"}, spans: []span{bothSigns(0.5, 1e3)}},
	{expr: "arccsc(x)", other: []string{"acsc"}, spans: []span{bothSigns(0.5, 1e3)}},
	{expr: "modulus(x)", other: []string{"abs"}, spans: []span{bothSigns(1e-3, 1e3)}},

	{expr: "polylog(2,x)", other: []string{"polylogarithm"}, spans: []span{bothSigns(1e-6, 1e6), uniform(-2, 1.1)}},
	{expr: "polylog(3,x)", spans: []span{bothSigns(1e-6, 1e3), uniform(-2, 1.1)}},
	// Just beyond 1 the imaginary part, -pi ln(x)^6/6!, is below what evalf keeps.
	{expr: "polylog(7,x)", spans: []span{bothSigns(1e-6, 1), uniform(-1e3, 1), uniform(1.5, 1e3)}},
	{expr: "polylog(1,x)", spans: []span{uniform(-10, 2)}},
	{expr: "polylog(0,x)", spans: []span{uniform(-10, 10)}},
	{expr: "polylog(-3,x)", spans: []span{uniform(-10, 10)}, floor: constantFloor(0.01)},
	{expr: "polylog(5/2,x)", spans: []span{uniform(-3, 1.1)}},
	{expr: "GammaInc(1/2,x)", spans: []span{bothSigns(1e-6, 700), uniform(1, 2)}},
	{expr: "GammaInc(0,x)", spans: []span{bothSigns(1e-6, 700), uniform(1, 2)}},
	{expr: "GammaInc(-2,x)", spans: []span{bothSigns(1e-3, 40), uniform(1, 2)}},
	{expr: "GammaInc(-5/2,x)", spans: []span{bothSigns(1e-3, 40), uniform(1, 2)}},
	{expr: "GammaInc(7/2,x)", spans: []span{bothSigns(1e-3, 40), uniform(4, 5)}},
	{expr: "GammaInc(5,x)", spans: []span{bothSigns(1e-3, 40)}, floor: constantFloor(1e-20)},
	{expr: "GammaInc(1/1000,x)", spans: []span{positive(1e-3, 40)}},
	{expr: "GammaInc(-2001/1000,x)", spans: []span{positive(1e-3, 40)}},
	{expr: "GammaInc(x,2)", spans: []span{uniform(-20, 20)}},
	{expr: "GammaInc(x,1/3)", spans: []span{uniform(-20, 20)}},
	{expr: "GAMMA(30,x)", spans: []span{positive(1, 100)}},
	{expr: "Gamma(1/3,x)", spans: []span{positive(1e-3, 100)}},
	{expr: "Ei(1,x)", spans: []span{bothSigns(1e-3, 40), uniform(1, 2)}, reference: "GammaInc(0,x)"},
	{expr: "Ei(3,x)", spans: []span{bothSigns(1e-3, 40), uniform(1, 2)}, reference: "x^2*GammaInc(-2,x)"},
	{expr: "Ei(-2,x)", spans: []span{bothSigns(1e-3, 40)}, reference: "GammaInc(3,x)/x^3"},
	{expr: "Ei(3/2,x)", spans: []span{bothSigns(1e-3, 40), uniform(1, 2)}, reference: "sqrt(x)*GammaInc(-1/2,x)"},
	{expr: "Ei(1/2,x)", spans: []span{bothSigns(1e-3, 40), uniform(1, 2)}, reference: "GammaInc(1/2,x)/sqrt(x)"},
	{expr: "Ei(100,x)", spans: []span{positive(1e-3, 40), uniform(1, 2)}},
	{expr: "psi(0,x)", spans: []span{bothSigns(1e-3, 1e3)}, floor: constantFloor(0.1)},
	{expr: "psi(1,x)", other: []string{"polygamma"}, spans: []span{bothSigns(1e-3, 1e3)}},
	{expr: "psi(2,x)", spans: []span{bothSigns(1e-3, 1e2)}, floor: constantFloor(0.1)},
	{expr: "psi(5,x)", spans: []span{bothSigns(1e-3, 1e2)}},
	{expr: "psi(-1,x)", spans: []span{bothSigns(1e-3, 1e2)}, floor: constantFloor(0.01)},
	{expr: "psi(-2,x)", spans: []span{bothSigns(1e-2, 1e2)}},
	{expr: "zeta(3,x)", spans: []span{bothSigns(1e-3, 1e2)}, floor: constantFloor(0.1)},
	{expr: "zeta(5/2,x)", spans: []span{bothSigns(1e-3, 1e2)}},
	{expr: "zeta(1/2,x)", spans: []span{bothSigns(1e-3, 1e2)}, floor: constantFloor(0.1)},
	{expr: "zeta(-5/2,x)", spans: []span{bothSigns(1e-3, 1e2)}},
	{expr: "zeta(x,2)", spans: []span{uniform(-10, 20)}, floor: constantFloor(0.1)},
	{expr: "EllipticF(x,-1)", other: []string{"elliptic_f"}, spans: []span{bothSigns(1e-6, 1e3)}},
	{expr: "EllipticF(x,1/3)", spans: []span{bothSigns(1e-6, 1e3)}},
	{expr: "EllipticF(x,99/100)", spans: []span{bothSigns(1e-3, 1e3)}},
	{expr: "EllipticF(x,2)", spans: []span{uniform(-2, 2)}},
	{expr: "EllipticF(x,1)", spans: []span{uniform(-2, 2)}},
	{expr: "EllipticF(7/5,x)", spans: []span{uniform(-50, 2)}},
	{expr: "EllipticF(arcsin(x),-1)", spans: []span{uniform(-1.1, 1.1)}},
	{expr: "EllipticE(x,-1)", other: []string{"elliptic_e"}, spans: []span{bothSigns(1e-6, 1e3)}},
	{expr: "EllipticE(x,1/3)", spans: []span{bothSigns(1e-6, 1e3)}},
	{expr: "EllipticE(x,99/100)", spans: []span{bothSigns(1e-3, 1e3)}},
	{expr: "EllipticE(x,2)", spans: []span{uniform(-2, 2)}},
	{expr: "EllipticE(x,1)", spans: []span{uniform(-20, 20)}},
	{expr: "EllipticE(7/5,x)", spans: []span{uniform(-50, 2)}},
	{expr: "EllipticPi(1/2,x,1/3)", other: []string{"elliptic_pi"}, spans: []span{uniform(-10, 10)}},
	{expr: "EllipticPi(2,x,1/3)", spans: []span{uniform(-3, 3)}},

	{expr: "Hypergeometric1F1(1/2,3/2,x)", other: []string{"hyp1f1", "KummerM"},
		spans: []span{bothSigns(1e-6, 700), uniform(-60, 60)}, reference: "sqrt(pi)*erfi(sqrt(x))/sqrt(x)/2"},
	{expr: "x*Hypergeometric1F1(1/2,3/2,x^2)", spans: []span{bothSigns(1e-6, 26)}, reference: "sqrt(pi)*erfi(x)/2"},
	{expr: "Hypergeometric1F1(1/3,4/3,x)", spans: []span{uniform(-60, 60)}},
	{expr: "Hypergeometric1F1(7/3,1/3,x)", spans: []span{uniform(-60, 60)}, reference: "exp(x)*(1+6*x+9*x^2/4)"},
	{expr: "Hypergeometric1F1(-1/2,5/2,x)", spans: []span{uniform(-60, 60)}},
	{expr: "Hypergeometric1F1(-3,5/2,x)", spans: []span{uniform(-60, 60)}},
	{expr: "Hypergeometric1F1(5/2,-3/2,x)", spans: []span{uniform(-60, 60)}},
	{expr: "Hypergeometric2F1(1/2,1/3,4/3,x)", other: []string{"hyp2f1"}, spans: []span{uniform(-3, 1.1), bothSigns(1, 300)}},
	{expr: "Hypergeometric2F1(1,1,2,x)", spans: []span{uniform(-3, 1.1), bothSigns(1, 300)}},
	{expr: "Hypergeometric2F1(1/2,5/2,1,x)", spans: []span{uniform(0.5, 1)}},
	{expr: "Hypergeometric2F1(1/3,1/4,31/12,x)", spans: []span{uniform(0.5, 1)}},
	{expr: "Hypergeometric2F1(1,2,2,x)", spans: []span{uniform(-3, 3)}},
	{expr: "Hypergeometric2F1(-3,2,3/2,x)", spans: []span{uniform(-3, 3)}},
	{expr: "IncompleteBeta(4/3,6/5,x)", other: []string{"betainc", "beta_inc"}, spans: []span{uniform(0, 1), uniform(-0.1, 1.1)}},
	{expr: "IncompleteBeta(1/2,2/3,x)", spans: []span{uniform(0, 1), positive(1e-6, 1)}},
	{expr: "IncompleteBeta(3,1/7,x)", spans: []span{uniform(-3, 1)}},
	{expr: "IncompleteBeta(3/2,4,x)", spans: []span{uniform(0, 3)}, floor: constantFloor(0.01)},
	{expr: "IncompleteBeta(x,2/3,1/3)", spans: []span{uniform(0, 20)}},
	{expr: "IncompleteBeta(1100,-1100,x)", spans: []span{uniform(0.35, 0.65)}},
	{expr: "IncompleteBeta(1070,-300,x)", spans: []span{uniform(0.4, 0.95)}},
	{expr: "IncompleteBeta(2201/2,-1100,x)", spans: []span{uniform(0.35, 0.65)}},
	{expr: "HypergeometricPFQ([1/2,1/2],[3/2,3/2],x)", other: []string{"hypergeometric"}, spans: []span{uniform(-60, 60)}},
	{expr: "HypergeometricPFQ([1/2,1/2,1],[3/2,3/2],x)", spans: []span{uniform(-1.2, 1.2)}},
	{expr: "HypergeometricPFQ([],[3/2],x)", spans: []span{uniform(-300, 100)}},
	{expr: "BesselJ(0,x)", other: []string{"bessel_j"}, spans: besselSpans, floor: besselFloor},
	{expr: "BesselJ(1,x)", spans: besselSpans, floor: besselFloor},
	{expr: "BesselJ(3,x)", spans: besselSpans, floor: besselFloor},
	{expr: "BesselJ(50,x)", spans: besselSpans, floor: besselFloorOf(50)},
	{expr: "BesselJ(1/2,x)", spans: besselSpans, floor: besselFloor},
	{expr: "BesselJ(1/3,x)", spans: besselSpans, floor: besselFloor},
	{expr: "BesselJ(99/2,x)", spans: besselSpans, floor: besselFloorOf(49.5)},
	{expr: "BesselJ(-3,x)", spans: besselSpans, floor: besselFloor},
	{expr: "BesselJ(-5/2,x)", spans: besselSpans, floor: besselFloor},
	{expr: "BesselJ(-7/3,x)", spans: besselSpans, floor: besselFloor},
	{expr: "BesselJ(1000,x)", spans: []span{uniform(900, 1100), positive(1000, 1e6)}, floor: besselFloorOf(1000)},
	{expr: "BesselJ(x,7)", spans: []span{uniform(-20, 40)}, floor: constantFloor(1e-3)},
	{expr: "BesselJ(x,40)", spans: []span{uniform(-20, 60)}, floor: constantFloor(1e-3)},
	{expr: "BesselY(0,x)", other: []string{"bessel_y"}, spans: besselSpans, floor: besselFloor, cut: true},
	{expr: "BesselY(1,x)", spans: besselSpans, floor: besselFloor, cut: true},
	{expr: "BesselY(4,x)", spans: besselSpans, floor: besselFloor, cut: true},
	{expr: "BesselY(50,x)", spans: besselSpans, floor: besselFloorOf(50), cut: true},
	{expr: "BesselY(1/2,x)", spans: besselSpans, floor: besselFloor, cut: true},
	{expr: "BesselY(1/3,x)", spans: besselSpans, floor: besselFloor, cut: true},
	{expr: "BesselY(99/2,x)", spans: besselSpans, floor: besselFloorOf(49.5), cut: true},
	{expr: "BesselY(-3,x)", spans: besselSpans, floor: besselFloor, cut: true},
	{expr: "BesselY(-5/2,x)", spans: besselSpans, floor: besselFloor, cut: true},
	{expr: "BesselY(x,7)", spans: []span{uniform(-20, 40)}, floor: constantFloor(0.01)},
	{expr: "BesselY(x,1)", spans: []span{uniform(-20, 40)}, floor: constantFloor(0.01)},
	{expr: "BesselI(0,x)", other: []string{"bessel_i"}, spans: modifiedSpans},
	{expr: "BesselI(1,x)", spans: modifiedSpans},
	{expr: "BesselI(50,x)", spans: modifiedSpans},
	{expr: "BesselI(1/2,x)", spans: modifiedSpans},
	{expr: "BesselI(99/2,x)", spans: modifiedSpans},
	{expr: "BesselI(-3,x)", spans: modifiedSpans},
	{expr: "BesselI(-1/3,x)", spans: modifiedSpans},
	{expr: "BesselI(x,7)", spans: []span{uniform(0, 40)}},
	{expr: "BesselK(0,x)", other: []string{"bessel_k"}, spans: modifiedSpans, cut: true},
	{expr: "BesselK(1,x)", spans: modifiedSpans, cut: true},
	{expr: "BesselK(50,x)", spans: modifiedSpans, cut: true},
	{expr: "BesselK(1/2,x)", spans: modifiedSpans, cut: true},
	{expr: "BesselK(1/3,x)", spans: modifiedSpans, cut: true},
	{expr: "BesselK(99/2,x)", spans: modifiedSpans, cut: true},
	{expr: "BesselK(-3,x)", spans: modifiedSpans, cut: true},
	{expr: "BesselK(x,7)", spans: []span{uniform(-40, 40)}},
	{expr: "BesselK(x,1)", spans: []span{uniform(-40, 40)}},
	{expr: "AppellF1(1/2,1/3,1/4,3/2,x,x/2)", spans: []span{uniform(-3, 1.1)}},
	{expr: "AppellF1(1/3,-1/2,1/2,4/3,x,-x)", spans: []span{uniform(-1, 1)}},
}

// compileAccuracy is what a row measured.
type compileAccuracy struct {
	points, real, declined int
	worst, at              float64
	perCall                time.Duration
	failure                string
}

func measureCompileAccuracy(row compileAccuracyRow, seed int64, budget time.Duration) (m compileAccuracy) {
	const points = 300 // for each span
	program, err := f64eval.CompileStringWith(row.expr, []string{"x"}, compileElsewhere)
	if err != nil {
		m.failure = err.Error()
		return m
	}
	reference := row.expr
	if row.reference != "" {
		reference = row.reference
	}
	evalf, err := polynomial.NewAnswerEvaluator(reference, "x")
	if err != nil {
		m.failure = err.Error()
		return m
	}
	evalf.EvaluateSteps()
	rng := rand.New(rand.NewSource(seed))
	started := time.Now()
	var spent time.Duration
	for i := 0; i < points*len(row.spans) && (i < 2*len(row.spans) || time.Since(started) < budget); i++ {
		x := row.spans[i%len(row.spans)].draw(rng)
		before := time.Now()
		got := program.Eval([]float64{x})
		spent += time.Since(before)
		m.points++
		v := evalf.Eval(map[string]complex128{"x": complex(x, 0)})
		if v.Err != "" { // no value of evalf to compare with
			m.declined++
			continue
		}
		want, _ := v.Re.Float64()
		imaginary := 0.0
		if v.Im != nil {
			imaginary, _ = v.Im.Float64()
		}
		if math.IsNaN(got) {
			// Not real: evalf's value has an imaginary part, which it drops beside a real one above 1e13.
			if imaginary == 0 && math.Abs(want) < 1e13 && !(row.cut && x < 0) {
				m.failure = fmt.Sprintf("no value at x = %v, evalf has %v", x, want)
			}
			continue
		}
		if math.Abs(imaginary) > 1e-12*math.Abs(want) {
			m.failure = fmt.Sprintf("%v at x = %v, where evalf has the complex value %v + %vi", got, x, want, imaginary)
			continue
		}
		m.real++
		size := math.Abs(want)
		if row.floor != nil {
			size = math.Max(size, row.floor(x))
		}
		if e := math.Abs(got-want) / size; size > 1e-290 && !(e <= m.worst) {
			m.worst, m.at = e, x
		}
	}
	m.perCall = spent / time.Duration(m.points)
	return m
}

// TestCompileAgreesWithEvalf: compile has the value of evalf, to 1e-12 (relative), at random points for
// every function name evalf accepts, and no value where evalf's is not real. The measured maxima, which
// -v prints, are the table of internal/f64eval/accuracy.go, taken with BL_SLOW_TESTS=1 for more points.
func TestCompileAgreesWithEvalf(t *testing.T) {
	// evalf's hypergeometric functions take up to 0.4 s a point: the time bounds the number of points.
	budget := 4 * time.Second
	if os.Getenv("BL_SLOW_TESTS") == "1" {
		budget = 40 * time.Second
	}
	results := make([]compileAccuracy, len(compileAccuracyRows))
	var wg sync.WaitGroup
	slots := make(chan struct{}, max(1, runtime.GOMAXPROCS(0)-1))
	for i, row := range compileAccuracyRows {
		wg.Add(1)
		go func() {
			defer wg.Done()
			slots <- struct{}{}
			defer func() { <-slots }()
			results[i] = measureCompileAccuracy(row, int64(i+1), budget)
		}()
	}
	wg.Wait()
	// The values of omega are in internal/f64eval, those of the zeros in TestBesselZeroTable.
	covered := map[string]bool{"omega": true, "besselj_zero": true, "bessely_zero": true}
	for i, row := range compileAccuracyRows {
		m := results[i]
		t.Logf("%-46s %5d points, %4d real, %3d declined by evalf: %.1e at %-22v %v a call",
			row.expr, m.points, m.real, m.declined, m.worst, m.at, m.perCall)
		if m.failure != "" {
			t.Errorf("%s: %s", row.expr, m.failure)
		}
		if m.worst > 1e-12 || m.real == 0 {
			t.Errorf("%s: relative error %.2e at x = %v (%d real values)", row.expr, m.worst, m.at, m.real)
		}
		name := strings.TrimPrefix(row.expr, "x*")
		name, rest, _ := strings.Cut(name, "(")
		covered[strings.ToLower(name)] = true
		first, err := f64eval.CompileStringWith(row.expr, []string{"x"}, compileElsewhere)
		if err != nil {
			continue
		}
		for _, other := range row.other {
			covered[strings.ToLower(other)] = true
			second, err := f64eval.CompileStringWith(other+"("+rest, []string{"x"}, compileElsewhere)
			if err != nil {
				t.Errorf("%s: %v", other, err)
				continue
			}
			for _, x := range []float64{-7.5, -0.3, 0.3, 0.8, 2.5} {
				if a, b := first.Eval([]float64{x}), second.Eval([]float64{x}); a != b && !(math.IsNaN(a) && math.IsNaN(b)) {
					t.Errorf("%s and %s differ at %v: %v, %v", row.expr, other, x, a, b)
				}
			}
		}
	}
	// The functions of Go's math package, and those with a step, have their tests in internal/f64eval.
	elementary := strings.Fields(`sqrt exp log ln sin cos tan sec csc cot sinh cosh tanh sech csch coth asin arcsin
		acos arccos atan arctan asinh arcsinh acosh arccosh atanh arctanh acoth arccoth asech arcsech
		acsch arccsch cbrt sign sgn floor ceil ceiling heaviside round trunc frac mod max min`)
	for _, name := range append(f64eval.Functions(), f64eval.FurtherNames()...) {
		if !covered[name] && !slices.Contains(elementary, name) {
			t.Errorf("no row compares %s with evalf", name)
		}
	}
}

// TestCompileAgreesWithEvalfInTwoVariables: calls whose arguments all vary, and products with other
// functions, as antiderivatives have them.
func TestCompileAgreesWithEvalfInTwoVariables(t *testing.T) {
	for _, expr := range []string{
		"-GammaInc(a+1,x)", "Si(x)*cos(a)", "polylog(2,-exp(x)*a)", "x^a*Hypergeometric2F1(1,a,a+1,-x)/a",
		"EllipticF(x,-a)+EllipticE(a,x/10)", "Ei(a*x)-li(x+2)", "Hypergeometric1F1(a,a+1,-x)", "zeta(a+1,x)",
	} {
		program, err := f64eval.CompileStringWith(expr, []string{"x", "a"}, compileElsewhere)
		if err != nil {
			t.Errorf("%s: %v", expr, err)
			continue
		}
		evalf, err := polynomial.NewAnswerEvaluator(expr, "x")
		if err != nil {
			t.Fatal(err)
		}
		rng := rand.New(rand.NewSource(7))
		for range 25 {
			x, a := 6*rng.Float64()+0.05, 4*rng.Float64()+0.1
			got := program.Eval([]float64{x, a})
			want := realAnswerValue(evalf.Eval(map[string]complex128{"x": complex(x, 0), "a": complex(a, 0)}))
			if math.IsNaN(want) || !(math.Abs(got-want) <= 1e-12*math.Max(math.Abs(want), 0.01)) {
				t.Errorf("%s at x = %v, a = %v: compile %v, evalf %v", expr, x, a, got, want)
			}
		}
	}
}

// TestCompileSpecialFunctionsCLI: the command's JSON has the values of the special functions, null where the
// value is not real, and the fallback through evalf.
func TestCompileSpecialFunctionsCLI(t *testing.T) {
	points := writeTempText(t, "points.json", "[[-0.5],[0.5],[2]]")
	for _, tc := range []struct{ expr, result string }{
		{"Li_2(x)", "[-0.44841420692364"},
		{"li(x + 1/2)", "[0, null, "},
		{"EllipticF(arcsin(x), -1)", ", null]"},
		{"EllipticPi(1/2, x, 1/3)", "[-0.5287"},
		{"round(5*x)", "[-2, 2, 10]"},
		{"mod(x, -3)", "[-0.5, -2.5, -1]"},
	} {
		got := runAlgebraOK(t, "compile", tc.expr, "--vars", "x", "--points", points, "--output", "json").Result
		if !strings.Contains(got, tc.result) {
			t.Errorf("compile %s: %s, want %s", tc.expr, got, tc.result)
		}
	}
	// evalf has no value for gamma(s, z), which the integrator reads as the lower incomplete gamma function.
	run := runAlgebraJSON(t, "compile", "gamma(1/2, x)", "--vars", "x", "--points", points, "--output", "json")
	if run.obj.Status != "unsupported" {
		t.Errorf("gamma(1/2, x): %+v", run)
	}
}
