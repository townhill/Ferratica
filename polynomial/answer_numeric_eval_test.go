package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
)

func answerValueComplex(t *testing.T, v AnswerValue) complex128 {
	t.Helper()
	if v.Err != "" {
		t.Fatalf("unexpected error %q", v.Err)
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im)
}

// TestAnswerEvaluatorReferenceValues compares every function of the reference table with its mpmath value,
// at real and complex arguments and next to the branch cuts.
func TestAnswerEvaluatorReferenceValues(t *testing.T) {
	evaluators := map[string]*AnswerEvaluator{}
	for _, ref := range answerEvalReferences {
		ev := evaluators[ref.expr]
		if ev == nil {
			var err error
			if ev, err = NewAnswerEvaluator(ref.expr, "x"); err != nil {
				t.Fatalf("%s: %v", ref.expr, err)
			}
			evaluators[ref.expr] = ev
		}
		got := ev.Eval(map[string]complex128{"x": complex(ref.re, ref.im)})
		if got.Err != "" {
			t.Errorf("%s at (%g, %g): error %q", ref.expr, ref.re, ref.im, got.Err)
			continue
		}
		parse := func(s string) *big.Float {
			f, _, err := big.ParseFloat(s, 10, 300, big.ToNearestEven)
			if err != nil {
				t.Fatalf("%s: bad reference %q", ref.expr, s)
			}
			return f
		}
		wantRe, wantIm := parse(ref.wantRe), parse(ref.wantIm)
		dRe := new(big.Float).Sub(got.Re, wantRe)
		dIm := new(big.Float).Sub(got.Im, wantIm)
		diff := new(big.Float).Sqrt(new(big.Float).Add(new(big.Float).Mul(dRe, dRe), new(big.Float).Mul(dIm, dIm)))
		size := new(big.Float).Sqrt(new(big.Float).Add(new(big.Float).Mul(wantRe, wantRe), new(big.Float).Mul(wantIm, wantIm)))
		bound := new(big.Float).SetFloat64(ref.tol)
		if size.Sign() != 0 {
			bound.Mul(bound, size)
		}
		if diff.Cmp(bound) > 0 {
			rel, _ := new(big.Float).Quo(diff, bound).Float64()
			t.Errorf("%s at (%g, %g): got %s + %s i, want %s + %s i (%.3g times the tolerance %g)",
				ref.expr, ref.re, ref.im, got.Re.Text('g', 25), got.Im.Text('g', 25), ref.wantRe, ref.wantIm, rel, ref.tol)
		}
	}
}

// answerEvalAcceptanceParams are the parameter values of the acceptance integrands.
var answerEvalAcceptanceParams = map[string]complex128{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "m": 2.5}

func answerEvalPoint(x complex128) map[string]complex128 {
	point := map[string]complex128{"x": x}
	for name, v := range answerEvalAcceptanceParams {
		point[name] = v
	}
	return point
}

// TestAnswerEvaluatorCentralDifference is the check an external benchmark makes: the central difference of
// the values of the antiderivative, with h = 1e-5, must match the integrand to 2e-4, at real points and, in
// the real and the imaginary direction, at a complex one. The integrands cover a plain rational answer, sums
// over the roots of polynomials of degree 5, 8 and 10 (the last two with coefficients from 1 to 1e9 and
// roots in close pairs), Si, Ei, and Hypergeometric2F1 on and off its cut.
func TestAnswerEvaluatorCentralDifference(t *testing.T) {
	const h = 1e-5
	// (a+b*arccos(c*x))/x^2 is itself on the cut of arccos at the real points beyond 1/c; integrand and
	// antiderivative are both read there in the evaluator's convention (arccos counter-clockwise).
	integrands := []string{
		"1/(x^3+1)",
		"1/(x^5-x-1)",
		"1/(a+b*cos(x)^5)",
		"1/(a+b*cosh(x)^8)",
		"cos(c+d*x)^6/(a+b*sin(c+d*x))^2",
		"sin(x)/x",
		"exp(x)/x",
		"sqrt(1-x^4)",
		"x^m*(a+b*x)^(3/2)",
		"(a+b*arccos(c*x))/x^2",
	}
	xs := []float64{0.21, 0.31, 0.43, 0.57, 0.71, 0.83}
	for _, integrand := range integrands {
		t.Run(integrand, func(t *testing.T) {
			answer, _, err := IntegrateStringWithRenderModeNote(integrand, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			F, err := NewAnswerEvaluator(answer, "x")
			if err != nil {
				t.Fatalf("answer %q: %v", answer, err)
			}
			f, err := NewAnswerEvaluator(integrand, "x")
			if err != nil {
				t.Fatal(err)
			}
			check := func(label string, x0, step complex128) complex128 {
				hi := answerValueComplex(t, F.Eval(answerEvalPoint(x0+step)))
				lo := answerValueComplex(t, F.Eval(answerEvalPoint(x0-step)))
				want := answerValueComplex(t, f.Eval(answerEvalPoint(x0)))
				got := (hi - lo) / (2 * step)
				if rel := cmplx.Abs(got-want) / cmplx.Abs(want); rel > 2e-4 {
					t.Errorf("%s: central difference %v, integrand %v (relative error %.3g)\nanswer: %s", label, got, want, rel, answer)
				}
				return got
			}
			for _, x0 := range xs {
				check("real point", complex(x0, 0), complex(h, 0))
			}
			z0 := complex(0.57, 0.125)
			alongReal := check("complex point, real direction", z0, complex(h, 0))
			alongImag := check("complex point, imaginary direction", z0, complex(0, h))
			if rel := cmplx.Abs(alongReal-alongImag) / cmplx.Abs(alongReal); rel > 2e-4 {
				t.Errorf("the two directions disagree: %v and %v", alongReal, alongImag)
			}
		})
	}
}

// TestAnswerEvaluatorRootSumDerivatives pins the two derivatives that double precision cannot produce: the
// root polynomial of 1/(a+b*cos(x)^5) has coefficients from 1 to 1e9 with roots near 0.1, and that of
// 1/(a+b*cosh(x)^8) has roots in close pairs.
func TestAnswerEvaluatorRootSumDerivatives(t *testing.T) {
	const h = 1e-5
	for integrand, want := range map[string]float64{
		"1/(a+b*cos(x)^5)":  0.447042123746,
		"1/(a+b*cosh(x)^8)": 0.414107407499,
	} {
		answer, _, err := IntegrateStringWithRenderModeNote(integrand, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if !strings.Contains(answer, rootSumMarker) {
			t.Fatalf("%s: the answer is no longer a sum over roots, so this test no longer covers one: %s", integrand, answer)
		}
		F, err := NewAnswerEvaluator(answer, "x")
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		hi := answerValueComplex(t, F.Eval(answerEvalPoint(0.21+h)))
		lo := answerValueComplex(t, F.Eval(answerEvalPoint(0.21-h)))
		got := (hi - lo) / (2 * h)
		if math.Abs(real(got)-want) > 2e-9 || math.Abs(imag(got)) > 2e-9 {
			t.Errorf("%s: derivative %v at 0.21, want %.12f", integrand, got, want)
		}
		if len(F.roots) != 1 {
			t.Errorf("%s: the roots were isolated %d times for one set of parameter values", integrand, len(F.roots))
		}
	}
}

// TestAnswerEvaluatorErrorsArePerPoint: a pole, a logarithmic singularity or an unbound symbol is the error
// of its own point, and the other points keep their values.
func TestAnswerEvaluatorErrorsArePerPoint(t *testing.T) {
	ev, err := NewAnswerEvaluator("1/(x - 1) + log(x - 2) + tan(x) + a", "x")
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		point   map[string]complex128
		wantErr string
	}{
		{map[string]complex128{"x": 0.5, "a": 1}, ""},
		{map[string]complex128{"x": 1, "a": 1}, "division by zero"},
		{map[string]complex128{"x": 2, "a": 1}, "log at zero"},
		{map[string]complex128{"x": 0.5}, "unbound symbol a"},
		{map[string]complex128{"x": complex(0.5, 0.25), "a": complex(1, -1)}, ""},
		{map[string]complex128{"x": 3, "a": complex(math.Inf(1), 0)}, "the coordinate a is not finite"},
	} {
		got := ev.Eval(tc.point)
		if got.Err != tc.wantErr {
			t.Errorf("at %v: error %q, want %q", tc.point, got.Err, tc.wantErr)
		}
		if tc.wantErr == "" && (got.Re == nil || got.Im == nil) {
			t.Errorf("at %v: no value", tc.point)
		}
	}
}

// TestAnswerEvaluatorPrincipalValuesOnTheRealAxis: a real point may have a complex value, the principal
// one, closed on the top of each cut, and the same branch is read across a stencil of real points even when
// rounding leaves a tiny imaginary part in an intermediate value.
func TestAnswerEvaluatorPrincipalValuesOnTheRealAxis(t *testing.T) {
	for _, tc := range []struct {
		expr string
		x    float64
		want complex128
	}{
		{"sqrt(x)", -3, complex(0, math.Sqrt(3))},
		{"log(x)", -2, complex(math.Ln2, math.Pi)},
		{"cbrt(x)", -8, complex(1, math.Sqrt(3))},
		{"x^(1/2)", -4, complex(0, 2)},
		{"arcsin(x)", 2, complex(math.Pi/2, -math.Log(2+math.Sqrt(3)))},
		{"arccos(x)", 2, complex(0, math.Log(2+math.Sqrt(3)))},
		{"log((x^(1/3))^3 - 2)", 1.5, complex(math.Log(0.5), math.Pi)},
		{"sqrt(exp(log(x)) - 1)", 0.5, complex(0, math.Sqrt(0.5))},
	} {
		ev, err := NewAnswerEvaluator(tc.expr, "x")
		if err != nil {
			t.Fatal(err)
		}
		for _, dx := range []float64{-1e-5, 0, 1e-5} {
			got := answerValueComplex(t, ev.Eval(map[string]complex128{"x": complex(tc.x+dx, 0)}))
			if cmplx.Abs(got-tc.want) > 1e-4 {
				t.Errorf("%s at %g: got %v, want about %v", tc.expr, tc.x+dx, got, tc.want)
			}
		}
	}
}

// TestAnswerEvaluatorRejectsVerdicts: a text that is not an expression never yields a value. It is either
// refused when the evaluator is built, or (a verdict made of words parses as a product of symbols)
// reported at every point as an unbound symbol.
func TestAnswerEvaluatorRejectsVerdicts(t *testing.T) {
	for _, text := range []string{UndecidedIntegralText, "Non-elementary integral", "x +* 2"} {
		ev, err := NewAnswerEvaluator(text, "x")
		if err != nil {
			continue
		}
		if val := ev.Eval(map[string]complex128{"x": 0.3}); val.Err == "" {
			t.Errorf("%q was evaluated to %v + %v i", text, val.Re, val.Im)
		}
	}
}

// TestBigEulerGammaDigits checks the 100-digit literal of Euler's constant against a value computed without
// it: gamma = -E1(x) - ln x - sum_(k>=1) (-x)^k/(k k!) (NIST Handbook 6.6.2) at x = 100, where E1(100), of
// size 1e-46, comes from its asymptotic expansion (6.12.1, exact there to e^(-100) of itself) and the series
// is summed with the 145 bits its largest term stands above the result.
func TestBigEulerGammaDigits(t *testing.T) {
	const work = 700
	x := bigCInt(work, 100)
	e1, ok := bigExpIntAsymptotic(x, work)
	if !ok {
		t.Fatal("E1(100) declined")
	}
	odd, even, ok := bigExpIntSeries(x.neg(), work)
	if !ok {
		t.Fatal("the series declined")
	}
	ln, ok := bigCLog(x, work)
	if !ok {
		t.Fatal("ln 100 declined")
	}
	computed := e1.add(ln).add(odd).add(even).neg()
	diff := new(big.Float).Sub(computed.re, bigEulerGamma(340))
	// 2^-270 is 5e-82: beyond the 256-bit (77-digit) working precision of the value evaluator, and within
	// what the truncated asymptotic expansion of E1(100) can certify.
	if bound := new(big.Float).SetMantExp(big.NewFloat(1), -270); diff.Abs(diff).Cmp(bound) > 0 {
		t.Fatalf("the literal differs from the computed constant by %s", diff.Text('g', 5))
	}
	if got, _ := bigEulerGamma(64).Float64(); got != eulerGammaConstant {
		t.Fatalf("the literal rounds to %v, the float64 constant of the repo is %v", got, eulerGammaConstant)
	}
}

// TestAnswerEvaluatorCutLimits pins the one-sided limits the value evaluator takes where the float
// evaluators decline (answerCutLimit), against mpmath 1.3 at 40 digits with the argument moved 1e-45 below
// the real axis: HypergeometricPFQ on its cut [1, oo), elliptic_f and elliptic_pi where arcsin of a real
// argument beyond 1 puts the amplitude on Re phi = pi/2, and the principal value of elliptic_pi past a pole
// of its integrand (the real part of mpmath's value, which is a one-sided limit).
func TestAnswerEvaluatorCutLimits(t *testing.T) {
	cases := []struct {
		expr string
		x    float64
		want complex128
		tol  float64
	}{
		{"HypergeometricPFQ([1, 11/4, 11/4], [13/4, 15/4], x)", 6.4, complex(-0.4528169534326142904, -0.14809970737365736510), 1e-12},
		{"HypergeometricPFQ([1, 11/4, 11/4], [13/4, 15/4], x)", 1.05, complex(4.604607666219395200, -2.996594801002584922), 1e-12},
		{"HypergeometricPFQ([1, 11/4, 11/4], [13/4, 15/4], x)", 2.5, complex(-1.039314919632890196, -1.282904539358846645), 1e-12},
		{"HypergeometricPFQ([1/2, 1, 3/2], [5/4, 7/4], x)", 6.4, complex(0.14191276001963769162, -0.6115038157501036585), 1e-12},
		{"HypergeometricPFQ([1/2, 1, 3/2], [5/4, 7/4], x)", 1.05, complex(2.190848599279610435, -1.621034431834066820), 1e-12},
		{"HypergeometricPFQ([1/2, 1, 3/2], [5/4, 7/4], x)", 2.5, complex(0.4336615515703644583, -1.006374072233398985), 1e-12},
		{"elliptic_f(arcsin(x), 1/3)", 1.0855, complex(1.733916885257935025, -0.5105332004541103117), 1e-14},
		{"elliptic_f(-arcsin(x), 1/3)", 1.0855, complex(-1.733916885257935025, 0.5105332004541103117), 1e-14},
		{"elliptic_f(arcsin(x), 3/10)", 1.5, complex(1.713889448178791062, -1.273438617379644817), 1e-14},
		{"elliptic_f(arcsin(x), -4/5)", 1.2, complex(1.348846512193268578, -0.4506155218699462559), 1e-14},
		{"elliptic_f(arcsin(x), 13/10)", 1.0855, complex(1.244985175479758327, -1.469491722092121256), 1e-14},
		{"elliptic_pi(2/5, arcsin(x), 3/10)", 1.0855, complex(2.237854372402024213, -0.8635193732915222003), 1e-13},
		{"elliptic_pi(-7/10, arcsin(x), 1/4)", 1.5, complex(1.280747518118249879, -0.6143797624663908771), 1e-13},
		{"elliptic_pi(2, x, 1/4)", 1.2, 0.3493927445363546247, 1e-13},
		{"elliptic_pi(2, x, 1/4)", 0.9, 1.090495655428455099, 1e-13},
		{"elliptic_pi(1353/1000, x, 131/500)", 1.3, 0.7879182727245527987, 1e-13},
		{"elliptic_pi(2, x, -7/10)", 1.2, 0.4970228791544877286, 1e-13},
		{"elliptic_pi(2, x, 1/4)", 4.3, 0.1741879485001043311, 1e-13},
		{"elliptic_pi(2, x, 1/4)", -1.2, -0.3493927445363546247, 1e-13},
		{"elliptic_pi(7/2, x, 1/2)", 2.0, -0.4205666192738857422, 1e-13},
	}
	for _, tc := range cases {
		ev, err := NewAnswerEvaluator(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		got := answerValueComplex(t, ev.Eval(map[string]complex128{"x": complex(tc.x, 0)}))
		if cmplx.Abs(got-tc.want) > tc.tol*cmplx.Abs(tc.want) {
			t.Errorf("%s at %g: got %v, want %v", tc.expr, tc.x, got, tc.want)
		}
	}
	// Where no limit is defined the point is an error naming the function, never a value: a pole of the
	// integrand of elliptic_pi beside a negative root argument (NIST 19.20.14 does not cover it).
	ev, err := NewAnswerEvaluator("elliptic_pi(2, x, 13/10)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if val := ev.Eval(map[string]complex128{"x": 1.2}); !strings.Contains(val.Err, "elliptic_pi") {
		t.Errorf("elliptic_pi(2, 1.2, 1.3): got %+v, want an error naming elliptic_pi", val)
	}
}

// TestAnswerEvaluatorPiPrincipalValueDerivative: past the pole the principal value still differentiates to
// the integrand 1/((1 - n sin(x)^2) sqrt(1 - m sin(x)^2)), and it is continuous through x = pi/2.
func TestAnswerEvaluatorPiPrincipalValueDerivative(t *testing.T) {
	const h = 1e-5
	for _, tc := range []struct{ n, m float64 }{{2, 0.25}, {1.353, 0.262}, {3.5, -0.7}} {
		expr := fmt.Sprintf("elliptic_pi(%v, x, %v)", tc.n, tc.m)
		ev, err := NewAnswerEvaluator(expr, "x")
		if err != nil {
			t.Fatal(err)
		}
		at := func(x float64) complex128 {
			return answerValueComplex(t, ev.Eval(map[string]complex128{"x": complex(x, 0)}))
		}
		for _, x0 := range []float64{1.1, 1.4, 1.7, 2.2, -1.3, 4.4} {
			s := math.Sin(x0)
			want := 1 / ((1 - tc.n*s*s) * math.Sqrt(1-tc.m*s*s))
			got := (at(x0+h) - at(x0-h)) / complex(2*h, 0)
			if cmplx.Abs(got-complex(want, 0)) > 2e-6*math.Abs(want) {
				t.Errorf("%s at %g: central difference %v, integrand %v", expr, x0, got, want)
			}
		}
		if jump := cmplx.Abs(at(math.Pi/2+1e-9) - at(math.Pi/2-1e-9)); jump > 1e-7 {
			t.Errorf("%s jumps by %g across pi/2", expr, jump)
		}
	}
}

// TestAnswerEvaluatorFloor: floor and ceiling of the real part, exactly.
func TestAnswerEvaluatorFloor(t *testing.T) {
	cases := []struct {
		expr string
		x    complex128
		want float64
	}{
		{"floor(x)", 2.5, 2}, {"floor(x)", -2.5, -3}, {"floor(x)", 3, 3}, {"floor(x)", -3, -3}, {"floor(x)", 0, 0},
		{"floor(x)", complex(-0.5, 2), -1}, {"ceiling(x)", 2.5, 3}, {"ceiling(x)", -2.5, -2}, {"ceiling(x)", 3, 3},
		{"pi*floor((x + pi)/(2*pi))", 4, math.Pi}, {"pi*floor((x + pi)/(2*pi))", -4, -math.Pi},
	}
	for _, tc := range cases {
		ev, err := NewAnswerEvaluator(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if got := answerValueComplex(t, ev.Eval(map[string]complex128{"x": tc.x})); cmplx.Abs(got-complex(tc.want, 0)) > 1e-15 {
			t.Errorf("%s at %v: got %v, want %v", tc.expr, tc.x, got, tc.want)
		}
	}
}

// TestAnswerEvaluatorRootPolynomialWithVariable: a root polynomial whose printed coefficients contain the
// variable (through a factor constant in it) has its roots recovered at each point, and the sum agrees with
// the same sum written without that factor.
func TestAnswerEvaluatorRootPolynomialWithVariable(t *testing.T) {
	with, err := NewAnswerEvaluator("Σ_{z: exp(2*(log(x) - log(3*x)))*z^3 - 2*z + 1 = 0} z*log(x - z)", "x")
	if err != nil {
		t.Fatal(err)
	}
	plain, err := NewAnswerEvaluator("Σ_{z: (1/9)*z^3 - 2*z + 1 = 0} z*log(x - z)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if !with.rootsUseVariable || plain.rootsUseVariable {
		t.Fatalf("rootsUseVariable: %v and %v, want true and false", with.rootsUseVariable, plain.rootsUseVariable)
	}
	for _, x := range []complex128{0.3, 0.7, complex(0.57, 0.125)} {
		a := answerValueComplex(t, with.Eval(map[string]complex128{"x": x}))
		b := answerValueComplex(t, plain.Eval(map[string]complex128{"x": x}))
		if cmplx.Abs(a-b) > 1e-13*cmplx.Abs(b) {
			t.Errorf("at %v: %v with the factor, %v without", x, a, b)
		}
	}
}
