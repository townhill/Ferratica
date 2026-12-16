package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// simpsonAlongRay integrates f along the segment from 0 to z with composite Simpson: an evaluator
// that shares nothing with the series, the functional equations or Carlson's duplication.
func simpsonAlongRay(f func(complex128) complex128, z complex128) complex128 {
	const panels = 20000
	h := 1.0 / panels
	sum := f(0) + f(z)
	for i := 1; i < panels; i++ {
		w := 2.0
		if i%2 == 1 {
			w = 4.0
		}
		sum += complex(w, 0) * f(z*complex(float64(i)*h, 0))
	}
	return sum * z * complex(h/3, 0)
}

func dilogIntegrand(t complex128) complex128 {
	if t == 0 {
		return 1
	}
	return -cmplx.Log(1-t) / t
}

func closeComplex(got, want complex128, tol float64) bool {
	return cmplx.Abs(got-want) <= tol*(1+cmplx.Abs(want))
}

func TestCmplxDilogKnownValues(t *testing.T) {
	const catalan = 0.915965594177219015054603514932384110774
	ln2 := math.Ln2
	pi2 := math.Pi * math.Pi
	cases := []struct {
		name string
		z    complex128
		want complex128
	}{
		{"zero", 0, 0},
		{"one", 1, complex(pi2/6, 0)},
		{"minus one", -1, complex(-pi2/12, 0)},
		{"one half", 0.5, complex(pi2/12-ln2*ln2/2, 0)},
		{"two, on the cut from below", 2, complex(pi2/4, -math.Pi*ln2)},
		{"two with a negative zero", complex(2, math.Copysign(0, -1)), complex(pi2/4, -math.Pi*ln2)},
		{"i", 1i, complex(-pi2/48, catalan)},
		{"minus i", -1i, complex(-pi2/48, -catalan)},
		{"golden ratio conjugate", complex((math.Sqrt(5)-1)/2, 0), complex(pi2/10-math.Pow(math.Log((math.Sqrt(5)-1)/2), 2), 0)},
		{"tiny", 1e-9, complex(1e-9+1e-18/4, 0)},
	}
	for _, tc := range cases {
		if got := cmplxDilog(tc.z); !closeComplex(got, tc.want, 1e-14) {
			t.Errorf("%s: Li_2(%v) = %v, want %v", tc.name, tc.z, got, tc.want)
		}
	}
}

func TestCmplxDilogMatchesDefiningIntegralOverThePlane(t *testing.T) {
	// Off the cut [1, inf) the ray from 0 stays in the cut plane, so NIST 25.12.2 along it is the
	// principal value. The points cover the series region, the reflection region, the inversion
	// region, the unit circle and both sides of the cut.
	points := []complex128{
		0.3 + 0.2i, -0.7 + 0.1i, 0.45 - 0.85i, 0.9 + 0.05i, 0.5 + 0.8660254i, cmplx.Exp(2.5i), cmplx.Exp(-0.3i),
		1.5 + 0.5i, 1.5 - 0.5i, 3 + 0.4i, 3 - 0.4i, -4 + 2i, -25, 0.2 - 7i, 40 + 9i,
	}
	for _, z := range points {
		want := simpsonAlongRay(dilogIntegrand, z)
		if got := cmplxDilog(z); !closeComplex(got, want, 1e-11) {
			t.Errorf("Li_2(%v) = %v, defining integral %v", z, got, want)
		}
	}
}

func TestCmplxDilogLandenIdentityNearTheBranchPoint(t *testing.T) {
	// NIST 25.12.3, Li_2(z) + Li_2(z/(z-1)) = -ln(1-z)^2/2 off [1, inf), is not one of the identities
	// the evaluator uses. Simpson along a ray that passes close to t = 1 is too coarse to referee there.
	for _, z := range []complex128{0.999, 1.0001 + 0.0001i, 1 - 1e-7i, 3 + 0.001i, 3 - 0.001i, 0.99 + 0.02i, 250 - 1e-3i} {
		l := cmplx.Log(1 - z)
		got := cmplxDilog(z) + cmplxDilog(z/(z-1))
		if want := -l * l / 2; !closeComplex(got, want, 1e-12) {
			t.Errorf("z=%v: Li_2(z) + Li_2(z/(z-1)) = %v, want %v", z, got, want)
		}
	}
}

func TestCmplxDilogCutIsContinuousFromBelow(t *testing.T) {
	for _, x := range []float64{1.2, 2, 7.5, 300} {
		on := cmplxDilog(complex(x, 0))
		below := cmplxDilog(complex(x, -1e-12))
		above := cmplxDilog(complex(x, 1e-12))
		if !closeComplex(on, below, 1e-10) {
			t.Errorf("x=%v: on the cut %v, just below %v", x, on, below)
		}
		if math.Abs(imag(on)+math.Pi*math.Log(x)) > 1e-12*(1+math.Log(x)) {
			t.Errorf("x=%v: Im Li_2 = %v, want -pi ln x", x, imag(on))
		}
		if !closeComplex(above, cmplx.Conj(below), 1e-10) {
			t.Errorf("x=%v: above %v is not the conjugate of below %v", x, above, below)
		}
	}
}

func TestCmplxEllipticEKnownValues(t *testing.T) {
	cases := []struct {
		name string
		phi  complex128
		m    float64
		want complex128
	}{
		{"complete, m=0", math.Pi / 2, 0, math.Pi / 2},
		{"complete, m=1", math.Pi / 2, 1, 1},
		{"m=0 is the identity", 0.7, 0, 0.7},
		{"m=0 is the identity, complex", 0.4 - 1.3i, 0, 0.4 - 1.3i},
		{"m=0 beyond the strip", 5, 0, 5},
		{"m=1 is sine on the strip", 0.3 + 0.4i, 1, cmplx.Sin(0.3 + 0.4i)},
		{"complete, m=1/2", math.Pi / 2, 0.5, 1.3506438810476755},
		{"complete, m=-1", math.Pi / 2, -1, 1.9100988945138560},
		{"complete, m=2", math.Pi / 2, 2, complex(0.5990701173677961, 0.5990701173677961)},
		{"branch point of m=2", math.Pi / 4, 2, 0.5990701173677961},
		{"zero", 0, 2, 0},
		{"odd", -math.Pi / 2, 0.5, -1.3506438810476755},
		{"two periods of m=1", 2 * math.Pi, 1, 4},
	}
	for _, tc := range cases {
		got, ok := cmplxEllipticE(tc.phi, tc.m)
		if !ok || !closeComplex(got, tc.want, 1e-13) {
			t.Errorf("%s: E(%v | %v) = %v (ok=%v), want %v", tc.name, tc.phi, tc.m, got, ok, tc.want)
		}
	}
}

func TestCmplxEllipticEMatchesDefiningIntegral(t *testing.T) {
	// Complex phase and m > 1, m < 0, 0 < m < 1. Every ray stays inside the strip |Re phi| < pi/2 and
	// off the real segments where 1 - m sin^2 is negative, except the real points, where the ray IS
	// the real axis and the principal root is the documented value.
	for _, m := range []float64{2, 3.5, 0.5, -1, 1} {
		for _, phi := range []complex128{
			0.3, 0.6 - 0.4i, math.Pi/4 - 0.5i, math.Pi/4 + 0.05 - 0.15i, -0.9 + 1.1i, 1.2 + 0.3i, 1.4 - 2i, 0.1 + 3i, 1.3,
		} {
			integrand := func(t complex128) complex128 {
				s := cmplx.Sin(t)
				return cmplx.Sqrt(cmplxPlusZeroImag(1 - complex(m, 0)*s*s))
			}
			tol := 1e-10
			if imag(phi) == 0 {
				tol = 1e-5 // Simpson across the square-root branch point on the real axis
			}
			want := simpsonAlongRay(integrand, phi)
			got, ok := cmplxEllipticE(phi, m)
			if !ok || !closeComplex(got, want, tol) {
				t.Errorf("E(%v | %v) = %v (ok=%v), defining integral %v", phi, m, got, ok, want)
			}
		}
	}
}

func TestCmplxEllipticEQuasiPeriod(t *testing.T) {
	for _, m := range []float64{2, 0.5, -1} {
		complete, _ := cmplxEllipticE(math.Pi/2, m)
		for _, phi := range []complex128{0.3, 0.6 - 0.4i, 1.2 + 0.3i} {
			base, _ := cmplxEllipticE(phi, m)
			for _, k := range []float64{-2, 1, 3} {
				got, ok := cmplxEllipticE(phi+complex(k*math.Pi, 0), m)
				if want := base + complex(2*k, 0)*complete; !ok || !closeComplex(got, want, 1e-13) {
					t.Errorf("E(%v + %v pi | %v) = %v (ok=%v), want %v", phi, k, m, got, ok, want)
				}
			}
		}
	}
}

// cdEvalAt parses and evaluates an expression with its derivative at x.
func cdEvalAt(t *testing.T, expr string, x complex128) cdual {
	t.Helper()
	e, errs := parser.Parse(expr)
	if len(errs) != 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	out, err := cdEval(e, "x", map[string]complex128{"x": x})
	if err != nil {
		t.Fatalf("cdEval %q at %v: %v", expr, x, err)
	}
	return out
}

func TestCdEvalPolylogAndEllipticE(t *testing.T) {
	// Each pair is a function and its derivative written without the function; the dual part must be
	// the derivative, and a central difference of the value must agree with it.
	pairs := []struct{ f, df string }{
		{"polylog(2,x)", "-log(1-x)/x"},
		{"PolyLog(2,3*x^2+1)", "-log(-3*x^2)*6*x/(3*x^2+1)"},
		{"Li_2(x)", "-log(1-x)/x"},
		{"dilog(1/x)", "log(1-1/x)/x"},
		{"polylog(1,x)", "1/(1-x)"},
		{"polylog(0,x)", "1/(1-x)^2"},
		{"elliptic_e(x,2)", "sqrt(1-2*sin(x)^2)"},
		{"EllipticE(x,1/2)", "sqrt(1-sin(x)^2/2)"},
		{"elliptic_e(1/4*pi-1/2*i*x,2)", "-i/2*sqrt(1-2*sin(1/4*pi-1/2*i*x)^2)"},
		{"elliptic_e(2*x+4,-3)", "2*sqrt(1+3*sin(2*x+4)^2)"},
	}
	for _, p := range pairs {
		for _, x := range []complex128{0.3 + 0.1i, -0.4 + 0.25i, 0.2 - 0.6i, 2.5 + 0.3i} {
			got := cdEvalAt(t, p.f, x)
			want := cdEvalAt(t, p.df, x).v
			if !closeComplex(got.d, want, 1e-12) {
				t.Errorf("D %s at %v = %v, want %v", p.f, x, got.d, want)
			}
			const h = 1e-5
			diff := (cdEvalAt(t, p.f, x+h).v - cdEvalAt(t, p.f, x-h).v) / (2 * h)
			if !closeComplex(diff, want, 1e-7) {
				t.Errorf("central difference of %s at %v = %v, want %v", p.f, x, diff, want)
			}
		}
	}
}

// A complex CONSTANT parameter (elliptic_e(x, i)) evaluates since RUBI batch 26
// (special_function_elliptic_complex_m_test.go); a parameter that depends on x is still declined.
func TestCdEvalPolylogDeclinesUnknownOrders(t *testing.T) {
	for _, expr := range []string{"polylog(41,x)", "polylog(-41,x)", "polylog(1/2+i,x)", "polylog(x,1/2)", "elliptic_e(x,x)"} {
		e, errs := parser.Parse(expr)
		if len(errs) != 0 {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		if out, err := cdEval(e, "x", map[string]complex128{"x": 0.3 + 0.1i}); err == nil {
			t.Errorf("%s evaluated to %v; it must be declined", expr, out)
		}
	}
}

func TestPolylogDerivativeReducesLowOrders(t *testing.T) {
	cases := []struct{ expr, mustNotContain string }{
		{"polylog(2,x)", "PolyLog"},
		{"polylog(2,x^2)", "PolyLog"},
		{"polylog(1,x)", "PolyLog"},
	}
	for _, tc := range cases {
		got, err := DifferentiateString(tc.expr, "x")
		if err != nil || got == "" || strings.Contains(got, tc.mustNotContain) {
			t.Fatalf("D %s = %q (err %v); want an elementary derivative", tc.expr, got, err)
		}
		for _, x := range []complex128{0.3 + 0.1i, -0.4 + 0.25i} {
			if d, want := cdEvalAt(t, got, x).v, cdEvalAt(t, tc.expr, x).d; !closeComplex(d, want, 1e-12) {
				t.Errorf("D %s = %q evaluates to %v at %v, want %v", tc.expr, got, d, x, want)
			}
		}
	}
	if got, err := DifferentiateString("polylog(3,x)", "x"); err != nil || !strings.Contains(got, "PolyLog(2") {
		t.Errorf("D polylog(3,x) = %q (err %v); want PolyLog(2, x)/x", got, err)
	}
}

// The three RUBI Bondarenko rows whose reference answers need these functions. The integrator does
// not produce them; this pins that the REFERENCE answers differentiate back to their integrands.
func TestBondarenkoReferenceAnswersDifferentiateToIntegrands(t *testing.T) {
	cases := []struct{ name, integrand, answer string }{
		{"log over nested radical", "log(1+x)/(x*sqrt(1+sqrt(1+x)))",
			"-8*atanh(sqrt(1+sqrt(1+x)))-atanh(sqrt(1+sqrt(1+x))/sqrt(2))*log(1+x)*sqrt(2)+2*atanh(1/sqrt(2))*log(1-sqrt(1+sqrt(1+x)))*sqrt(2)-2*atanh(1/sqrt(2))*log(1+sqrt(1+sqrt(1+x)))*sqrt(2)+polylog(2,-sqrt(2)*(1-sqrt(1+sqrt(1+x)))/(2-sqrt(2)))*sqrt(2)-polylog(2,sqrt(2)*(1-sqrt(1+sqrt(1+x)))/(2+sqrt(2)))*sqrt(2)-polylog(2,-sqrt(2)*(1+sqrt(1+sqrt(1+x)))/(2-sqrt(2)))*sqrt(2)+polylog(2,sqrt(2)*(1+sqrt(1+sqrt(1+x)))/(2+sqrt(2)))*sqrt(2)-2*log(1+x)/sqrt(1+sqrt(1+x))"},
		{"log times nested radical", "log(1+x)*sqrt(1+sqrt(1+x))/x",
			"16*atanh(sqrt(1+sqrt(1+x)))-2*atanh(sqrt(1+sqrt(1+x))/sqrt(2))*log(1+x)*sqrt(2)+4*atanh(1/sqrt(2))*log(1-sqrt(1+sqrt(1+x)))*sqrt(2)-4*atanh(1/sqrt(2))*log(1+sqrt(1+sqrt(1+x)))*sqrt(2)+2*polylog(2,-sqrt(2)*(1-sqrt(1+sqrt(1+x)))/(2-sqrt(2)))*sqrt(2)-2*polylog(2,sqrt(2)*(1-sqrt(1+sqrt(1+x)))/(2+sqrt(2)))*sqrt(2)-2*polylog(2,-sqrt(2)*(1+sqrt(1+sqrt(1+x)))/(2-sqrt(2)))*sqrt(2)+2*polylog(2,sqrt(2)*(1+sqrt(1+sqrt(1+x)))/(2+sqrt(2)))*sqrt(2)-16*sqrt(1+sqrt(1+x))+4*log(1+x)*sqrt(1+sqrt(1+x))"},
		{"hyperbolic radical", "sqrt(sinh(2*x)/cosh(x))",
			"2*i*elliptic_e(1/4*pi-1/2*i*x,2)*sqrt(2)*sqrt(sinh(x))/sqrt(i*sinh(x))"},
	}
	points := []complex128{0.3 + 0.1i, 0.5 - 0.2i, 0.2 + 0.35i, 0.7 - 0.1i, 1.6 + 0.4i, 0.9, 2.5}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, x := range points {
				got := cdEvalAt(t, tc.answer, x).d
				want := cdEvalAt(t, tc.integrand, x).v
				if !closeComplex(got, want, 1e-10) {
					t.Errorf("at x=%v: D answer = %v, integrand = %v", x, got, want)
				}
			}
			if ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, tc.answer, "x"); !ver.Certifies() {
				t.Errorf("complex-AD certificate declined: %s", ver.Details)
			}
		})
	}
}

// TestCmplxDilogOnUnitCircleTerminates: for |z| one rounding error above 1 the inversion z -> 1/z used
// to alternate without end. Li_2(e^(i t)) = pi^2/6 - t*(2*pi - t)/4 + i*Cl_2(t) for 0 <= t <= 2*pi
// (NIST 25.12.8 with 25.12.7), so the real part has a closed form to compare with.
func TestCmplxDilogOnUnitCircleTerminates(t *testing.T) {
	overflowed := complex(math.Float64frombits(0x3fe31d37276e7f4f), math.Float64frombits(0x3fe9aa07ebf18803))
	points := []complex128{overflowed, cmplx.Conj(overflowed)}
	for k := 1; k < 400; k++ {
		points = append(points, cmplx.Exp(complex(0, 2*math.Pi*float64(k)/400)))
	}
	for _, z := range points {
		got := cmplxDilog(z)
		theta := cmplx.Phase(z)
		if theta < 0 {
			theta += 2 * math.Pi
		}
		want := math.Pi*math.Pi/6 - theta*(2*math.Pi-theta)/4
		if math.Abs(real(got)-want) > 1e-12 {
			t.Fatalf("Re Li_2(%v) = %v, want %v", z, real(got), want)
		}
		if imag(z) != 0 && math.Abs(imag(cmplxDilog(cmplx.Conj(z)))+imag(got)) > 1e-12 {
			t.Fatalf("Li_2 is not conjugate-symmetric at %v", z)
		}
	}
}
