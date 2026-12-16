package polynomial

import (
	"math"
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

func closeTo(t *testing.T, label string, got, want complex128, tol float64) {
	t.Helper()
	if cmplx.Abs(got-want) > tol*(1+cmplx.Abs(want)) {
		t.Errorf("%s = %v, want %v", label, got, want)
	}
}

func TestSpecialFunctionValuesAgainstTabulatedConstants(t *testing.T) {
	const tol = 1e-13
	val := func(v complex128, ok bool) complex128 {
		if !ok {
			t.Fatalf("evaluator declined")
		}
		return v
	}
	closeTo(t, "E_0(1)", val(cmplxExpIntE(0, 1)), complex(math.Exp(-1), 0), tol)
	closeTo(t, "E_1(1)", val(cmplxExpIntE(1, 1)), 0.21938393439552029, tol)
	closeTo(t, "E_2(1)", val(cmplxExpIntE(2, 1)), 0.14849550677592205, tol)
	closeTo(t, "E_-1(1)", val(cmplxExpIntE(-1, 1)), complex(2*math.Exp(-1), 0), tol)
	closeTo(t, "Gamma(0,1)", val(cmplxGammaUpperAnyOrder(0, 1)), 0.21938393439552029, tol)
	closeTo(t, "Gamma(-1,1)", val(cmplxGammaUpperAnyOrder(-1, 1)), 0.14849550677592205, tol)
	closeTo(t, "Gamma(1/2,1)", val(cmplxGammaUpperAnyOrder(0.5, 1)), 0.2788055852806619, tol)
	closeTo(t, "lnGamma(1/2)", val(cmplxLogGamma(0.5)), complex(0.5*math.Log(math.Pi), 0), tol)
	closeTo(t, "lnGamma(1+i)", val(cmplxLogGamma(1+1i)), complex(-0.6509231993018563, -0.3016403204675331), tol)
	closeTo(t, "psi(1)", val(cmplxPolyGamma(0, 1)), -0.5772156649015329, tol)
	closeTo(t, "psi'(1)", val(cmplxPolyGamma(1, 1)), complex(math.Pi*math.Pi/6, 0), tol)
	closeTo(t, "psi''(1)", val(cmplxPolyGamma(2, 1)), -2.4041138063191886, tol)
	// Raabe's integral: int_0^1 lnGamma(t) dt = ln(2 pi)/2.
	closeTo(t, "psi^(-2)(1)", val(cmplxPolyGammaAnyOrder(-2, 1)), complex(0.5*math.Log(2*math.Pi), 0), 1e-11)
	closeTo(t, "zeta(2,1)", val(cmplxHurwitzZeta(2, 1)), complex(math.Pi*math.Pi/6, 0), tol)
	closeTo(t, "zeta(3,1)", val(cmplxHurwitzZeta(3, 1)), 1.2020569031595942, tol)
	closeTo(t, "W(1)", val(cmplxLambertW(1)), 0.5671432904097838, tol)
	closeTo(t, "W(e)", val(cmplxLambertW(complex(math.E, 0))), 1, tol)
}

func TestSpecialFunctionValuesSatisfyTheirIdentitiesOffTheAxis(t *testing.T) {
	for _, z := range []complex128{0.3 + 0.1i, -0.4 + 0.1i, 0.5 - 0.2i, -2.3 + 0.7i, 1.7 - 2.1i} {
		w, ok := cmplxLambertW(z)
		if !ok {
			t.Fatalf("W(%v) declined", z)
		}
		closeTo(t, "W e^W", w*cmplx.Exp(w), z, 1e-13)
		// DLMF 25.11.12: psi^(n)(z) = (-1)^(n+1) n! zeta(n+1, z).
		psi1, ok1 := cmplxPolyGamma(1, z)
		zeta2, ok2 := cmplxHurwitzZeta(2, z)
		if !ok1 || !ok2 {
			t.Fatalf("psi' or zeta declined at %v", z)
		}
		closeTo(t, "psi'(z) vs zeta(2,z)", psi1, zeta2, 1e-12)
		// E_2(z) = z*Gamma(-1, z) (NIST 8.19.1).
		e2, ok1 := cmplxExpIntE(2, z)
		g, ok2 := cmplxGammaUpperAnyOrder(-1, z)
		if !ok1 || !ok2 {
			t.Fatalf("E_2 or Gamma declined at %v", z)
		}
		closeTo(t, "E_2(z) vs z*Gamma(-1,z)", e2, z*g, 1e-12)
	}
}

// Each rule is checked against a central difference of the VALUE, so a wrong derivative or a value on
// the wrong branch fails. Sample points are off every cut.
func TestCdEvalSpecialDerivativesMatchFiniteDifferences(t *testing.T) {
	const h = 1e-5
	for _, expr := range []string{
		"Ei(2, x)", "Ei(-2, x)", "Ei(1, 2*x+1)", "GAMMA(2, x)", "GAMMA(0, x)", "GAMMA(-3, x)", "GAMMA(1/2, 3*x)",
		"Gamma(-5/2, x)", "Psi(0, x)", "Psi(2, x)", "Psi(-2, x)", "Psi(-4, x+1)", "lnGAMMA(x+1)", "GAMMA(x)",
		"Zeta(3, x)", "Zeta(1/2, x+1)", "ProductLog(2*x)", "LambertW(x+1)", "Li(x)", "asech(x)", "asech(-3*x)",
		"acsch(x)", "acoth(x)",
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		for _, z := range []complex128{0.3 + 0.1i, -0.4 + 0.1i, 0.5 - 0.2i, 0.2 + 0.35i, -0.6 - 0.15i} {
			at := func(p complex128) cdual {
				d, err := cdEval(parsed, "x", map[string]complex128{"x": p})
				if err != nil {
					t.Fatalf("%s at %v: %v", expr, p, err)
				}
				return d
			}
			mid := at(z)
			fd := (at(z+h).v - at(z-h).v) / (2 * h)
			if cmplx.Abs(fd-mid.d) > 1e-6*(1+cmplx.Abs(mid.d)) {
				t.Errorf("%s at %v: AD %v, finite difference %v", expr, z, mid.d, fd)
			}
		}
	}
}

// Far left of the plane the recurrences cannot reach the asymptotic region, and z+1 == z past -2^53: the
// evaluators decline there instead of looping.
func TestSpecialFunctionValuesDeclineOutOfRange(t *testing.T) {
	far := complex(-1e20, 0.5)
	if _, ok := cmplxLogGamma(far); ok {
		t.Error("lnGamma evaluated at -1e20")
	}
	if _, ok := cmplxPolyGamma(1, far); ok {
		t.Error("trigamma evaluated at -1e20")
	}
	if _, ok := cmplxHurwitzZeta(2, far); ok {
		t.Error("zeta evaluated at -1e20")
	}
	if _, ok := cmplxLogGamma(cmplx.Inf()); ok {
		t.Error("lnGamma evaluated at infinity")
	}
	if _, ok := cmplxExpIntE(1000000000, 1); ok {
		t.Error("E_n evaluated at an order of 1e9")
	}
}

// An overflowed sample is no evidence: Inf-Inf is NaN, which compares below every bound.
func TestComplexADDoesNotCountOverflowedSamples(t *testing.T) {
	if verifyHypergeometricAnswerByComplexAD("exp(10000*x)", "exp(10000*x)/9999", "x").Certifies() {
		t.Error("a wrong primitive of exp(10000*x) was certified on overflowed samples")
	}
}
