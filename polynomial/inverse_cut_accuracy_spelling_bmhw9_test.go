package polynomial

// Ferratica-bmhw9, review follow-up (PR #293): two regressions an independent review confirmed.
//
// 1. Accuracy at large |u|. The derivative taken as 1/cos v (and 1/cosh v, 1/sinh v, ...) inherits the digits
//    math/cmplx loses in v, which exceeded the 1e-6 bar of the real-axis refuter: arcsin(x) against
//    1/sqrt(1-x^2) had worst relative error 8.6e-9 at x = -1e4, 1.1e-6 at -1e5, 7.6e-6 at -1e6, and an infinite
//    value (so worst = 1) at -1e8; arccosh the same at both signs, arcsech 2.2e-5 at x = 1e6. The derivative is
//    now the algebraic one of before the convention, with its SIGN taken from the value, and the on-cut values
//    are evaluated on the accurate side of math/cmplx.
//
// 2. One constant, two sheets. cmplx.Pow(-4, 0.5) is (1.2e-16, 2), where sqrt(-4) is (0, 2), and math/cmplx.Atan
//    reads any tiny positive real part as the LEFT sheet of the cut [i, i*inf), where the convention wants the
//    RIGHT one. So arctan(x^(1/2)) and arctan(sqrt(x)) differed at x = -4 and a correct answer was refuted. A
//    negative real base to a half-integer power is now |b|^e times the exact phase (cmplxPowExactPhase), and in
//    real-axis mode cdSnapRealAxis snaps a rounding-level REAL part as it snaps an imaginary one.

import (
	"fmt"
	"math"
	"math/cmplx"
	"testing"
)

// The pre-convention derivative rules, as in bmhw9Legacy. Off the cuts the derivative must still be these.

// bmhw9BigPoints are the arguments of the large-|u| rows.
var bmhw9BigPoints = []float64{1e4, 1e5, 1e6, 1e8, -1e4, -1e5, -1e6, -1e8}

// TestRealAxisVerifierLargeArgumentsBmhw9 certifies correct answers to the accuracy they had before the
// convention (relative 1e-10 or better), at |x| = 1e4 ... 1e8 and both signs, and still refutes the wrong side.
func TestRealAxisVerifierLargeArgumentsBmhw9(t *testing.T) {
	certified := func(t *testing.T, answer, integrand string, xs []float64) {
		t.Helper()
		v := bmhw9Verdict(t, answer, integrand, xs)
		if v.checked != len(xs) || v.worst > 1e-10 {
			t.Errorf("d/dx [%s] vs [%s]: checked %d of %d, worst relative error %.3g, want <= 1e-10 (excluded %v)",
				answer, integrand, v.checked, len(xs), v.worst, v.excluded)
		}
	}
	t.Run("arcsin", func(t *testing.T) { certified(t, "arcsin(x)", "1/sqrt(1-x^2)", bmhw9BigPoints) })
	t.Run("arccos", func(t *testing.T) { certified(t, "arccos(x)", "-1/sqrt(1-x^2)", bmhw9BigPoints) })
	t.Run("arccosh", func(t *testing.T) { certified(t, "arccosh(x)", "1/(sqrt(x-1)*sqrt(x+1))", bmhw9BigPoints) })
	t.Run("arcsinh on the imaginary axis", func(t *testing.T) {
		certified(t, "arcsinh(i*x)", "i/sqrt(1-x^2)", bmhw9BigPoints)
	})
	t.Run("arctan on the imaginary axis", func(t *testing.T) {
		certified(t, "arctan(i*x)", "i/(1-x^2)", bmhw9BigPoints)
	})
	t.Run("arctanh", func(t *testing.T) { certified(t, "arctanh(x)", "1/(1-x^2)", bmhw9BigPoints) })
	t.Run("arcsech", func(t *testing.T) {
		// arcsech(x) = arccosh(1/x); the argument 1/x is large for small x and tiny for large x.
		certified(t, "arcsech(x)", "-1/(x^2*sqrt(1/x-1)*sqrt(1/x+1))", []float64{1e-4, 1e-6, 1e-8, -1e-4, -1e-6, -1e-8, 1e4, 1e6, 1e8})
	})
	t.Run("arcsec and arccsc", func(t *testing.T) {
		small := []float64{1e-4, 1e-6, 1e-8}
		negative := []float64{-1e-4, -1e-6, -1e-8}
		big := []float64{1e4, 1e6, 1e8}
		bigNegative := []float64{-1e4, -1e6, -1e8}
		certified(t, "arcsec(x)", "1/(x*sqrt(x^2-1))", append(append([]float64{}, small...), big...))
		certified(t, "arcsec(x)", "-1/(x*sqrt(x^2-1))", append(append([]float64{}, negative...), bigNegative...))
		certified(t, "arccsc(x)", "-1/(x*sqrt(x^2-1))", append(append([]float64{}, small...), big...))
		certified(t, "arccsc(x)", "1/(x*sqrt(x^2-1))", append(append([]float64{}, negative...), bigNegative...))
	})
	t.Run("the wrong side is still refuted", func(t *testing.T) {
		for _, tamper := range [][2]string{
			{"-arcsin(x)", "1/sqrt(1-x^2)"},
			{"-arccos(x)", "-1/sqrt(1-x^2)"},
			{"-arccosh(x)", "1/(sqrt(x-1)*sqrt(x+1))"},
			{"-arcsinh(i*x)", "i/sqrt(1-x^2)"},
		} {
			bmhw9Refuted(t, tamper[0], tamper[1], bmhw9BigPoints)
		}
		// The value-level wrong side at x > 1 (the ABOVE value of arcsin), where the explicit logarithm form
		// is itself accurate.
		bmhw9Refuted(t, "arcsin(x)^2/2", "(pi/2+i*log(x+sqrt(x^2-1)))/sqrt(1-x^2)", []float64{1e4, 1e6})
		bmhw9Certified(t, "arcsin(x)^2/2", "-i*log(i*x+sqrt(1-x^2))/sqrt(1-x^2)", []float64{1e4, 1e6})
	})
}

// TestInverseOnCutValuesAtLargeArgumentsBmhw9: the float64 values on the cuts agree with the 256-bit values to
// 1e-13 componentwise for |u| from 1e3 to 1e8, the segments where math/cmplx loses digits included
// ((-inf, -1] for asin, acos and acosh; (-i*inf, -i] for asinh).
func TestInverseOnCutValuesAtLargeArgumentsBmhw9(t *testing.T) {
	env := &rsBigEnv{}
	relative := func(got, want float64) float64 {
		if math.Abs(want) < 1e-30 {
			return math.Abs(got - want)
		}
		return math.Abs(got-want) / math.Abs(want)
	}
	cases := []struct {
		name  string
		onCut func(k float64) []complex128
	}{
		{"asin", func(k float64) []complex128 { return []complex128{complex(k, 0), complex(-k, 0)} }},
		{"acos", func(k float64) []complex128 { return []complex128{complex(k, 0), complex(-k, 0)} }},
		{"atanh", func(k float64) []complex128 { return []complex128{complex(k, 0), complex(-k, 0)} }},
		{"acosh", func(k float64) []complex128 { return []complex128{complex(-k, 0)} }},
		{"atan", func(k float64) []complex128 { return []complex128{complex(0, k), complex(0, -k)} }},
		{"asinh", func(k float64) []complex128 { return []complex128{complex(0, k), complex(0, -k)} }},
	}
	for _, c := range cases {
		for _, k := range []float64{1.5, 1e3, 1e5, 1e6, 1e8} {
			for _, u := range c.onCut(k) {
				t.Run(fmt.Sprintf("%s(%v)", c.name, u), func(t *testing.T) {
					bz, _ := rsBigFromComplex(u)
					ref, _, ok := env.bigInverse(c.name, bz)
					if !ok {
						t.Fatal("256-bit reference declined")
					}
					want, _ := ref.c128()
					got := cmplxInverseValue(c.name, u)
					if relative(real(got), real(want)) > 1e-13 || relative(imag(got), imag(want)) > 1e-13 {
						t.Errorf("float64 %v, 256-bit %v", got, want)
					}
				})
			}
		}
	}
}

// TestInverseOffCutDerivativeAtLargeArgumentsBmhw9: off the cuts the derivative is the pre-convention formula
// to rounding, at large |u| too (where 1/cos v would lose digits).
func TestInverseOffCutDerivativeAtLargeArgumentsBmhw9(t *testing.T) {
	points := map[string][]complex128{
		"asin":  {complex(1e4, 3), complex(-1e5, -2), complex(1e6, 7), complex(2, 1e6), complex(-3, 1e8), 0.3 + 1e5i},
		"acos":  {complex(1e4, 3), complex(-1e5, -2), complex(1e6, 7), complex(2, 1e6), complex(-3, 1e8)},
		"asinh": {complex(1e4, 3), complex(-1e5, -2), 1e6, -1e6, complex(2, 1e6), complex(-3, 1e8), 1e5, -1e5},
		"acosh": {complex(1e4, 3), complex(-1e5, -2), 1e5, 1e6, complex(2, 1e6), complex(-3, 1e8), 1e7i, -1e7i},
		"atan":  {complex(1e4, 3), complex(-1e5, -2), 1e6, -1e6, complex(2, 1e6)},
		"atanh": {complex(1e4, 3), complex(-1e5, -2), complex(2, 1e6), 1e6i},
		"acoth": {complex(1e4, 3), complex(-1e5, -2), 1e5, -1e6, complex(2, 1e6)},
		"asec":  {complex(1e4, 3), complex(-1e5, -2), 1e5, -1e6, complex(2, 1e6), 1e6i, complex(1e-4, 1e-4)},
		"acsc":  {complex(1e4, 3), complex(-1e5, -2), 1e5, -1e6, complex(2, 1e6), 1e6i, complex(1e-4, 1e-4)},
		"acot":  {complex(1e4, 3), complex(-1e5, -2), 1e5, -1e6, complex(2, 1e6), 1e-4, -1e-6},
		"asech": {complex(1e4, 3), complex(-1e5, -2), 1e5, complex(2, 1e6), 1e6i, complex(1e-4, 1e-4)},
		"acsch": {complex(1e4, 3), complex(-1e5, -2), 1e5, -1e6, complex(2, 1e6), 1e-4, -1e-6},
	}
	for name, zs := range points {
		for _, z := range zs {
			_, want := bmhw9Legacy(name, z)
			_, got := cmplxInverseFunction(name, z)
			if !bmhw9Close(got, want, 1e-14) {
				t.Errorf("%s'(%v) = %v, the pre-convention formula gives %v", name, z, got, want)
			}
		}
	}
}

// TestInverseDerivativeSignFollowsValueBmhw9: on a cut the derivative is the algebraic one with the sign the
// VALUE implies (cos v for arcsin, ...), including at large |u|.
func TestInverseDerivativeSignFollowsValueBmhw9(t *testing.T) {
	for _, c := range bmhw9OnCutCases {
		name := map[string]string{
			"arcsin": "asin", "arccos": "acos", "arctanh": "atanh", "arccosh": "acosh", "arctan": "atan",
			"arcsinh": "asinh", "arcsec": "asec", "arccsc": "acsc", "arccoth": "acoth", "arccot": "acot",
			"arccsch": "acsch", "arcsech": "asech",
		}[c.fn]
		for _, x := range append(append([]float64{}, c.xs...), 1e4, -1e4, 1e6, -1e6) {
			u := c.arg(x)
			if _, ok := bmhw9Side(c.base, c.baseArg(x)); !ok {
				continue
			}
			v, d := cmplxInverseFunction(name, u)
			var implied complex128 // the quantity whose reciprocal the derivative is, up to a known factor
			switch name {
			case "asin":
				implied = 1 / cmplx.Cos(v)
			case "acos":
				implied = -1 / cmplx.Sin(v)
			case "asinh":
				implied = 1 / cmplx.Cosh(v)
			case "acosh":
				implied = 1 / cmplx.Sinh(v)
			default:
				continue // atan, atanh, acot, acoth are rational; the reciprocal ones are checked through the FD rows
			}
			if real(d)*real(implied)+imag(d)*imag(implied) <= 0 {
				t.Errorf("%s'(%v) = %v points against the value's own %v", name, u, d, implied)
			}
			if !bmhw9Close(d, implied, 1e-6) && math.Abs(x) < 1e5 {
				t.Errorf("%s'(%v) = %v, the value implies %v", name, u, d, implied)
			}
		}
	}
}

// TestPowExactPhaseBmhw9: a negative real base to a half-integer power is |b|^e times the exact phase i^(2e),
// with the zero part exactly zero, whatever the spelling; any other power is cmplx.Pow.
func TestPowExactPhaseBmhw9(t *testing.T) {
	phases := [4]complex128{1, 1i, -1, -1i}
	for _, b := range []float64{-0.25, -1, -2, -2.5, -4, -9, -100} {
		for _, e := range []float64{0.5, -0.5, 1.5, -1.5, 2.5, 1, 2, -1, 0} {
			twoE := int(2 * e)
			want := complex(math.Pow(-b, e), 0) * phases[((twoE%4)+4)%4]
			got := cmplxPowExactPhase(complex(b, 0), complex(e, 0))
			if got != want {
				t.Errorf("(%v)^(%v) = %v, want the exact %v", b, e, got, want)
			}
			// The same constant through the evaluators.
			src := fmt.Sprintf("(%v)^(%v)", b, e)
			e1 := bmhw9Parse(t, src)
			for _, mode := range []string{"default", "real-axis"} {
				env := map[string]complex128{"x": complex(0.3, 0.7)}
				if mode == "real-axis" {
					env = map[string]complex128{"x": 0.3, cdRealAxisKey: 0}
				}
				v, err := cdEval(e1, "x", env)
				if err != nil || v.v != want {
					t.Errorf("cdEval %s (%s mode) = %v (%v), want %v", src, mode, v.v, err, want)
				}
			}
			if v, ok := evalComplexAST(e1, map[string]complex128{}); !ok || v != want {
				t.Errorf("evalComplexAST %s = %v, want %v", src, v, want)
			}
			if v, ok := cevalRadicalSum(e1, 0); !ok || v != want {
				t.Errorf("cevalRadicalSum %s = %v, want %v", src, v, want)
			}
		}
	}
	// A cube root is not a half-integer power: cmplx.Pow, off both axes.
	if got, want := cmplxPowExactPhase(-8, 1.0/3), cmplx.Pow(-8, 1.0/3); got != want {
		t.Errorf("(-8)^(1/3) = %v, want cmplx.Pow's %v", got, want)
	}
	// A positive base and a complex base are cmplx.Pow.
	for _, b := range []complex128{4, complex(-4, 1), 1i} {
		if got, want := cmplxPowExactPhase(b, 0.5), cmplx.Pow(b, 0.5); got != want {
			t.Errorf("(%v)^(1/2) = %v, want cmplx.Pow's %v", b, got, want)
		}
	}
}

// TestSnapRealAxisImaginaryNoiseBmhw9: in real-axis mode a rounding-level real part of an imaginary value is
// snapped to 0, as a rounding-level imaginary part of a real value is.
func TestSnapRealAxisImaginaryNoiseBmhw9(t *testing.T) {
	for _, z := range []complex128{complex(1.2e-16, 2), complex(-6e-17, -3), complex(5e-14, 1000), complex(-3e-15, 0.5)} {
		if got := cdSnapRealAxis(z); real(got) != 0 || imag(got) != imag(z) {
			t.Errorf("cdSnapRealAxis(%v) = %v, want the real part snapped to 0", z, got)
		}
	}
	for _, z := range []complex128{complex(2, 1.2e-16), complex(-3, -6e-17)} {
		if got := cdSnapRealAxis(z); imag(got) != 0 || real(got) != real(z) {
			t.Errorf("cdSnapRealAxis(%v) = %v, want the imaginary part snapped to 0", z, got)
		}
	}
	// A genuine part is kept, on either axis.
	for _, z := range []complex128{complex(0.1, 2), complex(1e-9, 1), complex(2, 1e-9), complex(0.3, 0.7)} {
		if got := cdSnapRealAxis(z); got != z {
			t.Errorf("cdSnapRealAxis(%v) = %v, a genuine part was snapped", z, got)
		}
	}
}

// TestSpellingsReachOneSheetBmhw9: the same constant written (-b)^(1/2) or sqrt(-b) is one number, so a
// function with a cut on the imaginary axis reads it on one sheet, in both modes.
func TestSpellingsReachOneSheetBmhw9(t *testing.T) {
	for _, b := range []string{"-4", "-9", "-2.5", "-0.25", "-100"} {
		for _, fn := range []string{"arctan", "arcsinh", "arccot", "arccsch", "arctanh", "arcsin"} {
			a := bmhw9Parse(t, fmt.Sprintf("%s((%s)^(1/2))", fn, b))
			s := bmhw9Parse(t, fmt.Sprintf("%s(sqrt(%s))", fn, b))
			for _, mode := range []string{"default", "real-axis"} {
				env := map[string]complex128{"x": complex(0.3, 0.7)}
				if mode == "real-axis" {
					env = map[string]complex128{"x": 0.3, cdRealAxisKey: 0}
				}
				va, errA := cdEval(a, "x", env)
				vs, errS := cdEval(s, "x", env)
				if (errA == nil) != (errS == nil) {
					t.Errorf("%s(%s), %s mode: errors %v against %v", fn, b, mode, errA, errS)
					continue
				}
				if errA == nil && (!bmhw9Close(va.v, vs.v, 1e-14) || !bmhw9Close(va.d, vs.d, 1e-14)) {
					t.Errorf("%s(%s), %s mode: (-b)^(1/2) gives %v, sqrt gives %v", fn, b, mode, va, vs)
				}
			}
			ea, okA := evalComplexAST(a, map[string]complex128{})
			es, okS := evalComplexAST(s, map[string]complex128{})
			if okA != okS || (okA && !bmhw9Close(ea, es, 1e-14)) {
				t.Errorf("evalComplexAST %s(%s): %v against %v", fn, b, ea, es)
			}
		}
	}
	// The case of the review: the answer written with x^(1/2) against the integrand written with sqrt(x).
	for _, x := range []float64{-4, -9, -2.5, -100, -0.5} {
		bmhw9Certified(t, "arctan(x^(1/2))^2", "arctan(sqrt(x))/((1+x)*sqrt(x))", []float64{x})
	}
	for _, x := range []float64{-0.9, -0.5, -0.25, -0.1} {
		bmhw9Certified(t, "arcsinh(x^(-1/2))", "-1/(2*x^(3/2)*sqrt(1+1/x))", []float64{x})
	}
}
