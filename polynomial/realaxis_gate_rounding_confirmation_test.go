package polynomial

import (
	"math/big"
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// The real-axis gate confirms a float64 refutation at 256 bits before it refuses an answer
// (ihRealAxisMismatchIsRounding). RUBI 1.2.3.3 line 82, 1/((d+e*x^n)*(a+b*x^n+c*x^(2*n))^3): the certified
// 2F1 answer of the quadratic-power route was refused on a float64 residual of 1.2e-06 on the axis beside
// 9e-07 at x + i*eps, both rounding (1e-64 or less at 256 bits), and the integration ended with the core's
// coefficient-work budget error.

const realAxisRoundingIntegrand = "1/((d+ee*x^n)*(a+b*x^n+c*x^(2*n))^3)"

func realAxisRoundingFixture(t *testing.T) string {
	t.Helper()
	raw, err := os.ReadFile("testdata/realaxis_gate_rounding_1233_line82.txt")
	if err != nil {
		t.Fatal(err)
	}
	return strings.TrimSpace(string(raw))
}

// TestRealAxisGateFloat64MismatchIsRounding: the answer that used to be refused is accepted, and its residual is
// rounding: far below the bound at 256 bits on the axis at the sample that refuted on arm64. Which float64 sample
// straddles the bound depends on the rounding of the platform (fused multiply-add: on amd64 that sample reads
// 5.5e-07 on the axis and 1.4e-06 beside it), so the straddle itself is searched for and logged, not required.
func TestRealAxisGateFloat64MismatchIsRounding(t *testing.T) {
	answer := realAxisRoundingFixture(t)
	env := map[string]complex128{"a": 0.5878, "b": 1.583, "c": 0.9679, "d": 1.963, "ee": 1.348, "n": -0.733}
	found := false
	for _, set := range ihRealParamSets([]string{"a", "b", "c", "d", "ee", "n"}) {
		same := true
		for k, v := range env {
			// formatParamSet prints four digits: the set is identified, not its exact values.
			if real(set[k]-v) > 1e-3 || real(v-set[k]) > 1e-3 || imag(set[k]) != 0 {
				same = false
			}
		}
		if same {
			env, found = set, true
		}
	}
	if !found {
		t.Fatal("the pinned parameter set is no longer one of the gate's sets: re-pin the sample")
	}
	const x = 0.153
	on, err := verifyByComplexADAtRealAxis(answer, realAxisRoundingIntegrand, "x", env, []complex128{complex(x, 0)})
	if err != nil || on.checked != 1 {
		t.Fatalf("axis sample: %v, checked %d", err, on.checked)
	}
	off, err := verifyByComplexADAt(answer, realAxisRoundingIntegrand, "x", env, []complex128{complex(x, ihRealAxisOffset)})
	if err != nil || off.checked != 1 {
		t.Fatalf("neighbour sample: %v, checked %d", err, off.checked)
	}
	t.Logf("pinned sample: float64 residual %.3g on the axis, %.3g beside it (bound %.0e)", on.worst, off.worst, ihRealAxisTol)
	aast, _ := parser.Parse(answer)
	iast, _ := parser.Parse(realAxisRoundingIntegrand)
	// Every sample of the gate that the float64 rule alone would refute on this platform is rounding at 256 bits.
	straddling := 0
	for _, set := range ihRealParamSets([]string{"a", "b", "c", "d", "ee", "n"}) {
		for _, px := range ihRealAxisPoints {
			onAxis, err := verifyByComplexADAtRealAxis(answer, realAxisRoundingIntegrand, "x", set, []complex128{complex(px, 0)})
			if err != nil || onAxis.checked == 0 || onAxis.worst <= ihRealAxisTol {
				continue
			}
			clean := false
			for _, eps := range []float64{ihRealAxisOffset, -ihRealAxisOffset} {
				beside, err := verifyByComplexADAt(answer, realAxisRoundingIntegrand, "x", set, []complex128{complex(px, eps)})
				clean = clean || (err == nil && beside.checked > 0 && beside.worst <= ihRealAxisTol)
			}
			if !clean {
				continue
			}
			straddling++
			if !ihRealAxisMismatchIsRounding(answer, iast, "x", set, px) {
				t.Fatalf("x = %v, %s: float64 residual %.3g on the axis was not resolved at 256 bits", px, formatParamSet(set), onAxis.worst)
			}
		}
	}
	t.Logf("%d sample(s) straddle the bound in float64 on this platform", straddling)
	high := verifyComplexADAtHighPrecisionRealAxis(aast, iast, "x", env, []complex128{complex(x, 0)})
	if high.checked != 1 || high.worst > 1e-30 {
		t.Fatalf("256-bit residual on the axis %.3g (checked %d), want rounding only", high.worst, high.checked)
	}
	if ok, why := ihRealAxisAccept(realAxisRoundingIntegrand, answer, "x", []string{"a", "b", "c", "d", "ee", "n"}); !ok {
		t.Fatalf("gate refused the answer: %s", why)
	}
	if b21RealAxisRefutes("quadratic-power", realAxisRoundingIntegrand, answer, "x", []string{"a", "b", "c", "d", "ee", "n"}) {
		t.Fatal("the refuter still refuses the answer")
	}
}

// TestRealAxisGateStillRefutesSmallJumps: controls. A wrong side of a cut whose mismatch is SMALL beside the
// integrand (a large analytic term added to both) is rechecked by the 256-bit confirmation, and
// must stay refuted there: with exact reals, with a parameter, with a negative real that is real only up to
// rounding ((x^d)^(1/d) = x*(1 + noise*i) for |d| < 1), and with inverse functions on their cuts.
func TestRealAxisGateStillRefutesSmallJumps(t *testing.T) {
	for _, tc := range []struct {
		integrand, answer string
		params            []string
		want              bool
	}{
		{"1000+sqrt(1/x)", "1000*x+2*sqrt(x)", nil, false},
		{"1000+sqrt(1/x)", "1000*x+2*x*sqrt(1/x)", nil, true},
		{"100000+sqrt(1/x)", "100000*x+2*sqrt(x)", nil, false},
		{"1000+sqrt(d)*sqrt(x)", "1000*x+(2/3)*x*sqrt(d*x)", []string{"d"}, false},
		{"1000+sqrt(d)*sqrt(x)", "1000*x+(2/3)*x*sqrt(d)*sqrt(x)", []string{"d"}, true},
		{"1000+sqrt(1/x)+0*d", "1000*x+2*sqrt((x^d)^(1/d))", []string{"d"}, false},
		// Inverse functions on their cuts (review of 2026-11-28): atanh against its logarithm with the other cut,
		// arcsin against arctan(x/sqrt(1-x^2)), each beside the right answer, and with the argument (x^d)^(1/d).
		// For the third row the 256-bit evaluator WITHOUT the real-axis snap reads the wrong answer as exact
		// (residual 0 at x = -2.913, d = 0.5878) where the snapped one reads the jump 3.1e-03.
		{"1000+atanh(x)", "1000*x+x*(1/2)*log((1+x)/(1-x))+(1/2)*log(1-x^2)", nil, false},
		{"1000+atanh(x)", "1000*x+x*atanh(x)+(1/2)*log(1-x^2)", nil, true},
		{"1000+atanh(x)+0*d", "1000*x-x*(1/2)*log((1-(x^d)^(1/d))/(1+(x^d)^(1/d)))+(1/2)*log(1-x^2)", []string{"d"}, false},
		{"1000-(1/2)*log((1-x)/(1+x))+0*d", "1000*x+x*atanh((x^d)^(1/d))+(1/2)*log(1-x^2)", []string{"d"}, false},
		{"1000+atanh(x)+0*d", "1000*x+x*atanh((x^d)^(1/d))+(1/2)*log(1-x^2)", []string{"d"}, true},
		{"1000+asin(x)", "1000*x+x*atan(x/sqrt(1-x^2))+sqrt(1-x^2)", nil, false},
		{"1000+asin(x)", "1000*x+x*asin(x)+sqrt(1-x^2)", nil, true},
		{"1000+atan(x/sqrt(1-x^2))+0*d", "1000*x+x*asin((x^d)^(1/d))+sqrt(1-x^2)", []string{"d"}, false},
		{"100000+atanh(x)", "100000*x+x*(1/2)*log((1+x)/(1-x))+(1/2)*log(1-x^2)", nil, false},
	} {
		got, why := ihRealAxisAccept(tc.integrand, tc.answer, "x", tc.params)
		if got != tc.want {
			t.Fatalf("gate(%s, %s) = %v (%s), want %v", tc.integrand, tc.answer, got, why, tc.want)
		}
	}
	// The first control: its mismatch is small at every sample, and the refutation is a 256-bit one.
	on, err := verifyByComplexADAtRealAxis("1000*x+2*sqrt(x)", "1000+sqrt(1/x)", "x", nil, []complex128{complex(-0.917, 0)})
	if err != nil || on.checked != 1 || on.worst <= ihRealAxisTol || on.worst >= 1e-2 {
		t.Fatalf("control residual %.3g (checked %d, err %v) is not a small mismatch", on.worst, on.checked, err)
	}
	aast, _ := parser.Parse("1000*x+2*sqrt(x)")
	iast, _ := parser.Parse("1000+sqrt(1/x)")
	if ihRealAxisMismatchIsRounding("1000*x+2*sqrt(x)", iast, "x", map[string]complex128{}, -0.917) {
		t.Fatal("a wrong side of a cut was read as rounding")
	}
	if high := verifyComplexADAtHighPrecisionRealAxis(aast, iast, "x", map[string]complex128{}, []complex128{complex(-0.917, 0)}); high.checked != 1 || high.worst < 1e-4 {
		t.Fatalf("256-bit residual of the control %.3g (checked %d), want the jump", high.worst, high.checked)
	}
}

// TestRealAxisGateStillRefutesLargeJumps: every mismatch is rechecked at 256 bits, whatever its size
// (Ferratica-c5vv0), so the wrong sides of a cut whose mismatch is of the size of the integrand are now
// decided by the 256-bit value and must still be refuted: the rows of TestRealAxisGateStillRefutesSmallJumps
// without the large analytic term, and a logarithm and a power merged across their cuts. Each stands beside the
// right answer.
func TestRealAxisGateStillRefutesLargeJumps(t *testing.T) {
	for _, tc := range []struct {
		integrand, answer string
		params            []string
		want              bool
	}{
		{"sqrt(1/x)", "2*sqrt(x)", nil, false},
		{"sqrt(1/x)", "2*x*sqrt(1/x)", nil, true},
		{"sqrt(d)*sqrt(x)", "(2/3)*x*sqrt(d*x)", []string{"d"}, false},
		{"sqrt(d)*sqrt(x)", "(2/3)*x*sqrt(d)*sqrt(x)", []string{"d"}, true},
		{"sqrt(1/x)+0*d", "2*sqrt((x^d)^(1/d))", []string{"d"}, false},
		{"atanh(x)", "x*(1/2)*log((1+x)/(1-x))+(1/2)*log(1-x^2)", nil, false},
		{"atanh(x)", "x*atanh(x)+(1/2)*log(1-x^2)", nil, true},
		{"atanh(x)+0*d", "-x*(1/2)*log((1-(x^d)^(1/d))/(1+(x^d)^(1/d)))+(1/2)*log(1-x^2)", []string{"d"}, false},
		{"asin(x)", "x*atan(x/sqrt(1-x^2))+sqrt(1-x^2)", nil, false},
		{"asin(x)", "x*asin(x)+sqrt(1-x^2)", nil, true},
		// log(a*x) against log(a)+log(x). (A sheet that is wrong on a whole half plane, (x^2)^(1/2) against x, has no
		// clean neighbour: the complex-point certificate refutes it, not this gate.)
		{"log(a)+log(x)", "x*log(a*x)-x", []string{"a"}, false},
		{"log(a)+log(x)", "x*(log(a)+log(x))-x", []string{"a"}, true},
		// A Gaussian in a logarithm with the logarithm split across its cut.
		{"exp(-(log(a)+log(x))^2)/x", "sqrt(pi)/2*erf(log(a*x))", []string{"a"}, false},
		{"exp(-(log(a)+log(x))^2)/x", "sqrt(pi)/2*erf(log(a)+log(x))", []string{"a"}, true},
	} {
		got, why := ihRealAxisAccept(tc.integrand, tc.answer, "x", tc.params)
		if got != tc.want {
			t.Fatalf("gate(%s, %s) = %v (%s), want %v", tc.integrand, tc.answer, got, why, tc.want)
		}
	}
}

// TestRsBigSnapRealAxis: the 256-bit snap is cdSnapRealAxis: noise beside a real or an imaginary value goes to
// an exact zero, a genuine part stays.
func TestRsBigSnapRealAxis(t *testing.T) {
	mk := func(re, im float64) rsBigComplex {
		return rsBigComplex{new(big.Float).SetPrec(256).SetFloat64(re), new(big.Float).SetPrec(256).SetFloat64(im)}
	}
	for _, tc := range []struct{ re, im, wantRe, wantIm float64 }{
		{-2, -1e-15, -2, 0},
		{-2, 1e-15, -2, 0},
		{1e-15, 3, 0, 3},
		{-2, 1e-9, -2, 1e-9},
		{1, 1, 1, 1},
		{0, 0, 0, 0},
	} {
		got := rsBigSnapRealAxis(mk(tc.re, tc.im))
		re, _ := got.re.Float64()
		im, _ := got.im.Float64()
		if re != tc.wantRe || im != tc.wantIm || (tc.wantIm == 0 && got.im.Signbit()) {
			t.Fatalf("snap(%v, %v) = (%v, %v), want (%v, %v) with +0", tc.re, tc.im, re, im, tc.wantRe, tc.wantIm)
		}
	}
	// Square root of a negative real with noise below the axis: from above after the snap, as cdEval reads it.
	root := rsBigSqrt(rsBigSnapRealAxis(mk(-4, -1e-15)))
	if im, _ := root.im.Float64(); im != 2 {
		t.Fatalf("sqrt(-4 - noise*i) after the snap has imaginary part %v, want +2", im)
	}
}
