package polynomial

import (
	"math/cmplx"
	"testing"
)

// RUBI batch 14 (Ferratica-3pgle): post-failure substitution, partial-fraction and by-parts
// fallbacks. Every answer is checked against the ORIGINAL integrand with a 101/100 negative control
// (batch14CheckRow).

func TestDerivativeDividesRows(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		{"x^2*cos(a+b*x^3)^7*sin(a+b*x^3)", []string{"a", "b"}},
		{"x^5*cos(a+b*x^3)^7*sin(a+b*x^3)", []string{"a", "b"}},
		{"x/(a+b*csc(c+d*x^2))^2", []string{"a", "b", "c", "d"}},
		{"x*cos(sqrt(3)*sqrt(2+x^2))/sqrt(2+x^2)", nil},
		{"cos(x)*cos(cos(x))*sin(x)*sin(cos(x))", nil},
		{"sin(log(a+b*x))", []string{"a", "b"}},
		{"sin(2^x)/(1+2^x)", nil},
		// variations
		{"3*x^3*sin(x^4+1)^2", nil},
		{"cos(log(x))/x", nil},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) { batch14CheckRow(t, row.integrand, row.params) })
	}
	// A candidate whose quotient keeps x is rejected.
	if _, ok := derivativeDividesImage(mustParseExpr(t, "x^3*sin(x^2)"), mustParseExpr(t, "x^3"), "x", "u"); ok {
		t.Fatalf("x^3*sin(x^2) with u = x^3 accepted")
	}
}

func TestTrigRationalPartialFractionRows(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		{"sin(a+b*x)/(c+d*x^2)", []string{"a", "b", "c", "d"}},
		{"cos(a+b*x)/(c+d*x+e*x^2)", []string{"a", "b", "c", "d", "e"}},
		{"sin(x)/(x*(1+x))", nil},
		{"cos(2*x+1)*(3+x)/(x^2-5)", nil},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) { batch14CheckRow(t, row.integrand, row.params) })
	}
	// A double pole is not a pair of simple poles.
	if _, ok := trigRationalPartialFractions(mustParseExpr(t, "sin(x)/(1+x)^2"), "x", nil); ok {
		t.Fatalf("double pole split")
	}
}

func TestTrigMobiusArgumentRows(t *testing.T) {
	rows := []string{
		"sin((a+b*x)/(c+d*x))",
		"sin((a+b*x)/(c+d*x))^3",
		"cos((a+b*x)/(c+d*x))^2",
		"sin(sqrt(1-a*x)/sqrt(1+a*x))^2/(1-a^2*x^2)",
		"cos((2*x+1)/(x+3))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { batch14CheckRow(t, integrand, []string{"a", "b", "c", "d"}) })
	}
	// A degenerate Moebius map (constant) is not this route's.
	if _, _, ok := trigMobiusArgumentImage(mustParseExpr(t, "sin((2+4*x)/(1+2*x))"), "x", "u", nil); ok {
		t.Fatalf("degenerate Moebius argument accepted")
	}
}

func TestTrigByPartsRows(t *testing.T) {
	rows := []string{
		"x*cos(x)/(a+b*sin(x))^2",
		"x*(b+a*sin(x))/(a+b*sin(x))^2",
		"sin(a*x)^3/(x*(a*x*cos(a*x)-sin(a*x))^2)",
		"sin(a*x)^4/(x^2*(a*x*cos(a*x)-sin(a*x))^2)",
		"cos(a*x)^3/(x*(cos(a*x)+a*x*sin(a*x))^2)",
		"cos(a*x)^4/(x^2*(cos(a*x)+a*x*sin(a*x))^2)",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { batch14CheckRow(t, integrand, []string{"a", "b"}) })
	}
}

// Kappa-chart images that are not even in u are taken when their square roots merge into one conic
// radical: (sec(x)-cos(x))^(-k/2), u = cos(x) image ((1-u^2)/u)^(-k/2)/sqrt(1-u^2).
func TestKappaChartMergedImageRows(t *testing.T) {
	if testing.Short() {
		t.Skip("about a minute")
	}
	for _, integrand := range []string{"1/(-cos(x)+sec(x))^(1/2)", "1/(-cos(x)+sec(x))^(3/2)"} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { batch14CheckRow(t, integrand, nil) })
	}
	img := mustParseExpr(t, "(-1)/(sqrt(1-u^2)*sqrt((1-u^2)/u))")
	merged, kappa, ok := mergeImageSquareRoots(img, "u", nil)
	if !ok {
		t.Fatalf("merge declined")
	}
	// merged * kappa must equal the image as values.
	for _, u := range []complex128{0.3 + 0.2i, -0.4 + 0.7i, 1.7 - 0.3i} {
		env := map[string]complex128{"u": u}
		a, e1 := cdEval(img, "\x00", env)
		m, e2 := cdEval(merged, "\x00", env)
		k, e3 := cdEval(kappa, "\x00", env)
		if e1 != nil || e2 != nil || e3 != nil {
			t.Fatalf("eval: %v %v %v", e1, e2, e3)
		}
		if d := a.v - m.v*k.v; real(d)*real(d)+imag(d)*imag(d) > 1e-20 {
			t.Fatalf("image %v != merged*kappa %v at u=%v", a.v, m.v*k.v, u)
		}
		if kk := k.v * k.v; real(kk-1)*real(kk-1)+imag(kk)*imag(kk) > 1e-20 {
			t.Fatalf("kappa^2 = %v, want 1", kk)
		}
	}
}

// tan/cot of a + b*log(x) to a symbolic power: AppellF1 with the complex alpha -i/(2b), certified by the
// complex-alpha evaluator (cmplxAppellF1Gamma1C).
func TestTrigLogPowerAppellF1Rows(t *testing.T) {
	for _, integrand := range []string{"tan(a+log(x))^p", "tan(a+b*log(x))^p", "cot(a+2*log(x))^p", "cot(a+b*log(x))^p", "3*tan(1+2*log(x))^(1/3)"} {
		answer, ok := tryIntegrateTrigLogPower(mustParseExpr(t, integrand), "x")
		if !ok {
			t.Fatalf("%q: route declined", integrand)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
			t.Fatalf("%q: negative control certified", integrand)
		}
	}
	// An integer power and a non-logarithmic argument are not this route's.
	for _, integrand := range []string{"tan(a+log(x))^2", "tan(a+b*x)^p"} {
		if _, ok := tryIntegrateTrigLogPower(mustParseExpr(t, integrand), "x"); ok {
			t.Fatalf("%q: route claimed it", integrand)
		}
	}
}

// The complex-alpha F1 path agrees with the real path at a real alpha and with the series near the disk.
func TestAppellF1ComplexAlphaAgrees(t *testing.T) {
	for _, c := range []struct {
		al     float64
		be, bp float64
		X, Y   complex128
	}{{0.7, -0.35, 0.35, 0.8 + 0.3i, -0.8 - 0.3i}, {-0.6, 0.4, -0.2, 0.9 - 0.4i, 0.3 + 0.7i}, {1.3, 0.5, 0.5, -2.1 + 0.4i, 0.6 + 0.2i}} {
		a, ok1 := cmplxAppellF1Gamma1(c.al, c.be, c.bp, c.X, c.Y)
		b, ok2 := cmplxAppellF1Gamma1C(complex(c.al, 0), complex(c.be, 0), complex(c.bp, 0), c.X, c.Y)
		if !ok1 || !ok2 || cmplx.Abs(a-b) > 1e-12*(1+cmplx.Abs(a)) {
			t.Fatalf("real %v (%v) vs complex %v (%v)", a, ok1, b, ok2)
		}
	}
	for _, al := range []complex128{0.3 - 0.5i, -0.5i, -0.7 + 0.25i} {
		X, Y := complex(0.55, 0.1), complex(-0.52, 0.05)
		s, ok1 := appellF1G1SeriesC(al, -0.4, 0.4, X, Y)
		v, ok2 := cmplxAppellF1Gamma1C(al, -0.4, 0.4, X, Y)
		if !ok1 || !ok2 || cmplx.Abs(s-v) > 1e-12 {
			t.Fatalf("al=%v: series %v vs regime %v", al, s, v)
		}
	}
}
