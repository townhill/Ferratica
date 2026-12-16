package polynomial

import (
	"math/cmplx"
	"strconv"
	"testing"
)

// RUBI batch 14 (Ferratica-3pgle): multiple-angle radicals through the odd-parity chain
// (de Moivre reduction, the k*p split and the squarefree radicand split of the tangent chart), the
// multiple-angle trig quotient route, and the rotated-amplitude route for (b*cos+c*sin+K)^p with
// K^2 = b^2 + c^2. Every answer is checked against the ORIGINAL integrand with a 101/100 control.

func batch14CheckRow(t *testing.T, integrand string, params []string) {
	t.Helper()
	outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{
		Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true,
		DisplayMode: AlgebraicLogDisplayExplicit,
	})
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr(%q): %v", integrand, err)
	}
	answer := outcome.Formatted
	if outcome.Status != IntegrationStatusSuccess || isNonElementaryOutputString(answer) {
		t.Fatalf("%q: status %s, answer %q", integrand, outcome.Status, answer)
	}
	if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got != renderedMatch {
		if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
			t.Fatalf("%q: numeric verdict %v, complex AD %+v\nanswer: %s", integrand, got, v, answer)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
			t.Fatalf("%q: negative control certified", integrand)
		}
		return
	}
	if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+answer+")", "x") == renderedMatch {
		t.Fatalf("%q: negative control matched", integrand)
	}
}

func TestTrigMultipleAngleRadicalRows(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		// 4.7.1: sin(2 theta)^(m/2) next to sin(theta), cos(theta), csc(theta)
		{"sin(a+b*x)*sin(2*a+2*b*x)^(1/2)", []string{"a", "b"}},
		{"cos(a+b*x)/sin(2*a+2*b*x)^(1/2)", []string{"a", "b"}},
		{"csc(a+b*x)*sin(2*a+2*b*x)^(3/2)", []string{"a", "b"}},
		{"sin(a+b*x)^3/sin(2*a+2*b*x)^(3/2)", []string{"a", "b"}},
		// 4.7.7: c*tan(theta)*tan(2*theta) = 2*c*u^2/(1-u^2), squarefree split to sqrt(2*c*(1-u^2))
		{"cos(2*(a+b*x))*sqrt(c*tan(a+b*x)*tan(2*(a+b*x)))", []string{"a", "b", "c"}},
		{"1/sqrt(c*tan(a+b*x)*tan(2*(a+b*x)))", []string{"a", "b", "c"}},
		{"sec(2*(a+b*x))^3/sqrt(c*tan(a+b*x)*tan(2*(a+b*x)))", []string{"a", "b", "c"}},
		// variations: numeric argument and coefficient
		{"cos(x)^3*sqrt(sin(2*x))", nil},
		{"sin(x)*cos(2*x)*sqrt(1+sin(x)^2)", nil},
		{"sqrt(3*tan(2*x+1)*tan(4*x+2))", nil},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) { batch14CheckRow(t, row.integrand, row.params) })
	}
}

func TestTrigMultipleAngleQuotientRows(t *testing.T) {
	for _, integrand := range []string{
		"cot(5*x)*sin(x)", "sec(4*x)*sin(x)", "csc(5*x)*sin(x)", "cos(x)*cot(5*x)", "cos(x)*sec(5*x)",
		"cos(x)*csc(3*x)", "tan(3*x)*cos(x)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { batch14CheckRow(t, integrand, nil) })
	}
	// Not this route's: no denominator, a radical, or x outside the trig arguments.
	// ... nor doubled angles, which the exact core integrates with its own certificate.
	for _, integrand := range []string{"sin(5*x)*sin(x)", "sqrt(cot(5*x))*sin(x)", "x*cot(5*x)*sin(x)", "tan(x)/(1+tan(x/2))"} {
		parsed := mustParseExpr(t, integrand)
		if _, ok := tryIntegrateMultipleAngleTrigQuotient(parsed, "x"); ok {
			t.Fatalf("%q: multiple-angle quotient route claimed it", integrand)
		}
	}
}

func TestTrigDeMoivre(t *testing.T) {
	phi := mustParseExpr(t, "a+b*x")
	for m := -5; m <= 5; m++ {
		if m == 0 {
			continue
		}
		for _, sine := range []bool{true, false} {
			name := "cos"
			if sine {
				name = "sin"
			}
			got := trigDeMoivre(phi, m, sine)
			want := mustParseExpr(t, name+"("+strconv.Itoa(m)+"*(a+b*x))")
			for _, x := range []complex128{complex(0.3, 0.2), complex(-0.7, 0.4)} {
				env := map[string]complex128{"x": x, "a": 0.4, "b": 1.3}
				g, err1 := cdEval(got, "x", env)
				w, err2 := cdEval(want, "x", env)
				if err1 != nil || err2 != nil || cmplx.Abs(g.v-w.v) > 1e-12*(1+cmplx.Abs(w.v)) {
					t.Fatalf("de Moivre %s(%d phi): %v vs %v (%v %v)", name, m, g.v, w.v, err1, err2)
				}
			}
		}
	}
}

func TestRotatedAmplitudePowerRows(t *testing.T) {
	rows := []string{
		"sqrt(b*cos(d+e*x)+c*sin(d+e*x)+sqrt(b^2+c^2))",
		"1/sqrt(b*cos(d+e*x)+c*sin(d+e*x)-sqrt(b^2+c^2))",
		"(b*cos(d+e*x)+c*sin(d+e*x)+sqrt(b^2+c^2))^(5/2)",
		"1/(b*cos(d+e*x)+c*sin(d+e*x)-sqrt(b^2+c^2))^(3/2)",
		"1/(b*cos(d+e*x)+c*sin(d+e*x)+sqrt(b^2+c^2))",
		"1/(b*cos(d+e*x)+c*sin(d+e*x)+sqrt(b^2+c^2))^3",
		// variations: numeric 3-4-5, K a negative number, a constant factor
		"sqrt(3*cos(x)+4*sin(x)+5)",
		"-2/(3*cos(2*x+1)-4*sin(2*x+1)-5)^(3/2)",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed := mustParseExpr(t, integrand)
			answer, ok := tryIntegrateRotatedAmplitudePower(parsed, "x")
			if !ok {
				t.Fatalf("route declined %q", integrand)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify %q: %+v", answer, v)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control certified")
			}
		})
	}
	// K^2 != b^2 + c^2 is not this route's.
	for _, integrand := range []string{"sqrt(b*cos(x)+c*sin(x)+b)", "sqrt(3*cos(x)+4*sin(x)+6)"} {
		if _, ok := tryIntegrateRotatedAmplitudePower(mustParseExpr(t, integrand), "x"); ok {
			t.Fatalf("%q: route claimed a non-degenerate amplitude", integrand)
		}
	}
}

// Imaginary-logarithm answers that the symbolic verifier and the real check cannot decide are
// decided by the complex sweep (RubiResultEquivalent, costly-radical branch).
func TestRubiResultEquivalentImaginaryLogRows(t *testing.T) {
	for _, integrand := range []string{"sec(a+2*log(c*x^(1/2*i)))^3", "x*csc(a+2*log(c*x^i))^3"} {
		got, err := IntegrateStringWithParams(integrand, "x", []string{"a", "c"})
		if err != nil || isNonElementaryOutputString(got) {
			t.Fatalf("%q: %v %q", integrand, err, got)
		}
		if !RubiResultEquivalent(integrand, "x", got, "0") {
			t.Fatalf("%q: certified answer compared unequal: %s", integrand, got)
		}
		if RubiResultEquivalent(integrand, "x", "(101/100)*("+got+")", "0") {
			t.Fatalf("%q: scaled answer compared equal", integrand)
		}
	}
}

// Trig radicals whose product is a perfect square up to cos^2 (post-failure collapse) and trig sums
// distributed before linearization.
func TestTrigRadicalSquareCollapseRows(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		{"sqrt(a-a*sin(e+f*x))*sqrt(c+c*sin(e+f*x))/x", []string{"a", "c", "e", "f"}},
		{"(c+c*sin(e+f*x))^(3/2)*sqrt(a-a*sin(e+f*x))/x^2", []string{"a", "c", "e", "f"}},
		{"(a+b*sin(d+e*x))*sqrt(b^2+2*a*b*sin(d+e*x)+a^2*sin(d+e*x)^2)", []string{"a", "b", "d", "e"}},
		{"(a+b*sin(d+e*x))/(b^2+2*a*b*sin(d+e*x)+a^2*sin(d+e*x)^2)^(3/2)", []string{"a", "b", "d", "e"}},
		// variations: cos instead of sin, numeric coefficients
		{"sqrt(2+2*cos(3*x))*sqrt(5-5*cos(3*x))/x", nil},
		{"(1+sin(e+f*x))*cos(e+f*x)/x^2", []string{"e", "f"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) { batch14CheckRow(t, row.integrand, row.params) })
	}
	// A product that is not a square up to cos^2 is not collapsed.
	for _, integrand := range []string{"sqrt(1+sin(x))*sqrt(2+sin(x))/x", "sqrt(a+b*sin(x))/x"} {
		if _, _, ok := trigRadicalSquareCollapse(mustParseExpr(t, integrand), "x", []string{"a", "b"}); ok {
			t.Fatalf("%q: collapsed a non-square radicand product", integrand)
		}
	}
}

// A constant phase r*pi (denominator 1, 2, 3, 4, 6) between commensurate arguments is expanded by the
// addition formulas with exact sin/cos values; other phases are not admitted.
func TestTrigMultipleAnglePhaseRows(t *testing.T) {
	for _, integrand := range []string{"cos(1/2*x)^2*tan(1/4*pi+1/2*x)", "sin(x)*cot(x+pi/3)"} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { batch14CheckRow(t, integrand, nil) })
	}
	for _, c := range []struct {
		delta string
		ok    bool
		r     string
	}{{"pi/4", true, "1/4"}, {"-2*pi/3", true, "-2/3"}, {"pi/5", false, ""}, {"1", false, ""}, {"a", false, ""}} {
		r, ok := trigRationalPiMultiple(mustParseExpr(t, c.delta), []string{"a"})
		if ok != c.ok || (ok && r.RatString() != c.r) {
			t.Fatalf("trigRationalPiMultiple(%s) = %v, %v; want %v, %s", c.delta, r, ok, c.ok, c.r)
		}
	}
}
