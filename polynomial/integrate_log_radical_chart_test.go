package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Family K1 (RUBI 3.3 Logarithms): logarithms over one square root of a quadratic by the Euler chart.
var lqrRows = []struct {
	in     string
	params []string
}{
	{"(a+b*log(c*(d+e*x)^n))/sqrt(2+g*x^2)", []string{"a", "b", "c", "d", "e", "g", "n"}},
	{"(a+b*log(c*(d+e*x)^n))/sqrt(f+g*x^2)", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(a+b*log(c*(d+e*x)^n))/(sqrt(2-g*x)*sqrt(2+g*x))", []string{"a", "b", "c", "d", "e", "g", "n"}},
	{"(a+b*log(c*(d+e*x)^n))/(sqrt(f-g*x)*sqrt(f+g*x))", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(a+b*log(c*(d*(e+f*x)^p)^q))/(sqrt(g-h*x)*sqrt(g+h*x))", []string{"a", "b", "c", "d", "e", "f", "g", "h", "p", "q"}},
	// variations outside the corpus
	{"(a+b*log(d+e*x))/sqrt(f+g*x^2)", []string{"a", "b", "d", "e", "f", "g"}},
	{"log(d+e*x)/sqrt(f-g*x^2)", []string{"d", "e", "f", "g"}},
	{"(a+b*log(c*(d+e*x)^n))/sqrt(x^2+3*x+5)", []string{"a", "b", "c", "d", "e", "n"}},
	{"log(d+e*x)/sqrt(h*x^2+f*x+g)", []string{"d", "e", "f", "g", "h"}},
}

func lqrDirect(t *testing.T, in string, params []string) string {
	t.Helper()
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", in, errs)
	}
	got, ok := lqrRun(parsed, "x", params)
	if !ok {
		t.Fatalf("%s: chart declined", in)
	}
	return got
}

func TestLogRadicalChartCertifies(t *testing.T) {
	for _, r := range lqrRows {
		got := lqrDirect(t, r.in, r.params)
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, got, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", r.in, got, ver.Details)
		}
		if ok, why := lpRealAxisAccept(r.in, got, "x"); !ok {
			t.Errorf("%s: real axis: %s", r.in, why)
		}
		if defect, bad := radicalRelationDefect(got, "x", r.params); bad {
			t.Errorf("%s: radical relation defect: %s", r.in, defect)
		}
	}
}

func TestLogRadicalChartEndToEnd(t *testing.T) {
	for _, r := range []int{0, 3, 5} {
		in := lqrRows[r].in
		got, err := IntegrateStringWithParams(in, "x", lqrRows[r].params)
		if err != nil {
			t.Fatalf("%s: %v", in, err)
		}
		if !specialAnswerCertifies(in, got) {
			t.Errorf("%s: no certified special-function answer: %s", in, got)
		}
	}
}

// The derivative of the answer equals the integrand on the real line, for parameter sets of both signs.
func TestLogRadicalChartRealAxis(t *testing.T) {
	sets := []map[string]complex128{
		{"a": 1.3, "b": 0.7, "c": 1.9, "d": 0.6, "e": 1.1, "f": 2.4, "g": 1.4, "h": 0.9, "n": 2.5, "p": 1.2, "q": 0.8},
		{"a": -1.3, "b": 0.7, "c": 1.9, "d": -0.6, "e": 1.1, "f": 2.4, "g": -1.4, "h": -0.9, "n": 1.5, "p": -1.2, "q": 0.8},
		{"a": 1.3, "b": -0.7, "c": 2.2, "d": 0.6, "e": -1.1, "f": 3.2, "g": 1.4, "h": 0.9, "n": 3.0, "p": 2.0, "q": -1.5},
	}
	xs := []float64{-3.1, -1.6, -0.8, -0.35, 0.35, 0.8, 1.6, 3.1}
	for _, r := range lqrRows {
		got := lqrDirect(t, r.in, r.params)
		agreed := 0
		for _, set := range sets {
			for _, x := range xs {
				v, err := verifyByComplexADAtRealAxis(got, r.in, "x", set, []complex128{complex(x, 0)})
				if err != nil || v.checked == 0 {
					continue
				}
				if v.worst > 1e-6 {
					t.Errorf("%s at x=%v, set %v: derivative differs from the integrand (worst %.3g)\n  %s", r.in, x, set, v.worst, got)
				}
				agreed++
			}
		}
		if agreed < 6 {
			t.Errorf("%s: only %d real-axis samples were evaluable", r.in, agreed)
		}
	}
}

func TestLogRadicalChartTamperRefuted(t *testing.T) {
	for _, r := range lqrRows[:5] {
		got := lqrDirect(t, r.in, r.params)
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, "(11/10)*("+got+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", r.in)
		}
	}
}

// Outside the class the chart declines: a cubic radicand, two different radicals.
func TestLogRadicalChartDeclinesOutsideClass(t *testing.T) {
	for _, in := range []string{
		"log(d+e*x)/sqrt(1+x^3)",
		"log(d+e*x)/(sqrt(1+x^2)*sqrt(2+x^2))",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatalf("parse %s", in)
		}
		if got, ok := lqrRun(parsed, "x", []string{"d", "e"}); ok {
			t.Errorf("%s: chart answered outside its class: %s", in, got)
		}
	}
}

// A logarithm OF the radical is read in t as a logarithm of a rational function, so the chart may answer; whatever it
// returns is accepted only through the certificate, and a wrong answer is refuted.
func TestLogRadicalChartLogOfRadicalIsCertifiedOrRefuted(t *testing.T) {
	in := "log(d+e*x+sqrt(1+x^2))/sqrt(1+x^2)"
	parsed, _ := parser.Parse(in)
	got, ok := lqrRun(parsed, "x", []string{"d", "e"})
	if !ok {
		return
	}
	if ver := verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+got+")", "x"); ver.Certifies() {
		t.Errorf("tampered answer certified")
	}
}
