package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Family K3: a logarithm with several letters split into one-letter logarithms plus a constant of the field.
var lsRows = []struct {
	in     string
	params []string
}{
	{"log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)^2/(a+b*x)", []string{"a", "b", "c", "d", "e", "f", "p", "q", "r"}},
	{"log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)^2/(g+h*x)", []string{"a", "b", "c", "d", "e", "f", "g", "h", "p", "q", "r"}},
	// variations outside the corpus
	{"log(f*(a+b*x)^p*(c+d*x)^q)^2/(c+d*x)", []string{"a", "b", "c", "d", "f", "p", "q"}},
	{"log((a+b*x)*(c+d*x))^2/(g+h*x)", []string{"a", "b", "c", "d", "g", "h"}},
	{"(m+log(f*(a+b*x)^p*(c+d*x)^q))*log(g*(a+b*x)^n)/(c+d*x)", []string{"a", "b", "c", "d", "f", "g", "m", "n", "p", "q"}},
}

func lsDirect(t *testing.T, in string, params []string) string {
	t.Helper()
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", in, errs)
	}
	got, ok := lsRun(parsed, "x", params)
	if !ok {
		t.Fatalf("%s: letter split declined", in)
	}
	return got
}

func TestLogLetterSplitCertifies(t *testing.T) {
	for _, r := range lsRows {
		got := lsDirect(t, r.in, r.params)
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, got, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", r.in, got, ver.Details)
		}
		if ok, why := lpRealAxisAccept(r.in, got, "x"); !ok {
			t.Errorf("%s: real axis: %s", r.in, why)
		}
		if defect, bad := radicalRelationDefect(got, "x", r.params); bad {
			t.Errorf("%s: radical relation defect: %s", r.in, defect)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, "(11/10)*("+got+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", r.in)
		}
	}
}

// The derivative of the answer equals the integrand on the real line, for parameter sets of both signs and samples on
// both sides of every singularity (the letters and the pole).
func TestLogLetterSplitRealAxis(t *testing.T) {
	sets := []map[string]complex128{
		{"a": 1.3, "b": 0.7, "c": 1.9, "d": 0.6, "e": 1.1, "f": 0.8, "g": 1.4, "h": 0.9, "m": 0.5, "n": 2.5, "p": 1.2, "q": 0.8, "r": 1.5},
		{"a": -1.3, "b": 0.7, "c": 1.9, "d": -0.6, "e": 1.1, "f": 0.8, "g": 1.4, "h": -0.9, "m": -0.5, "n": 1.5, "p": -1.2, "q": 0.8, "r": 2.0},
		{"a": 1.3, "b": -0.7, "c": 2.2, "d": 0.6, "e": 1.7, "f": 1.3, "g": -1.4, "h": 0.9, "m": 1.5, "n": 3.0, "p": 2.0, "q": -1.5, "r": -1.0},
	}
	xs := []float64{-3.1, -1.6, -0.8, -0.35, 0.35, 0.8, 1.6, 3.1, 5.3}
	for _, r := range lsRows {
		got := lsDirect(t, r.in, r.params)
		agreed := 0
		for _, set := range sets {
			for _, x := range xs {
				v, err := verifyByComplexADAtRealAxis(got, r.in, "x", set, []complex128{complex(x, 0)})
				if err != nil || v.checked == 0 {
					continue
				}
				if v.worst > 1e-6 {
					t.Errorf("%s at x=%v, set %v: derivative differs from the integrand (worst %.3g)", r.in, x, set, v.worst)
				}
				agreed++
			}
		}
		if agreed < 6 {
			t.Errorf("%s: only %d real-axis samples were evaluable", r.in, agreed)
		}
	}
}

// Outside the class the split declines: no logarithm with two letters, or letters the engine cannot read.
func TestLogLetterSplitDeclinesOutsideClass(t *testing.T) {
	for _, in := range []string{
		"log(a+b*x)^2/(c+d*x)",
		"log(x+sin(x))^2/x",
	} {
		parsed, _ := parser.Parse(in)
		if got, ok := lsRun(parsed, "x", []string{"a", "b", "c", "d"}); ok {
			t.Errorf("%s: split answered outside its class: %s", in, got)
		}
	}
}
