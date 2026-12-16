package polynomial

import (
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Family K2: by parts onto log(c*x^n) with an inverse circular or hyperbolic call in the cofactor.
var lbitRows = []struct {
	in     string
	params []string
}{
	{"(d+e*x^2)*arcsin(a*x)^2*log(c*x^n)", []string{"a", "c", "d", "e", "n"}},
	{"(d+e*x^2)*arccos(a*x)^2*log(c*x^n)", []string{"a", "c", "d", "e", "n"}},
	{"(d+e*x^2)*asinh(a*x)^2*log(c*x^n)", []string{"a", "c", "d", "e", "n"}},
	{"(d+e*x^2)*acosh(a*x)^2*log(c*x^n)", []string{"a", "c", "d", "e", "n"}},
	// variations outside the corpus
	{"arcsin(a*x)^2*log(c*x^n)", []string{"a", "c", "n"}},
	{"x^2*arccos(a*x)^2*log(c*x^n)", []string{"a", "c", "n"}},
	{"asinh(a*x)^2*log(c*x^n)", []string{"a", "c", "n"}},
	// odd power times arctan: the tail term arctan(a*x)/x (Ti_2, bead g6enh) is non-elementary
	{"x*arctan(a*x)*log(c*x^n)", []string{"a", "c", "n"}},
	{"x^2*arcsin(a*x)^2*log(c*x^n)", []string{"a", "c", "n"}},
}

func TestLogPartsInverseTailEndToEnd(t *testing.T) {
	// arcsin (circular) and acosh (hyperbolic, radical product): the arccos/asinh rows are screened in the RUBI run.
	for _, r := range []int{0, 3} {
		r := lbitRows[r]
		got, err := IntegrateStringWithParams(r.in, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.in, err)
		}
		if !specialAnswerCertifies(r.in, got) {
			t.Errorf("%s: no certified special-function answer: %s", r.in, got)
		}
		if ok, why := lpRealAxisAccept(r.in, got, "x"); !ok {
			t.Errorf("%s: real axis: %s", r.in, why)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, "(11/10)*("+got+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", r.in)
		}
	}
}

func TestLogPartsInverseTailVariations(t *testing.T) {
	for _, r := range lbitRows[4:] {
		got, err := IntegrateStringWithParams(r.in, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.in, err)
		}
		if !specialAnswerCertifies(r.in, got) {
			t.Errorf("%s: no certified special-function answer: %s", r.in, got)
		}
	}
}

// The rewrite of the printed logarithmic forms back to asinh and acosh, and nothing else.
func TestLogPartsInverseTailLogToInverse(t *testing.T) {
	s := &sfbpEngine{variable: "x", params: []string{"a"}, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	cases := []struct{ in, want string }{
		{"log(x*a+sqrt(x^2*a^2+1))", "asinh(x*a)"},
		{"log(sqrt(x^2*a^2+1)+x*a)", "asinh(x*a)"},
		{"log(a*x+sqrt(a*x-1)*sqrt(a*x+1))", "acosh(a*x)"},
		{"log(x+sqrt(x^2+2))", "log(x+sqrt(x^2+2))"},
		{"log(x+sqrt(x^2-1))", "log(x+sqrt(x^2-1))"},
	}
	for _, c := range cases {
		parsed, errs := parser.Parse(c.in)
		if len(errs) > 0 {
			t.Fatalf("parse %s", c.in)
		}
		got := sfbpKey(lbptLogToInverse(parsed, "x", s))
		want, _ := parser.Parse(c.want)
		if got != sfbpKey(want) {
			t.Errorf("%s: got %s, want %s", c.in, got, c.want)
		}
	}
}
