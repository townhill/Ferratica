package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestLogPolylogScaledSymbolicPowers(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f", "g", "k", "m", "n"}
	for _, expr := range []string{
		"(g*x)^(-1+2*m)*(a+b*log(c*x^n))*log(d*(e+f*x^m)^k)",
		"(g*x)^(-1-m)*(a+b*log(c*x^n))*log(d*(e+f*x^m)^k)",
		"x^(-1+m)*(a+b*log(c*x^n))*log(d*(e+f*x^m)^k)", // no scale factor
		"(g*x)^(-1+m)*log(d*(e+f*x^m)^k)",              // not in the corpus
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		ans, ok := integrateLogPolylogRun(parsed, "x", params)
		if !ok {
			t.Errorf("%s: declined", expr)
			continue
		}
		if !verifyHypergeometricAnswerByComplexAD(expr, ans, "x").Certifies() {
			t.Errorf("%s: not certified: %s", expr, ans)
			continue
		}
		if good, why := lpRealAxisAccept(expr, ans, "x"); !good {
			t.Errorf("%s: real axis: %s", expr, why)
		}
		if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+ans+")", "x").Certifies() {
			t.Errorf("%s: tampered answer certified", expr)
		}
	}
}

func TestLogPolylogMergeXPowers(t *testing.T) {
	parsed, _ := parser.Parse("x*x^(-1+m)*log(x)+x^2/x^m")
	s := &sfbpEngine{variable: "x", params: []string{"m"}, inner: sfbpMaxInner}
	got := sfbpKey(lpMergeXPowers(parsed, "x", s))
	if !strings.Contains(got, "x^m") || !strings.Contains(got, "x^(-m + 2)") || strings.Contains(got, "x*x") {
		t.Errorf("merged to %q", got)
	}
}
