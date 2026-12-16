package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

var tlCases = []struct {
	expr   string
	params []string
}{
	{"(a+b*log(c*x^n))^3*polylog(k,e*x^q)/x", []string{"a", "b", "c", "e", "k", "n", "q"}},
	{"(a+b*log(c*x^n))*polylog(k,e*x^q)/x", []string{"a", "b", "c", "e", "k", "n", "q"}},
	{"log(x)*polylog(n,a*x)/x", []string{"a", "n"}},
	{"log(x)^2*polylog(n,a*x)/x", []string{"a", "n"}},
	{"(a+b*log(c*x^n))*polylog(3,e*x)/x", []string{"a", "b", "c", "e", "n"}},
	{"q*polylog(-1+k,e*x^q)/(b*n*x*(a+b*log(c*x^n)))-polylog(k,e*x^q)/(x*(a+b*log(c*x^n))^2)", []string{"a", "b", "c", "e", "k", "n", "q"}},
	// Not in the corpus: a negative power of x inside the argument, a squared logarithm, an order shift.
	{"log(c*x^n)^2*polylog(k,e/x^3)/x", []string{"c", "e", "k", "n"}},
	{"(a+b*log(x))*(polylog(k,e*x)+polylog(k+1,e*x))/x", []string{"a", "b", "e", "k"}},
}

func TestTLadderCertified(t *testing.T) {
	for _, c := range tlCases {
		parsed, errs := parser.Parse(c.expr)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", c.expr, errs)
		}
		ans, ok := integrateTLadderRun(parsed, "x", c.params)
		if !ok {
			t.Errorf("%s: declined", c.expr)
			continue
		}
		if !verifyHypergeometricAnswerByComplexAD(c.expr, ans, "x").Certifies() {
			t.Errorf("%s: not certified: %s", c.expr, ans)
		}
		if good, why := lpRealAxisAccept(c.expr, ans, "x"); !good {
			t.Errorf("%s: real axis: %s", c.expr, why)
		}
	}
}

func TestTLadderEndToEnd(t *testing.T) {
	res, err := IntegrateStringWithParams("(a+b*log(c*x^n))^2*polylog(k,e*x^q)/x", "x", []string{"a", "b", "c", "e", "k", "n", "q"})
	if err != nil || !strings.Contains(res, "polylog") || !specialAnswerCertifies("(a+b*log(c*x^n))^2*polylog(k,e*x^q)/x", res) {
		t.Fatalf("got %q, %v", res, err)
	}
}

func TestTLadderTamperRefuted(t *testing.T) {
	expr := "(a+b*log(c*x^n))*polylog(k,e*x^q)/x"
	parsed, _ := parser.Parse(expr)
	ans, ok := integrateTLadderRun(parsed, "x", []string{"a", "b", "c", "e", "k", "n", "q"})
	if !ok {
		t.Fatal("declined")
	}
	tampered := "(11/10)*(" + ans + ")"
	if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
		t.Error("tampered answer certified")
	}
}

func TestTLadderDeclines(t *testing.T) {
	for _, expr := range []string{
		"polylog(k,e*x^q)/(x*(a+b*log(c*x^n)))", // never closes (unintegrated in RUBI)
		"(a+b*log(c*x^n))^p*polylog(k,e*x^q)/x", // symbolic power of the logarithm
		"log(x)*log(1+x)*polylog(2,x)/x",        // two logarithms of different growth
		"sin(x)*polylog(2,x)/x",                 // another call of x
	} {
		parsed, _ := parser.Parse(expr)
		if ans, ok := integrateTLadderRun(parsed, "x", []string{"a", "b", "c", "e", "k", "n", "p", "q"}); ok {
			t.Errorf("%s: expected decline, got %s", expr, ans)
		}
	}
}
