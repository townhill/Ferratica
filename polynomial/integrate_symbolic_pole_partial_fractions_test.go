package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-qxosg: R(x)*P^(k/2), deg(P) <= 2, with three or more poles that have parameters of their own. None of
// these rows finished before; each takes about a second at most. b09CheckAnswer differentiates the answer by AD and by
// differences and refuses its 11/10 multiple.
func TestSymbolicPolePartialFractionRows(t *testing.T) {
	for _, c := range []b09Case{
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*sqrt(b*x^2+a))", "a,b,c,d,e1,f,g,h"},
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*sqrt(x^2+1))", "c,d,e1,f,g,h"},
		{"sqrt(b*x^2+z1)/((c+d*x)*(e1+f*x)*(g+h*x))", "b,z1,c,d,e1,f,g,h"},
		// Variations: four poles, a double pole, the pole 0, k = 3 and k = -3, a linear radicand, an expanded denominator.
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*(p+q*x)*sqrt(a+b*x+k*x^2))", "a,b,k,c,d,e1,f,g,h,p,q"},
		{"1/((c+d*x)^2*(e1+f*x)*(g+h*x)*sqrt(x^2+1))", "c,d,e1,f,g,h"},
		{"1/(x*(c+d*x)*(e1+f*x)*sqrt(x^2+1))", "c,d,e1,f"},
		{"(a+b*x^2)^(3/2)/((c+d*x)*(e1+f*x)*(g+h*x))", "a,b,c,d,e1,f,g,h"},
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*(a+b*x^2)^(3/2))", "a,b,c,d,e1,f,g,h"},
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*sqrt(a+b*x))", "a,b,c,d,e1,f,g,h"},
		{"1/((c*e1+(c*f+d*e1)*x+d*f*x^2)*(g+h*x)*sqrt(x^2+1))", "c,d,e1,f,g,h"},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(c.integrand, "x", c.options())
			if err != nil {
				t.Fatal(err)
			}
			b09CheckAnswer(t, c, out, symbolicPoleMethod)
			if containsNamedSpecialFunction(out.Formatted) {
				t.Fatalf("an elementary integral became %s", out.Formatted)
			}
		})
	}
}

// Another integration variable, with a parameter named x.
func TestSymbolicPolePartialFractionOtherVariable(t *testing.T) {
	integrand := "1/((c+d*t)*(x+f*t)*(g+h*t)*sqrt(1-t^2))"
	out, ok := symbolicPolePartialFractionOutcome(integrand, "t", &IntegrateOptions{AllowHeuristics: true, Params: strings.Split("c,d,x,f,g,h", ",")}, nil)
	if !ok {
		t.Fatal("declined")
	}
	if !out.Certificate.Verified || !verifyHypergeometricAnswerByComplexAD(integrand, out.Formatted, "t").Certifies() {
		t.Fatalf("not certified: %s", out.Formatted)
	}
	if verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+out.Formatted+")", "t").Certifies() {
		t.Fatal("the check accepts a multiple of the answer")
	}
}

// The route leaves alone what finishes without it, and what is not of genus 0.
func TestSymbolicPolePartialFractionScope(t *testing.T) {
	for _, tc := range []struct{ integrand, params string }{
		{"1/((c+d*x)*(e1+f*x)*sqrt(b*x^2+a))", "a,b,c,d,e1,f"},               // two poles
		{"1/((d+e1*x)*(b*x+c*x^2)^(3/2))", "b,c,d,e1"},                       // the radicand's own factors do not count
		{"1/((d+e1*x)*(f+g*x)*(a+b*x+c*x^2)^(3/2))", "a,b,c,d,e1,f,g"},       // nor does the radicand
		{"1/((d+e1*x)^(3/2)*(b*x+c*x^2)^2)", "b,c,d,e1"},                     // {x}, {b,c}
		{"1/((c+d*x)*(c+2*d*x)*(c+3*d*x)*sqrt(x^2+1))", "c,d"},               // one set of parameters
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*sqrt(x^3+a))", "a,c,d,e1,f,g,h"},       // genus 1
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*(a+b*x^2)^(1/3))", "a,b,c,d,e1,f,g,h"}, // a cube root
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*sqrt(a+b*x)*sqrt(p+q*x))", "a,b,c,d,e1,f,g,h,p,q"},
		{"1/((c+d*x)*(e1+f*x)*(g+h*x))", "c,d,e1,f,g,h"},
	} {
		opts := &IntegrateOptions{AllowHeuristics: true, Params: strings.Split(tc.params, ",")}
		if out, ok := symbolicPolePartialFractionOutcome(tc.integrand, "x", opts, nil); ok {
			t.Errorf("%s is out of scope, got %s", tc.integrand, out.Formatted)
		}
	}
	noHeuristics := &IntegrateOptions{Params: []string{"c", "d", "e1", "f", "g", "h"}}
	if _, ok := symbolicPolePartialFractionOutcome("1/((c+d*x)*(e1+f*x)*(g+h*x)*sqrt(x^2+1))", "x", noHeuristics, nil); ok {
		t.Error("the route must not run without AllowHeuristics: its acceptance is the complex AD check")
	}
}
