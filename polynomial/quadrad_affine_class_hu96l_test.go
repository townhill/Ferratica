package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// CLASS A of the batch-20 affine-shift route is "image terms C s^m (A + B s^n)^p". Without the test of the
// image it claimed every integrand with an affine base under a power (Ferratica-hu96l).
func TestQuadradAffineImageRequiresBinomialRadicalsHu96l(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want bool
	}{
		{"1/sqrt(a+b*(c+d*x)^4)", true},
		{"x/sqrt(a+b*(c+d*x)^4)", true},
		{"x^2*(a+b*(c+d*x)^3)^(1/3)", true},
		// The shifted radicand is a trinomial in s.
		{"(d+h*x)^m*(f+g*x)*sqrt(a+b*x+c*x^2)", false},
		{"(d+h*x)^m/((f+g*x)*sqrt(a+b*x+c*x^2))", false},
		{"(d+h*x)^(1/3)*(a+b*x+c*x^2)^p", false},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", tc.expr, errs)
		}
		if _, got := quadradAffineImage(parsed, "x", extractSymbolicParams(parsed, "x")); got != tc.want {
			t.Fatalf("%s: quadradAffineImage ok = %v, want %v", tc.expr, got, tc.want)
		}
	}
}

// RUBI 1.2.1.4 rows 945, 948 answer with Appell F1 again, and row 947 (RUBI: unintegrable) declines
// within the bound instead of running past ten minutes.
func TestLinearPowerTimesLinearTimesSqrtQuadraticRowsHu96l(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f", "g", "m"}
	run := func(expr string) (string, bool) {
		done := make(chan string, 1)
		go func() {
			got, _ := IntegrateStringWithParams(expr, "x", params)
			done <- got
		}()
		select {
		case got := <-done:
			return got, true
		case <-time.After(loadbudget.Scale(120 * time.Second)):
			return "", false
		}
	}
	for _, tc := range []struct{ expr, rubi string }{
		{"(d+e*x)^m*(f+g*x)*sqrt(a+b*x+c*x^2)", "(e*f-d*g)*(d+e*x)^(1+m)*AppellF1(1+m,-1/2,-1/2,2+m,2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))),2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))*sqrt(a+b*x+c*x^2)/(e^2*(1+m)*sqrt(1-2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))))*sqrt(1-2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c)))))+g*(d+e*x)^(2+m)*AppellF1(2+m,-1/2,-1/2,3+m,2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))),2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))*sqrt(a+b*x+c*x^2)/(e^2*(2+m)*sqrt(1-2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))))*sqrt(1-2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c)))))"},
		{"(d+e*x)^m*(f+g*x)^2/sqrt(a+b*x+c*x^2)", "g^2*(d+e*x)^(1+m)*sqrt(a+b*x+c*x^2)/(c*e*(2+m))+(e*(b*d-a*e)*g^2*(1+m)+c*(d^2*g^2+e^2*f^2*(2+m)-2*d*e*f*g*(2+m)))*(d+e*x)^(1+m)*AppellF1(1+m,1/2,1/2,2+m,2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))),2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))*sqrt(1-2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))))*sqrt(1-2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))/(c*e^3*(1+m)*(2+m)*sqrt(a+b*x+c*x^2))-1/2*g*(b*e*g*(3+2*m)+c*(2*d*g-4*e*f*(2+m)))*(d+e*x)^(2+m)*AppellF1(2+m,1/2,1/2,3+m,2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))),2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))*sqrt(1-2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))))*sqrt(1-2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))/(c*e^3*(2+m)^2*sqrt(a+b*x+c*x^2))"},
	} {
		got, finished := run(tc.expr)
		if !finished {
			t.Fatalf("%s: no answer within the bound", tc.expr)
		}
		if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
			t.Fatalf("%s: expected an AppellF1 answer, got %q", tc.expr, got)
		}
		if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
			t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
		}
	}
	if _, finished := run("(d+e*x)^m*sqrt(a+b*x+c*x^2)/(f+g*x)"); !finished {
		t.Fatalf("row 947: no decision within the bound")
	}
}
