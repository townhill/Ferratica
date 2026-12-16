package polynomial

import (
	"testing"

	"ferratica/parser"
)

// sqrt and a positive power of the exact literal 0 are the constant 0 (cdExactZeroLiteral). RUBI 4.7.5
// lines 29, 36 and 43 write the degenerate member of sin(a+b*log(c*x^n))^p/x as b = sqrt(0); the correct
// answers log(x)*sin(a)^p read DIFFER because every sample was "sqrt at zero".
func TestRubiEquivalentSqrtOfLiteralZero(t *testing.T) {
	cases := []struct {
		integrand, result string
		want              bool
	}{
		{"sin(a+log(c*x^n)*sqrt(0))/x", "log(x)*sin(a)", true},
		{"sin(a+log(c*x^n)*sqrt(0))^2/x", "(4*tan((1/2)*a)^2)/(tan((1/2)*a)^4 + 2*tan((1/2)*a)^2 + 1)*log(x)", true},
		{"sin(a+log(c*x^n)*sqrt(0))^3/x", "(8*tan((1/2)*a)^3)/(tan((1/2)*a)^6 + 3*tan((1/2)*a)^4 + 3*tan((1/2)*a)^2 + 1)*log(x)", true},
		{"cos(a+log(c*x^n)*sqrt(2-2))/x", "log(x)*cos(a)", true},
		{"sin(a+log(c*x^n)*0^(1/2))/x", "log(x)*sin(a)", true},
		// Wrong answers stay wrong.
		{"sin(a+log(c*x^n)*sqrt(0))/x", "log(x)*cos(a)", false},
		{"sin(a+log(c*x^n)*sqrt(0))/x", "2*log(x)*sin(a)", false},
		{"sin(a+log(c*x^n)*sqrt(0))^2/x", "log(x)*sin(a)", false},
	}
	for _, c := range cases {
		if got := RubiResultEquivalent(c.integrand, "x", c.result, "\x00no-string-match"); got != c.want {
			t.Errorf("RubiResultEquivalent(%s, %s) = %v, want %v", c.integrand, c.result, got, c.want)
		}
	}
}

// Only an argument that is exactly 0 by rational arithmetic and has no symbol qualifies: a zero of u(x),
// a parameter expression that cancels, and a negative power stay undefined.
func TestCdEvalExactZeroLiteralScope(t *testing.T) {
	env := map[string]complex128{"x": 0, "a": 1.5}
	defined := []string{"sqrt(0)", "sqrt(2-2)", "0^(1/2)", "(1/2-2/4)^(3/2)", "sqrt(0)*x + 1"}
	undefined := []string{"sqrt(x)", "sqrt(x^2)", "sqrt(a-a)", "x^(1/2)", "0^(-1/2)", "(a-a)^(1/2)"}
	for _, s := range defined {
		e, errs := parser.Parse(s)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", s, errs)
		}
		if _, err := cdEval(e, "x", env); err != nil {
			t.Errorf("cdEval(%s) = error %v, want a value", s, err)
		}
	}
	for _, s := range undefined {
		e, errs := parser.Parse(s)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", s, errs)
		}
		if _, err := cdEval(e, "x", env); err == nil {
			t.Errorf("cdEval(%s) returned a value, want undefined", s)
		}
	}
	e, _ := parser.Parse("sqrt(0)*x + 1")
	if got, err := cdEval(e, "x", map[string]complex128{"x": 2}); err != nil || got.v != 1 || got.d != 0 {
		t.Errorf("cdEval(sqrt(0)*x+1) = %v, %v; want value 1, derivative 0", got, err)
	}
}
