package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

// The derivative-divides unit pre-screen (Ferratica-sb2wq) is one-sided: it may only report
// that kappa^2 varies, never that it is constant. A locally constant unit must pass through to the
// exact zero test, and a varying factor must be caught without it.
func TestDerivativeDividesUnitPrescreenIsOneSided(t *testing.T) {
	for _, tc := range []struct {
		kappaSquared string
		varies       bool
	}{
		// Locally constant units: kappa^2 is x-free in the field.
		{"(sqrt(a-c^2*x^2)/sqrt(d-c^2*d*x^2/a))^2", false},
		{"(sqrt(x)*sqrt(x+1)/sqrt(x^2+x))^2", false},
		{"(exp(log(x)/2)/sqrt(x))^2", false},
		{"((1+x)^(1/2)*(1-x)^(1/2)/sqrt(1-x^2))^2", false},
		// Varying factors.
		{"(sqrt(1+x^2))^2", true},
		{"(sqrt(d+e*x^2)/x)^2", true},
		{"(exp(c*x)*sqrt(a+x))^2", true},
		// Scale: the screen reads the logarithmic derivative D(kappa^2)/kappa^2, so a unit that is
		// tiny or huge at the sample points is judged like one of size 1 (Ferratica-c6zc8).
		{"(sqrt(1+x^2)/10^9)^2", true},
		{"(10^9*sqrt(1+x^2))^2", true},
		{"(exp(-20)*sqrt(d+e*x^2)/x)^2", true},
		{"((sqrt(a-c^2*x^2)/sqrt(d-c^2*d*x^2/a))/10^9)^2", false},
		{"(10^9*sqrt(x)*sqrt(x+1)/sqrt(x^2+x))^2", false},
		{"(exp(-20)*(1+x)^(1/2)*(1-x)^(1/2)/sqrt(1-x^2))^2", false},
	} {
		parsed, errs := parser.Parse(tc.kappaSquared)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", tc.kappaSquared, errs)
		}
		if got := ddUnitSquareVaries(parsed, "x"); got != tc.varies {
			t.Errorf("ddUnitSquareVaries(%s) = %v, want %v", tc.kappaSquared, got, tc.varies)
		}
	}
}

// The unit the screen must let through still yields its image (Ferratica-egnyy): for
// g = arctan(c*x/sqrt(a-c^2*x^2)), g' = c/sqrt(a-c^2*x^2), so f = c*g/sqrt(d-c^2*d*x^2/a) = g*g'*kappa
// with kappa = sqrt(a-c^2*x^2)/sqrt(d-c^2*d*x^2/a), whose square is a/d.
func TestDerivativeDividesUnitPrescreenKeepsLocallyConstantUnit(t *testing.T) {
	f, errs := parser.Parse("c*arctan(c*x/sqrt(a-c^2*x^2))/sqrt(d-c^2*d*x^2/a)")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	g, errs := parser.Parse("arctan(c*x/sqrt(a-c^2*x^2))")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	h, unit, ok := derivativeDividesImageWithUnit(f, g, "x", "u", "K")
	if !ok || h == nil || unit == nil {
		t.Fatalf("expected an image with a locally constant unit, got h=%v unit=%v ok=%v", h, unit, ok)
	}
}

// The unit that hung RUBI 6.1.1 row 115 (Ferratica-c6zc8). Inside the hyperbolic-radical-
// collapse image of 1/((c+d*x)*(a+i*a*sinh(e+f*x))^2), the derivative-divides route tried g = the
// whole denominator, so f = 1/g left kappa = 1/(g*g') as its unit. kappa^2 is about 1e-8 at every
// sample point and D(kappa^2) about ten times that, so the absolute screen |D| > 1e-2*(1+|kappa^2|)
// never fired, and the exact zero test ran on a 1.9 MB derivative: 40 of the row's 48 s, 60 GB
// allocated, and 11 minutes under the RUBI harness's load. The logarithmic derivative sees it at once.
func TestDerivativeDividesUnitPrescreenCatchesTinyValuedUnitHang115(t *testing.T) {
	const kappa = `(c + d*x)^(-1)*((a + i*a*0)*(cosh((ee + f*x)/2) + i*sinh((ee + f*x)/2))^2)^(-2)*exp(4*(1/2*ee + 1/2*x*f))*(((2*exp(8*(1/2*ee + 1/2*x*f)) - 4*exp(6*(1/2*ee + 1/2*x*f)) + 4*exp(2*(1/2*ee + 1/2*x*f)) - 2)*i^4 + (8*exp(8*(1/2*ee + 1/2*x*f)) - 8*exp(6*(1/2*ee + 1/2*x*f)) - 8*exp(2*(1/2*ee + 1/2*x*f)) + 8)*i^3 + (12*exp(8*(1/2*ee + 1/2*x*f)) - 12)*i^2 + (8*exp(8*(1/2*ee + 1/2*x*f)) + 8*exp(6*(1/2*ee + 1/2*x*f)) + 8*exp(2*(1/2*ee + 1/2*x*f)) + 8)*i + 2*exp(8*(1/2*ee + 1/2*x*f)) + 4*exp(6*(1/2*ee + 1/2*x*f)) - 4*exp(2*(1/2*ee + 1/2*x*f)) - 2)*f*c + (((2*x*exp(8*(1/2*ee + 1/2*x*f)) - 4*x*exp(6*(1/2*ee + 1/2*x*f)) + 4*x*exp(2*(1/2*ee + 1/2*x*f)) - 2*x)*i^4 + (8*x*exp(8*(1/2*ee + 1/2*x*f)) - 8*x*exp(6*(1/2*ee + 1/2*x*f)) - 8*x*exp(2*(1/2*ee + 1/2*x*f)) + 8*x)*i^3 + (12*x*exp(8*(1/2*ee + 1/2*x*f)) - 12*x)*i^2 + (8*x*exp(8*(1/2*ee + 1/2*x*f)) + 8*x*exp(6*(1/2*ee + 1/2*x*f)) + 8*x*exp(2*(1/2*ee + 1/2*x*f)) + 8*x)*i + 2*x*exp(8*(1/2*ee + 1/2*x*f)) + 4*x*exp(6*(1/2*ee + 1/2*x*f)) - 4*x*exp(2*(1/2*ee + 1/2*x*f)) - 2*x)*f + (exp(8*(1/2*ee + 1/2*x*f)) - 4*exp(6*(1/2*ee + 1/2*x*f)) + 6*exp(4*(1/2*ee + 1/2*x*f)) - 4*exp(2*(1/2*ee + 1/2*x*f)) + 1)*i^4 + (4*exp(8*(1/2*ee + 1/2*x*f)) - 8*exp(6*(1/2*ee + 1/2*x*f)) + 8*exp(2*(1/2*ee + 1/2*x*f)) - 4)*i^3 + (6*exp(8*(1/2*ee + 1/2*x*f)) - 12*exp(4*(1/2*ee + 1/2*x*f)) + 6)*i^2 + (4*exp(8*(1/2*ee + 1/2*x*f)) + 8*exp(6*(1/2*ee + 1/2*x*f)) - 8*exp(2*(1/2*ee + 1/2*x*f)) - 4)*i + exp(8*(1/2*ee + 1/2*x*f)) + 4*exp(6*(1/2*ee + 1/2*x*f)) + 6*exp(4*(1/2*ee + 1/2*x*f)) + 4*exp(2*(1/2*ee + 1/2*x*f)) + 1)*d)^(-1)`
	parsed, errs := parser.Parse("(" + kappa + ")^2")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	start := time.Now()
	if !ddUnitSquareVaries(parsed, "x") {
		t.Fatalf("the prescreen must report that kappa^2 varies")
	}
	if elapsed := time.Since(start); elapsed > 2*time.Second {
		t.Fatalf("prescreen took %v; it must stay a cheap numeric check", elapsed)
	}
}

// The factor-matching screen (Ferratica-vgrrm) is one-sided: it may only report two factor
// texts as different. Two spellings of one field element, including spellings whose principal values
// differ by a locally constant unit, must pass through to the exact zero test.
func TestDerivativeDividesDistinctPrescreenIsOneSided(t *testing.T) {
	for _, tc := range []struct {
		a, b     string
		distinct bool
	}{
		// One field element in two spellings.
		{"b/(b*x + a)", "b/(a + b*x)", false},
		{"sqrt(x)*sqrt(x+1)", "sqrt(x^2+x)", false},
		{"(1+x)^(1/2)*(1-x)^(1/2)", "sqrt(1-x^2)", false},
		{"exp(x*log(2))", "2^x", false},
		{"sqrt(a-c^2*x^2)/sqrt(d-c^2*d*x^2/a)", "sqrt(a/d)", false},
		{"(a+b*x)^(5/2)", "(a+b*x)^2*sqrt(a+b*x)", false},
		{"(x^2-1)/(x-1)", "x+1", false},
		// Different factors.
		{"x", "x+1", true},
		{"sqrt(1+x^2)", "x", true},
		{"a*x", "b*x", true},
		{"(a+b*x)^(5/2)", "(a+b*x)^(3/2)", true},
		{"log(a+b*x)", "a+b*x", true},
		// Scale: the gap is relative, so a tiny or a huge pair is judged like one of size 1.
		{"x/10^9", "(x+1)/10^9", true},
		{"10^9*sqrt(x)*sqrt(x+1)", "10^9*sqrt(x^2+x)", false},
		// The reported shape: a factor of the six-parameter Mobius image against a small one.
		{"(a*d*e + ((c*d^2 + a*e^2)*(d - f*x^2))/(g*x^2 - e) + c*d*e*((d - f*x^2)/(g*x^2 - e))^2)^(5/2)", "g*x^2 - e", true},
		// Nothing to evaluate: left to the exact test.
		{"x +", "x", false},
	} {
		if got := ddClearlyDistinct(tc.a, tc.b, "x"); got != tc.distinct {
			t.Errorf("ddClearlyDistinct(%s, %s) = %v, want %v", tc.a, tc.b, got, tc.distinct)
		}
	}
}

// ddSameExpr answers as the exact zero test alone did: the screen only removes work on pairs the
// exact test would have rejected.
func TestDerivativeDividesSameExprAgreesWithExactTest(t *testing.T) {
	for _, tc := range []struct{ a, b string }{
		{"b/(b*x + a)", "b/(a + b*x)"},
		{"sqrt(x)*sqrt(x+1)", "sqrt(x^2+x)"},
		{"(a+b*x)^(5/2)", "(a+b*x)^2*sqrt(a+b*x)"},
		{"(x^2-1)/(x-1)", "x+1"},
		{"x", "x+1"},
		{"sqrt(1+x^2)", "x"},
		{"a*x", "b*x"},
		{"(a+b*x)^(5/2)", "(a+b*x)^(3/2)"},
	} {
		want := radicalStringIsZero("(" + tc.a + ")-(" + tc.b + ")")
		if got := ddSameExpr(tc.a, tc.b, "x"); got != want {
			t.Errorf("ddSameExpr(%s, %s) = %v, exact zero test says %v", tc.a, tc.b, got, want)
		}
	}
}
