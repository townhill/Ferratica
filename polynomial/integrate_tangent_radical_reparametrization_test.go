package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Elementary integrals of radicals of a tangent with the variable outside the tangent. The derivatives of
// x*sqrt(tan(x)+5) and x^2*sqrt(tan(x)+5) need X = arctan(t(u)) pushed forward to x itself: written as
// arctan(tan(x)) it is off by a multiple of π that multiplies sqrt(tan(x)+5), and the refuter withheld the
// answer (at x = -1.7 + 0.1i). (1+tan(x)^2)*x/sqrt(tan(x)+5) timed out before.
func TestTangentRadicalsAreIntegrated(t *testing.T) {
	derivative := func(t *testing.T, F string) string {
		f, err := DifferentiateString(F, "x")
		if err != nil {
			t.Fatal(err)
		}
		return f
	}
	for _, c := range []struct {
		name string
		f    func(*testing.T) string
	}{
		{"D x*sqrt(tan(x)+5)", func(t *testing.T) string { return derivative(t, "x*sqrt(tan(x)+5)") }},
		{"D x^2*sqrt(tan(x)+5)", func(t *testing.T) string { return derivative(t, "x^2*sqrt(tan(x)+5)") }},
		{"D x*(tan(x)+2)^(1/3)", func(t *testing.T) string { return derivative(t, "x*(tan(x)+2)^(1/3)") }},
		{"D x*log(1+sqrt(tan(x)+5))", func(t *testing.T) string { return derivative(t, "x*log(1+sqrt(tan(x)+5))") }},
		{"(1+tan(x)^2)*x/sqrt(tan(x)+5)", func(*testing.T) string { return "(1+tan(x)^2)*x/sqrt(tan(x)+5)" }},
		// Square roots of radicands quadratic in the tangent, by Euler's substitution: u = tan(x) + sqrt(Q) when
		// the leading coefficient is a square, u = (sqrt(Q) - g)/(tan(x) - p) at a rational point (p, g).
		{"D x*sqrt(tan(x)^2+3)", func(t *testing.T) string { return derivative(t, "x*sqrt(tan(x)^2+3)") }},
		{"D x*sqrt(2*tan(x)^2+1)", func(t *testing.T) string { return derivative(t, "x*sqrt(2*tan(x)^2+1)") }},
		{"D x*sqrt(3*tan(x)^2+2*tan(x)+1)", func(t *testing.T) string { return derivative(t, "x*sqrt(3*tan(x)^2+2*tan(x)+1)") }},
		{"D x^2/sqrt(tan(x)^2+2*tan(x)+5)", func(t *testing.T) string { return derivative(t, "x^2/sqrt(tan(x)^2+2*tan(x)+5)") }},
		{"D x^2*(tan(x)^2+4)^(3/2)", func(t *testing.T) string { return derivative(t, "x^2*(tan(x)^2+4)^(3/2)") }},
		{"x*tan(x)/sqrt(tan(x)^2+1)", func(*testing.T) string { return "x*tan(x)/sqrt(tan(x)^2+1)" }},
	} {
		t.Run(c.name, func(t *testing.T) {
			f := c.f(t)
			o, err := IntegrateExpr(f, "x", DefaultIntegrateOptions())
			if err != nil {
				t.Fatal(err)
			}
			if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("%s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			// A logarithm in the integrand is outside the route's scope; another route answers it.
			if o.Certificate == nil || o.Certificate.Method != tangentRadicalMethod && !strings.Contains(f, "log(") {
				t.Errorf("answered by %+v", o.Certificate)
			}
			if strings.Contains(o.Formatted, "arctan(tan(") || strings.Contains(o.Formatted, "atan(tan(") {
				t.Errorf("the primitive was written as arctan(tan(...)): %s", o.Formatted)
			}
			if got := verifyRenderedAnswerNumeric(f, o.Formatted, "x"); got == renderedMismatch {
				t.Errorf("the derivative of %s is another function", o.Formatted)
			}
		})
	}
}

// The change of variable is an isomorphism, so a proof about the image is one about the integrand.
//
// x/sqrt(tan(x)+5): with u = sqrt(tan(x)+5), tan(x) = u^2-5 and dx = 2u/(1+(u^2-5)^2) du, the image is
// 2*X/d(u) du with X = arctan(u^2-5) and d = (u^2-5)^2+1. It is a polynomial of degree 1 in the primitive X,
// so by Theorem 5.8.1 (Bronstein p.158) it has an elementary integral only if 2/d = Db + c*X' = Db + 2c*u/d
// for some b in C(u) and constant c. (2-2c*u)/d has simple poles at the four roots of d, with residues
// (2-2c*alpha)/d'(alpha), and these cannot all vanish, so no rational b exists. x*sqrt(tan(x)+5) is the same
// with numerator 2u^2 - 2c*u, which vanishes at no more than two of the roots.
func TestTangentRadicalProofsCarryOver(t *testing.T) {
	for _, f := range []string{
		"x/sqrt(tan(x)+5)",
		"x*sqrt(tan(x)+5)",
		"x/(tan(x)+5)^(1/3)",
		"x^2*sqrt(tan(2*x)+1)",
		"x/sqrt(2*tan(x)+3)",
		"x*tan(x)/sqrt(tan(x)+1)",
		"x/sqrt(a*tan(x)+b)",
		// Radicands quadratic in the tangent with a rational point. With u = tan(x) + sqrt(tan(x)^2+1),
		// tan(x) = (u^2-1)/(2u), and X = arctan(tan(x)) has X' = 2/(1+u^2): x*|sec(x)| is not elementary.
		"x*sqrt(tan(x)^2+1)",
		"x*sqrt(tan(2*x)^2+1)",
		"x/sqrt(tan(x)^2+2*tan(x)+5)",
		"x/sqrt(2*tan(x)^2+1)",
	} {
		t.Run(f, func(t *testing.T) {
			o, err := IntegrateExpr(f, "x", DefaultIntegrateOptions())
			if err != nil {
				t.Fatal(err)
			}
			if o.Status != IntegrationStatusNonElementary || o.Semantics != IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			if o.Certificate == nil || o.Certificate.Method != tangentRadicalMethod {
				t.Fatalf("decided by %+v", o.Certificate)
			}
			if !strings.Contains(o.Certificate.Reason, "Theorem 5.8.1") && !strings.Contains(o.Certificate.Reason, "Image: ") {
				t.Errorf("the reason names neither the core's proof nor the image: %s", o.Certificate.Reason)
			}
		})
	}
}

// Which integrands the route takes, and the substitution it makes.
func TestTangentRadicalImageScope(t *testing.T) {
	for _, c := range []struct {
		f      string
		tOfU   string // tan(a*x+b) as a function of u; "" when the route declines
		reason string
	}{
		{"x/sqrt(tan(x)+5)", "x^2 - 5", ""},
		{"x/sqrt(2*tan(3*x+1)+3)", "(x^2 - 3)/2", ""},
		{"x/(tan(x/2)+2)^(1/3)", "x^3 - 2", ""},
		{"1/sqrt(tan(x)+5)", "", "no bare x: the pre-exact tangent routes keep it"},
		{"sqrt(tan(x)^2+1)", "", "no bare x: the pre-exact tangent routes keep it"},
		{"x*sqrt(tan(x)^2+1)", "(x^2 - 1)/(2*x)", ""},
		{"x/sqrt(tan(x)^2+2*tan(x)+5)", "(x^2 - 5)/(2*x + 2)", ""},
		{"x*sqrt(4*tan(x)^2+3)", "(x^2 - 3)/(4*x)", ""},
		{"x*sqrt(3-tan(x)^2)", "", "a conic with no rational point (t^2 + g^2 = 3)"},
		{"x*sqrt(tan(x)^3+1)", "", "a cubic radicand: a curve of genus 1"},
		{"x*(tan(x)^2+1)^(1/3)", "", "a cube root of a quadratic is not a conic"},
		{"x*sqrt(tan(x)^2+1)*sqrt(tan(x)+2)", "", "two radicands"},
		{"sqrt(tan(x)+1)*sqrt(tan(x)+2)", "", "two radicands"},
		{"sin(x)*sqrt(tan(x)+1)", "", "another function"},
		{"sqrt(tan(x^2)+1)", "", "a tangent of a nonlinear argument"},
		{"tan(x)*sqrt(tan(2*x)+1)", "", "two tangent arguments"},
		{"x*tan(x)", "", "no radical"},
		{"x*sqrt(x+1)", "", "no tangent"},
	} {
		t.Run(c.f, func(t *testing.T) {
			parsed, errs := parser.Parse(c.f)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			change, ok := newTangentRadicalImage(parsed, "x")
			if c.tOfU == "" {
				if ok {
					t.Fatalf("taken, but declining is expected (%s)", c.reason)
				}
				return
			}
			if !ok {
				t.Fatal("declined")
			}
			if !signCarrierSquaresEqual(change.tOfU, mustParse(t, c.tOfU), "x", nil) {
				t.Errorf("tan = %s, want %s", formatExpr(change.tOfU), c.tOfU)
			}
		})
	}
}
