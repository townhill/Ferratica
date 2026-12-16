package polynomial

import (
	"strconv"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
)

// Tests for tryIntegrateTrigHalfAngleRadicalRational (Ferratica-mdz9k). The route is called
// directly: it is not wired into the dispatch. Every positive row must verify numerically as a
// rendered answer and a 1% perturbation of the answer must be a Mismatch (the negative control
// proves the verifier is not vacuous).

var halfAngleRadicalPositiveRows = []string{
	// RUBI 4.1.3 families.
	"(A+B*sin(e+f*x))/((c+d*sin(e+f*x))*sqrt(a+a*sin(e+f*x)))",
	"(A+B*sin(e+f*x))/((c+d*sin(e+f*x))^2*sqrt(a+a*sin(e+f*x)))",
	"(A+B*sin(e+f*x))/((c+d*sin(e+f*x))^3*sqrt(a+a*sin(e+f*x)))",
	"(A+B*sin(e+f*x))*sqrt(a+a*sin(e+f*x))/(c+d*sin(e+f*x))^2",
	"(A+B*sin(e+f*x))*sqrt(a+a*sin(e+f*x))/(c+d*sin(e+f*x))^3",
	"(a+a*sin(e+f*x))^(3/2)*(A+B*sin(e+f*x))/(c+d*sin(e+f*x))^2",
	"(a+a*sin(e+f*x))^(5/2)*(A+B*sin(e+f*x))/(c+d*sin(e+f*x))",
	"(a+a*sin(e+f*x))^(5/2)*(A+B*sin(e+f*x))/(c+d*sin(e+f*x))^3",
	"(A+B*sin(e+f*x))/((a+a*sin(e+f*x))^(3/2)*(c+d*sin(e+f*x)))",
	"(A+B*sin(e+f*x))/((a+a*sin(e+f*x))^(5/2)*(c+d*sin(e+f*x))^3)",
	// Variations: the cos mirror, the minus sign, numeric coefficients, csc.
	"(A+B*cos(e+f*x))/((c+d*cos(e+f*x))*sqrt(a+a*cos(e+f*x)))",
	"(A+B*sin(e+f*x))/((c+d*sin(e+f*x))*sqrt(a-a*sin(e+f*x)))",
	"sqrt(a-a*cos(e+f*x))/(c+d*cos(e+f*x))^2",
	"sqrt(3+3*sin(2*x+1))/(2+sin(2*x+1))^2",
	"csc(e+f*x)*sqrt(a+a*sin(e+f*x))",
	// More of the family: bare radicals (n = 0 and n < 0), a constant factor with a sign and a
	// denominator, a reversed slope, an x-free coefficient that is itself a constant function of
	// a parameter, powers of T and of csc, and a numeric cos radicand.
	"sqrt(1+sin(x))",
	"1/sqrt(1+sin(x))",
	"sin(x)*sqrt(1+sin(x))",
	"sqrt(1+sin(x))/sin(x)^2",
	"-pi*sqrt(a+a*sin(e-f*x))/3",
	"(2+cos(3*x))^2/(1-cos(3*x))^(3/2)",
	"(1+sin(x))^(-3/2)*(2+sin(x))",
	"sqrt(a+a*cos(f*x))*(A+B*cos(f*x))",
	"(c+d*sin(f*x))/(a-a*sin(f*x))^(5/2)",
}

// Rows whose g is ALGEBRAIC in t (secondary radicals): RUBI 4.2.3.1 and a sin variation.
var halfAngleRadicalSecondaryRows = []string{
	"cos(c+d*x)^(1/2)/(1+cos(c+d*x))^(1/2)",
	"cos(c+d*x)^(3/2)/(1+cos(c+d*x))^(1/2)",
	"cos(c+d*x)^(5/2)/(1+cos(c+d*x))^(1/2)",
	"1/(cos(c+d*x)^(1/2)*(1+cos(c+d*x))^(1/2))",
	"1/(cos(c+d*x)^(7/2)*(1+cos(c+d*x))^(1/2))",
	"cos(c+d*x)^(3/2)/(1-cos(c+d*x))^(1/2)",
	"(a+a*cos(c+d*x))^(1/2)/cos(c+d*x)^(5/2)",
	"(a+a*cos(c+d*x))^(3/2)*sec(c+d*x)^(7/2)",
	"(a-a*cos(c+d*x))^(1/2)/cos(c+d*x)^(5/2)",
	"sin(e+f*x)^(1/2)*sqrt(a+a*sin(e+f*x))/(c+d*sin(e+f*x))",
	// A secondary radical whose base is affine in T but not +-alpha: g = (a + b t)^(1/2).
	"sqrt(a+b*sin(e+f*x))*sqrt(1+sin(e+f*x))",
	"sqrt(a+a*sin(e+f*x))*sqrt(sin(e+f*x))",
}

// Rows whose secondary radical is a power of sec (base 1/t). The branch of (1/S)^q differs from the
// branch of S^(-q) where S = cos(theta) < 0, so the route keeps (1/t)^q, and the inner integration of
// (1/(1-X^2))^(3/2)/(2-X^2) prints an unreadable root-sum (status unsupported):
//
//	(2/d)*(1/(1-u^2))^(3/2)*(2-u^2)^(-1)  ->  2*u*sqrt(-1/(u^2-1))/d + Sigma_{z: 2*d^2*z^2+1=0} z*log(...)
//	(2/d)*(1/(1-u^2))^(-1/2)*(2-u^2)^(-1) ->  "Non-elementary integral" (status partial)
//
// Soundness only: any answer the route does return for them must verify; a decline is logged.
var halfAngleRadicalSecantPowerRows = []string{
	"sec(c+d*x)^(3/2)/sqrt(1+cos(c+d*x))",
	"1/(sec(c+d*x)^(1/2)*sqrt(1+cos(c+d*x)))",
}

func TestHalfAngleRadicalRationalPositiveRows(t *testing.T) {
	runHalfAngleRows(t, halfAngleRadicalPositiveRows)
}

func TestHalfAngleRadicalRationalSecondaryRadicalRows(t *testing.T) {
	runHalfAngleRows(t, halfAngleRadicalSecondaryRows)
}

func TestHalfAngleRadicalRationalSecantPowerRowsAreSound(t *testing.T) {
	for _, integrand := range halfAngleRadicalSecantPowerRows {
		expr, err := parseStandaloneExpr(integrand)
		if err != nil {
			t.Fatalf("parse %s: %v", integrand, err)
		}
		exact := false
		ans, ok := tryIntegrateTrigHalfAngleRadicalRational(expr, "x", &exact)
		if !ok {
			t.Logf("declined (known inner-integration gap): %s", integrand)
			continue
		}
		if verdict := verifyRenderedAnswerNumeric(integrand, ans, "x"); verdict != renderedMatch {
			t.Fatalf("answer for %s is not a numeric Match (%v): %s", integrand, verdict, ans)
		}
		t.Logf("integrated (exact=%v): %s => %s", exact, integrand, ans)
	}
}

func runHalfAngleRows(t *testing.T, rows []string) {
	t.Helper()
	runHalfAngleRowsWith(t, rows, tryIntegrateTrigHalfAngleRadicalRational)
}

// runHalfAngleRowsWith runs the rows through the given half-angle route (circular or hyperbolic,
// Ferratica-60co3): every row must be answered, verify numerically, and fail both negative
// controls.
func runHalfAngleRowsWith(t *testing.T, rows []string, route func(ast.Expr, string, *bool) (string, bool)) {
	t.Helper()
	{
		for _, integrand := range rows {
			integrand := integrand
			t.Run(integrand, func(t *testing.T) {
				expr, err := parseStandaloneExpr(integrand)
				if err != nil {
					t.Fatalf("parse %s: %v", integrand, err)
				}
				exact := false
				start := time.Now()
				ans, ok := route(expr, "x", &exact)
				elapsed := time.Since(start)
				if !ok {
					t.Fatalf("declined %s (%v)", integrand, elapsed)
				}
				verdict := verifyRenderedAnswerNumeric(integrand, ans, "x")
				if verdict != renderedMatch {
					t.Fatalf("answer for %s is not a numeric Match (%v): %s", integrand, verdict, ans)
				}
				// A 1% error sits exactly on rsMismatchTol now that the arbiter's transcendental values
				// are exact (no lift noise pushes it over), so 101/100 must never Match and 11/10 must
				// be a decisive Mismatch, for the circular and the hyperbolic rows alike: since
				// Ferratica-hcfu5 the plain 256-bit arbiter evaluates sinh, cosh and their
				// quotients exactly, so a hyperbolic disagreement is confirmed instead of ambiguous.
				if bad := verifyRenderedAnswerNumeric(integrand, "(101/100)*("+ans+")", "x"); bad == renderedMatch {
					t.Fatalf("negative control for %s: the 101/100 copy is a Match", integrand)
				}
				if bad := verifyRenderedAnswerNumeric(integrand, "(11/10)*("+ans+")", "x"); bad != renderedMismatch {
					t.Fatalf("negative control for %s is %v, want Mismatch", integrand, bad)
				}
				if strings.Contains(strings.ToLower(ans), "non-elementary") {
					t.Fatalf("answer for %s mentions non-elementary: %s", integrand, ans)
				}
				t.Logf("proof=%s elapsed=%v  %s  =>  %s", map[bool]string{true: "exact", false: "numeric"}[exact], elapsed, integrand, ans)
			})
		}
	}
}

// Integrands this route must NOT claim. Each one is outside a stated hypothesis; a decline is
// "not handled", never a verdict about the integral.
func TestHalfAngleRadicalRationalDeclines(t *testing.T) {
	rows := map[string]string{
		// a + b sin with b != +-a is an elliptic integral, not the half-angle family.
		"sqrt(a+b*sin(e+f*x))/(c+d*sin(e+f*x))": "radicand slope is not +-alpha",
		// the complementary function occurs.
		"cos(e+f*x)*sqrt(a+a*sin(e+f*x))": "C occurs",
		// two different radicands.
		"sqrt(a+a*sin(e+f*x))*sqrt(c-c*sin(e+f*x))": "two radicands",
		// N even: no radical (the integrand is rational in sin).
		"(a+a*sin(e+f*x))^2/(c+d*sin(e+f*x))": "N even, no radical",
		// N even with a radical: sqrt(R)*sqrt(R) = R.
		"sqrt(a+a*sin(e+f*x))*sqrt(a+a*sin(e+f*x))/(c+d*sin(e+f*x))": "N even with radicals",
		// a power outside the half-integer family.
		"(a+a*sin(e+f*x))^(1/3)/(c+d*sin(e+f*x))": "cube root",
		// a different argument inside the same integrand.
		"sqrt(a+a*sin(e+f*x))/(c+d*sin(2*e+f*x))": "two arguments",
		// an x-dependent factor that is not a function of T(theta).
		"x*sqrt(a+a*sin(e+f*x))": "stray x",
		// tan is not in the family.
		"tan(e+f*x)*sqrt(a+a*sin(e+f*x))": "tan",
		// sin and cos together.
		"sqrt(a+a*sin(e+f*x))/(c+d*cos(e+f*x))": "sin and cos",
		// a nonlinear angle: the slope is not x-free.
		"sqrt(a+a*sin(x^2))/(c+d*sin(x^2))": "slope depends on x",
		// secondary radical with an x-dependent base.
		"sqrt(x)*sqrt(a+a*sin(e+f*x))": "secondary radical of x",
		// secondary radical with no primary radicand (a + b sin, b != +-a, alone).
		"sqrt(sin(e+f*x))/(c+d*sin(e+f*x))": "no primary radicand",
		// secondary exponent outside the bounded range.
		"sin(x)^(1/65)*sqrt(1+sin(x))": "secondary exponent denominator too large",
		// a secondary power of the primary radicand (denominator 3, so not primary): the image
		// (2 - X^2)^(1/3) integrates only to Hypergeometric2F1, which this route does not ship.
		"(1+sin(x))^(1/3)*sqrt(1+sin(x))": "special-function antiderivative",
		// two primary-shaped radicands with a secondary one present.
		"sqrt(sin(x))*sqrt(a+a*sin(x))*sqrt(c-c*sin(x))": "two primaries with a secondary",
		// a constant radicand slope of zero is not an angle.
		"sqrt(a+a*sin(e))*sin(x)": "argument of the radicand free of x",
	}
	for integrand, why := range rows {
		integrand, why := integrand, why
		t.Run(why, func(t *testing.T) {
			expr, err := parseStandaloneExpr(integrand)
			if err != nil {
				t.Fatalf("parse %s: %v", integrand, err)
			}
			exact := true
			if ans, ok := tryIntegrateTrigHalfAngleRadicalRational(expr, "x", &exact); ok {
				t.Fatalf("%s (%s) must decline, got %s", integrand, why, ans)
			}
			if exact {
				t.Fatalf("a declined call must leave exactProof false")
			}
		})
	}
}

// The identities the theorem rests on, checked by differentiating v = C/sqrt(R) with the repo's own
// differentiator and comparing numerically (alpha = 3, f = 2, theta = 2x + 1, both signs, both
// bases): D(v) = -sigma*eps*f*w/(2*alpha) with w = sqrt(R), and v^2 = (1 - eps*T)/alpha.
func TestHalfAngleRadicalRationalSubstitutionIdentities(t *testing.T) {
	cases := []struct {
		name         string
		base, comp   string
		sigma, eps   int
		alphaStr     string
		radicandText string
	}{
		{"sin plus", "sin", "cos", 1, 1, "3", "3+3*sin(2*x+1)"},
		{"sin minus", "sin", "cos", 1, -1, "3", "3-3*sin(2*x+1)"},
		{"cos plus", "cos", "sin", -1, 1, "3", "3+3*cos(2*x+1)"},
		{"cos minus", "cos", "sin", -1, -1, "3", "3-3*cos(2*x+1)"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			v := c.comp + "(2*x+1)/sqrt(" + c.radicandText + ")"
			dv, err := DifferentiateString(v, "x")
			if err != nil {
				t.Fatalf("differentiate %s: %v", v, err)
			}
			sign := "-"
			if c.sigma*c.eps < 0 {
				sign = "+"
			}
			// D(v) = -sigma*eps*f*w/(2*alpha) = -sigma*eps*2*sqrt(R)/6
			want := sign + "(2*sqrt(" + c.radicandText + "))/(2*" + c.alphaStr + ")"
			if verdict := verifyRenderedAnswerNumeric(want, v, "x"); verdict != renderedMatch {
				// verifyRenderedAnswerNumeric(integrand, antiderivative): integrand = D(v) = want.
				t.Fatalf("D(%s) = %s does not match %s (verdict %v); differentiator returned %s", v, want, v, verdict, dv)
			}
			// v^2 = (1 - eps*T)/alpha: D(v^2) = -eps*sigma*f*C/alpha is checked by asking whether v^2 is an
			// antiderivative of that expression (equal up to a constant, which differentiation ignores).
			sq := "(" + c.comp + "(2*x+1))^2/(" + c.radicandText + ")"
			dSq := "(" + intString(-c.eps*c.sigma*2) + ")*" + c.comp + "(2*x+1)/" + c.alphaStr
			if verdict := verifyRenderedAnswerNumeric(dSq, sq, "x"); verdict != renderedMatch {
				t.Fatalf("v^2 identity fails: D(%s) should be %s (verdict %v)", sq, dSq, verdict)
			}
		})
	}
}

func intString(n int) string {
	return strconv.Itoa(n)
}
