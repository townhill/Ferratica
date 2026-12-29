package polynomial

// Ferratica-fgvm3 (review finding S1): a variable-exponent power tower used to be
// declined before the exact core and reported as PROVED non-elementary, with an unverified
// "variable-exponent-power-tower-decline" certificate. These tests pin the repair:
//   - elementary towers (exponent cancellation, identities, reciprocal logarithms, the
//     exp(log(base)*exponent) spellings) are integrated and verified by exact differentiation;
//   - only b(x)^g(x) with b, g ∈ Q(x) nonconstant is proved non-elementary, by the decided Risch
//     DE of power_tower_rde.go (Bronstein Thm 5.9.1 + Lemma 6.1.1);
//   - every other tower is undecided, never proved_non_elementary.

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

const fgvm3OldDeclineMethod = "variable-exponent-power-tower-decline"

func fgvm3Outcome(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("IntegrateExpr(%q): %v", expr, err)
	}
	if out == nil {
		t.Fatalf("IntegrateExpr(%q): nil outcome", expr)
	}
	if out.Certificate != nil && out.Certificate.Method == fgvm3OldDeclineMethod {
		t.Fatalf("%s: the syntactic power-tower decline is back: %#v", expr, out.Certificate)
	}
	return out
}

// Elementary power towers: each is elementary on a suitable real interval and must be
// integrated, with a verified answer, through the service and the public text.
var fgvm3ElementaryTowers = []string{
	// review S1 inputs
	"x^(x+1-x)",
	"x^(2*x/x)",
	"x^(sin(x)^2+cos(x)^2)",
	"x^(1/log(x))",
	"x^(log(2)/log(x))",
	"exp(x)^(1/x)",
	"exp(log(x)*(x+1-x))",
	// variations: other cancellations, bases and the exp(log(base)*exponent) spellings
	"x^((x^2+3*x)/x-x)",
	"(x+1)^(1/log(x+1))",
	"(x^2+1)^(3/log(x^2+1))",
	"exp(log(x)*(2*x/x))",
	"exp(log(x)*(1/log(x)))",
	"exp(log(x)*(log(2)/log(x)))",
	"exp(log(x)*(sin(x)^2+cos(x)^2))",
	"exp(log(exp(x))*(1/x))",
	"(x+1-x)^x",
}

func TestPowerTowerElementaryFamiliesAreIntegratedFgvm3(t *testing.T) {
	for _, expr := range fgvm3ElementaryTowers {
		t.Run(expr, func(t *testing.T) {
			out := fgvm3Outcome(t, expr)
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("%s: status %q semantics %q (formatted %q), want success/proved_elementary",
					expr, out.Status, out.Semantics, out.Formatted)
			}
			if out.Certificate == nil || !out.Certificate.Verified || !out.Certificate.Verification.Certifies() {
				t.Fatalf("%s: answer %q is not certified: %#v", expr, out.Formatted, out.Certificate)
			}
			// Independent exact differentiation of the returned answer.
			if ver := VerifyByDifferentiation(expr, out.Formatted, "x"); !ver.Certifies() {
				t.Fatalf("%s: D(%s) does not verify: %+v", expr, out.Formatted, ver)
			}
			pub, err := IntegrateStringWithRenderMode(expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
			if err != nil {
				t.Fatalf("%s: public text: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(pub) {
				t.Fatalf("%s: public text %q has no answer", expr, pub)
			}
		})
	}
}

// The legacy string route (integrate_string.go) had its own copy of the decline.
func TestPowerTowerStringRouteDoesNotDeclineElementaryFgvm3(t *testing.T) {
	for _, expr := range fgvm3ElementaryTowers {
		t.Run(expr, func(t *testing.T) {
			got, err := integrateStringInternal(expr, "x", nil, true, AlgebraicLogDisplayExplicit, time.Time{})
			if err != nil {
				t.Fatalf("%s: %v", expr, err)
			}
			if strings.TrimSpace(got) == "Non-elementary integral" || strings.TrimSpace(got) == "" {
				t.Fatalf("%s: string route returned %q, want an elementary antiderivative", expr, got)
			}
			if ver := VerifyByDifferentiation(expr, got, "x"); !ver.Certifies() {
				t.Fatalf("%s: string-route answer %q does not verify: %+v", expr, got, ver)
			}
		})
	}
	// A decided verdict still short-circuits the string route.
	if got, err := integrateStringInternal("x^x", "x", nil, true, AlgebraicLogDisplayExplicit, time.Time{}); err != nil ||
		strings.TrimSpace(got) != "Non-elementary integral" {
		t.Fatalf("x^x: string route = %q, %v; want the decided non-elementary sentinel", got, err)
	}
}

// b^g with b, g ∈ Q(x) nonconstant: proved non-elementary, with the decided-RDE certificate.
func TestPowerTowerRationalBaseExponentIsProvedByDecidedRDEFgvm3(t *testing.T) {
	for _, expr := range []string{
		"x^x",
		"exp(x*log(x))",
		"exp(log(x)*x)",
		"x^(x+1)",
		"x^(2*x)",
		"x^(-x)",
		"(x+1)^x",
		"(1/x)^x",
		"x^(x^2)",
		"(x^2+1)^(1/x)",
		"x^(x/(x+1))",
		"(2*x+3)^(x^3-x)",
		"exp(3*log(x^2+1)*x)",
	} {
		t.Run(expr, func(t *testing.T) {
			out := fgvm3Outcome(t, expr)
			if out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: status %q semantics %q, want non_elementary/proved_non_elementary", expr, out.Status, out.Semantics)
			}
			c := out.Certificate
			if c == nil || c.Engine != "service-preexact-candidate" || c.Method != "rational-power-tower-hyperexponential-rde" {
				t.Fatalf("%s: certificate %#v, want the decided rational-power-tower RDE", expr, c)
			}
			for _, needle := range []string{"Thm 5.9.1", "Lemma 6.1.1", "decided: no solution"} {
				if !strings.Contains(c.Reason, needle) {
					t.Fatalf("%s: certificate reason lacks %q: %q", expr, needle, c.Reason)
				}
			}
			pub, err := IntegrateStringWithRenderMode(expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
			if err != nil || strings.TrimSpace(pub) != "Non-elementary integral" {
				t.Fatalf("%s: public text %q (%v), want the proved verdict", expr, pub, err)
			}
		})
	}
}

// Towers outside the decided class: whatever the pipeline returns, it must not be a proof of
// non-elementarity. (x^2)^(1/log(x)) is e^2 only where log(x^2) = 2*log(x), i.e. on the right
// half-plane (Corless-Jeffrey: the unwinding term 2πiK(2 log x) is nonzero for Re x < 0), so it
// is undecided rather than integrated.
func TestPowerTowerOutsideDecidedClassIsNeverAProofFgvm3(t *testing.T) {
	for _, expr := range []string{
		"x^(pi*x)",
		"(x^2)^(1/log(x))",
		"exp(log(x^2)*(1/log(x)))",
	} {
		t.Run(expr, func(t *testing.T) {
			out := fgvm3Outcome(t, expr)
			if out.Status == IntegrationStatusNonElementary ||
				out.Semantics == IntegrationSemanticProvedNonElementary ||
				out.Semantics == IntegrationSemanticCertifiedAbelianIntegral {
				t.Fatalf("%s: undecided tower reported as a verdict: status %q semantics %q certificate %#v",
					expr, out.Status, out.Semantics, out.Certificate)
			}
			if out.Status == IntegrationStatusSuccess {
				if ver := VerifyByDifferentiation(expr, out.Formatted, "x"); ver.Refuted() {
					t.Fatalf("%s: shipped answer %q is refuted: %+v", expr, out.Formatted, ver)
				}
				return
			}
			pub, err := IntegrateStringWithRenderMode(expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
			if err != nil || strings.TrimSpace(pub) != UndecidedIntegralText {
				t.Fatalf("%s: public text %q (%v), want %q", expr, pub, err, UndecidedIntegralText)
			}
		})
	}
}

// Towers outside the class of the criterion that the exact core decides: u^w = exp(w*log(u)) needs v with
// Dv + D(w*log(u))*v = 1, and D(w*log(u)) has positive degree in the logarithm at the top of the coefficient
// field, so the leading terms of a polynomial v cannot cancel (Bronstein Lemma 6.5.1(i), p.206).
func TestPowerTowerOutsideDecidedClassIsProvedByTheCoreFgvm3(t *testing.T) {
	for _, expr := range []string{"x^sin(x)", "log(x)^x", "x^log(x)", "sin(x)^x", "x^(a*x)", "x^sqrt(x)", "x^(x^100)"} {
		out := fgvm3Outcome(t, expr)
		if out.Semantics != IntegrationSemanticProvedNonElementary || out.Certificate == nil || out.Certificate.Engine != "exact-core" {
			t.Errorf("%s: semantics %q, certificate %#v; want the exact core's proof", expr, out.Semantics, out.Certificate)
		}
	}
	// The same towers with the factor that makes them exact derivatives.
	for _, expr := range []string{"x^log(x)*log(x)/x", "log(x)^x*(log(log(x))+1/log(x))", "x^sqrt(x)*(log(x)+2)/sqrt(x)"} {
		if out := fgvm3Outcome(t, expr); out.Semantics != IntegrationSemanticProvedElementary {
			t.Errorf("%s: semantics %q (%q), want the elementary answer", expr, out.Semantics, out.Formatted)
		}
	}
}

func TestDecideRationalPowerTowerClassFgvm3(t *testing.T) {
	for _, tc := range []struct {
		expr    string
		decided bool
	}{
		{"x^x", true},
		{"exp(log(x)*x)", true},
		{"(x^2-1)^(1/(x+2))", true},
		// a constant exponent or base after exact simplification is not in the class
		{"x^(x+1-x)", false},
		{"x^(2*x/x)", false},
		{"x^((x^2+3*x)/x-x)", false},
		{"(x+1-x)^x", false},
		{"exp(log(x)*(x+1-x))", false},
		// parameters, named constants, calls: not Q(x)
		{"x^(a*x)", false},
		{"x^(pi*x)", false},
		{"x^(e*x)", false},
		{"x^sin(x)", false},
		{"x^(1/log(x))", false},
		{"exp(x)^(1/x)", false},
		{"log(x)^x", false},
		// literal exponents, constant bases and the resource guard
		{"x^2", false},
		{"x^(1/3)", false},
		{"2^x", false},
		{"x^(x^100)", false},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", tc.expr, errs[0].Message)
		}
		verdict, decided := decideRationalPowerTowerNonElementary(parsed, "x", nil)
		if decided != tc.decided {
			t.Fatalf("%s: decided=%v (%+v), want %v", tc.expr, decided, verdict, tc.decided)
		}
	}
}
