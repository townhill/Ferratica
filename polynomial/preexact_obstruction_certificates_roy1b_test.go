package polynomial

// Ferratica-roy1b (review follow-up to S1): the pre-exact "obstruction" verdicts for
// log(log(x)), sqrt(log(x)), exp(sqrt(log(x))), log(x)/sqrt(x^2-1) and
// log(x)*arctan(x)/(1+x^2) used to be literal-shape declines reported as PROVED non-elementary,
// with reasons that only named the special function of the answer. These tests pin the repair:
//   - each decided class keeps non_elementary/proved_non_elementary, with a certificate whose
//     Method names the decided Risch argument and whose Reason states the proof
//     (preexact_obstruction_certificates.go);
//   - the zero-constant member (1-1)*log(x)*arctan(x)/(1+x^2), whose integral is 0, used to be
//     "proved" non-elementary: it is a counterexample and must be integrated;
//   - scaled, shifted, parametric and elementary near-misses are not decided by these routes.

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// The pre-roy1b methods; none may come back.
var roy1bOldMethods = []string{
	"bare-log-log-obstruction",
	"exp-sqrt-log-obstruction",
	"bare-sqrt-log-obstruction",
	"log-over-arcosh-kernel-obstruction",
	"log-arctan-kernel-polylog-obstruction",
}

var roy1bNewMethods = []string{
	preExactNestedLogMethod,
	preExactSqrtLogMethod,
	preExactExpSqrtLogMethod,
	preExactLogOverArcoshMethod,
	preExactLogArctanMethod,
}

func roy1bOutcome(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("IntegrateExpr(%q): %v", expr, err)
	}
	if out == nil {
		t.Fatalf("IntegrateExpr(%q): nil outcome", expr)
	}
	if out.Certificate != nil {
		for _, old := range roy1bOldMethods {
			if out.Certificate.Method == old {
				t.Fatalf("%s: the undecided pre-exact decline %q is back: %#v", expr, old, out.Certificate)
			}
		}
	}
	return out
}

func roy1bParse(t *testing.T, expr string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs[0].Message)
	}
	return parsed
}

func TestPreExactObstructionDecidedClassesAreProvedRoy1b(t *testing.T) {
	for _, tc := range []struct {
		expr    string
		method  string
		needles []string
	}{
		// nested logarithms of every depth >= 2 (residue criterion, Thm 5.6.1)
		{"log(log(x))", preExactNestedLogMethod, []string{"depth 2", "Thm 5.6.1", "residue x is not constant"}},
		{"ln(ln(x))", preExactNestedLogMethod, []string{"depth 2", "Thm 5.6.1"}},
		{"log(log(log(x)))", preExactNestedLogMethod, []string{"depth 3", "Thm 5.6.1"}},
		{"log(log(log(log(x))))", preExactNestedLogMethod, []string{"depth 4", "Thm 5.6.1"}},
		// sqrt(log x): Thm 5.9.1 RDE Dv+2u*v=2u^2
		{"sqrt(log(x))", preExactSqrtLogMethod, []string{"Thm 5.9.1", "Lemma 6.1.1", "Dv+2u*v=2u^2", "decided: no solution"}},
		{"log(x)^(1/2)", preExactSqrtLogMethod, []string{"Thm 5.9.1", "decided: no solution"}},
		{"sqrt(ln(x))", preExactSqrtLogMethod, []string{"Thm 5.9.1"}},
		// exp(sqrt(log x)): Thm 5.9.1 RDE Dv+v=2u*theta
		{"exp(sqrt(log(x)))", preExactExpSqrtLogMethod, []string{"Thm 5.9.1", "Lemma 6.1.1", "Dv+v=2u*theta", "decided: no solution"}},
		{"exp(log(x)^(1/2))", preExactExpSqrtLogMethod, []string{"Thm 5.9.1"}},
		// log(x)/sqrt(x^2-1): Thm 5.8.1 limited integration on the rational conic
		{"log(x)/sqrt(x^2-1)", preExactLogOverArcoshMethod, []string{"Thm 5.8.1", "s=x+y", "decided: no solution"}},
		{"log(x)/(x^2-1)^(1/2)", preExactLogOverArcoshMethod, []string{"Thm 5.8.1"}},
		{"log(x)/sqrt(x^2+(-1))", preExactLogOverArcoshMethod, []string{"Thm 5.8.1"}},
		// c*log(x)^k*arctan(x)^j/(1+x^2), c != 0: Thm 5.8.1 limited integration
		{"log(x)*arctan(x)/(1+x^2)", preExactLogArctanMethod, []string{"Thm 5.8.1", "1*t1^1*t2^1", "decided: no solution"}},
		{"arctan(x)*log(x)/(x^2+1)", preExactLogArctanMethod, []string{"Thm 5.8.1"}},
		{"3*log(x)*arctan(x)/(1+x^2)", preExactLogArctanMethod, []string{"3*t1^1*t2^1"}},
		{"log(x)*atan(x)/(1+x^2)", preExactLogArctanMethod, []string{"Thm 5.8.1"}},
		{"log(x)*log(x)*arctan(x)/(1+x^2)", preExactLogArctanMethod, []string{"t1^2*t2^1"}},
		{"log(x)*arctan(x)*arctan(x)/(1+x^2)", preExactLogArctanMethod, []string{"t1^1*t2^2"}},
		// family variations the same proof covers (before roy1b these two hit a core error)
		{"log(x)^2*arctan(x)/(1+x^2)", preExactLogArctanMethod, []string{"t1^2*t2^1"}},
		{"-log(x)*arctan(x)/(1+x^2)", preExactLogArctanMethod, []string{"-1*t1^1*t2^1"}},
		{"arctan(x)^3*log(x)^2/(1+x^2)", preExactLogArctanMethod, []string{"t1^2*t2^3"}},
		{"log(x)*(-2)*arctan(x)/(x^2+1)", preExactLogArctanMethod, []string{"-2*t1^1*t2^1"}},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			out := roy1bOutcome(t, tc.expr)
			if out.Semantics == IntegrationSemanticCertifiedSpecialFunction {
				// A post-failure route answered the row in special functions (log(x)/sqrt(x^2-1) in
				// dilogarithms since RUBI batch 26). That answer must certify, and the proof must still
				// be what the pipeline holds underneath, i.e. with the post-failure routes switched off.
				if !specialAnswerCertifies(tc.expr, out.Formatted) {
					t.Fatalf("%s: special-function answer does not certify: %s", tc.expr, out.Formatted)
				}
				exact := DefaultIntegrateOptions()
				exact.AllowHeuristics = false
				proved, err := IntegrateExpr(tc.expr, "x", exact)
				if err != nil || proved == nil {
					t.Fatalf("%s without heuristics: %v", tc.expr, err)
				}
				out = proved
			}
			if out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: status %q semantics %q, want non_elementary/proved_non_elementary", tc.expr, out.Status, out.Semantics)
			}
			c := out.Certificate
			if c == nil || c.Engine != "service-preexact-candidate" || c.Method != tc.method {
				t.Fatalf("%s: certificate %#v, want method %q", tc.expr, c, tc.method)
			}
			if c.Verified {
				t.Fatalf("%s: a non-elementarity proof has no answer to verify; Verified must stay false: %#v", tc.expr, c)
			}
			if strings.Contains(c.Reason, "declined") {
				t.Fatalf("%s: reason still reads as a decline: %q", tc.expr, c.Reason)
			}
			for _, needle := range tc.needles {
				if !strings.Contains(c.Reason, needle) {
					t.Fatalf("%s: certificate reason lacks %q: %q", tc.expr, needle, c.Reason)
				}
			}
			if out.Formatted != "Non-elementary integral" {
				t.Fatalf("%s: formatted %q", tc.expr, out.Formatted)
			}
		})
	}
}

// (1-1)*log(x)*arctan(x)/(1+x^2) is 0: the old matcher multiplied the numeric factors away
// unchecked and "proved" it non-elementary. A zero constant is outside the decided class.
func TestPreExactLogArctanZeroConstantIsNotProvedRoy1b(t *testing.T) {
	for _, expr := range []string{
		"(1-1)*log(x)*arctan(x)/(1+x^2)",
		"0*log(x)*arctan(x)/(1+x^2)",
		"log(x)*(2-2)*arctan(x)/(x^2+1)",
	} {
		t.Run(expr, func(t *testing.T) {
			if v, decided := decidePreExactObstruction(roy1bParse(t, expr), "x"); decided {
				t.Fatalf("%s: zero integrand decided non-elementary: %+v", expr, v)
			}
			out := roy1bOutcome(t, expr)
			if out.Status == IntegrationStatusNonElementary || out.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: zero integrand reported non-elementary: %#v", expr, out.Certificate)
			}
			if out.Status == IntegrationStatusSuccess {
				if ver := VerifyByDifferentiation(expr, out.Formatted, "x"); ver.Refuted() {
					t.Fatalf("%s: answer %q refuted: %+v", expr, out.Formatted, ver)
				}
			}
		})
	}
}

// Inputs outside every decided class: the decider claims nothing, and the service outcome never
// carries a roy1b method. Elementary near-misses must be integrated and verify.
func TestPreExactObstructionOutsideDecidedClassesRoy1b(t *testing.T) {
	undecided := []string{
		// scaled, shifted or extra-factor nested logarithms
		"2*log(log(x))",
		"log(log(2*x))",
		"log(log(x)+1)",
		"x*log(log(x))",
		"log(x)",
		// sqrt(log) variants
		"2*sqrt(log(x))",
		"sqrt(log(2*x))",
		"sqrt(log(x)+1)",
		"log(x)^(1/3)",
		"exp(2*sqrt(log(x)))",
		"exp(sqrt(log(x)))*x",
		// other conics or numerators
		"log(x)/sqrt(x^2-4)",
		"log(x)/sqrt(x^2+1)",
		"log(2*x)/sqrt(x^2-1)",
		"x*log(x)/sqrt(x^2-1)",
		// log-arctan near-misses
		"log(x)*arctan(x)/(2+x^2)",
		"log(x)*arctan(2*x)/(1+x^2)",
		"log(x)^(1/2)*arctan(x)/(1+x^2)",
		"log(x)*arctan(x)/(1+x^2)^2",
		// parameters
		"log(log(a*x))",
		"sqrt(log(a*x))",
		"log(x)/sqrt(x^2-a)",
		"a*log(x)*arctan(x)/(1+x^2)",
		"log(x)*arctan(x)/(a+x^2)",
	}
	for _, expr := range undecided {
		t.Run("decider/"+expr, func(t *testing.T) {
			if v, decided := decidePreExactObstruction(roy1bParse(t, expr), "x"); decided {
				t.Fatalf("%s: outside the decided classes but decided: %+v", expr, v)
			}
		})
	}
	// Service level, on inputs that finish quickly: never a roy1b certificate.
	for _, expr := range []string{
		"2*log(log(x))", "log(log(2*x))", "log(log(x)+1)", "2*sqrt(log(x))",
		"log(x)/sqrt(-1+x^2)", "log(x)^(1/2)*arctan(x)/(1+x^2)",
	} {
		t.Run("service/"+expr, func(t *testing.T) {
			out := roy1bOutcome(t, expr)
			if out.Certificate != nil {
				for _, m := range roy1bNewMethods {
					if out.Certificate.Method == m {
						t.Fatalf("%s: outside the class but certified by %q", expr, m)
					}
				}
			}
		})
	}
	// Elementary near-misses: integrated with a verified answer.
	for _, expr := range []string{
		"log(log(x))/x",
		"sqrt(log(x))/x",
		"1/(x*sqrt(log(x)))",
		"log(x)^0*arctan(x)/(1+x^2)",
		"arctan(x)/(1+x^2)",
	} {
		t.Run("elementary/"+expr, func(t *testing.T) {
			if v, decided := decidePreExactObstruction(roy1bParse(t, expr), "x"); decided {
				t.Fatalf("%s: elementary integrand decided non-elementary: %+v", expr, v)
			}
			out := roy1bOutcome(t, expr)
			if out.Status != IntegrationStatusSuccess {
				t.Fatalf("%s: status %q semantics %q, want success", expr, out.Status, out.Semantics)
			}
			if ver := VerifyByDifferentiation(expr, out.Formatted, "x"); !ver.Certifies() {
				t.Fatalf("%s: answer %q does not verify: %+v", expr, out.Formatted, ver)
			}
		})
	}
}

func TestMatchLogArctanKernelMultiplicitiesRoy1b(t *testing.T) {
	for _, tc := range []struct {
		expr string
		c    string
		k, j int
	}{
		{"log(x)*arctan(x)/(1+x^2)", "1", 1, 1},
		{"-(log(x)*arctan(x)/(1+x^2))", "-1", 1, 1},
		{"(-3)*log(x)^3*atan(x)^2/(x^2+1)", "-3", 3, 2},
		{"sqrt(4)*ln(x)*arctan(x)*(-3)/(1+x^2)", "-6", 1, 1},
	} {
		c, k, j, ok := matchLogArctanKernel(roy1bParse(t, tc.expr), "x")
		if !ok || c.RatString() != tc.c || k != tc.k || j != tc.j {
			t.Fatalf("%s: got (%v, %d, %d, %v), want (%s, %d, %d)", tc.expr, c, k, j, ok, tc.c, tc.k, tc.j)
		}
	}
}
