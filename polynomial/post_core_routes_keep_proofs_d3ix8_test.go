package polynomial

import (
	"testing"
)

// User decision 2026-11-25 (Ferratica-d3ix8): the quartic elliptic route (batch 20), the even-quartic
// reparametrization (batch 21 family D) and the quadratic-power route (batch 21, Appell F1) no longer follow the
// exact core's proof of non-elementarity with a special-function answer. Each row is proved by the core; the route
// still answers it when given no proof, so the decline is the proof's doing, and the pipeline reports the proof. The
// control row is undecided at the core and keeps the quadratic-power route's certified Appell F1 answer. The older
// special-function routes are deliberately left as they were (the user's choice), and are not pinned here.
func TestBatch20And21RoutesKeepTheCoreProofD3ix8(t *testing.T) {
	coreOutcome := func(t *testing.T, integrand string) *IntegrationOutcome {
		t.Helper()
		opts := DefaultIntegrateOptions()
		opts.AllowHeuristics = false
		core, err := IntegrateExpr(integrand, "x", opts)
		if err != nil || core == nil {
			t.Fatalf("core-level IntegrateExpr: %v", err)
		}
		return core
	}
	type route func(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool)
	for _, tc := range []struct {
		integrand string
		name      string
		route     route
	}{
		{"x/((x+2)*sqrt(1+x^4))", "quartic elliptic", quarticEllipticFallbackOutcome},
		{"1/((x+2)*sqrt(1+x^4))", "quartic elliptic", quarticEllipticFallbackOutcome},
		{"x/((x+2)*sqrt(1+x^4))", "even quartic", quarticEvenReparamFallbackOutcome},
		{"1/((x-1)*sqrt(x^6+1))", "quadratic power", quadraticPowerFallbackOutcome},
	} {
		t.Run(tc.name+" "+tc.integrand, func(t *testing.T) {
			core := coreOutcome(t, tc.integrand)
			if !outcomeProvesNonElementary(core) {
				t.Fatalf("core-level status=%q semantics=%q, want the proof", core.Status, core.Semantics)
			}
			if out, ok := tc.route(tc.integrand, "x", core, DefaultIntegrateOptions(), nil); ok {
				t.Fatalf("the %s route answered after the proof: %.120s", tc.name, out.Formatted)
			}
			special, ok := tc.route(tc.integrand, "x", nil, DefaultIntegrateOptions(), nil)
			if !ok || special == nil || !containsNamedSpecialFunction(special.Formatted) {
				t.Fatalf("the %s route does not answer this row without a proof either, so the row tests nothing", tc.name)
			}
			out, err := IntegrateExpr(tc.integrand, "x", DefaultIntegrateOptions())
			if err != nil || out == nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if !outcomeProvesNonElementary(out) || out.Formatted != "Non-elementary integral" {
				method := ""
				if out.Certificate != nil {
					method = out.Certificate.Engine + "/" + out.Certificate.Method
				}
				t.Fatalf("status=%q semantics=%q route=%s formatted=%.120q, want the core's proof", out.Status, out.Semantics, method, out.Formatted)
			}
		})
	}
	t.Run("undecided control", func(t *testing.T) {
		const integrand = "x^4/((x-1)*sqrt(2*x^6+6))"
		if core := coreOutcome(t, integrand); outcomeProvesNonElementary(core) || core.Status == IntegrationStatusSuccess {
			t.Fatalf("core-level status=%q, want an undecided outcome", core.Status)
		}
		out, err := IntegrateExpr(integrand, "x", DefaultIntegrateOptions())
		if err != nil || out == nil {
			t.Fatalf("IntegrateExpr: %v", err)
		}
		if out.Status != IntegrationStatusSuccess || !CertifiesSpecialFunctionAntiderivative(integrand, out.Formatted, "x") {
			t.Fatalf("status=%q formatted=%.120q, want a certified special-function antiderivative", out.Status, out.Formatted)
		}
	})
}

// User decision 2026-12-13: the quadratic-power route answers after a core proof when the integrand has a power of
// an x-dependent base with a parameter in its exponent. The tower re-presentation route (Ferratica-aw8mu)
// proves these RUBI rows (1.3.2 row 562, 1.2.3.2 rows 601-604) non-elementary for a generic exponent; they passed
// before with the route's certified Appell F1 / 2F1 answers, which hold for every exponent. Each row must be proved
// by the core (otherwise it tests nothing), answered by the route after that proof, and answered by the pipeline.
// The numeric-exponent pins of TestBatch20And21RoutesKeepTheCoreProofD3ix8 are the controls that the rule stands.
func TestQuadraticPowerAnswersSymbolicExponentRowsAfterTheCoreProof(t *testing.T) {
	for _, integrand := range []string{
		"x^m/(a*c+b*c*x^n+d*sqrt(a+b*x^n))",
		"(d*x)^m*(a+b*x^n+c*x^(2*n))^(3/2)",
		"(d*x)^m*(a+b*x^n+c*x^(2*n))^(1/2)",
		"(d*x)^m/(a+b*x^n+c*x^(2*n))^(1/2)",
		"(d*x)^m/(a+b*x^n+c*x^(2*n))^(3/2)",
		// Variations of the family: another radical index and a shifted exponent.
		"x^(m+1)/(a+b*x^n+c*x^(2*n))^(1/2)",
		"(d*x)^m*(a+b*x^n+c*x^(2*n))^(5/2)",
	} {
		t.Run(integrand, func(t *testing.T) {
			exact := DefaultIntegrateOptions()
			exact.AllowHeuristics = false
			core, err := IntegrateExpr(integrand, "x", exact)
			if err != nil || core == nil {
				t.Fatalf("core-level IntegrateExpr: %v", err)
			}
			if !outcomeProvesNonElementary(core) {
				t.Fatalf("core-level status=%q semantics=%q, want the proof (the row tests nothing without it)", core.Status, core.Semantics)
			}
			special, ok := quadraticPowerFallbackOutcome(integrand, "x", core, DefaultIntegrateOptions(), nil)
			if !ok || special == nil || !containsNamedSpecialFunction(special.Formatted) {
				t.Fatalf("the quadratic-power route did not answer after the proof")
			}
			out, err := IntegrateExpr(integrand, "x", DefaultIntegrateOptions())
			if err != nil || out == nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if out.Status != IntegrationStatusSuccess || !containsNamedSpecialFunction(out.Formatted) {
				t.Fatalf("status=%q semantics=%q formatted=%.120q, want the certified special-function answer", out.Status, out.Semantics, out.Formatted)
			}
			if classifyIntegrationOutcomeSemantics(out) == IntegrationSemanticProvedNonElementary {
				t.Fatalf("the special-function answer is reported as a proof")
			}
		})
	}
}
