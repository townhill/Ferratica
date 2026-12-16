package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
	"time"
)

// TestRadicalCompositumMultiRadicalSumNoHang guards the radical-compositum Phase-0 safety
// finding (Ferratica-uukm): int(x^(1/3)/sqrt(1+x^2) + x/sqrt(1+x^3)) — a sum over a
// degree-12 multi-radical compositum — integrates to a sum of Hypergeometric₂F₁ closed forms,
// but its SECONDARY re-verification used to hang (>90s): verifyByDifferentiationGuarded rebuilt
// a field for the special-function result (buildIncompleteBeta → CheckPrimitiveDependency →
// Simplify → polyMVGCD) and blew up super-polynomially over the multi-radical tower.
//
// The fix is the kd4v mechanism: formattedVerificationSkipReason skips the secondary symbolic
// re-verification for Hypergeometric/IncompleteBeta closed forms (which the theorem-backed
// Chebyshev/binomial candidate already self-certifies). This preserves the correct closed form
// rather than wrongly declining a genuinely-elementary-up-to-special-functions integral.
func TestRadicalCompositumMultiRadicalSumNoHang(t *testing.T) {
	expr := "x^(1/3)/sqrt(1+x^2) + x/sqrt(1+x^3)"
	done := make(chan string, 1)
	go func() {
		r, _ := IntegrateString(expr, "x", NoOpTracer{})
		done <- r
	}()
	select {
	case got := <-done:
		if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected a special-function closed form for %q, got %q", expr, got)
		}
		if !strings.Contains(got, "Hypergeometric") {
			t.Fatalf("expected the Hypergeometric₂F₁ closed form for %q, got %q", expr, got)
		}
		if containsExposedInternalVar(got, "x") {
			t.Fatalf("result for %q leaks an internal variable: %q", expr, got)
		}
	case <-time.After(parallelLoadTimeout(30 * time.Second)):
		// ~14.5s in isolation; scale the hang budget by parallel-shard load (ejd0) so
		// CPU contention under the gate does not false-fail this bounded-but-slow case.
		t.Fatalf("IntegrateString(%q) hung", expr)
	}
}

// TestSpecialFunctionResultSkipsSecondaryVerify pins that the special-function skip preserves
// (does not break) the sharper Chebyshev/IncompleteBeta routing the compositum work must never
// preempt.
func TestSpecialFunctionResultSkipsSecondaryVerify(t *testing.T) {
	cases := map[string]string{
		"x^(1/15)*(1-x)^(1/20)": "IncompleteBeta",
		"x^(1/3)/sqrt(1+x^2)":   "Hypergeometric",
	}
	for expr, want := range cases {
		expr, want := expr, want
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			start := time.Now()
			go func() {
				r, _ := IntegrateString(expr, "x", NoOpTracer{})
				done <- r
			}()
			select {
			case got := <-done:
				if time.Since(start) > parallelLoadTimeout(10*time.Second) {
					t.Fatalf("%q took %v (expected fast special-function route)", expr, time.Since(start))
				}
				if !strings.Contains(got, want) {
					t.Fatalf("expected %s closed form for %q, got %q", want, expr, got)
				}
			case <-time.After(parallelLoadTimeout(15 * time.Second)):
				t.Fatalf("%q hung", expr)
			}
		})
	}
}

// TestRadicalCompositumHangDeclineGuard pins the Phase-4 generic-compositum hang decline-guard
// (Ferratica-uukm). x*sqrt(1+x^3)*sqrt(1-2x+x^5) is a compositum of two independent
// radicals whose elementary part (if any) is captured upstream by the pre-exact
// separable-radical-sum candidate; what remains drove the generic algebraic integrator into
// super-polynomial PolyMV-GCD/derivation over the high-genus degree-4 compositum curve and hung
// (>30s, never returned). compositumRadicalModelTooLarge now declines >=2-radical composita whose
// combined model exceeds maxCompositumRadicalModel by returning a clean non-elementary result
// (NOT a Go error — that would surface as an empty string), so the correct verdict is reached in
// bounded time. Single radicals and small composita are unaffected.
func TestRadicalCompositumHangDeclineGuard(t *testing.T) {
	// The former hang must now return a bounded, non-empty non-elementary verdict.
	done := make(chan string, 1)
	go func() { r, _ := IntegrateString("x*sqrt(1+x^3)*sqrt(1-2*x+x^5)", "x", NoOpTracer{}); done <- r }()
	select {
	case got := <-done:
		if strings.TrimSpace(got) == "" {
			t.Fatalf("decline guard returned an empty string (should be a non-elementary verdict)")
		}
		if !IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected a non-elementary verdict for the high-model compositum, got %q", got)
		}
	case <-time.After(parallelLoadTimeout(20 * time.Second)):
		t.Fatalf("x*sqrt(1+x^3)*sqrt(1-2*x+x^5) hung — the compositum decline-guard did not fire")
	}

	// Elementary composita and single radicals must NOT be affected by the guard.
	mustStayElementary := map[string]string{
		"1/(sqrt(1+x)*sqrt(1-x))":       "arcsin(x)",
		"sqrt(x)":                       "",
		"1/sqrt(x^2+1) + 1/sqrt(x^2+4)": "log(",
		"1/2*(-2*sqrt(1+x^3)+5*x^4*sqrt(1+x^3)-3*x^2*sqrt(1-2*x+x^5))/(sqrt(1+x^3)*sqrt(1-2*x+x^5))": "sqrt(x^5 - 2*x + 1)",
	}
	for expr, want := range mustStayElementary {
		expr, want := expr, want
		t.Run(expr, func(t *testing.T) {
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("guard wrongly declined an elementary integrand %q: got %q", expr, got)
			}
			if want != "" && !strings.Contains(got, want) {
				t.Fatalf("expected %q to contain %q, got %q", expr, want, got)
			}
		})
	}
}

// TestAffineRadicalQuotientLCMNoHang pins the Ferratica-bn1g fix. The
// reported integral has six raw radical generators, but they are all powers of
// two affine bases, 1+x and 1-x. The correct reduction is the Trager simple
// radical isomorphism with t=((1-x)/(1+x))^(1/6) (or inverse orientation),
// which makes the transformed integrand rational in t and avoids the dense
// degree-648 Kummer/norm model.
func TestAffineRadicalQuotientLCMNoHang(t *testing.T) {
	expr := "x*(1+x)^(2/3)*sqrt(1-x)/(-(1-x)^(5/6)*(1+x)^(1/3)+(1-x)^(2/3)*sqrt(1+x))"
	done := make(chan *IntegrationOutcome, 1)
	go func() {
		out, _ := IntegrateExpr(expr, "x", nil)
		done <- out
	}()
	select {
	case out := <-done:
		if out == nil || out.Status != IntegrationStatusSuccess {
			t.Fatalf("expected successful elementary primitive for %q, got %#v", expr, out)
		}
		if strings.TrimSpace(out.Formatted) == "" || strings.Contains(strings.ToLower(out.Formatted), "non-elementary") {
			t.Fatalf("expected elementary primitive for %q, got %q", expr, out.Formatted)
		}
		if out.Certificate == nil || out.Certificate.Method != "affine-radical-quotient-lcm" {
			t.Fatalf("expected affine-radical-quotient-lcm route for %q, got %#v", expr, out.Certificate)
		}
	case <-time.After(parallelLoadTimeout(30 * time.Second)):
		t.Fatalf("IntegrateExpr(%q) hung", expr)
	}
}

func TestAffineRadicalQuotientLCMRouteGuards(t *testing.T) {
	accepts := []string{
		"x*(1+x)^(2/3)*sqrt(1-x)/(-(1-x)^(5/6)*(1+x)^(1/3)+(1-x)^(2/3)*sqrt(1+x))",
		"(1+x)^(1/3)*sqrt(1-x)/((1-x)^(1/3)*sqrt(1+x)+(1+x)^(1/3)*sqrt(1-x))",
	}
	for _, expr := range accepts {
		expr := expr
		t.Run("accept/"+expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse failed for %q: %v", expr, errs)
			}
			if got, ok := tryIntegrateAffineRadicalQuotientLCM(parsed, "x"); !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("expected quotient-radical LCM route to accept %q, got ok=%v out=%q", expr, ok, got)
			}
		})
	}

	declines := []string{
		"(1+x)^(1/3)+(1-x)^(1/3)",
		"(1+x)^(1/3)+sqrt(1+x^2)",
	}
	for _, expr := range declines {
		expr := expr
		t.Run("decline/"+expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse failed for %q: %v", expr, errs)
			}
			if got, ok := tryIntegrateAffineRadicalQuotientLCM(parsed, "x"); ok {
				t.Fatalf("expected quotient-radical LCM route to decline %q, got %q", expr, got)
			}
		})
	}
}

// TestRadicalCompositumWrongAnswerGuard pins the Phase-3 independent branch-safe numeric guard
// (Ferratica-uukm, the 2pjs doctrine). The generic algebraic / parallel-Risch closure path
// emitted a WRONG closed form for 1/((1+x)^(1/3)+x^(1/3)): a bogus sum of log(cbrt(x)+const) terms
// with no (1+x) dependence at all (the integrand is non-elementary — its (x^2+x)^(1/3) cross-term
// is an abelian integral on a genus-1 superelliptic curve). The service-layer symbolic verifier
// SKIPS over the algebraic tower (and the pre-exact candidate even self-reported Verified=true), so
// the wrong answer shipped unflagged. suppressDefinitivelyWrongRadicalResult now runs an
// independent complex finite difference at every IntegrateExpr return and suppresses the result
// (-> non-elementary) when it provably fails to differentiate back to the integrand at every
// evaluable sample.
func TestRadicalCompositumWrongAnswerGuard(t *testing.T) {
	// The wrong answer must be suppressed. Since Ferratica-tyluj (infinite-place reduction
	// and the residue divisor over every place) the core finds a CORRECT primitive: the integral is
	// pseudo-elliptic, not non-elementary as this comment's original premise said (the genus-1
	// cross-term is integrable). Its derivative matches the integrand to ~1e-10 at real and complex
	// samples, including Re x < 0. So the guard is satisfied either by suppression or by a returned
	// answer that differentiates back to the integrand; the old all-cbrt(x) form fails that check.
	got, _ := IntegrateString("1/((1+x)^(1/3)+x^(1/3))", "x", NoOpTracer{})
	requireSuppressedOrVerifiedCubeRootSum(t, got)

	// SAFETY: correct primitives the limited evaluator can evaluate must NOT be rejected. These
	// span elementary controls, rationalized radical sums/quotients, and skip-form results.
	mustSurvive := []string{
		"1/(x^(1/2)+x^(1/3))",
		"x^(1/6)/(1+x^(1/3))",
		"1/(1+x^(1/3))",
		"x/(1+x)^(1/3)",
		"1/(sqrt(1+x)+sqrt(1-x))",
		"sqrt(x)*sqrt(1+x)",
		"log(x^2+sqrt(1-x^2))",
		"1/sqrt(x^2+1)",
		"x^2/sqrt(1+x^3)+x/sqrt(1+x^2)",
		"sin(x)*cos(x)",
		"x*exp(x^2)",
		"1/(x^2+1)",
		"sqrt(1-x^2)",
	}
	for _, expr := range mustSurvive {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("guard wrongly rejected a correct primitive for %q: got %q", expr, got)
			}
		})
	}
}

// TestRadicalCompositumPhase2 covers the Phase-2 sign-flip-norm rationalization of
// sum-of-radicals denominators over a degree-2 compositum (Ferratica-uukm). The
// integrand 1/(sqrt(1+x)+sqrt(1-x)) is elementary — multiplying num/den by the real sign-flip
// conjugates ∏_{s≠id} σ_s(den) turns the denominator into the Galois-invariant field norm
// (g1-g2)^2 = 4x^2 (radical-free), giving the equivalent integrand (sqrt(1+x)-sqrt(1-x))/(2x),
// which integrates by Q(x)-linearity into a sum of R(x,sqrt(linear)) primitives. The engine
// previously returned a WRONG "non-elementary" verdict because the monomial-only rationalizer
// declined any denominator that still depended on a radical after clearing.
//
// Certification note: each assembled primitive contains log((sqrt-1)/(sqrt+1))-style sub-terms
// whose argument is negative on part of the real line, so the real-valued finite-difference
// check is inconclusive there; the complex finite-difference fallback (cevalRadicalSum) confirms
// d/dx(answer)=integrand on the principal branch.
func TestRadicalCompositumPhase2(t *testing.T) {
	type tc struct {
		expr    string
		samples []float64
	}
	cases := []tc{
		{"1/(sqrt(1+x)+sqrt(1-x))", []float64{0.2, 0.5, -0.3, 0.7}},
		{"1/(sqrt(1+x)-sqrt(1-x))", []float64{0.2, 0.5, -0.3, 0.7}},
		// Sum denominator with a constant radicand difference (norm den is constant): no 1/x
		// pole, so the primitive is a polynomial-in-radicals form.
		{"x/(sqrt(1+x)+sqrt(2+x))", []float64{0.2, 0.5, 1.1, 2.0}},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() { r, _ := IntegrateString(c.expr, "x", NoOpTracer{}); done <- r }()
			select {
			case got := <-done:
				if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected an elementary primitive for %q, got %q", c.expr, got)
				}
				if containsExposedInternalVar(got, "x") || strings.Contains(got, "sqrt(y") {
					t.Fatalf("result for %q leaks a radical/internal variable: %q", c.expr, got)
				}
				worst, n := complexFDVerify(t, got, c.expr, c.samples)
				if n == 0 || worst > 1e-6 {
					t.Fatalf("primitive for %q did not verify (worst %.2e, n=%d): %q", c.expr, worst, n, got)
				}
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung", c.expr)
			}
		})
	}
}

// TestRadicalCompositumPhase1 covers the Phase-1 full sign-graded basis decomposition for
// degree-2 monomial-denominator composita (Ferratica-uukm). The candidate now keeps
// cross terms sqrt(g_i)*sqrt(g_j) (the old separable candidate declined them via mixed=true),
// reforming each to the single radical sqrt(prod g_i). A genus/degree gate
// (maxReformedCrossRadicalDegree) declines high-genus reforms so they degrade to the generic
// integrator instead of stalling on a radical that was never in the input.
func TestRadicalCompositumPhase1(t *testing.T) {
	type tc struct {
		expr string
		want string // substring the result must contain ("" = bounded non-elementary is acceptable)
	}
	cases := []tc{
		// Existing separable wins must be preserved.
		{"1/2*(-2*sqrt(1+x^3)+5*x^4*sqrt(1+x^3)-3*x^2*sqrt(1-2*x+x^5))/(sqrt(1+x^3)*sqrt(1-2*x+x^5))", "sqrt(x^5 - 2*x + 1)"},
		{"1/(sqrt(1+x)*sqrt(1-x))", "arcsin(x)"},
		{"1/sqrt(x^2+1) + 1/sqrt(x^2+4)", "log("},
		// New: a low-genus cross term (degree-4 reform) integrates bounded (non-elementary here,
		// but via the correct full-basis decomposition, not a stall or a radical-var leak).
		{"sqrt(1+x^2)*sqrt(2+x^2)", ""},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() { r, _ := IntegrateString(c.expr, "x", NoOpTracer{}); done <- r }()
			select {
			case got := <-done:
				if strings.TrimSpace(got) == "" {
					t.Fatalf("empty result for %q", c.expr)
				}
				if containsExposedInternalVar(got, "x") || strings.Contains(got, "sqrt(y") {
					t.Fatalf("result for %q leaks a radical/internal variable: %q", c.expr, got)
				}
				if c.want != "" && !strings.Contains(got, c.want) {
					t.Fatalf("expected %q to contain %q, got %q", c.expr, c.want, got)
				}
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung", c.expr)
			}
		})
	}
}

// TestRadicalCompositumWrongAnswerGuardTightened pins the Ferratica-sz0s upgrade to the
// global radical wrong-answer guard. 1/((1+x^2)^(1/3)*(1+x)^(1/2)) is a genuine degree-6 compositum
// cross-term (non-elementary), but a heuristic path shipped the wrong closed form
// 2*sqrt(x+1)/cbrt(x^2+1). The original guard required a unanimous real-axis mismatch under a
// lenient 0.25·(1+|g|) threshold, which a single coincidental near-match near a singularity (x≈−0.29,
// where |g| is large so the threshold is large) defeated. The threshold is tightened to 0.05·(1+|g|)
// (a correct primitive still matches to ~1e-9, far below it), restoring a unanimous mismatch. The
// guard is also scoped to RADICAL integrands only (countRadicalOccurrences ≥ 1): off-axis sampling
// was rejected as unsafe (correct branch conventions diverge off the real axis), and the tight
// threshold must not second-guess non-radical results where unrelated engine inaccuracies the
// symbolic verifier accepts (e.g. a cos((-4)*x)-sign trig product-to-sum) would otherwise be flagged.
func TestRadicalCompositumWrongAnswerGuardTightened(t *testing.T) {
	// Since Ferratica-uzrxh the post-core AppellF1 route (integrate_appell_linear_quadratic.go)
	// answers this integrand with a special-function antiderivative certified by branch-aware complex
	// AD. That is not the wrong elementary form this test guards against: the elementary decline is
	// still a decline (a special-function answer is never a proof that no elementary one exists), and
	// the wrong closed form 2*sqrt(x+1)/cbrt(x^2+1) must still never ship. Either a decline or a
	// certified special-function answer is acceptable.
	outcome, err := IntegrateExpr("1/((1+x^2)^(1/3)*(1+x)^(1/2))", "x", DefaultIntegrateOptions())
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr failed: %v", err)
	}
	got := strings.TrimSpace(outcome.Formatted)
	if !IsNoElementaryAnswerOutput(got) {
		certifiedSpecial := outcome.Status == IntegrationStatusSuccess &&
			outcome.Semantics == IntegrationSemanticCertifiedSpecialFunction &&
			outcome.Certificate != nil && outcome.Certificate.Verified &&
			outcome.Certificate.Verification != nil && outcome.Certificate.Verification.Certifies() &&
			strings.Contains(got, "AppellF1(")
		if !certifiedSpecial {
			t.Fatalf("expected the wrong 2*sqrt(x+1)/cbrt(x^2+1) form suppressed to non-elementary (or a certified special-function answer), got %q (status %s, semantics %s)", got, outcome.Status, outcome.Semantics)
		}
	}
	// The Phase-3 cube-root-sum wrong answer must remain caught.
	// (Since tyluj a verified primitive is also acceptable; see TestRadicalCompositumWrongAnswerGuard.)
	gotCubeRootSum, _ := IntegrateString("1/((1+x)^(1/3)+x^(1/3))", "x", NoOpTracer{})
	requireSuppressedOrVerifiedCubeRootSum(t, gotCubeRootSum)
	// Correct primitives must survive — radical (degree-2, mixed-degree, rational-real) AND
	// non-radical (trig product-to-sum, which the radical guard must not touch).
	mustSurvive := []string{
		"1/(x^2*(1+x)^(1/3))", "(1+x)^(1/3)/x", "1/sqrt(x^3+x^2)", "1/(sqrt(1+x)+sqrt(1-x))",
		"x^2/(1+x^3)^(1/2) + x/(1+x^2)^(1/3)", "1/(x^4-x^2+1)", "1/(x^2+1)", "sqrt(1-x^2)",
		"1/((1+x^2)^(1/4)*x)", "1/(x*sqrt(1+x))", "sqrt(x)*sqrt(1+x)", "x/(1+x)^(1/3)",
		"x*(1+x^2)^(1/3) + x^2*(1+x^3)^(1/2)", "x^(1/15)*(1-x)^(1/20)",
		"sin(x)*sin(2*x)*sin(3*x)", "cos(3*x)*sin(x)", "sqrt(x)/(x^2+1)",
	}
	for _, expr := range mustSurvive {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("radical wrong-answer guard wrongly rejected a correct primitive for %q: got %q", expr, got)
			}
		})
	}
}

// requireSuppressedOrVerifiedCubeRootSum accepts the Phase-3 guard outcome for
// 1/((1+x)^(1/3)+x^(1/3)): either the result is suppressed to non-elementary, or it is a primitive
// whose derivative matches the integrand by independent complex AD on the positive real axis
// (where every principal cube root is real and continuous). The old wrong all-cbrt(x) closed form
// has no (1+x) dependence and fails this check.
func requireSuppressedOrVerifiedCubeRootSum(t *testing.T, got string) {
	t.Helper()
	if IsNoElementaryAnswerOutput(got) {
		return
	}
	v, err := verifyByComplexAD(got, "1/((1+x)^(1/3)+x^(1/3))", "x", nil, []float64{0.4, 0.7, 1.3, 1.9, 3.3})
	if err != nil || v.checked < 3 || v.worst > 1e-7 {
		t.Fatalf("1/((1+x)^(1/3)+x^(1/3)) returned %q, which is neither suppressed nor verified (err=%v, checked=%d, worst=%.3g)", got, err, v.checked, v.worst)
	}
}
