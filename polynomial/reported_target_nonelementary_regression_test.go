package polynomial_test

import (
	"fmt"
	"os"
	"strconv"
	"strings"
	"testing"
	"time"

	_ "ferratica/algebraic" // registers the algebraic integrator
	"ferratica/polynomial"
)

// Ferratica-5qyf. The reported target
//
//	int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^4)), x)
//
// produced NO OUTPUT AT ALL — measured past 60 minutes, killed. Three separate stages declined it
// on representation rather than mathematics, all keying on the same thing: sqrt(3) arrived as an
// algebraic TOWER GENERATOR y1 with ConstField nil, because integrateExprExactCore never asked for
// numeric-radical promotion. So the denominator was x^7 + (6*y1+10)*x^4 + x^3 + 6*y1 + 10, the
// residue elimination target was not reduced (deg 14 R(z) over 15 interpolation nodes instead of
// deg 6 over 7), residuePolynomialNeedsCoefficientField refused the K path, and the rational path
// failed with "coefficients must be rational numbers, not functions".
//
// With promotion the K path is reached, and the elementarity verdict now comes from mod-p
// divisor-order incompatibility instead of BuildSplitFieldComplete, which never finished.
//
// The verdict itself is independently established, twice over:
//   - exact arithmetic in Q(sqrt 3, sqrt(29+16*sqrt 3)): the naive height of n*[P+-P-] on
//     Y^2 = X^3 - 4X grows 13→34→151→639→2585→10341→41586→166568→666515 bits under doubling,
//     i.e. x4 each time, so the canonical height is positive and the class is NON-torsion;
//   - orders 10 (p=13), 6 (p=23), 26 (p=61), 58 (p=109) are pairwise incompatible for any single
//     global torsion order.
//
// Non-torsion of that place-pair class is exactly Trager's obstruction, so NO elementary
// primitive exists and "Non-elementary integral" is the correct answer, not a decline.
//
// In production that proof is the finite-place orbit certificate (algebraic/
// finite_place_orbit_certificate.go). Until Ferratica-5qyf's follow-up it reached the
// polynomial layer only as a reason STRING, with no typed certificate, so the outcome was
// classified unsupported and the CLI printed "Undecided". Only the string API's internal sentinel
// made this test look green. The certificate now travels as
// NonElementaryCertificate.FinitePlaceOrbitNonTorsion, and the outcome is proved_non_elementary.
//
// The linear-pole rows x+√2 and x+√3 have ONE residue orbit with rational coefficients, so neither
// the multi-orbit rescue nor the residue-lattice K path ever ran the certificate on them, and they
// printed "Undecided". Since Ferratica-xffvm the log part runs it on every orbit shape, over
// K = Q too, so they join the table with the same proof. Their rational sibling x+1 has compatible
// orders (its class [P₋ − P₊] has order 2), so that certificate declines on it. It is proved by a
// different certificate, the torsion log part (algebraic/quadratic_torsion_log_part.go): the
// generator u = (y + √2·(x² + x + 1))/(x + 1)² has div(u) = 2·(P₋ − P₊), and the remainder after
// (1/(2√2))·log(u) is exactly ½·dx/y, which no logarithmic part can cancel.

func reportedTargetBudget(d time.Duration) time.Duration {
	p := 1
	if v := strings.TrimSpace(os.Getenv("POLY_SHARD_PARALLELISM")); v != "" {
		if n, err := strconv.Atoi(v); err == nil && n > 1 {
			p = n
		}
	}
	const maxScale = 8
	if p > maxScale {
		p = maxScale
	}
	return d * time.Duration(p)
}

func integrateReportedTarget(t *testing.T, expr string, d time.Duration) string {
	t.Helper()
	type result struct {
		out string
		err error
	}
	ch := make(chan result, 1)
	go func() {
		out, err := polynomial.IntegrateString(expr, "x")
		ch <- result{out, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateString(%q): %v", expr, r.err)
		}
		return r.out
	case <-time.After(d):
		t.Fatalf("IntegrateString(%q) did not terminate within %s", expr, d)
		return ""
	}
}

func TestReportedTargetQuarticRadicalIsCertifiedNonElementary(t *testing.T) {
	cases := []struct {
		name string
		expr string
	}{
		// The reported target and its conjugate, (1-sqrt 3)^3 = 10 - 6*sqrt 3.
		{"reported target", "x/((10+x^3+6*sqrt(3))*sqrt(1+x^4))"},
		{"conjugate constant", "x/((10+x^3-6*sqrt(3))*sqrt(1+x^4))"},
		// Same finite poles, but x^4 in the numerator gives f dx a NONZERO residue at the places
		// over x = infinity. The Hensel isolation witness (Ferratica-89ww) puts every such
		// residue in Q_p (degree-one places, residues in K) while the orbit's +-r is not, so the
		// verdict needs no residue-at-infinity computation.
		{"nonzero residue at infinity", "x^4/((10+x^3+6*sqrt(3))*sqrt(1+x^4))"},
		// Ferratica-xffvm: one pole place pair, one residue orbit z² − r² with RATIONAL
		// coefficients (r² = 3/10 and 2/5). Orders of [P₊−P₋]: x+√3 10 (p=13), 6 (p=37), 18 (p=71);
		// x+√2 4 (p=31), 6 (p=71), 10 (p=79); incompatible, so the class is non-torsion.
		{"linear pole sqrt3", "x/((x+sqrt(3))*sqrt(1+x^4))"},
		{"linear pole sqrt2", "x/((x+sqrt(2))*sqrt(1+x^4))"},
		// Variations: another algebraic constant, other radicands x⁴ + A, and K = Q, where the
		// certificate holds verbatim (SOUNDNESS (f) in algebraic/finite_place_orbit_certificate.go).
		{"linear pole sqrt5", "x/((x+sqrt(5))*sqrt(1+x^4))"},
		{"linear pole sqrt2, radicand x^4+2", "x/((x+sqrt(2))*sqrt(x^4+2))"},
		{"linear pole sqrt3, radicand x^4-1", "x/((x+sqrt(3))*sqrt(x^4-1))"},
		{"linear pole over Q", "x/((x+2)*sqrt(1+x^4))"},
		{"linear pole over Q, constant numerator", "1/((x+2)*sqrt(1+x^4))"},
		// Torsion residue divisor, proved by the torsion log-part certificate instead (see the file
		// comment): the rational linear pole, and variations where [D_z - iota(D_z)] is torsion too.
		{"rational linear pole", "x/((x+1)*sqrt(1+x^4))"},
		{"rational linear pole, constant numerator", "1/((x+1)*sqrt(1+x^4))"},
		// x -> -x is an automorphism of y^2 = x^4 + 1.
		{"mirrored rational linear pole", "x/((x-1)*sqrt(1+x^4))"},
		// (a*x + b)/((x+1)*y) has holomorphic remainder ((a+b)/2)*dx/y; a = 1, b = 2.
		{"rational linear pole, linear numerator", "(x+2)/((x+1)*sqrt(1+x^4))"},
		// x = 2s carries this to the target on y^2 = x^4 + 1.
		{"scaled curve", "x/((x+2)*sqrt(x^4+16))"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			// Deliberately NOT parallel: these share a process with the cubic sibling's
			// wall-clock guard below, and interleaving made that guard measure contention
			// rather than the integration.
			got := integrateReportedTarget(t, tc.expr, reportedTargetBudget(120*time.Second))
			// The exact verdict text, which claims a proof (UndecidedIntegralText must fail here), or a certified
			// special-function antiderivative with the proof made at the core level.
			assertReportedTargetVerdictOrSpecial(t, tc.expr, got)
		})
	}
}

// TestReportedTargetProvedVerdictCrossesThePublicBoundary pins WHY the reported target prints the
// verdict: the outcome itself is proved_non_elementary, carries the certificate's reason, and its
// trace labels the step "Certified verdict" with the good-reduction witness. Before the fix the
// same integrand came back status=unsupported with an empty NonElementaryReason (the CLI printed
// "Undecided"), while the core's trace already said "Certified verdict". One row only: each costs
// ~13s, and the conjugate and x^4 rows reach the same certificate (TestReportedTargetQuartic...).
func TestReportedTargetProvedVerdictCrossesThePublicBoundary(t *testing.T) {
	const expr = "x/((10+x^3+6*sqrt(3))*sqrt(1+x^4))"
	out := integrateReportedTargetOutcome(t, expr, reportedTargetBudget(120*time.Second))
	if out.Formatted != "Non-elementary integral" {
		t.Fatalf("%s: formatted %q, want the verdict", expr, out.Formatted)
	}
	if out.Status != polynomial.IntegrationStatusNonElementary ||
		out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("%s: status=%q semantics=%q, want %q/%q", expr, out.Status, out.Semantics,
			polynomial.IntegrationStatusNonElementary, polynomial.IntegrationSemanticProvedNonElementary)
	}
	if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "Hensel witness") {
		t.Fatalf("%s: the finite-place certificate's reason did not reach the outcome: %+v", expr, out.ExactResult)
	}
	var verdict, witness bool
	for _, e := range out.Trace {
		switch e.Title {
		case "Certified verdict":
			verdict = verdict || strings.Contains(e.Description, "Hensel witness")
		case "Good-reduction witness":
			witness = witness || strings.Contains(e.Description, "Jac(F_")
		}
	}
	if !verdict || !witness {
		t.Fatalf("%s: trace lacks the certified verdict (%v) or its good-reduction witness (%v)", expr, verdict, witness)
	}
}

// TestReportedTargetSingleOrbitProofIsTheFinitePlaceCertificate pins WHY the single-orbit rows print
// the verdict (Ferratica-xffvm): the outcome is proved_non_elementary and carries the
// finite-place orbit certificate, with its Hensel witness and good-reduction orders, over K = Q(√2)
// with a rational residue polynomial and over K = Q. Before, both came back undecided.
func TestReportedTargetSingleOrbitProofIsTheFinitePlaceCertificate(t *testing.T) {
	for _, expr := range []string{"x/((x+sqrt(2))*sqrt(1+x^4))", "x/((x+2)*sqrt(1+x^4))"} {
		out := integrateReportedTargetCoreOutcome(t, expr, reportedTargetBudget(120*time.Second))
		assertReportedTargetProved(t, expr, out)
		if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "Hensel witness") {
			t.Fatalf("%s: the finite-place certificate's reason did not reach the outcome: %+v", expr, out.ExactResult)
		}
		witness := false
		for _, e := range out.Trace {
			if e.Title == "Good-reduction witness" && strings.Contains(e.Description, "Jac(F_") {
				witness = true
			}
		}
		if !witness {
			t.Fatalf("%s: trace lacks the good-reduction witness", expr)
		}
		assertReportedTargetPublicOutcome(t, expr)
	}
}

// TestReportedTargetTorsionLogPartProofCrossesThePublicBoundary pins WHY the rational linear-pole
// row prints the verdict: the outcome is proved_non_elementary with the torsion log-part
// certificate's reason, and the trace shows "Certified verdict" and the "Torsion log part" step.
//
// The row's class [P₊−P₋] on y² = x⁴ + 1 has order 2 at every usable prime up to 199, so no
// non-torsion certificate can decide it; it is 2-torsion, and the certificate exhibits the
// generator. The involution σ: x ↦ 1/x, y ↦ y/x² explains the verdict independently: it fixes P±
// and gives ω − σω = dx/y for ω = x dx/((x+1)y). If ω = dh + Σ cᵢ·dlog vᵢ, the residue-free
// combination Σ cᵢ·dlog(vᵢ/σvᵢ) vanishes (Trager printed p.273), so dx/y = d(h − σh) would be
// exact, and a nonzero holomorphic differential never is.
func TestReportedTargetTorsionLogPartProofCrossesThePublicBoundary(t *testing.T) {
	const expr = "x/((x+1)*sqrt(1+x^4))"
	out := integrateReportedTargetCoreOutcome(t, expr, reportedTargetBudget(120*time.Second))
	assertReportedTargetProved(t, expr, out)
	if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "quadratic_torsion_log_part") {
		t.Fatalf("%s: the torsion certificate's reason did not reach the outcome: %+v", expr, out.ExactResult)
	}
	var verdict, torsion bool
	for _, e := range out.Trace {
		switch e.Title {
		case "Certified verdict":
			verdict = verdict || strings.Contains(e.Description, "torsion log part")
		case "Torsion log part":
			torsion = torsion || strings.Contains(e.Description, "l = 2")
		}
	}
	if !verdict || !torsion {
		t.Fatalf("%s: trace lacks the certified verdict (%v) or the torsion log part (%v)", expr, verdict, torsion)
	}
	assertReportedTargetPublicOutcome(t, expr)
}

// TestReportedTargetTorsionOrdersBeyondTheOldCap pins rows whose residue classes have torsion orders
// 9 and 12, which the torsion log part's former 16-row search cap (l <= 8 for a linear pole) missed,
// so they printed "Undecided". The good-reduction bound (algebraic/quadratic_torsion_order_bound.go,
// Trager Ch.6 Cor 6.5) pins the order from two reductions and the route searches that one order.
// The curves: y² = x³ − 39x² + 288x + 2304 has P₀ = (0, 48) of order 9 and [P − ι(P)] = 2P; the
// quartic is a model of a Kubert curve with Z/12 on which [P₊ − P₋] at x = −9 has order 12. Order 10
// and the other variations are pinned at the route level (algebraic/quadratic_torsion_order_bound_test.go);
// each row here costs 3-10 s end to end.
func TestReportedTargetTorsionOrdersBeyondTheOldCap(t *testing.T) {
	for _, tc := range []struct {
		expr  string
		order int
	}{
		{"1/(x*sqrt(x^3-39*x^2+288*x+2304))", 9},
		{"1/((x+9)*sqrt(x^4+222*x^2+2880*x+3681))", 12},
	} {
		out := integrateReportedTargetCoreOutcome(t, tc.expr, reportedTargetBudget(120*time.Second))
		assertReportedTargetProved(t, tc.expr, out)
		if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "quadratic_torsion_log_part") {
			t.Fatalf("%s: the torsion certificate's reason did not reach the outcome: %+v", tc.expr, out.ExactResult)
		}
		want := fmt.Sprintf("l = %d, the only order allowed by", tc.order)
		pinned := false
		for _, e := range out.Trace {
			if e.Title == "Torsion log part" && strings.Contains(e.Description, want) && strings.Contains(e.Description, "Cor 6.5") {
				pinned = true
			}
		}
		if !pinned {
			t.Fatalf("%s: trace lacks the torsion log part at the pinned order %d", tc.expr, tc.order)
		}
		assertReportedTargetPublicOutcome(t, tc.expr)
	}
}

// TestReportedTargetTorsionLogPartElementaryControls are the elementary members of the same family:
// (x - 1)/((x+1)*sqrt(1+x^4)) = (1/sqrt2)*log((y + sqrt2*(x^2+x+1))/(x+1)^2) up to a constant, and its
// mirror. The torsion log part is COMPLETE there (zero remainder), so the route declines and the
// elementary routes answer; a verdict or an undecided text here would be a soundness or coverage
// regression.
func TestReportedTargetTorsionLogPartElementaryControls(t *testing.T) {
	for _, expr := range []string{
		"(x-1)/((x+1)*sqrt(1+x^4))",
		"(x+1)/((x-1)*sqrt(1+x^4))",
	} {
		out := integrateReportedTargetOutcome(t, expr, reportedTargetBudget(120*time.Second))
		if out.Status != polynomial.IntegrationStatusSuccess ||
			out.Semantics != polynomial.IntegrationSemanticProvedElementary {
			t.Fatalf("%s: status=%q semantics=%q formatted=%q, want a verified elementary answer",
				expr, out.Status, out.Semantics, out.Formatted)
		}
		if !strings.Contains(out.Formatted, "log") {
			t.Fatalf("%s: formatted %q, want the logarithmic primitive", expr, out.Formatted)
		}
	}
}

// TestReportedTargetGeneralHyperellipticIsCertifiedNonElementary pins the finite-place orbit
// certificate on curves other than y² = x⁴ + A (Ferratica-89ww follow-up). The genus-2 row
// 1/((x−1)·√(x⁶+1)) printed "Undecided" until then: its class [P₊ − P₋] has orders 6 mod 7 and 9 mod
// 17 (9 mod 17 and 21 mod 41 also by Cantor's algorithm, independently of this code), so it is
// non-torsion by Trager Cor 6.5 (printed p.283), and the Hensel witness isolates its residue. The
// variations cover genus 1 to 3, odd and even degree (one ι-fixed place over ∞, or two places), a
// non-square leading coefficient (holomorphic at ∞, or lc a square at the witness prime), and
// residue orbits over K = Q and K = Q(√d) with rational and with irrational coefficients. Each row's
// certificate is pinned in algebraic/finite_place_orbit_general_curve_test.go; the genus-3
// odd-degree row needs primes 41 and 97 and costs about 5 s, the x+1+√2 row about 6 s.
func TestReportedTargetGeneralHyperellipticIsCertifiedNonElementary(t *testing.T) {
	for _, expr := range []string{
		"1/((x-1)*sqrt(x^6+1))",
		"x/((x+2)*sqrt(x^6+1))",
		"1/((x-1)*sqrt(x^5+1))",
		"1/((x-1)*sqrt(x^7+1))",
		"1/((x-1)*sqrt(x^8+1))",
		"1/((x-1)*sqrt(x^3+2))",
		"1/((x-1)*sqrt(2*x^6+1))",
		"x^4/((x-1)*sqrt(2*x^6+1))",
		"x/((x+sqrt(3))*sqrt(x^6+1))",
		"x/((x+1+sqrt(2))*sqrt(x^6+1))",
	} {
		got := integrateReportedTarget(t, expr, reportedTargetBudget(120*time.Second))
		assertReportedTargetVerdictOrSpecial(t, expr, got)
	}
}

// TestReportedTargetGenusTwoProofCrossesThePublicBoundary pins WHY the genus-2 target prints the
// verdict: the outcome is proved_non_elementary with the finite-place certificate's reason, which
// names the curve, and the trace's good-reduction witness shows the orders in Jac(F_7) and Jac(F_17).
func TestReportedTargetGenusTwoProofCrossesThePublicBoundary(t *testing.T) {
	const expr = "1/((x-1)*sqrt(x^6+1))"
	out := integrateReportedTargetCoreOutcome(t, expr, reportedTargetBudget(120*time.Second))
	assertReportedTargetProved(t, expr, out)
	if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "Hensel witness") ||
		!strings.Contains(out.ExactResult.NonElementaryReason, "genus 2") {
		t.Fatalf("%s: the finite-place certificate's reason did not reach the outcome: %+v", expr, out.ExactResult)
	}
	witness := false
	for _, e := range out.Trace {
		if e.Title == "Good-reduction witness" && strings.Contains(e.Description, "Jac(F_7)") &&
			strings.Contains(e.Description, "Jac(F_17)") && strings.Contains(e.Description, "x^6 + 1") {
			witness = true
		}
	}
	if !witness {
		t.Fatalf("%s: trace lacks the good-reduction witness on y² = x⁶ + 1", expr)
	}
	assertReportedTargetPublicOutcome(t, expr)
}

// TestReportedTargetOutsideBothCertificatesStaysUndecided keeps a decline control for the trace
// label now that every linear-pole row above is proved. The row is outside both certificates' scope
// for a mathematical reason, not a coverage one: on y² = 2x⁶ + 6, x⁴ dx/((x−1)·y) has residues
// ±1/(2√2) at (1, ±√8) and ∓1/√2 at the two places over x = ∞ (in t = 1/x, f = (√2/2)(1 + t + …)).
// The finite residue is a rational multiple of the infinite one, so the divisor that Trager's
// criterion (printed p.273) makes torsion is P₊ − P₋ ∓ 2(∞₊ − ∞₋), not P₊ − P₋. The finite-place
// certificate's isolation fails, and it declines, through the condition that the leading
// coefficient 2 be a square at the witness prime (algebraic/finite_place_orbit_certificate.go,
// SOUNDNESS (d)). The torsion log part only builds generators of D_z − ι(D_z). The core's remainder
// completions decline, and a decline proves nothing unless the subtracted terms carry the residue
// divisor and the non-exactness is proved (Trager printed pp.273-274). The trace must say so rather
// than "Certified verdict". If a future route decides this row, flip it into a proved or elementary
// table with that route's own pin.
func TestReportedTargetOutsideBothCertificatesStaysUndecided(t *testing.T) {
	cases := []struct {
		name string
		expr string
	}{
		{"finite residue a rational multiple of a residue at infinity", "x^4/((x-1)*sqrt(2*x^6+6))"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			// Core level: neither a proof nor an elementary answer, and the decline is labelled as such. With the
			// heuristics off the steps reach only the outcome's collected trace, so the titles are read from it.
			out, err := polynomial.IntegrateExpr(tc.expr, "x", reportedTargetCoreOptions())
			if err != nil || out == nil {
				t.Fatalf("%s: core-level IntegrateExpr: %v", tc.expr, err)
			}
			core := &reportedTargetTitleTracer{}
			for _, e := range out.Trace {
				core.AddStep(e.Title, e.Description, "")
			}
			if out.Status == polynomial.IntegrationStatusSuccess || out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: core-level status=%q semantics=%q, want an undecided outcome", tc.expr, out.Status, out.Semantics)
			}
			if !core.has("Undecided (no certificate)") {
				t.Fatalf("%s: core-level trace does not label the decline: %v", tc.expr, core.titles)
			}
			// The public text (CLI, REPL, and the string APIs since publicIntegrationText): undecided, or a certified
			// special-function antiderivative, which decides nothing about elementarity. Never a certified verdict.
			tr := &reportedTargetTitleTracer{}
			got, err := polynomial.IntegrateStringWithRenderMode(tc.expr, "x",
				polynomial.AlgebraicLogDisplayExplicit, polynomial.OutputSyntaxText, tr)
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if got != polynomial.UndecidedIntegralText && !reportedTargetSpecialAnswer(tc.expr, got) {
				t.Fatalf("%s: expected %q or a certified special-function antiderivative, got: %s", tc.expr, polynomial.UndecidedIntegralText, got)
			}
			for _, title := range append(append([]string{}, core.titles...), tr.titles...) {
				if title == "Certified verdict" {
					t.Fatalf("%s: trace claims a certified verdict for an undecided outcome: %v", tc.expr, tr.titles)
				}
			}
		})
	}
}

// reportedTargetTitleTracer records step titles.
type reportedTargetTitleTracer struct{ titles []string }

func (r *reportedTargetTitleTracer) AddStep(title, description, formula string) {
	r.titles = append(r.titles, title)
}
func (r *reportedTargetTitleTracer) PushSection(string)        {}
func (r *reportedTargetTitleTracer) PopSection()               {}
func (r *reportedTargetTitleTracer) SetIntegrationVar(string)  {}
func (r *reportedTargetTitleTracer) GetIntegrationVar() string { return "x" }
func (r *reportedTargetTitleTracer) Progress(string)           {}
func (r *reportedTargetTitleTracer) has(title string) bool {
	for _, t := range r.titles {
		if t == title {
			return true
		}
	}
	return false
}

func integrateReportedTargetOutcome(t *testing.T, expr string, d time.Duration) *polynomial.IntegrationOutcome {
	t.Helper()
	return integrateReportedTargetOutcomeWith(t, expr, d, nil)
}

// RUBI batch 21 (user decision 2026-11-21). The full pipeline could follow the exact core's proof that no
// ELEMENTARY antiderivative exists with a certified special-function antiderivative (Appell F1 from the binomial
// carrier routes, Legendre F, E, Pi from the cubic and quartic elliptic routes), and that answer was then the public
// one. The pins below therefore accept such an answer from the full pipeline, and pin the PROOF at the core level:
// IntegrateExpr with AllowHeuristics off, which skips the pre-exact heuristics, the post-failure chain and every
// special-function route, and is where the certificates in this file are made.
//
// User decision 2026-11-25 (Ferratica-d3ix8): the quartic elliptic route (batch 20), the even-quartic
// reparametrization and the quadratic-power route (batch 21, Appell F1) no longer follow a proof; the other
// special-function routes still may. The x^4 + A and sextic rows here that those routes answered now print the verdict.

// reportedTargetCoreOptions are the options of the core-level run.
func reportedTargetCoreOptions() *polynomial.IntegrateOptions {
	opts := polynomial.DefaultIntegrateOptions()
	opts.AllowHeuristics = false
	return opts
}

// integrateReportedTargetCoreOutcome is integrateReportedTargetOutcome at the core level.
func integrateReportedTargetCoreOutcome(t *testing.T, expr string, d time.Duration) *polynomial.IntegrationOutcome {
	t.Helper()
	return integrateReportedTargetOutcomeWith(t, expr, d, reportedTargetCoreOptions())
}

// reportedTargetSpecialAnswer reports a special-function antiderivative that the branch-aware complex-AD certificate
// confirms against the integrand, while rejecting an 11/10-scaled copy (the certificate discriminates here).
func reportedTargetSpecialAnswer(expr, got string) bool {
	return polynomial.CertifiesSpecialFunctionAntiderivative(expr, got, "x") &&
		!polynomial.CertifiesSpecialFunctionAntiderivative(expr, "(11/10)*("+got+")", "x")
}

// assertReportedTargetProved fails unless the outcome is the proved verdict.
func assertReportedTargetProved(t *testing.T, expr string, out *polynomial.IntegrationOutcome) {
	t.Helper()
	if out.Formatted != "Non-elementary integral" {
		t.Fatalf("%s: formatted %q, want the verdict", expr, out.Formatted)
	}
	if out.Status != polynomial.IntegrationStatusNonElementary ||
		out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("%s: status=%q semantics=%q, want %q/%q", expr, out.Status, out.Semantics,
			polynomial.IntegrationStatusNonElementary, polynomial.IntegrationSemanticProvedNonElementary)
	}
}

// assertReportedTargetVerdictOrSpecial checks a public text: the verdict "Non-elementary integral" (printed only for a
// proved outcome, publicIntegrationText), or a certified special-function antiderivative, in which case the core-level
// run must still prove the verdict. UndecidedIntegralText, an elementary answer and an uncertified one fail.
func assertReportedTargetVerdictOrSpecial(t *testing.T, expr, got string) {
	t.Helper()
	if got == "Non-elementary integral" {
		return
	}
	if !reportedTargetSpecialAnswer(expr, got) {
		t.Fatalf("%s: expected the certified verdict %q or a certified special-function antiderivative, got: %s",
			expr, "Non-elementary integral", got)
	}
	assertReportedTargetProved(t, expr, integrateReportedTargetCoreOutcome(t, expr, reportedTargetBudget(120*time.Second)))
}

// assertReportedTargetPublicOutcome checks the full pipeline's outcome of a row whose proof is pinned at the core
// level: the proved verdict, or a certified special-function antiderivative.
func assertReportedTargetPublicOutcome(t *testing.T, expr string) {
	t.Helper()
	out := integrateReportedTargetOutcome(t, expr, reportedTargetBudget(120*time.Second))
	if out.Formatted == "Non-elementary integral" {
		assertReportedTargetProved(t, expr, out)
		return
	}
	if out.Status != polynomial.IntegrationStatusSuccess ||
		out.Semantics != polynomial.IntegrationSemanticCertifiedSpecialFunction || !reportedTargetSpecialAnswer(expr, out.Formatted) {
		t.Fatalf("%s: status=%q semantics=%q formatted=%.200q, want the verdict or a certified special-function antiderivative",
			expr, out.Status, out.Semantics, out.Formatted)
	}
}

func integrateReportedTargetOutcomeWith(t *testing.T, expr string, d time.Duration, opts *polynomial.IntegrateOptions) *polynomial.IntegrationOutcome {
	t.Helper()
	type result struct {
		out *polynomial.IntegrationOutcome
		err error
	}
	ch := make(chan result, 1)
	go func() {
		out, err := polynomial.IntegrateExpr(expr, "x", opts)
		ch <- result{out, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil || r.out == nil {
			t.Fatalf("IntegrateExpr(%q): %v", expr, r.err)
		}
		return r.out
	case <-time.After(d):
		t.Fatalf("IntegrateExpr(%q) did not terminate within %s", expr, d)
		return nil
	}
}

// TestReportedTargetMixedYDegreeIsCertifiedNonElementary: a y⁰ part next to a proved y¹ part. The
// finite-place orbit certificate needs a numerator odd in y, so x/((x+√2)·√(1+x⁴)) + 1/(x+√2)
// (residues 1 ± r instead of ±r) printed "Undecided". Trager App. A.1 (printed pp.289-290; Ch.5
// §5.4, printed p.278): on y² = F(x), σ: y ↦ −y commutes with D, so an elementary integrand would
// have an elementary y¹ component. The core therefore decides the y¹ component alone when the
// whole integrand ends undecided, and its proof is a proof for the integrand
// (algebraic/y_degree_component_split.go, Ferratica-hdq3o). Each row printed "Undecided" before.
func TestReportedTargetMixedYDegreeIsCertifiedNonElementary(t *testing.T) {
	cases := []struct {
		name, expr string
	}{
		{"reported row", "x/((x+sqrt(2))*sqrt(1+x^4)) + 1/(x+sqrt(2))"},
		{"one fraction", "(x+sqrt(1+x^4))/((x+sqrt(2))*sqrt(1+x^4))"},
		{"polynomial y⁰ part", "x/((x+sqrt(3))*sqrt(1+x^4)) + x^2"},
		{"radicand x^4+2", "x/((x+sqrt(2))*sqrt(x^4+2)) + 1/x"},
		{"over Q", "x/((x+2)*sqrt(1+x^4)) + 1/(x+2)"},
		{"over Q, y⁰ pole elsewhere", "1/((x+2)*sqrt(1+x^4)) + 3/(x-5)"},
		{"over Q, arctangent y⁰ part", "x/((x+2)*sqrt(1+x^4)) + 1/(x^2+1)"},
		{"algebraic constant in the y⁰ part only", "x/((x+sqrt(2))*sqrt(1+x^4)) + sqrt(2)/(x^2+2)"},
		// u = exp(x): the core integrates (1/((u+2)√(1+u⁴)) + 1/(u+2)) du.
		{"exponential base", "exp(x)/((exp(x)+2)*sqrt(1+exp(4*x))) + exp(x)/(exp(x)+2)"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			// Sequential, as in TestReportedTargetQuarticRadicalIsCertifiedNonElementary: the budget
			// must measure the integration, not contention.
			got := integrateReportedTarget(t, tc.expr, reportedTargetBudget(120*time.Second))
			assertReportedTargetVerdictOrSpecial(t, tc.expr, got)
		})
	}
}

// TestReportedTargetMixedYDegreeProofIsTheComponentCertificate pins WHY the mixed row prints the
// verdict: proved_non_elementary semantics, a reason naming App. A.1 and the component's Hensel
// witness, and a trace that shows the y-degree component and its good-reduction orders.
func TestReportedTargetMixedYDegreeProofIsTheComponentCertificate(t *testing.T) {
	const expr = "x/((x+sqrt(2))*sqrt(1+x^4)) + 1/(x+sqrt(2))"
	out := integrateReportedTargetOutcome(t, expr, reportedTargetBudget(120*time.Second))
	if out.Formatted != "Non-elementary integral" {
		t.Fatalf("%s: formatted %q, want the verdict", expr, out.Formatted)
	}
	if out.Status != polynomial.IntegrationStatusNonElementary ||
		out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("%s: status=%q semantics=%q, want %q/%q", expr, out.Status, out.Semantics,
			polynomial.IntegrationStatusNonElementary, polynomial.IntegrationSemanticProvedNonElementary)
	}
	if out.ExactResult == nil {
		t.Fatalf("%s: no exact result", expr)
	}
	for _, want := range []string{"Trager App. A.1", "Hensel witness"} {
		if !strings.Contains(out.ExactResult.NonElementaryReason, want) {
			t.Fatalf("%s: the reason lacks %q: %q", expr, want, out.ExactResult.NonElementaryReason)
		}
	}
	var component, witness bool
	for _, e := range out.Trace {
		switch e.Title {
		case "y-degree component (Trager App. A.1)":
			component = true
		case "Good-reduction witness":
			witness = witness || strings.Contains(e.Description, "Jac(F_")
		}
	}
	if !component || !witness {
		t.Fatalf("%s: trace lacks the y-degree component (%v) or its good-reduction witness (%v)", expr, component, witness)
	}
}

// TestReportedTargetMixedYDegreeElementaryStillIntegrates: an elementary y⁰ part plus an
// elementary y¹ part keeps its primitive. The x+1 row's y¹ component, which used to stand here as
// undecided, is now proved by the torsion log part (TestReportedTargetTorsionLogPartProofCrossesThe
// PublicBoundary), so the mixed integrand is proved through the split (Trager App. A.1). The primitives are the pre-change output, checked by hand: d/dx (1/2)·log(x² + y) =
// x/y for y² = x⁴ + 1, and likewise with u = exp(x). The first row used to be integrated term by
// term in the polynomial layer; the core now integrates it through the split's assembled sum
// (TestReportedTargetMixedYDegreeSingleFractionIntegratesInTheCore), to the same text. The exp row
// used to fall through the core to the term-by-term rescue, which printed exp(2*x). Now the
// pre-exact route for one exponential carrier answers it first: its image on the carrier
// u = exp(x), u/√(1+u⁴) + 1/(u+1), integrates through the split, and the route substitutes back
// in its own exp(x)^k style (the style it already printed for exp(x)/√(1+exp(2x)) on the PR #238
// base). The answer is the same function, accepted by the route's exact field certificate.
func TestReportedTargetMixedYDegreeElementaryStillIntegrates(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"x/sqrt(1+x^4) + 1/(x+1)", "(1/2)*log(x^2 + sqrt(x^4 + 1)) + log(1 + x)"},
		{"x^3/sqrt(1+x^4) + 1/x", "(1/2)*sqrt(x^4 + 1) + log(x)"},
		{"(x+sqrt(1+x^4))/sqrt(1+x^4)", "x + (1/2)*log(x^2 + sqrt(x^4 + 1))"},
		{"exp(2*x)/sqrt(1+exp(4*x)) + exp(x)/(exp(x)+1)", "(1/2)*log(exp(x)^2 + sqrt(exp(x)^4 + 1)) + log(1 + exp(x))"},
	} {
		got := integrateReportedTarget(t, tc.expr, reportedTargetBudget(120*time.Second))
		if got != tc.want {
			t.Fatalf("%s: expected %q, got: %s", tc.expr, tc.want, got)
		}
	}

	const mixed = "x/((x+1)*sqrt(1+x^4)) + 1/(x+1)"
	out := integrateReportedTargetCoreOutcome(t, mixed, reportedTargetBudget(120*time.Second))
	assertReportedTargetProved(t, mixed, out)
	assertReportedTargetPublicOutcome(t, mixed)
	if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "Trager App. A.1") ||
		!strings.Contains(out.ExactResult.NonElementaryReason, "torsion log part") {
		t.Fatalf("%s: the verdict did not come through the y¹ component's torsion proof: %+v", mixed, out.ExactResult)
	}
}

// TestReportedTargetMixedYDegreeSingleFractionIntegratesInTheCore: the other half of the y-degree
// split (algebraic/y_degree_component_split.go, Ferratica-hdq3o). x/√(1+x⁴) + 1/(x+1) as
// ONE fraction ends undecided in the whole-integrand pipeline, and the polynomial layer's
// term-by-term rescue sees a single summand, so it printed "Undecided". Over K(x) the y⁰ part
// always has an elementary integral (Bronstein Ch.2, Thm 2.4.1, printed p.47), so when the y¹
// component integrates on its own, the core returns the sum, accepted only after exact
// differentiation in the function field. Every row printed "Undecided" on the PR #238 base; the
// variations change the y⁰ part (arctangent, an algebraic constant, a parameter, root sums over a
// real quadratic and an irreducible cubic), the radicand and the genus. The outcome must be a
// verified success, and the printed primitive must itself differentiate back to the integrand
// (VerifyByDifferentiation; the tamper row is its control). The root-sum rows matter most: the
// core's exact check certifies the terms, not their rendering (CertifiedInFunctionField skips the
// string verifier), and their real log/arctan form depends on LogTerm.BaseFieldArgument.
func TestReportedTargetMixedYDegreeSingleFractionIntegratesInTheCore(t *testing.T) {
	cases := []struct{ name, expr, want string }{
		{"reported target", "(x^2 + x + sqrt(1+x^4))/((x+1)*sqrt(1+x^4))",
			"(1/2)*log(x^2 + sqrt(x^4 + 1)) + log(1 + x)"},
		{"arctangent y⁰ part", "(x^3 + x + sqrt(1+x^4))/((x^2+1)*sqrt(1+x^4))",
			"(1/2)*log(x^2 + sqrt(x^4 + 1)) + arctan(x)"},
		{"algebraic constant", "(x^2 + x*sqrt(2) + sqrt(1+x^4))/((x+sqrt(2))*sqrt(1+x^4))",
			"(1/2)*log(x^2 + sqrt(x^4 + 1)) + log(sqrt(2) + x)"},
		{"parameter in the y⁰ part", "(x^2 + x + a*sqrt(1+x^4))/((x+1)*sqrt(1+x^4))",
			"(1/2)*log(x^2 + sqrt(x^4 + 1)) + a*log(1 + x)"},
		{"radicand x⁴ − 1", "(x^2 + x + sqrt(x^4-1))/((x+1)*sqrt(x^4-1))",
			"(1/2)*log(x^2 + sqrt(x^4 - 1)) + log(1 + x)"},
		{"genus 2", "(x^3 + x^2 + sqrt(1+x^6))/((x+1)*sqrt(1+x^6))",
			"(1/3)*log(x^3 + sqrt(x^6 + 1)) + log(1 + x)"},
		{"root sum over a real quadratic", "(x^3 - 2*x + sqrt(1+x^4))/((x^2-2)*sqrt(1+x^4))",
			"(1/2)*log(x^2 + sqrt(x^4 + 1)) + (1/2)/sqrt(2)*log((sqrt(2) - x)/(sqrt(2) + x))"},
		{"root sum over an irreducible cubic", "(x^4 + 2*x + sqrt(1+x^4))/((x^3+2)*sqrt(1+x^4))",
			"(1/2)*log(x^2 + sqrt(x^4 + 1)) + cbrt(1/108)*log(x + 6*cbrt(1/108)) + (-1/2)*cbrt(1/108)*log((x - ((-6)*(-cbrt(1/108)))/2)^2 + (((-6)*sqrt(3)*cbrt(1/108))/2)^2) - (2*sqrt(3)*cbrt(1/108))/2*arctan((x - ((-6)*(-cbrt(1/108)))/2)/(((-6)*sqrt(3)*cbrt(1/108))/2))"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			out := integrateReportedTargetOutcome(t, tc.expr, reportedTargetBudget(120*time.Second))
			if out.Formatted != tc.want {
				t.Fatalf("%s: formatted %q, want %q", tc.expr, out.Formatted, tc.want)
			}
			if out.Status != polynomial.IntegrationStatusSuccess ||
				out.Semantics != polynomial.IntegrationSemanticProvedElementary {
				t.Fatalf("%s: status=%q semantics=%q, want %q/%q", tc.expr, out.Status, out.Semantics,
					polynomial.IntegrationStatusSuccess, polynomial.IntegrationSemanticProvedElementary)
			}
			if out.ExactResult == nil || !out.ExactResult.CertifiedInFunctionField {
				t.Fatalf("%s: the core's exact verification did not reach the outcome: %+v", tc.expr, out.ExactResult)
			}
			if out.Certificate == nil || out.Certificate.Verification == nil ||
				out.Certificate.Verification.Kind() != polynomial.VerdictVerified {
				t.Fatalf("%s: the outcome is not verified: %+v", tc.expr, out.Certificate)
			}
			sum := false
			for _, e := range out.Trace {
				sum = sum || (e.Title == "y-degree sum" && strings.Contains(e.Description, "verified exactly"))
			}
			if !sum {
				t.Fatalf("%s: the trace lacks the split's verified sum", tc.expr)
			}
			// The printed primitive of the cubic row carries the algebraic constants cbrt(1/108) and sqrt(3),
			// which the branch-safe certificate does not admit yet (Ferratica-si7ut): the
			// principal-branch audit keeps its record as a sample (Ferratica-zajtn). The outcome's
			// own certificate, checked above, is unaffected.
			if v := polynomial.VerifyByDifferentiation(tc.expr, out.Formatted, "x"); v.Kind() != polynomial.VerdictVerified &&
				v.Kind() != polynomial.VerdictNumericallyConsistent {
				t.Fatalf("%s: the printed primitive does not differentiate to the integrand: %v (%v)", tc.expr, v.Kind(), v.Error)
			}
		})
	}

	// Tamper controls for the printed-primitive check above: a wrong log coefficient, and the
	// root-sum rows with the sign of a conjugate-pair term flipped.
	for _, tc := range []struct{ expr, wrong string }{
		{"(x^2 + x + sqrt(1+x^4))/((x+1)*sqrt(1+x^4))", "(1/2)*log(x^2 + sqrt(x^4 + 1)) + 2*log(1 + x)"},
		{"(x^3 - 2*x + sqrt(1+x^4))/((x^2-2)*sqrt(1+x^4))",
			"(1/2)*log(x^2 + sqrt(x^4 + 1)) + (1/2)/sqrt(2)*log((sqrt(2) + x)/(sqrt(2) - x))"},
		{"(x^4 + 2*x + sqrt(1+x^4))/((x^3+2)*sqrt(1+x^4))",
			"(1/2)*log(x^2 + sqrt(x^4 + 1)) + cbrt(1/108)*log(x + 6*cbrt(1/108)) + (-1/2)*cbrt(1/108)*log((x - ((-6)*(-cbrt(1/108)))/2)^2 + (((-6)*sqrt(3)*cbrt(1/108))/2)^2) + (2*sqrt(3)*cbrt(1/108))/2*arctan((x - ((-6)*(-cbrt(1/108)))/2)/(((-6)*sqrt(3)*cbrt(1/108))/2))"},
	} {
		if v := polynomial.VerifyByDifferentiation(tc.expr, tc.wrong, "x"); v.Kind() != polynomial.VerdictRefuted {
			t.Fatalf("control: a wrong primitive for %s was not refuted: %v", tc.expr, v.Kind())
		}
	}
}

// TestReportedTargetMixedYDegreeNonAlgebraicPartIsNoFalseVerdict: a non-elementary part outside the
// radical's field (exp(x²)) never reaches the core's y⁰ component, because the split accepts only
// coefficients in K(x) (condition (c) in algebraic/y_degree_component_split.go; the algebraic test
// TestQuadraticOddComponentSoundnessGates pins it). The integral IS non-elementary, so either verdict
// text is correct; what must never appear is a primitive. The text differs by path, and did so
// before the split: IntegrateString prints "Non-elementary integral" while the traced path (the
// CLI) prints "Undecided", both on the PR #232 base.
func TestReportedTargetMixedYDegreeNonAlgebraicPartIsNoFalseVerdict(t *testing.T) {
	const expr = "exp(x^2) + x/((x+sqrt(2))*sqrt(1+x^4)) + 1/(x+sqrt(2))"
	got := integrateReportedTarget(t, expr, reportedTargetBudget(120*time.Second))
	if got != "Non-elementary integral" && got != polynomial.UndecidedIntegralText {
		t.Fatalf("%s: expected a verdict or a decline, got a primitive: %s", expr, got)
	}
}

// TestReportedTargetCubicSiblingKeepsItsPrimitive is the other half of the guard. The cubic-radical
// sibling IS elementary and must keep emitting its certified RootSum primitive: the finite-place
// shortcut must never fire here, and the promotion change must not perturb the answer. Verified
// byte-identical to the pre-change output. Since the 89ww follow-up the shortcut covers y² = 1 + x³
// too, and it still cannot fire: an elementary integral makes every isolated residue class torsion,
// so its orders are compatible at every prime (Trager Cor 6.5) and the every-pairing test fails.
//
// It costs 145s unloaded against 99s before this change (measured, idle machine) -- the promotion
// reroutes it -- so the guard is set well above that. The slowdown is the accepted price of the
// target going from no-output-in-60-minutes to 12s; CLAUDE.md §3 puts correctness first, and the
// answer here is unchanged to the byte.
func TestReportedTargetCubicSiblingKeepsItsPrimitive(t *testing.T) {
	got := integrateReportedTarget(t,
		"x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))", reportedTargetBudget(900*time.Second))
	if polynomial.IsNoElementaryAnswerOutput(got) {
		t.Fatalf("cubic sibling regressed to a non-elementary verdict: %s", got)
	}
	if !strings.Contains(got, "Σ_{z:") || !strings.Contains(got, "log(") {
		t.Fatalf("cubic sibling lost its certified RootSum primitive: %s", got)
	}
	if !strings.Contains(got, "sqrt(3)") {
		t.Fatalf("cubic sibling lost the algebraic constant from its answer: %s", got)
	}
}

// TestNumericRadicalPromotionLeavesSplittingFieldCasesAlone pins the regression the promotion
// comment calls catastrophic. These integrands carry NO numeric radical in their input — the
// sqrt(2) belongs to the splitting field of R and appears only in the answer — so promotion must
// not fire and the results must be untouched. Measured identical before and after.
func TestNumericRadicalPromotionLeavesSplittingFieldCasesAlone(t *testing.T) {
	cases := []struct {
		name, expr, want string
	}{
		{"sqrt(2-x^2)", "sqrt(2-x^2)", "arcsin(x/sqrt(2))"},
		{"arcsin family", "1/sqrt(2-x^2)", "arcsin(x/sqrt(2))"},
		{"affine arctan", "1/(x^2+2)", "arctan(x/sqrt(2))"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			got := integrateReportedTarget(t, tc.expr, reportedTargetBudget(60*time.Second))
			if !strings.Contains(got, tc.want) {
				t.Fatalf("%s: expected %q in the primitive, got: %s", tc.expr, tc.want, got)
			}
		})
	}
}

// TestGeneralQuarticRadicandTerminates is Ferratica-a69e: a general (non x^4+A) quartic
// radicand with an algebraic constant in the pole. It produced NO OUTPUT before the constant field
// was preserved across GetSubField and threaded through RischDERational/WeakNormalizer/SPDE --
// measured >180s with no output on the pre-fix binary, 21s after.
//
// The assertion is termination with a decided answer. This integrand's verdict is NOT covered by
// the y^2 = x^4 + A finite-place certificate, so unlike the reported target it is not independently
// proved here; what this test guards is that the coefficient swell is gone.
func TestGeneralQuarticRadicandTerminates(t *testing.T) {
	cases := []string{
		"x/((x+sqrt(3))*sqrt(x^4+x+1))",
		"x/((x+sqrt(2))*sqrt(x^4+x+1))",
		"x/((x+sqrt(3))*sqrt(x^4+x^2+1))",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got := integrateReportedTarget(t, expr, reportedTargetBudget(180*time.Second))
			if strings.TrimSpace(got) == "" {
				t.Fatalf("%s: empty result", expr)
			}
			for _, leak := range []string{"c1", "y1", "y2"} {
				if strings.Contains(got, leak) {
					t.Fatalf("%s: output leaked internal generator %q: %s", expr, leak, got)
				}
			}
		})
	}
}
