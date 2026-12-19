package polynomial

import (
	"fmt"
	"strings"
)

// The plain-text renderer of steps mode (docs/teaching_trace_report.md §1.1, §4.5;
// Ferratica-2tlmv). It reads a StepsReport, i.e. recorded values; nothing here computes
// mathematics or keys text to particular integrands (CLAUDE.md §4).

// stepsBoxSummaries is the recipe of each algorithm box, printed once per run beside the instance
// (decision 1 of spec §8). Entries are added with each algorithm's record points (steps-1c,
// steps-2c, steps-3); the pages are those of docs/steps_mode/bronstein_theorem_map.md.
var stepsBoxSummaries = map[string]string{
	"IntegrateRationalFunction": "(g, h) <- HermiteReduce(numerator f, denominator f); (Q, R) <- PolyDivide(numerator h, " +
		"denominator h); return g + ∫Q dx + IntRationalLogPart(R, denominator h). (p.52)",
	"HermiteReduce": "(D_1, ..., D_m) <- SquareFree(D); for each i >= 2 with deg D_i > 0: V <- D_i, U <- D/V^i, and for " +
		"j = i-1 down to 1 solve B*U*V' + C*V = -A/j with deg B < deg V, then g <- g + B/V^j and A <- -j*C - U*B'; " +
		"then D <- U*V. Return (g, A/D). (quadratic version, p.41)",
	"PolyDivide": "numerator(h) = Q*denominator(h) + R with deg R < deg denominator(h), h taken in lowest terms.",
	"IntRationalLogPart (Lazard-Rioboo-Trager)": "(R, R_0, R_1, ...) <- SubResultant_x(D, A - t*D'); (Q_1, ..., Q_n) <- " +
		"SquareFree(R); for each i with deg Q_i > 0: S_i <- D if i = deg D, else the PRS remainder of degree i in x, " +
		"divided by gcd(A_j, Q_i)^j for the squarefree factors A_j of lc_x(S_i); return Σ_i Σ_{Q_i(a)=0} a*log S_i(a, x). (p.51)",
	"ResidueReduce": "d <- denominator f, (p, a) <- PolyDivide(numerator f, d); r <- resultant_t(d, a - z*Dd); " +
		"(r_n, r_s) <- SplitFactor(r, κ_D); if r_n is not a constant the integral is not elementary, else return " +
		"Σ over the roots α of r_s of α*log S(α, t), S from gcd(d, a - α*Dd) or the PRS. (pp.151-153)",
	"LogToReal": "write R(u + i*v) = P + i*Q and S(u + i*v, x) = A + i*B; return Σ over the real solutions of P = Q = 0 " +
		"with v > 0 of u*log(A^2 + B^2) + v*LogToAtan(A, B), plus Σ over the real roots a of R of a*log S(a, x). (p.69)",
	"LogToAtan": "if B | A return 2*arctan(A/B); if deg A < deg B return LogToAtan(-B, A); (D, C, G) <- " +
		"ExtendedEuclidean(B, -A), so B*D - A*C = G; return 2*arctan((A*D + B*C)/G) + LogToAtan(D, C). (p.63)",
	"IntegratePrimitive": "(g1, h, r) <- HermiteReduce(f, D); (g2, β) <- ResidueReduce(h, D); if β = 0 return " +
		"(g1 + g2, 0); (q, β) <- IntegratePrimitivePolynomial(h - Dg2 + r, D); return (g1 + g2 + q, β). (p.160)",
	"IntegrateHyperexponential": "(g1, h, r) <- HermiteReduce(f, D); (g2, β) <- ResidueReduce(h, D); if β = 0 " +
		"return (g1 + g2, 0); (q, β) <- IntegrateHyperexponentialPolynomial(h - Dg2 + r, D); return " +
		"(g1 + g2 + q, β). (p.163)",
	"IntegrateHypertangent": "(g1, h, r) <- HermiteReduce(f, D); (g2, β) <- ResidueReduce(h, D); if β = 0 return " +
		"(g1 + g2, 0); p <- h - Dg2 + r; (q1, β) <- IntegrateHypertangentReduced(p, D); if β = 0 return " +
		"(g1 + g2 + q1, 0); (q2, c) <- IntegrateHypertangentPolynomial(p - Dq1, D); if Dc = 0 return " +
		"(g1 + g2 + q1 + q2 + c*log(t^2 + 1), 1), else return (g1 + g2 + q1 + q2, 0). (p.172)",
	"IntegrateNonLinearNoSpecial": "(g1, h, r) <- HermiteReduce(f, D); (g2, β) <- ResidueReduce(h, D); if β = 0 " +
		"return (g1 + g2, 0); (q1, q2) <- PolynomialReduce(h - Dg2 + r, D); if q2 is in k then β <- 1 else " +
		"β <- 0; return (g1 + g2 + q1, β). (p.173)",
	"HermiteReduce (monomial extension)": "(f_p, f_s, f_n) <- CanonicalRepresentation(f, D); (a, d) <- (numerator, " +
		"denominator of f_n), d monic; (d_1, ..., d_m) <- SquareFree(d); g <- 0; for i <- 2..m with deg d_i > 0: " +
		"v <- d_i, u <- d/v^i, and for j <- i-1 down to 1: (b, c) <- ExtendedEuclidean(u*Dv, v, -a/j), " +
		"g <- g + b/v^j, a <- -j*c - u*Db; then d <- u*v; (q, r) <- PolyDivide(a, u*v); return " +
		"(g, r/(u*v), q + f_p + f_s). (p.139)",
	"PolynomialReduce": "if deg p < δ(t) return (0, p); m <- deg p - δ(t) + 1; q0 <- (lc(p)/(m*λ(t)))*t^m; " +
		"(q, r) <- PolynomialReduce(p - Dq0, D); return (q0 + q, r). (p.141)",
}

const stepsLabelWidth = 11

// RenderStepsText renders the report.
func RenderStepsText(rep *StepsReport) string {
	if rep == nil {
		return ""
	}
	var b strings.Builder
	section := func(label, first string, rest ...string) {
		fmt.Fprintf(&b, "%-*s%s\n", stepsLabelWidth, label, first)
		for _, l := range rest {
			fmt.Fprintf(&b, "%-*s%s\n", stepsLabelWidth, "", l)
		}
	}
	v := rep.Variable
	section("PROBLEM", fmt.Sprintf("∫ %s d%s. Decide whether it is elementary and, if so, find it.", rep.Expr, v))
	section("FRAME", "Liouville (Bronstein Thm 5.5.1, p.142; Thm 5.5.3, p.145): if the integral is elementary,",
		"it is v + Σ cᵢ·log(uᵢ) with v, uᵢ in the integrand's field and cᵢ algebraic constants.",
		"The algorithm either finds v and the logarithms or proves that none exist.",
		"This derivation follows the book's algorithms: the core's own shortcuts (a hyperbolic formula table,",
		"trig pattern matches, a hard-coded ∫x/(x^4+1), the CRT pre-split of rational functions, the",
		"Almkvist-Zeilberger hyperexponential solver) are off.")

	tower := []string{fmt.Sprintf("K₀ = ℚ(%s), D = d/d%s.", v, v)}
	nonElementaryGenerator := false
	for _, t := range rep.Tower {
		line := t.Var
		if t.Expression != "" {
			line += " = " + t.Expression
		}
		line += ": " + t.Kind
		if t.Derivative != "" {
			line += ", D(" + t.Var + ") = " + t.Derivative
		}
		tower = append(tower, line)
		if t.Kind == "generator" {
			nonElementaryGenerator = true
		}
	}
	for _, c := range rep.Constants {
		line := "constant " + c.Var
		if c.Denotes != "" {
			line += " = " + c.Denotes
		}
		tower = append(tower, line+", D("+c.Var+") = 0")
	}
	if len(rep.Tower) == 0 && rep.DerivationErr == "" {
		tower = append(tower, "No transcendental or algebraic generator: the integrand is in K₀.")
	}
	section("TOWER", tower[0], tower[1:]...)
	seen := map[string]bool{}
	for _, s := range rep.TowerSteps {
		renderStepText(&b, s, 1, seen)
	}

	d := rep.Derivation
	var reduction []*DerivationStep
	if d != nil {
		for _, s := range d.Steps {
			if s != nil && !strings.HasPrefix(s.ID, "tower.") {
				reduction = append(reduction, s)
			}
		}
	}
	if len(reduction) > 0 {
		section("REDUCTION", "")
		for _, s := range reduction {
			renderStepText(&b, s, 1, seen)
		}
		var boxes []string
		for name := range seen {
			if sum, ok := stepsBoxSummaries[name]; ok {
				boxes = append(boxes, name+": "+sum)
			}
		}
		if len(boxes) > 0 {
			sortStrings(boxes)
			section("BOXES", boxes[0], boxes[1:]...)
		}
	} else {
		section("REDUCTION", "No step of the decision procedure was recorded for this integrand.",
			"(The nonlinear case and Trager's algebraic case are not recorded yet.)")
	}

	if rep.CoreAnswer.Tower != "" {
		if rep.CoreVerified != "" {
			section("ASSEMBLE", "In the tower: "+rep.CoreAnswer.Tower)
		} else {
			section("ASSEMBLE", "In the tower (a candidate, not verified): "+rep.CoreAnswer.Tower)
		}
	}
	switch {
	case rep.CoreVerified != "":
		section("VERIFY", rep.CoreVerified)
	case rep.CoreAnswer.Tower != "" && rep.CoreCheck != "":
		section("VERIFY", "Not verified in the field: "+rep.CoreCheck)
	case rep.CoreAnswer.Tower != "":
		section("VERIFY", "Not verified in the field.")
	}
	if rep.CoreAnswer.Values != "" {
		section("TRANSLATE", "With the generators substituted: "+rep.CoreAnswer.Values)
	}
	if len(rep.Reconcile) > 0 {
		section("RECONCILE", rep.Reconcile[0], rep.Reconcile[1:]...)
	}

	switch {
	case d == nil:
		section("VERDICT", "Not decided: the derivation run produced no record. This is not a proof.")
	case d.Verdict == DerivationElementary:
		section("VERDICT", "Elementary; the antiderivative was verified in the tower.")
	case d.Verdict == DerivationProvedNotElementary && !stepsHasInconsistency(rep):
		lines := certificateLines(d.Certificate)
		if nonElementaryGenerator {
			lines = append(lines, "The tower has a non-elementary generator, so this proves non-integrability over k(t) only (Bronstein p.136).")
		}
		section("VERDICT", "Proved not elementary.", lines...)
	case d.Verdict == DerivationProvedNotElementary:
		section("VERDICT", "Withheld: the derivation's claim contradicts the verified shipped answer (see RECONCILE).")
	case stepsShipProvesNonElementary(rep.Ship):
		section("VERDICT", "Proved not elementary, by the certificate under RECONCILE. The derivation above did not decide it: "+d.StoppedAt)
	default:
		section("VERDICT", "Not decided: "+d.StoppedAt)
	}
	return b.String()
}

func stepsHasInconsistency(rep *StepsReport) bool {
	for _, l := range rep.Reconcile {
		if strings.HasPrefix(l, "INCONSISTENCY") {
			return true
		}
	}
	return false
}

// certificateLines renders a certificate chain, outermost first.
func certificateLines(c *NoSolutionCertificate) []string {
	var out []string
	prefix := ""
	for ; c != nil; c = c.Inner {
		out = append(out, fmt.Sprintf("%s%s: %s (%s)", prefix, c.Step, c.Statement, c.Theorem))
		prefix = "because "
	}
	return out
}

func renderStepText(b *strings.Builder, s *DerivationStep, depth int, seen map[string]bool) {
	if s == nil {
		return
	}
	pad := strings.Repeat(" ", stepsLabelWidth+2*(depth-1))
	head := s.Algorithm.Name
	if s.Algorithm.Box != "" {
		head += " (" + s.Algorithm.Box + ")"
	}
	if s.ID != "" {
		head = "[" + s.ID + "] " + head
	}
	fmt.Fprintf(b, "%s%s\n", pad, head)
	seen[s.Algorithm.Name] = true
	inner := pad + "  "
	if s.Why != "" {
		fmt.Fprintf(b, "%sWhy: %s\n", inner, s.Why)
	}
	if s.Justify.Theorem != "" {
		line := "Theorem: " + s.Justify.Theorem
		if s.Justify.Guarantees != "" {
			line += ". " + s.Justify.Guarantees
		}
		fmt.Fprintf(b, "%s%s\n", inner, line)
	}
	for _, h := range s.Justify.Hypotheses {
		mark := "✓"
		if !h.Holds {
			mark = "✗"
		}
		line := mark + " " + h.Statement
		if h.Evidence != "" {
			line += ": " + h.Evidence
		}
		fmt.Fprintf(b, "%s%s\n", inner, line)
	}
	for _, in := range s.Input {
		fmt.Fprintf(b, "%sInput %s = %s\n", inner, in.Name, fieldValueText(in.Value))
	}
	for _, w := range s.Work {
		if w.Value != "" {
			fmt.Fprintf(b, "%s%s = %s\n", inner, w.Equation, w.Value)
		} else {
			fmt.Fprintf(b, "%s%s\n", inner, w.Equation)
		}
	}
	for _, out := range s.Output {
		fmt.Fprintf(b, "%sOutput %s = %s\n", inner, out.Name, fieldValueText(out.Value))
	}
	if s.Failure != "" {
		fmt.Fprintf(b, "%sIf there were no solution: %s\n", inner, s.Failure)
	}
	if s.Deviation != "" {
		fmt.Fprintf(b, "%sDeviation from the box: %s\n", inner, s.Deviation)
	}
	if s.Generalize != nil && s.Generalize.Recipe != "" {
		fmt.Fprintf(b, "%sFor a similar integrand: %s\n", inner, s.Generalize.Recipe)
	}
	for _, c := range s.Children {
		renderStepText(b, c, depth+1, seen)
	}
}

func fieldValueText(v FieldValue) string {
	if v.Values != "" && v.Values != v.Tower {
		return v.Tower + "   [" + v.Values + "]"
	}
	return v.Tower
}

func sortStrings(s []string) {
	for i := 1; i < len(s); i++ {
		for j := i; j > 0 && s[j] < s[j-1]; j-- {
			s[j], s[j-1] = s[j-1], s[j]
		}
	}
}
