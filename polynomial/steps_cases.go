package polynomial

import (
	"fmt"
	"strconv"
	"strings"
)

// Steps mode: the per-monomial case roots of Bronstein Ch.5 (steps-2c, Ferratica-2tlmv).
//
// Integrate (integrate.go) opens ONE root step per transcendental monomial t, after
// AnalyzeMonomial has classified it and before the case algorithm runs: IntegratePrimitive
// (box p.160), IntegrateHyperexponential (p.163), IntegrateHypertangent (p.172) or
// IntegrateNonLinearNoSpecial (p.173). The recorder is a stack, so everything the case does nests
// inside it: HermiteReduce (box p.139), ResidueReduce (p.153), PolynomialReduce (p.141) and the
// recursion into k, whose own steps appear as its children.
//
// Every record point here is reached only when the field carries a recorder (the derivation run),
// and every function returns at once on a nil recorder, so the shipped run builds none of these
// strings. The theorem numbers and pages come from docs/steps_mode/bronstein_theorem_map.md
// (T3, T4, T5, T7-T10, D6, S2, S3).

// hypertangentDelta is δ(t) of a hypertangent monomial (Bronstein Def 5.10.1, p.164).
const hypertangentDelta = 2

// current returns the innermost open step; nil on a nil recorder or when no step is open.
func (r *stepRecorder) current() *DerivationStep {
	if r == nil || len(r.open) == 0 {
		return nil
	}
	return r.open[len(r.open)-1]
}

// findRoot returns the top-level step with the given ID; nil when none was recorded.
func (r *stepRecorder) findRoot(id string) *DerivationStep {
	if r == nil {
		return nil
	}
	for _, s := range r.roots {
		if s != nil && s.ID == id {
			return s
		}
	}
	return nil
}

// rootCount is the number of top-level steps recorded so far.
func (r *stepRecorder) rootCount() int {
	if r == nil {
		return 0
	}
	return len(r.roots)
}

// keepOnlyTowerRootsSince drops the top-level steps recorded after mark whose ID is not a tower
// decision ("tower."). The field builder runs searches of its own while it builds the tower (the
// guarded in-field integration that looks for a dependency of log(a), builder.go
// tryGuardedIntegrateInField, calls Integrate); those are not steps of the decision procedure and
// would otherwise sit at the root beside the case root. The tower decisions themselves are kept.
func (r *stepRecorder) keepOnlyTowerRootsSince(mark int) {
	if r == nil || mark < 0 || mark >= len(r.roots) {
		return
	}
	kept := append([]*DerivationStep(nil), r.roots[:mark]...)
	for _, s := range r.roots[mark:] {
		if s != nil && strings.HasPrefix(s.ID, "tower.") {
			kept = append(kept, s)
		}
	}
	r.roots = kept
}

// recordingField returns field in a derivation run and nil otherwise. The box routines the case
// algorithms call (ResidueReduce) record their step through the field; the shipped run keeps
// passing no field, exactly as before.
func recordingField(field *DifferentialField) *DifferentialField {
	if field.recorder() == nil {
		return nil
	}
	return field
}

// monomialCase is the content of a case root step.
type monomialCase struct {
	id, name, box string
	why           string
	justify       Justification
	deviation     string
	etaLabel      string // the label of the Work line for η, α or Dt
}

// towerEvidence names the builder's structure-theorem step that certified the generator, when the
// derivation recorded one under the standard ID; otherwise it says that none was recorded.
func towerEvidence(rec *stepRecorder, kind, topVar, theorem string) string {
	id := "tower." + kind + "." + topVar
	if rec.findRoot(id) != nil {
		return fmt.Sprintf("certified by the builder's structure-theorem step %s (%s)", id, theorem)
	}
	return fmt.Sprintf("the builder adjoined %s as a monomial; no structure-theorem step was recorded for it", topVar)
}

// zeroOrFractionString is polyFractionString, with a zero numerator written as 0.
func zeroOrFractionString(num, den *PolyOverField) string {
	if num.IsZero() {
		return "0"
	}
	return polyFractionString(num, den)
}

func rationalOrSymbol(rf *RationalFunc, symbol string) string {
	if rf == nil {
		return symbol
	}
	return rf.String()
}

// etaOf is η (Dt, Dt/t or Dt/(t²+1)): MonomialInfo.Eta, else Lambda.
func etaOf(info *MonomialInfo) *RationalFunc {
	if info.Eta != nil {
		return info.Eta
	}
	return info.Lambda
}

func primitiveCase(rec *stepRecorder, info *MonomialInfo, topVar string) monomialCase {
	evidence := towerEvidence(rec, "log", topVar, "Corollary 9.3.1(i), p.284")
	return monomialCase{
		id: "log", name: "IntegratePrimitive", box: "Bronstein p.160",
		why: fmt.Sprintf("the top generator %s is primitive: D%s = %s ∈ k (δ(%s) = 0)",
			topVar, topVar, rationalOrSymbol(etaOf(info), "η"), topVar),
		etaLabel: fmt.Sprintf("η = D%s", topVar),
		justify: Justification{
			Theorem: "Theorem 5.8.2, p.159 (proof p.159), with Theorem 5.8.1, pp.157-158",
			Guarantees: "when limited integration with respect to Dt is decidable in k, the algorithm either proves f has " +
				"no elementary integral over k(t) or returns g elementary over k(t) with f − Dg ∈ k; that remainder is " +
				"integrated in k by the steps nested below",
			Hypotheses: []Hypothesis{
				{Statement: "t is a monomial over k with no new constants (Theorem 5.1.1, p.130)", Holds: true, Evidence: evidence},
				{Statement: "Dt = η is not the derivative of an element of k", Holds: true, Evidence: evidence},
			},
		},
	}
}

func hyperexponentialCase(rec *stepRecorder, info *MonomialInfo, topVar string) monomialCase {
	evidence := towerEvidence(rec, "exp", topVar, "Corollary 9.3.1(ii), p.284")
	return monomialCase{
		id: "exp", name: "IntegrateHyperexponential", box: "Bronstein p.163",
		why: fmt.Sprintf("the top generator %s is hyperexponential: D%s/%s = %s ∈ k (δ(%s) = 1)",
			topVar, topVar, topVar, rationalOrSymbol(etaOf(info), "η"), topVar),
		etaLabel: fmt.Sprintf("η = D%s/%s", topVar, topVar),
		justify: Justification{
			Theorem: "Theorem 5.9.2, p.163 (proof p.163), with Theorem 5.9.1, pp.160-161",
			Guarantees: "when the Risch differential equations over k can be solved and Dt/t is not the logarithmic " +
				"derivative of a k-radical, the algorithm either proves f has no elementary integral over k(t) or " +
				"returns g with f − Dg ∈ k",
			Hypotheses: []Hypothesis{
				{Statement: "t is a monomial over k with no new constants (Theorem 5.1.2, pp.130-131)", Holds: true, Evidence: evidence},
				{Statement: "Dt/t = η is not the logarithmic derivative of a k-radical", Holds: true, Evidence: evidence},
			},
		},
	}
}

func hypertangentCase(rec *stepRecorder, info *MonomialInfo, field *DifferentialField, topVar string) monomialCase {
	noImaginaryUnit := !constantFieldContainsImaginaryUnit(field)
	imaginaryEvidence := "the constant field has no sqrt(-1)"
	if !noImaginaryUnit {
		imaginaryEvidence = "the constant field contains sqrt(-1) (an algebraic constant with minimal polynomial x²+1)"
	}
	c := monomialCase{
		id: "tan", name: "IntegrateHypertangent", box: "Bronstein p.172",
		why: fmt.Sprintf("the top generator %s is hypertangent: D%s/(%s²+1) = %s ∈ k (δ(%s) = 2)",
			topVar, topVar, topVar, rationalOrSymbol(etaOf(info), "α"), topVar),
		etaLabel: fmt.Sprintf("α = D%s/(%s²+1)", topVar, topVar),
		justify: Justification{
			Theorem: "Theorem 5.10.4, p.171, with Theorems 5.10.2 (p.166) and 5.10.3 (p.167)",
			Guarantees: "when the coupled differential systems over k can be solved and √−1·Dt/(t²+1) is not the " +
				"logarithmic derivative of a k(√−1)-radical, the algorithm either proves f has no elementary integral " +
				"over k(t) or returns g with f − Dg ∈ k",
			Hypotheses: []Hypothesis{
				{Statement: "sqrt(-1) ∉ k", Holds: noImaginaryUnit, Evidence: imaginaryEvidence},
				{Statement: "t is a monomial over k with no new constants (Theorem 5.10.1, pp.164-165)", Holds: true,
					Evidence: towerEvidence(rec, "tan", topVar, "Corollary 9.3.2(iv), p.290")},
			},
		},
	}
	if !noImaginaryUnit {
		c.deviation = "sqrt(-1) is in k, so t²+1 splits: the change of monomial θ = (√−1 − t)/(√−1 + t), " +
			"hyperexponential over k (Bronstein p.166), is used instead"
	}
	if info.IsHyperbolic {
		c.why = fmt.Sprintf("the top generator %s is a hyperbolic tangent: D%s/(1−%s²) = %s ∈ k (δ(%s) = 2)",
			topVar, topVar, topVar, rationalOrSymbol(etaOf(info), "α"), topVar)
		c.deviation = stepsJoin(c.deviation, "Bronstein §5.10 treats Dt/(t²+1) ∈ k; IntegrateHypertangent requires it "+
			"and declines for this monomial")
	}
	return c
}

func nonlinearCase(info *MonomialInfo, topVar string) monomialCase {
	return monomialCase{
		id: "nonlinear", name: "IntegrateNonLinearNoSpecial", box: "Bronstein p.173",
		why: fmt.Sprintf("the top generator %s is nonlinear: D%s has degree %d in %s, and is not in k, nor a k-multiple "+
			"of %s, nor a k-multiple of %s²+1 or 1−%s² (δ(%s) = %d)",
			topVar, topVar, info.Delta, topVar, topVar, topVar, topVar, topVar, info.Delta),
		etaLabel: fmt.Sprintf("D%s", topVar),
		justify: Justification{
			Theorem: "Theorem 5.11.1, p.173; Corollary 5.11.1, p.172",
			Guarantees: "when t has no special polynomials, the algorithm either proves f has no elementary integral over " +
				"k(t) (the reduced polynomial part q2 is outside k, Corollary 5.11.1) or computes g with f − Dg ∈ k",
			Hypotheses: []Hypothesis{{
				Statement: "S^irr = ∅ (no special polynomials)", Holds: false,
				Evidence: "not established by the code (footnote 4, p.174: it needs an outside proof); whatever this " +
					"case returns is a search, not a verdict",
			}},
		},
	}
}

// monomialCaseFor returns the case root content for info; ok is false for a type with no case root.
func monomialCaseFor(rec *stepRecorder, info *MonomialInfo, field *DifferentialField, topVar string) (monomialCase, bool) {
	switch info.Type {
	case MonomialTypePrimitive:
		return primitiveCase(rec, info, topVar), true
	case MonomialTypeHyperexponential:
		return hyperexponentialCase(rec, info, topVar), true
	case MonomialTypeHypertangent:
		return hypertangentCase(rec, info, field, topVar), true
	case MonomialTypeNonlinear:
		return nonlinearCase(info, topVar), true
	}
	return monomialCase{}, false
}

// beginCaseRootStep opens the root step of the case that integrates f = fNum/fDen over the top
// monomial topVar. The caller closes it with defer rec.End(root). Nil on a nil recorder.
func beginCaseRootStep(rec *stepRecorder, info *MonomialInfo, field *DifferentialField, topVar string, fNum, fDen *PolyOverField) *DerivationStep {
	if rec == nil || info == nil {
		return nil
	}
	c, ok := monomialCaseFor(rec, info, field, topVar)
	if !ok {
		return nil
	}
	root := rec.Begin(c.id, StepAlgorithm{Name: c.name, Box: c.box})
	root.Why = c.why
	root.Justify = c.justify
	root.Deviation = c.deviation
	root.AddInput("f", FieldValue{Tower: polyFractionString(fNum, fDen)})
	root.AddWork(fmt.Sprintf("δ(%s)", topVar), strconv.Itoa(info.Delta))
	if eta := etaOf(info); eta != nil {
		label := c.etaLabel
		if info.Lambda != nil {
			label += fmt.Sprintf(" = λ(%s)", topVar)
		}
		root.AddWork(label, eta.String())
	}
	return root
}

// recordCaseOutcome records what the case returned: the antiderivative in the tower, or why there
// is none. A decline without a certificate is never described as a proof.
func recordCaseOutcome(root *DerivationStep, result *IntegrationResult, topVar string) {
	if root == nil || result == nil {
		return
	}
	switch {
	case result.IsElementary:
		root.AddOutput("∫f dx", FieldValue{Tower: strings.TrimSpace(stepsFormatResult(result, topVar))})
	case result.NonElementaryCertificate != nil:
		root.AddWork("outcome", "not elementary over k(t) (certificate below)")
	case strings.TrimSpace(result.NonElementaryReason) != "":
		root.AddWork("outcome", "not elementary over k(t) by a decision of the code that records no structured certificate: "+
			strings.TrimSpace(result.NonElementaryReason))
	default:
		root.AddWork("outcome", "not decided by this case (no certificate); this is not a proof")
	}
}

// beginMonomialHermiteStep opens the HermiteReduce step of a monomial case (Bronstein map T3);
// caseID is the case root's ID ("log", "exp", "tan"). Nil on a nil recorder.
func beginMonomialHermiteStep(rec *stepRecorder, caseID string) *DerivationStep {
	s := rec.Begin(caseID+".hermite", StepAlgorithm{
		Name: "HermiteReduce (monomial extension)", Box: "Bronstein p.139 (quadratic version)",
	})
	if s == nil {
		return nil
	}
	s.Why = "remove the multiple normal poles; what remains is h (simple) plus r (reduced)"
	s.Justify = Justification{
		Theorem: "Theorem 5.3.1, p.138 (proof pp.138-139)",
		Guarantees: "f = Dg + h + r with h simple and r reduced; the denominators of g, h and r divide den f; " +
			"the special part of the denominator stays in r untouched",
	}
	return s
}

// recordHermiteSkipped notes on the case root (the innermost open step) that HermiteReduce had
// nothing to reduce.
func recordHermiteSkipped(rec *stepRecorder, caseID string) {
	if cur := rec.current(); cur != nil && cur.ID == caseID {
		cur.AddWork("HermiteReduce: nothing to do (no normal part)", "")
	}
}

// beginPrimitiveHermite opens the HermiteReduce step of IntegratePrimitive. The code splits off
// the polynomial quotient f_p first and reduces the proper fraction remainder/den, which is f_n:
// a primitive monomial has no special polynomial (S = k, Theorem 5.1.1), so f_s = 0. When the
// remainder is zero there is nothing to reduce and the note goes on the case root instead.
func beginPrimitiveHermite(rec *stepRecorder, remainder, den, quotient *PolyOverField) *DerivationStep {
	if rec == nil {
		return nil
	}
	if remainder.IsZero() {
		recordHermiteSkipped(rec, "log")
		return nil
	}
	s := beginMonomialHermiteStep(rec, "log")
	s.AddInput("f_n", FieldValue{Tower: polyFractionString(remainder, den)})
	s.AddWork("canonical representation", "f_p = "+quotient.String()+
		", f_s = 0 (a primitive monomial has no special polynomial)")
	return s
}

// endPrimitiveHermite records (g, h, r) and closes the step. Following the box, h is the proper
// part of the reduced fraction and r collects the polynomial parts: f_p and the quotient of h.
func endPrimitiveHermite(rec *stepRecorder, s *DerivationStep, gNum, gDen, hNum, hDen, quotient *PolyOverField) {
	if s == nil {
		return
	}
	hProper, r := hNum, quotient
	if hq, hr, err := PolyDivide(hNum, hDen); err == nil && hq != nil && hr != nil {
		hProper, r = hr, quotient.Add(hq)
	}
	s.AddOutput("g", FieldValue{Tower: zeroOrFractionString(gNum, gDen)})
	s.AddOutput("h", FieldValue{Tower: zeroOrFractionString(hProper, hDen)})
	s.AddOutput("r", FieldValue{Tower: r.String()})
	rec.End(s)
}

// beginHyperexpHermite opens the HermiteReduce step of IntegrateHyperexponential (box p.163, step
// 1). The code has already split off the polynomial part P (f_p) and, when the denominator had
// one, the special part over a power of t (Theorem 5.1.2: S^irr = {t}), which goes back through
// the box p.162 term by term; what reaches Hermite is the normal part A/den. Nil on a nil recorder.
func beginHyperexpHermite(rec *stepRecorder, A, den, P *PolyOverField) *DerivationStep {
	if rec == nil {
		return nil
	}
	if A.IsZero() {
		recordHermiteSkipped(rec, "exp")
		return nil
	}
	s := beginMonomialHermiteStep(rec, "exp")
	s.AddInput("f_n", FieldValue{Tower: polyFractionString(A, den)})
	s.AddWork("canonical representation", "f_p = "+P.String()+
		" (integrated by the box p.162); f_s, the part over a power of t, is integrated term by term by the same box")
	return s
}

// endHyperexpHermite records (g, h, r) and closes the step: h is the proper part left by the
// reduction and r its polynomial part (f_p and f_s were handled before the step).
func endHyperexpHermite(rec *stepRecorder, s *DerivationStep, gNum, gDen, hNum, hDen *PolyOverField) {
	if s == nil {
		return
	}
	hProper, r := hNum, NewPolyOverFieldZero()
	if hq, hr, err := PolyDivide(hNum, hDen); err == nil && hq != nil && hr != nil {
		hProper, r = hr, hq
	}
	s.AddOutput("g", FieldValue{Tower: zeroOrFractionString(gNum, gDen)})
	s.AddOutput("h", FieldValue{Tower: zeroOrFractionString(hProper, hDen)})
	s.AddOutput("r", FieldValue{Tower: r.String()})
	rec.End(s)
}

// specialPartString writes f_s = specialNum/(t²+1)^m of a hypertangent split.
func specialPartString(split *hypertangentSplit, fieldVar string) string {
	if split.specialPower == 0 || split.specialNum.IsZero() {
		return "0"
	}
	return fmt.Sprintf("(%s)/(%s^2 + 1)^%d", split.specialNum, fieldVar, split.specialPower)
}

// beginHypertangentHermite opens the HermiteReduce step of IntegrateHypertangent: the canonical
// representation f = f_p + f_s + f_n of a hypertangent monomial (Theorem 5.10.1: every special
// irreducible divides t²+1), then the reduction of f_n.
func beginHypertangentHermite(rec *stepRecorder, split *hypertangentSplit, fieldVar string) *DerivationStep {
	s := beginMonomialHermiteStep(rec, "tan")
	if s == nil {
		return nil
	}
	s.AddInput("f_n", FieldValue{Tower: polyFractionString(split.normalNum, split.normalDen)})
	s.AddWork("canonical representation", "f_p = "+split.polyPart.String()+", f_s = "+specialPartString(split, fieldVar))
	return s
}

// endHypertangentHermite records (g, h, r). h is the proper fraction left by the reduction and r
// is the reduced element f_p + (polynomial part of the reduced fraction) + f_s.
func endHypertangentHermite(s *DerivationStep, split *hypertangentSplit, fieldVar string, gNum, gDen, hNum, hDen, reducedPoly *PolyOverField) {
	if s == nil {
		return
	}
	r := reducedPoly.String()
	if special := specialPartString(split, fieldVar); special != "0" {
		if reducedPoly.IsZero() {
			r = special
		} else {
			r += " + " + special
		}
	}
	s.AddOutput("g", FieldValue{Tower: zeroOrFractionString(gNum, gDen)})
	s.AddOutput("h", FieldValue{Tower: zeroOrFractionString(hNum, hDen)})
	s.AddOutput("r", FieldValue{Tower: r})
}

// recordPrimitiveLogDerivativeShortcut notes that the primitive case read the logarithmic part
// off directly instead of running ResidueReduce.
func recordPrimitiveLogDerivativeShortcut(rec *stepRecorder, lp LogPart) {
	if cur := rec.current(); cur != nil && cur.ID == "log" {
		cur.AddWork("ResidueReduce: not run",
			"h = c·Dt/t with c a constant, so ∫h = c·log(t) is read off directly (a shortcut of this code, not a step of the box); "+
				"log part "+fmt.Sprint(lp.CoeffPoly)+" · log("+fmt.Sprint(lp.ArgPoly)+")")
	}
}

// beginPolynomialReduceStep opens PolynomialReduce (box p.141, Bronstein map T4) for p ∈ k[t].
func beginPolynomialReduceStep(rec *stepRecorder, caseID string, p *PolyOverField) *DerivationStep {
	s := rec.Begin(caseID+".polyreduce", StepAlgorithm{Name: "PolynomialReduce", Box: "Bronstein p.141"})
	if s == nil {
		return nil
	}
	s.Why = "write p = Dq + r with deg r < δ(t), so that only the terms of degree below δ(t) are left to integrate"
	s.Justify = Justification{
		Theorem: "Theorem 5.4.1, p.140",
		Guarantees: "for t nonlinear and any p in k[t] there are q, r in k[t] with p = Dq + r and deg r < δ(t); " +
			"each pass removes the leading term of p with D(q0)",
	}
	s.AddInput("p", FieldValue{Tower: p.String()})
	return s
}

// recordPolynomialReducePass records one pass of the box: m = deg p − δ + 1, q0 = lc(p)/(m·λ(t))·t^m
// and the new p = p − Dq0.
func recordPolynomialReducePass(s *DerivationStep, pass, degree, delta int, lc *RationalFunc, q0, newP *PolyOverField) {
	if s == nil {
		return
	}
	m := degree - delta + 1
	s.AddWork(fmt.Sprintf("pass %d: m = deg p − δ(t) + 1", pass), fmt.Sprintf("%d − %d + 1 = %d", degree, delta, m))
	s.AddWork(fmt.Sprintf("pass %d: q0 = lc(p)/(m·λ(t))·t^m, with lc(p) = %s", pass, lc), q0.String())
	s.AddWork(fmt.Sprintf("pass %d: p − Dq0", pass), newP.String())
}

// endPolynomialReduceStep records (q, r) and closes the step.
func endPolynomialReduceStep(rec *stepRecorder, s *DerivationStep, delta int, q, r *PolyOverField) {
	if s == nil {
		return
	}
	if q != nil && q.IsZero() && r != nil && r.Degree() < delta {
		s.AddWork(fmt.Sprintf("deg p < δ(t) = %d", delta), "nothing to reduce: q = 0 and r = p")
	}
	if q != nil {
		s.AddOutput("q", FieldValue{Tower: q.String()})
	}
	if r != nil {
		s.AddOutput("r", FieldValue{Tower: r.String()})
	}
	rec.End(s)
}
