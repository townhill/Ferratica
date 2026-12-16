package polynomial

import (
	"strings"
	"testing"
)

// Tests for the case roots of steps mode (Bronstein Ch.5; steps-2c A0, Ferratica-2tlmv):
// one root step per monomial case, HermiteReduce (box p.139), PolynomialReduce (box p.141), the
// residue criterion's certificate (Thm 5.6.1(ii), p.149) and the reduced ASSEMBLE line. Like the
// k3wnj tests they read the RECORDED values of a derivation run, never rendered text, and compare
// them with the values printed in the book's examples (read off the rendered pages of
// Bronstein/Images/Chapter 5, printed = image number - 16).

func a0Report(t *testing.T, expr string) *StepsReport {
	t.Helper()
	rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if rep.Derivation == nil {
		t.Fatalf("%s: no derivation", expr)
	}
	return rep
}

// a0CaseRoots returns the recorded top-level steps that are not tower decisions.
func a0CaseRoots(rep *StepsReport) []*DerivationStep {
	var out []*DerivationStep
	for _, s := range rep.Derivation.Steps {
		if s != nil && !strings.HasPrefix(s.ID, "tower.") {
			out = append(out, s)
		}
	}
	return out
}

func a0StepIDs(steps []*DerivationStep) []string {
	out := make([]string, 0, len(steps))
	for _, s := range steps {
		out = append(out, s.ID)
	}
	return out
}

// a0TowerVar is the tower variable whose real expression is expr.
func a0TowerVar(t *testing.T, rep *StepsReport, expr string) string {
	t.Helper()
	for _, line := range rep.Tower {
		if line.Expression == expr {
			return line.Var
		}
	}
	t.Fatalf("no tower generator denotes %s: %+v", expr, rep.Tower)
	return ""
}

// a0HasInput reports whether one of the steps with the given ID has an input called name that is
// equal, as a rational function, to want.
func a0HasInput(t *testing.T, steps []*DerivationStep, id, name, want string) bool {
	t.Helper()
	for _, s := range k3Steps(steps, id) {
		for _, in := range s.Input {
			if in.Name == name && k3Parse(t, in.Value.Tower).Sub(k3Parse(t, want)).Simplify().IsZero() {
				return true
			}
		}
	}
	return false
}

func TestStepsCaseRootNestsTheRecursionSteps2cA0(t *testing.T) {
	cases := []struct {
		expr, rootID, algorithm string
		recursesIntoK           bool
	}{
		{"x*log(x)", "log", "IntegratePrimitive", true},
		{"x^2*log(x)", "log", "IntegratePrimitive", true},
		{"x*sin(x)", "tan", "IntegrateHypertangent", true},
		{"tan(x)^2", "tan", "IntegrateHypertangent", true},
		{"x*exp(x)", "exp", "IntegrateHyperexponential", false},
	}
	for _, c := range cases {
		t.Run(c.expr, func(t *testing.T) {
			rep := a0Report(t, c.expr)
			roots := a0CaseRoots(rep)
			if len(roots) != 1 || roots[0].ID != c.rootID {
				t.Fatalf("%s: non-tower root steps %v, want exactly [%s]", c.expr, a0StepIDs(roots), c.rootID)
			}
			root := roots[0]
			if root.Algorithm.Name != c.algorithm {
				t.Errorf("%s: root algorithm %q, want %q", c.expr, root.Algorithm.Name, c.algorithm)
			}
			if c.recursesIntoK && len(k3Steps(root.Children, "rat")) == 0 {
				t.Errorf("%s: the recursion into k must be a descendant of the case root", c.expr)
			}
			if len(root.Input) != 1 || root.Input[0].Name != "f" {
				t.Errorf("%s: root inputs %+v, want f", c.expr, root.Input)
			}
			if len(root.Justify.Hypotheses) == 0 {
				t.Errorf("%s: the case root states no hypotheses", c.expr)
			}
			for _, h := range root.Justify.Hypotheses {
				wantEvidence := "tower." // the builder's structure-theorem step
				if strings.HasPrefix(h.Statement, "sqrt(-1)") {
					wantEvidence = "no sqrt(-1)"
				}
				if !h.Holds || !strings.Contains(h.Evidence, wantEvidence) {
					t.Errorf("%s: hypothesis %q: holds=%v evidence %q, want it to mention %q",
						c.expr, h.Statement, h.Holds, h.Evidence, wantEvidence)
				}
			}
		})
	}

	// The remainder f − Dg ∈ k of ∫x·log x is −x/2 (box p.160, q = (x²/2)·t): the nested rational
	// step integrates it.
	rep := a0Report(t, "x*log(x)")
	if !a0HasInput(t, rep.Derivation.Steps, "rat", "f", "(-1/2)*x") {
		t.Errorf("x*log(x): no nested rat step with input f = -x/2")
	}
}

// With sqrt(-1) in k the hypertangent hypothesis fails and the root says which algorithm runs
// instead (Bronstein p.166); the other hypothesis keeps its certificate.
func TestStepsHypertangentOverImaginaryUnitRootSteps2cA0(t *testing.T) {
	rep := a0Report(t, "1/(tan(x)-i)")
	root := k3Step(t, rep.Derivation, "tan")
	hyps := root.Justify.Hypotheses
	if len(hyps) != 2 || hyps[0].Holds || !strings.Contains(hyps[0].Evidence, "contains sqrt(-1)") || !hyps[1].Holds {
		t.Fatalf("hypotheses %+v", hyps)
	}
	if !strings.Contains(root.Deviation, "θ = (√−1 − t)/(√−1 + t)") || !strings.Contains(root.Deviation, "p.166") {
		t.Errorf("deviation %q", root.Deviation)
	}
	if !strings.Contains(RenderStepsText(rep), "✗ sqrt(-1) ∉ k") {
		t.Errorf("the rendered derivation must mark the failed hypothesis")
	}
}

// The case root is a record point like any other: no recorder, no step, and nothing formatted.
func TestStepsCaseRootNeedsTheRecorderSteps2cA0(t *testing.T) {
	info := &MonomialInfo{Type: MonomialTypePrimitive, Eta: rationalOne}
	one := NewPolyOverFieldConst(rationalOne)
	if got := beginCaseRootStep(nil, info, nil, "t1", one, one); got != nil {
		t.Errorf("a step without a recorder: %+v", got)
	}
	rec := newStepRecorder()
	if got := beginCaseRootStep(rec, &MonomialInfo{Type: MonomialTypeAlgebraic}, nil, "t1", one, one); got != nil {
		t.Errorf("an algebraic generator has no case root: %+v", got)
	}
	root := beginCaseRootStep(rec, info, nil, "t1", one, one)
	if root == nil || root.ID != "log" || len(root.Justify.Hypotheses) != 2 {
		t.Fatalf("root %+v", root)
	}
	if !strings.Contains(root.Justify.Hypotheses[0].Evidence, "no structure-theorem step was recorded") {
		t.Errorf("evidence %q: with no tower step recorded the root must not claim a certificate", root.Justify.Hypotheses[0].Evidence)
	}
	rec.End(root)
	recordCaseOutcome(nil, &IntegrationResult{}, "t1") // a nil root is a no-op
}

// Ex 5.3.1, p.140: (x − tan x)/tan² x gives (g, h, r) = (−x/t, 0, −x).
func TestStepsEx531HermiteInTanExtensionSteps2cA0(t *testing.T) {
	rep := a0Report(t, "(x - tan(x))/tan(x)^2")
	u := a0TowerVar(t, rep, "tan(x)")
	h := k3Step(t, rep.Derivation, "tan.hermite")
	k3Equal(t, "g", k3Named(t, h, h.Output, "g"), "-x/"+u)
	k3Equal(t, "h", k3Named(t, h, h.Output, "h"), "0")
	k3Equal(t, "r", k3Named(t, h, h.Output, "r"), "-x")
	if h.Algorithm.Name != "HermiteReduce (monomial extension)" || h.Algorithm.Box != "Bronstein p.139 (quadratic version)" {
		t.Errorf("algorithm %+v", h.Algorithm)
	}
	if !strings.Contains(h.Justify.Theorem, "5.3.1") {
		t.Errorf("theorem %q", h.Justify.Theorem)
	}
	root := k3Step(t, rep.Derivation, "tan")
	if len(k3Steps(root.Children, "tan.hermite")) != 1 {
		t.Errorf("tan.hermite must be a child of the case root")
	}
}

// a0HermiteIdentityHolds checks f = Dg + h + r for the recorded (g, h, r) of the step, in the
// tower with Dx = 1 and the given derivatives of the tower variables.
func a0HermiteIdentityHolds(t *testing.T, h *DerivationStep, f string, derivs map[string]string) bool {
	t.Helper()
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne}}
	for v, dv := range derivs {
		D.VarDeriv[v] = k3Parse(t, dv)
	}
	g := k3Parse(t, k3Named(t, h, h.Output, "g"))
	sum := D.DerivRationalFunc(g).
		Add(k3Parse(t, k3Named(t, h, h.Output, "h"))).
		Add(k3Parse(t, k3Named(t, h, h.Output, "r")))
	return sum.Sub(k3Parse(t, f)).Simplify().IsZero()
}

// Variations over the general family: the primitive and hypertangent cases with a repeated normal
// pole, and an integrand whose denominator has only a special part (no Hermite step, a note on the
// case root instead).
func TestStepsHermiteInMonomialCasesVariationsSteps2cA0(t *testing.T) {
	t.Run("primitive double pole", func(t *testing.T) {
		rep := a0Report(t, "1/(x*log(x)^2)")
		u := a0TowerVar(t, rep, "log(x)")
		h := k3Step(t, rep.Derivation, "log.hermite")
		if !a0HermiteIdentityHolds(t, h, "1/(x*"+u+"^2)", map[string]string{u: "1/x"}) {
			t.Errorf("f != Dg + h + r for %+v", h.Output)
		}
		k3Equal(t, "g", k3Named(t, h, h.Output, "g"), "-1/"+u)
	})
	t.Run("hypertangent cubic pole", func(t *testing.T) {
		rep := a0Report(t, "1/tan(x)^3")
		u := a0TowerVar(t, rep, "tan(x)")
		h := k3Step(t, rep.Derivation, "tan.hermite")
		if !a0HermiteIdentityHolds(t, h, "1/"+u+"^3", map[string]string{u: u + "^2 + 1"}) {
			t.Errorf("f != Dg + h + r for %+v", h.Output)
		}
	})
	t.Run("special part only", func(t *testing.T) {
		rep := a0Report(t, "x/(tan(x)^2+1)^2")
		root := k3Step(t, rep.Derivation, "tan")
		if len(k3Steps(rep.Derivation.Steps, "tan.hermite")) != 0 {
			t.Fatalf("no Hermite step expected: the denominator is a power of t^2+1, which is special")
		}
		note := false
		for _, w := range root.Work {
			note = note || strings.Contains(w.Equation, "HermiteReduce: nothing to do")
		}
		if !note {
			t.Errorf("no 'nothing to do' note on the case root: %+v", root.Work)
		}
	})
}

// Ex 5.6.2, pp.151-152: (2 log² x − log x − x²)/(log³ x − x² log x). r_n = −4x(x²−1)(z − x) is not
// a constant (the box's resultant differs from the book's by a power of x) and r_s = x²(z² − 1/4),
// so the integral is not elementary (it is ½ log((log x + x)/(log x − x)) + Li(x)).
func TestStepsEx562ResidueCriterionProvesLiNonElementarySteps2cA0(t *testing.T) {
	rep := a0Report(t, "(2*log(x)^2 - log(x) - x^2)/(log(x)^3 - x^2*log(x))")
	d := rep.Derivation
	if d.Verdict != DerivationProvedNotElementary {
		t.Fatalf("verdict %q (stopped at %q), want proved_not_elementary", d.Verdict, d.StoppedAt)
	}
	if d.Certificate == nil || !strings.Contains(d.Certificate.Step, "ResidueReduce") ||
		!strings.Contains(d.Certificate.Theorem, "5.6.1") {
		t.Fatalf("certificate %+v", d.Certificate)
	}
	res := k3Step(t, d, "tower.residue")
	rnText := k3Work(t, res, "SplitFactor(R, κ_D): r_n")
	if !rationalFuncDependsOnVar(k3Parse(t, rnText), "z") {
		t.Errorf("r_n = %s is a constant in z; the book's is -4x(x^2-1)(z-x)", rnText)
	}
	// The book's r_n vanishes at z = x: it is a multiple of z − x by an element of k.
	if q := k3Parse(t, rnText).Div(k3Parse(t, "z - x")).Simplify(); rationalFuncDependsOnVar(q, "z") || q.IsZero() {
		t.Errorf("r_n = %s is not (an element of k) * (z - x)", rnText)
	}
	rsText := k3Work(t, res, "SplitFactor(R, κ_D): r_s")
	if q := k3Parse(t, rsText).Div(k3Parse(t, "z^2 - 1/4")).Simplify(); rationalFuncDependsOnVar(q, "z") || q.IsZero() {
		t.Errorf("r_s = %s is not (an element of k) * (z^2 - 1/4), the book's r_s = x^2 (z^2 - 1/4)", rsText)
	}
	if len(k3Steps(k3Step(t, d, "log").Children, "tower.residue")) != 1 {
		t.Errorf("the residue step must be a child of the case root")
	}
	text := RenderStepsText(rep)
	for _, want := range []string{"Proved not elementary", "Theorem 5.6.1(ii), p.149", "IntegratePrimitive (Bronstein p.160)"} {
		if !strings.Contains(text, want) {
			t.Errorf("rendered derivation lacks %q", want)
		}
	}
}

// Variation: the residue criterion proves ∫dx/log x = li(x) non-elementary. The certificate rides
// the result of IntegratePrimitive itself, also on the call path without a field or a recorder.
func TestStepsResidueCertificateVariationSteps2cA0(t *testing.T) {
	rep := a0Report(t, "1/log(x)")
	if rep.Derivation.Verdict != DerivationProvedNotElementary || rep.Derivation.Certificate == nil ||
		!strings.Contains(rep.Derivation.Certificate.Step, "ResidueReduce") {
		t.Fatalf("1/log(x): verdict %q, certificate %+v", rep.Derivation.Verdict, rep.Derivation.Certificate)
	}

	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "t": mustParseRational(t, "1/x")}}
	res, err := IntegratePrimitive(NewPolyOverFieldConst(rationalOne), NewPolyOverFieldVar("t"), D)
	if err != nil {
		t.Fatal(err)
	}
	if res.Elementary || res.Certificate == nil || !strings.Contains(res.Certificate.Theorem, "5.6.1(ii)") {
		t.Errorf("IntegratePrimitive(1/t), Dt = 1/x: elementary=%v certificate=%+v", res.Elementary, res.Certificate)
	}
}

// PolynomialReduce (box p.141; Ex 5.4.1: tan² x = D(tan x) − 1): one pass for degree 2, two for 4.
func TestStepsPolynomialReduceInTanExtensionSteps2cA0(t *testing.T) {
	rep := a0Report(t, "tan(x)^2")
	u := a0TowerVar(t, rep, "tan(x)")
	p := k3Step(t, rep.Derivation, "tan.polyreduce")
	k3Equal(t, "q", k3Named(t, p, p.Output, "q"), u)
	k3Equal(t, "r", k3Named(t, p, p.Output, "r"), "-1")
	m := strings.Split(k3Work(t, p, "pass 1: m = deg p − δ(t) + 1"), " = ")
	k3Equal(t, "m", m[len(m)-1], "1")

	rep = a0Report(t, "tan(x)^4")
	u = a0TowerVar(t, rep, "tan(x)")
	p = k3Step(t, rep.Derivation, "tan.polyreduce")
	q := k3Parse(t, k3Named(t, p, p.Output, "q"))
	r := k3Parse(t, k3Named(t, p, p.Output, "r"))
	if deg := rationalFuncDegree(r, u); deg >= hypertangentDelta {
		t.Errorf("deg r = %d, want < %d", deg, hypertangentDelta)
	}
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, u: k3Parse(t, u+"^2 + 1")}}
	if !D.DerivRationalFunc(q).Add(r).Sub(k3Parse(t, u+"^4")).Simplify().IsZero() {
		t.Errorf("p != Dq + r for q = %v, r = %v", q, r)
	}
	_ = k3Work(t, p, "pass 2: m = deg p − δ(t) + 1") // tan^4 needs a second pass; k3Work fails the test without one
}

// The ASSEMBLE line shows the rational part in lowest terms: x*exp(x) used to print
// (x^2 - x)*t1/x.
func TestStepsAssembleIsReducedSteps2cA0(t *testing.T) {
	cases := []struct {
		name     string
		num, den *PolyOverField
		want     string // the reduced rational part, as a rational function in x and t1
	}{
		{"common factor x", NewPolyOverFieldMonomial("t1", mustParseRational(t, "x^2 - x"), 1),
			NewPolyOverFieldConst(mustParseRational(t, "x")), "(x - 1)*t1"},
		{"common factor t1 - 1", NewPolyOverFieldVar("t1").Mul(NewPolyOverFieldVar("t1")).Sub(NewPolyOverFieldConst(rationalOne)),
			NewPolyOverFieldVar("t1").Sub(NewPolyOverFieldConst(rationalOne)), "t1 + 1"},
		{"already reduced", NewPolyOverFieldVar("t1"), NewPolyOverFieldConst(mustParseRational(t, "x + 1")), "t1/(x + 1)"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			res := IntegrationResult{RationalPartNum: c.num, RationalPartDen: c.den, IsElementary: true}
			reduced := reduceRationalPartForSteps(res, "t1")
			if res.RationalPartNum != c.num || res.RationalPartDen != c.den {
				t.Fatalf("the input was modified")
			}
			before, err1 := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
			after, err2 := polyOverFieldFracToRationalFuncMultivariate(reduced.RationalPartNum, reduced.RationalPartDen)
			if err1 != nil || err2 != nil {
				t.Fatal(err1, err2)
			}
			if !after.Sub(before).Simplify().IsZero() {
				t.Errorf("the value changed: %v -> %v", before, after)
			}
			text := strings.TrimSpace(FormatIntegrationResult(&reduced, "x"))
			k3Equal(t, "formatted rational part", text, c.want)
			if c.name == "common factor x" && strings.Contains(text, "/x") {
				t.Errorf("formatted %q still divides by x", text)
			}
		})
	}

	// End to end: x*exp(x).
	rep := a0Report(t, "x*exp(x)")
	u := a0TowerVar(t, rep, "exp(x)")
	k3Equal(t, "ASSEMBLE", rep.CoreAnswer.Tower, "(x - 1)*"+u)
}
