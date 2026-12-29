package polynomial

import (
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"testing"
	"time"
)

// The JSON reader of a steps report (steps_render_json.go) against the text reader: both take the verdict
// from decideSteps and list the same recorded steps.

// stepsVerdictLine is how the text begins its VERDICT section for each verdict.
var stepsVerdictLine = map[StepsVerdict]string{
	StepsElementary:          "Elementary; the antiderivative was verified in the tower.",
	StepsProvedNotElementary: "Proved not elementary",
	StepsNotElementaryOverKT: "Proved not elementary.",
	StepsUndecided:           "Not decided: ",
	StepsWithheld:            "Withheld: ",
}

// checkStepsReaders compares the two readings of rep and returns the JSON one.
func checkStepsReaders(t *testing.T, rep *StepsReport) *StepsJSON {
	t.Helper()
	text, got := RenderStepsText(rep), StepsAsJSON(rep)
	_, verdict, _ := strings.Cut(text, "\nVERDICT")
	verdict = strings.TrimSpace(verdict)
	if want, ok := stepsVerdictLine[got.Verdict]; !ok || !strings.HasPrefix(verdict, want) {
		t.Fatalf("%s: JSON says %q, the text %q", rep.Expr, got.Verdict, verdict)
	}
	if overKT := strings.Contains(verdict, "over k(t) only"); overKT != (got.Verdict == StepsNotElementaryOverKT) {
		t.Fatalf("%s: JSON says %q, the text %q", rep.Expr, got.Verdict, verdict)
	}
	var fromJSON []string
	var visit func(steps []StepJSON, depth int)
	visit = func(steps []StepJSON, depth int) {
		for _, s := range steps {
			head := s.Algorithm
			if s.Source != "" {
				head += " (" + s.Source + ")"
			}
			if s.ID != "" {
				head = "[" + s.ID + "] " + head
			}
			fromJSON = append(fromJSON, strings.Repeat(" ", stepsLabelWidth+2*(depth-1))+head)
			inner := strings.Repeat(" ", stepsLabelWidth+2*depth)
			for _, w := range s.Work {
				line := inner + w.Equation
				if w.Value != "" {
					line += " = " + w.Value
				}
				if !strings.Contains(text, line+"\n") {
					t.Fatalf("%s: the text has no line %q", rep.Expr, line)
				}
			}
			for label, values := range map[string][]StepValueJSON{"Input ": s.Input, "Output ": s.Output} {
				for _, v := range values {
					if !strings.Contains(text, inner+label+v.Name+" = "+v.Value) {
						t.Fatalf("%s: the text has no %s%s = %s", rep.Expr, label, v.Name, v.Value)
					}
				}
			}
			visit(s.Children, depth+1)
		}
	}
	visit(got.TowerSteps, 1)
	visit(got.Derivation, 1)
	var fromText []string
	for _, line := range strings.Split(text, "\n") {
		if slices.Contains(fromJSON, line) {
			fromText = append(fromText, line)
		}
	}
	if !slices.Equal(fromJSON, fromText) {
		t.Fatalf("%s: the steps differ:\nJSON %q\ntext %q", rep.Expr, fromJSON, fromText)
	}
	for _, link := range got.Certificate {
		if !strings.Contains(verdict, link.Step+": "+link.Statement+" ("+link.Theorem+")") {
			t.Fatalf("%s: the text does not show the link %+v:\n%s", rep.Expr, link, verdict)
		}
	}
	if because := strings.Count(verdict, "because "); len(got.Certificate) > 0 && len(got.Certificate) != because+1 {
		t.Fatalf("%s: %d links in JSON, %d in the text", rep.Expr, len(got.Certificate), because+1)
	}
	return got
}

func TestStepsJSONAgreesWithText(t *testing.T) {
	const tangent = "(tan(x)^3 + (x+1)*tan(x)^2 + tan(x) + x + 2)*exp(tan(x)) + 1/(x^2+1)"
	for expr, want := range map[string]StepsVerdict{
		"x^2": StepsElementary, "1/(x^3-1)": StepsElementary, "x*exp(x)": StepsElementary, "x*log(x)": StepsElementary,
		"1/(x^5-x-1)": StepsElementary, "tan(x)": "", "log(x^2)+log(x)": "", tangent: "",
		"exp(-x^2)": StepsProvedNotElementary, "exp(x)/x": StepsProvedNotElementary, "exp(exp(x))": StepsProvedNotElementary,
		"exp(exp(x))+log(x)": "", "sin(x)/x": StepsProvedNotElementary, "1/log(x)": StepsProvedNotElementary,
		"1/sqrt(x^4+1)": StepsUndecided, "sqrt(1+x^2)": "", "x/sqrt(x^4+1)": "", "RootOf(y^2-x^3-1,y)": "",
	} {
		t.Run(strings.ReplaceAll(expr, "/", ":"), func(t *testing.T) {
			t.Parallel()
			rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
			if err != nil {
				t.Fatal(err)
			}
			got := checkStepsReaders(t, rep)
			if want != "" && got.Verdict != want {
				t.Errorf("verdict %q, want %q", got.Verdict, want)
			}
			if (got.Verdict == StepsUndecided) != (got.StoppedAt != "") && got.ProvedBy == "" {
				t.Errorf("verdict %q with stopped_at %q", got.Verdict, got.StoppedAt)
			}
			if got.Verdict == StepsElementary && (got.Assembled == nil || got.Verified == "") {
				t.Errorf("elementary without its antiderivative and check: %+v", got)
			}
			if got.Verdict == StepsProvedNotElementary && got.ProvedBy == "" && len(got.Certificate) == 0 {
				t.Error("a proof without its certificate")
			}
		})
	}
}

// The verdicts that no integrand of the tests gives, on reports built by hand.
func TestStepsJSONVerdictsOfHandBuiltReports(t *testing.T) {
	inner := &NoSolutionCertificate{Step: "I", Theorem: "T2", Statement: "m < 0", StepID: "rde.1"}
	cert := &NoSolutionCertificate{Step: "S", Theorem: "T1", Statement: "no solution", Inner: inner}
	proof := &Derivation{Verdict: DerivationProvedNotElementary, Certificate: cert}
	success := &IntegrationOutcome{Status: IntegrationStatusSuccess}

	withheld := &StepsReport{Expr: "f", Variable: "x", Ship: success, ShipText: "(1/3)*x^3", Derivation: proof}
	withheld.Reconcile = stepsReconcile(withheld)
	got := checkStepsReaders(t, withheld)
	if got.Verdict != StepsWithheld || got.Certificate != nil || got.ProvedBy != "" || len(got.Reconcile) == 0 {
		t.Errorf("a withheld claim is shown as %+v", got)
	}

	overKT := &StepsReport{Expr: "g", Variable: "x", Ship: success, ShipText: "Si(x)", Derivation: proof,
		Tower: []StepsTowerLine{{Var: "t1", Kind: stepsOtherGenerator}}}
	got = checkStepsReaders(t, overKT)
	if got.Verdict != StepsNotElementaryOverKT || len(got.Certificate) != 2 || got.Certificate[1].StepID != "rde.1" {
		t.Errorf("a proof over k(t) is shown as %+v", got)
	}

	if got = checkStepsReaders(t, &StepsReport{Expr: "h", Variable: "x"}); got.Verdict != StepsUndecided || got.StoppedAt == "" {
		t.Errorf("no derivation is shown as %+v", got)
	}
}

// Every field of a step reaches the object, and an empty one leaves no key.
func TestStepsJSONHasEveryFieldOfAStep(t *testing.T) {
	value := []NamedValue{{Name: "p", Value: FieldValue{Tower: "x*t1", Values: "x*exp(x)"}}}
	step := &DerivationStep{
		ID: "hyperexp.1", Algorithm: StepAlgorithm{Name: "A", Box: "Bronstein p.1"}, Why: "why",
		Input: value, Output: value, Work: []WorkLine{{Equation: "deg p", Value: "1"}, {Equation: "a remark"}},
		Failure: "failure", Deviation: "deviation", Generalize: &Template{Recipe: "recipe", Bindings: value},
		Children: []*DerivationStep{{Algorithm: StepAlgorithm{Name: "B"}}},
	}
	step.Justify.Theorem, step.Justify.Guarantees = "theorem", "guarantees"
	step.Justify.Hypotheses = append(step.Justify.Hypotheses, Hypothesis{Statement: "h", Holds: false, Evidence: "e"})
	rep := &StepsReport{Expr: "f", Variable: "x", Tower: []StepsTowerLine{{Var: "t1", Kind: "k"}},
		Derivation: &Derivation{Verdict: DerivationUndecided, StoppedAt: "here", Steps: []*DerivationStep{step}}}
	raw, err := json.Marshal(StepsAsJSON(rep).Derivation)
	if err != nil {
		t.Fatal(err)
	}
	const v = `[{"name":"p","value":"x*t1","value_latex":"x \\cdot t_{1}","values":"x*exp(x)","values_latex":"x \\cdot e^{x}"}]`
	want := `[{"id":"hyperexp.1","algorithm":"A","source":"Bronstein p.1","why":"why","theorem":"theorem","guarantees":"guarantees",` +
		`"hypotheses":[{"statement":"h","holds":false,"evidence":"e"}],"input":` + v +
		`,"work":[{"equation":"deg p","value":"1","value_latex":"1"},{"equation":"a remark"}],"output":` + v +
		`,"failure":"failure","deviation":"deviation","generalize":{"recipe":"recipe","bindings":` + v + `},"children":[{"algorithm":"B"}]}]`
	if string(raw) != want {
		t.Errorf("got  %s\nwant %s", raw, want)
	}
}

func TestOutcomeRoute(t *testing.T) {
	if r := OutcomeRoute(nil); r != nil {
		t.Errorf("no outcome has the route %+v", r)
	}
	if r := OutcomeRoute(&IntegrationOutcome{Certificate: &IntegrationCertificate{}}); r != nil {
		t.Errorf("an empty certificate has the route %+v", r)
	}
	want := RouteJSON{Engine: "e", Method: "m", Reason: "r"}
	if r := OutcomeRoute(&IntegrationOutcome{Certificate: &IntegrationCertificate{Engine: "e", Method: "m", Reason: " r "}}); r == nil || *r != want {
		t.Errorf("route %+v, want %+v", r, want)
	}
}

// A derivation that is stopped keeps the answer and the steps that it recorded, and is undecided. The run
// goes on writing to its recorder afterwards, which -race checks against the reading of the report.
func TestStoppedDerivationKeepsAnswerAndSteps(t *testing.T) {
	ship := &IntegrationOutcome{Status: IntegrationStatusSuccess}
	rep := &StepsReport{Expr: "f", Variable: "x", Ship: ship, ShipText: "F"}
	recorded, release, ended := make(chan struct{}), make(chan struct{}), make(chan struct{})
	limit := StepsLimit{Remaining: 200 * time.Millisecond, Reason: "the time limit of 1s (--time-limit)"}
	got := rep.deriveWithin(limit, func(run *StepsReport, recorder *stepRecorder) {
		defer close(ended)
		outer := recorder.Begin("outer.1", StepAlgorithm{Name: "Outer"})
		inner := recorder.Begin("inner.1", StepAlgorithm{Name: "Inner"})
		inner.Work = append(inner.Work, WorkLine{Equation: "a", Value: "1"})
		recorder.End(inner)
		close(recorded)
		<-release
		for i := range 100 {
			outer.Work = append(outer.Work, WorkLine{Equation: fmt.Sprint(i)})
			recorder.End(recorder.Begin("late", StepAlgorithm{Name: "Late"}))
		}
		run.Derivation = &Derivation{Verdict: DerivationProvedNotElementary}
	})
	<-recorded
	close(release)
	out := checkStepsReaders(t, got)
	<-ended
	if got.Ship != ship || got.ShipText != "F" {
		t.Errorf("the answer changed: %+v", got)
	}
	if out.Verdict != StepsUndecided || !strings.Contains(out.StoppedAt, limit.Reason) || !strings.Contains(out.StoppedAt, "not a proof") {
		t.Errorf("a stopped derivation is %q, stopped at %q", out.Verdict, out.StoppedAt)
	}
	if len(out.Derivation) != 1 || len(out.Derivation[0].Children) != 1 || len(out.Derivation[0].Children[0].Work) != 1 {
		t.Errorf("the recorded steps are %+v", out.Derivation)
	}
	none := DeriveSteps("x*exp(x)", "x", AlgebraicLogDisplayExplicit, ship, "F", StepsLimit{Remaining: -1, Reason: "the limit"})
	if j := checkStepsReaders(t, none); j.Verdict != StepsUndecided || j.Derivation == nil || !strings.Contains(j.StoppedAt, "before the derivation began") {
		t.Errorf("a derivation without time is %+v", j)
	}
}

// A limit that is not reached changes nothing in the derivation.
func TestDerivationWithinItsLimitIsTheSame(t *testing.T) {
	for _, expr := range []string{"x*exp(x)", "exp(-x^2)", "1/sqrt(x^4+1)"} {
		free, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatal(err)
		}
		limited := DeriveSteps(expr, "x", AlgebraicLogDisplayExplicit, free.Ship, free.ShipText, StepsLimit{Remaining: time.Minute, Reason: "the limit"})
		if a, b := RenderStepsText(free), RenderStepsText(limited); a != b {
			t.Errorf("%s: with a limit\n%s\nwithout\n%s", expr, b, a)
		}
	}
}

// Each entry of a certificate names the step that recorded it, where several steps have the same algorithm.
func TestStepsJSONCertificateNamesItsSteps(t *testing.T) {
	for expr, want := range map[string][]string{
		"exp(-x^2)":           {"exp.poly.i1", "rde.poly"},
		"exp(x^2)+exp(2*x^2)": {"exp.poly.i2", "rde.poly"},
		"exp(x)/x+exp(2*x)":   {"exp.poly.i1", "rde.normal"},
		"1/log(x)":            {"tower.residue"},
		"sin(x)/x":            {"", ""}, // the hypertangent case records its reduction without substeps
	} {
		rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatal(err)
		}
		var got []string
		for _, c := range StepsAsJSON(rep).Certificate {
			got = append(got, c.StepID)
		}
		if !slices.Equal(got, want) {
			t.Errorf("%s: the certificate belongs to the steps %q, want %q", expr, got, want)
		}
	}
}

// A derivation that never began is not described as a case that is not recorded.
func TestStepsTextOfADerivationThatNeverBegan(t *testing.T) {
	text := RenderStepsText(UnderivedStepsReport("x*exp(x)", "x", nil, "", "the time limit"))
	if strings.Contains(text, "not recorded yet") || !strings.Contains(text, "in the time given") {
		t.Errorf("the text is\n%s", text)
	}
}
