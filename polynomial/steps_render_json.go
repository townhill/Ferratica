package polynomial

import (
	"slices"
	"strings"
)

// The JSON reader of a StepsReport (`integrate --steps --output json`). Like RenderStepsText it only
// reads recorded values, and what the report establishes comes from decideSteps, which both share.
//
// A value that is one expression has LaTeX beside it, in a field of the same name with _latex added,
// by the printer of answer_latex (ResultLaTeX). A value that is prose or an equation has none.

// StepsJSON is a StepsReport as `integrate --help` describes it.
type StepsJSON struct {
	Verdict StepsVerdict `json:"verdict"`
	// ProvedBy is "answer" when the proof is the certificate of the shipped answer and the derivation
	// itself decided nothing; absent otherwise.
	ProvedBy    string                 `json:"proved_by,omitempty"`
	StoppedAt   string                 `json:"stopped_at,omitempty"`
	Certificate []StepsCertificateJSON `json:"certificate,omitempty"`
	Tower       []StepsGeneratorJSON   `json:"tower"`
	Constants   []StepsConstantJSON    `json:"constants"`
	TowerSteps  []StepJSON             `json:"tower_steps"`
	Derivation  []StepJSON             `json:"derivation"`
	Assembled   *StepsAssembledJSON    `json:"assembled,omitempty"`
	// Verified is how the assembled answer was checked in the tower; NotVerified says that it was not.
	Verified    string            `json:"verified,omitempty"`
	NotVerified string            `json:"not_verified,omitempty"`
	Reconcile   []string          `json:"reconcile,omitempty"`
	Boxes       map[string]string `json:"boxes,omitempty"`
	Route       *RouteJSON        `json:"route,omitempty"`
}

// StepsCertificateJSON is one link of the chain of NoSolutionCertificate, outermost first.
type StepsCertificateJSON struct {
	Step      string `json:"step"`
	Theorem   string `json:"theorem"`
	Statement string `json:"statement"`
	StepID    string `json:"step_id,omitempty"`
}

// StepsGeneratorJSON is one generator of the tower.
type StepsGeneratorJSON struct {
	Variable        string `json:"variable"`
	Kind            string `json:"kind"`
	Expression      string `json:"expression,omitempty"`
	ExpressionLaTeX string `json:"expression_latex,omitempty"`
	Derivative      string `json:"derivative,omitempty"`
	DerivativeLaTeX string `json:"derivative_latex,omitempty"`
}

// StepsConstantJSON is a constant adjoined to the field of constants.
type StepsConstantJSON struct {
	Variable     string `json:"variable"`
	Denotes      string `json:"denotes,omitempty"`
	DenotesLaTeX string `json:"denotes_latex,omitempty"`
	Note         string `json:"note,omitempty"`
}

// StepsAssembledJSON is the derivation's antiderivative, in the tower and with the generators substituted.
type StepsAssembledJSON struct {
	Tower       string `json:"tower,omitempty"`
	TowerLaTeX  string `json:"tower_latex,omitempty"`
	Values      string `json:"values,omitempty"`
	ValuesLaTeX string `json:"values_latex,omitempty"`
}

// StepJSON is a DerivationStep.
type StepJSON struct {
	ID         string               `json:"id,omitempty"`
	Algorithm  string               `json:"algorithm"`
	Source     string               `json:"source,omitempty"`
	Why        string               `json:"why,omitempty"`
	Theorem    string               `json:"theorem,omitempty"`
	Guarantees string               `json:"guarantees,omitempty"`
	Hypotheses []StepHypothesisJSON `json:"hypotheses,omitempty"`
	Input      []StepValueJSON      `json:"input,omitempty"`
	Work       []StepWorkJSON       `json:"work,omitempty"`
	Output     []StepValueJSON      `json:"output,omitempty"`
	Failure    string               `json:"failure,omitempty"`
	Deviation  string               `json:"deviation,omitempty"`
	Generalize *StepTemplateJSON    `json:"generalize,omitempty"`
	Children   []StepJSON           `json:"children,omitempty"`
}

// StepHypothesisJSON is one hypothesis of a step's theorem; Holds is always present.
type StepHypothesisJSON struct {
	Statement string `json:"statement"`
	Holds     bool   `json:"holds"`
	Evidence  string `json:"evidence,omitempty"`
}

// StepValueJSON is a named value in tower variables, and in Values with the generators substituted
// where that is another text.
type StepValueJSON struct {
	Name        string `json:"name"`
	Value       string `json:"value"`
	ValueLaTeX  string `json:"value_latex,omitempty"`
	Values      string `json:"values,omitempty"`
	ValuesLaTeX string `json:"values_latex,omitempty"`
}

// StepWorkJSON is a line of work: an equation or a description, and its value if it has one.
type StepWorkJSON struct {
	Equation   string `json:"equation"`
	Value      string `json:"value,omitempty"`
	ValueLaTeX string `json:"value_latex,omitempty"`
}

// StepTemplateJSON is a step's recipe for a similar integrand.
type StepTemplateJSON struct {
	Recipe   string          `json:"recipe,omitempty"`
	Bindings []StepValueJSON `json:"bindings,omitempty"`
}

// RouteJSON names what produced the shipped answer.
type RouteJSON struct {
	Engine string `json:"engine,omitempty"`
	Method string `json:"method,omitempty"`
	Reason string `json:"reason,omitempty"`
}

// OutcomeRoute is the route of the outcome's certificate, or nil when it names none.
func OutcomeRoute(outcome *IntegrationOutcome) *RouteJSON {
	if outcome == nil || outcome.Certificate == nil {
		return nil
	}
	c := outcome.Certificate
	route := RouteJSON{Engine: strings.TrimSpace(c.Engine), Method: strings.TrimSpace(c.Method), Reason: strings.TrimSpace(c.Reason)}
	if route == (RouteJSON{}) {
		return nil
	}
	return &route
}

// certifiedStep is the first step, at or below these, of the certificate's algorithm that recorded this very
// certificate as its reason for having no solution; nil when none did.
func certifiedStep(steps []*DerivationStep, c *NoSolutionCertificate) *DerivationStep {
	for _, s := range steps {
		if s == nil {
			continue
		}
		if s.Algorithm.Name+" ("+s.Algorithm.Box+")" == c.Step {
			for _, line := range s.Work {
				if line.Value == c.String() {
					return s
				}
			}
		}
		if found := certifiedStep(s.Children, c); found != nil {
			return found
		}
	}
	return nil
}

// StepsAsJSON reads a report into the object for --output json.
func StepsAsJSON(rep *StepsReport) *StepsJSON {
	if rep == nil {
		return nil
	}
	w := stepsJSONWriter{}
	for _, t := range rep.Tower {
		w.names = append(w.names, t.Var)
	}
	for _, c := range rep.Constants {
		w.names = append(w.names, c.Var)
	}
	decision := decideSteps(rep)
	out := &StepsJSON{
		Verdict: decision.Verdict, StoppedAt: decision.StoppedAt,
		Tower: []StepsGeneratorJSON{}, Constants: []StepsConstantJSON{},
		TowerSteps: w.steps(rep.TowerSteps), Derivation: w.steps(stepsReduction(rep)),
		Verified: rep.CoreVerified, Reconcile: rep.Reconcile, Boxes: stepsBoxes(rep), Route: OutcomeRoute(rep.Ship),
	}
	if decision.ByAnswer {
		out.ProvedBy = "answer"
	}
	scope := stepsReduction(rep)
	for c := decision.Certificate; c != nil; c = c.Inner {
		link := StepsCertificateJSON{Step: c.Step, Theorem: c.Theorem, Statement: c.Statement, StepID: c.StepID}
		if step := certifiedStep(scope, c); step != nil {
			link.StepID, scope = step.ID, step.Children // what it holds because of is below the step
		}
		out.Certificate = append(out.Certificate, link)
	}
	for _, t := range rep.Tower {
		out.Tower = append(out.Tower, StepsGeneratorJSON{Variable: t.Var, Kind: t.Kind, Expression: t.Expression,
			ExpressionLaTeX: w.latex(t.Expression), Derivative: t.Derivative, DerivativeLaTeX: w.latex(t.Derivative)})
	}
	for _, c := range rep.Constants {
		out.Constants = append(out.Constants, StepsConstantJSON{Variable: c.Var, Denotes: c.Denotes, DenotesLaTeX: w.latex(c.Denotes), Note: c.Note})
	}
	if a := rep.CoreAnswer; a != (FieldValue{}) {
		out.Assembled = &StepsAssembledJSON{Tower: a.Tower, TowerLaTeX: w.latex(a.Tower), Values: a.Values, ValuesLaTeX: w.latex(a.Values)}
		if rep.CoreVerified == "" {
			out.NotVerified = stepsOr(rep.CoreCheck, "Not verified in the field.")
		}
	}
	return out
}

// stepsJSONWriter knows the names that the tower gives to its generators and constants.
type stepsJSONWriter struct{ names []string }

func (w stepsJSONWriter) steps(steps []*DerivationStep) []StepJSON {
	out := make([]StepJSON, 0, len(steps))
	for _, s := range steps {
		if s == nil {
			continue
		}
		step := StepJSON{
			ID: s.ID, Algorithm: s.Algorithm.Name, Source: s.Algorithm.Box, Why: s.Why,
			Theorem: s.Justify.Theorem, Guarantees: s.Justify.Guarantees,
			Input: w.values(s.Input), Output: w.values(s.Output),
			Failure: s.Failure, Deviation: s.Deviation, Children: w.steps(s.Children),
		}
		for _, h := range s.Justify.Hypotheses {
			step.Hypotheses = append(step.Hypotheses, StepHypothesisJSON(h))
		}
		for _, line := range s.Work {
			step.Work = append(step.Work, StepWorkJSON{Equation: line.Equation, Value: line.Value, ValueLaTeX: w.latex(line.Value)})
		}
		if g := s.Generalize; g != nil && (g.Recipe != "" || len(g.Bindings) > 0) {
			step.Generalize = &StepTemplateJSON{Recipe: g.Recipe, Bindings: w.values(g.Bindings)}
		}
		out = append(out, step)
	}
	return out
}

func (w stepsJSONWriter) values(values []NamedValue) []StepValueJSON {
	var out []StepValueJSON
	for _, v := range values {
		value := StepValueJSON{Name: v.Name, Value: v.Value.Tower, ValueLaTeX: w.latex(v.Value.Tower)}
		if v.Value.Values != "" && v.Value.Values != v.Value.Tower {
			value.Values, value.ValuesLaTeX = v.Value.Values, w.latex(v.Value.Values)
		}
		out = append(out, value)
	}
	return out
}

// latex typesets a value that is one expression. A lone word such as "holds" reads as a symbol and is
// prose, unless the tower has that name.
func (w stepsJSONWriter) latex(text string) string {
	text = strings.TrimSpace(text)
	word := len(text) > 1 && text != "pi" && !strings.ContainsFunc(text, func(r rune) bool { return (r < 'a' || r > 'z') && (r < 'A' || r > 'Z') })
	if word && !slices.Contains(w.names, text) {
		return ""
	}
	out, _ := ResultLaTeX(text)
	return out
}
