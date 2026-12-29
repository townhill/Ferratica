package polynomial

import (
	"slices"
	"sync/atomic"
)

// The record of a derivation run for steps mode (docs/teaching_trace_report.md §4.2;
// Ferratica-6ebwt). A derivation is DATA: renderers (text, Markdown, LaTeX) and golden tests
// read the recorded values, never rendered text. The theorem numbers and pages that steps cite
// come from docs/steps_mode/bronstein_theorem_map.md and docs/steps_mode/trager_theorem_map.md.
//
// Recording never changes a result. A field carries a *stepRecorder only in the derivation run;
// everywhere else it is nil, and the nil recorder is a no-op whose methods return at once and
// allocate nothing. A record point formats its values ONLY under `if rec := ...; rec != nil`, so
// the shipped run does not even build the strings.

// StepAlgorithm names the algorithm a step runs: the book's name and the page of its box.
type StepAlgorithm struct {
	Name string // e.g. "IntegrateHypertangentReduced"
	Box  string // e.g. "Bronstein p.169"
}

// Hypothesis is one hypothesis of the step's theorem, with whether it holds here and why.
type Hypothesis struct {
	Statement string // e.g. "sqrt(-1) is not in k"
	Holds     bool
	Evidence  string
}

// Justification is the theorem that makes the step correct.
type Justification struct {
	Theorem    string // e.g. "Theorem 5.10.3, p.167 (proof pp.168-169)"
	Guarantees string // what the theorem guarantees, in one sentence
	Hypotheses []Hypothesis
}

// FieldValue is a value both in tower variables and with the generators substituted.
type FieldValue struct {
	Tower  string // e.g. (t - x)/(t^2+1)
	Values string // e.g. (tan(x/2) - x)/(tan(x/2)^2+1); empty when not computed
}

// NamedValue is a named input or output of a step. Steps keep them in a slice, in the order
// the algorithm produces them, so that renderings are deterministic.
type NamedValue struct {
	Name  string
	Value FieldValue
}

// WorkLine is one intermediate computation: an equation or a description, and its value.
type WorkLine struct {
	Equation string
	Value    string
}

// Template is the "for a similar integrand" recipe (spec §1.2, field 8): the algorithm's general
// recipe with the instance's values bound to its placeholders. It is never text keyed to a
// particular integrand (CLAUDE.md §4).
type Template struct {
	Recipe   string
	Bindings []NamedValue
}

// DerivationStep is one step of a derivation (spec §1.2, the eight fields).
type DerivationStep struct {
	ID         string // stable, e.g. "tan.reduced.m1"
	Algorithm  StepAlgorithm
	Why        string // the decision that selected this algorithm
	Justify    Justification
	Input      []NamedValue
	Work       []WorkLine
	Output     []NamedValue
	Failure    string // what "no solution" here would prove, with its theorem; "" when nothing
	Generalize *Template
	Children   []*DerivationStep // sub-problems: an RDE, a coupled system, a recursion into k
	Deviation  string            // non-empty when the code deviates from the box, with the reason
}

// DerivationVerdict is the verdict language of spec §1.3.
type DerivationVerdict string

const (
	// DerivationElementary: the antiderivative was verified in the field.
	DerivationElementary DerivationVerdict = "elementary"
	// DerivationProvedNotElementary: a step whose theorem turns "no solution" into
	// non-elementarity fired (Bronstein map T5, T7, T8, T9, T10, E9), with a certificate.
	DerivationProvedNotElementary DerivationVerdict = "proved_not_elementary"
	// DerivationNotElementaryOverKT: the "no" came from a recursion into k under a
	// nonelementary primitive t (Bronstein p.136): not elementary over k(t) only.
	DerivationNotElementaryOverKT DerivationVerdict = "not_elementary_over_kt"
	// DerivationUndecided: a decline, a budget stop, an uncertified search, a heuristic failure.
	DerivationUndecided DerivationVerdict = "undecided"
)

// Derivation is the record of one derivation run.
type Derivation struct {
	Steps   []*DerivationStep
	Verdict DerivationVerdict
	// Certificate is set exactly when Verdict is DerivationProvedNotElementary (or
	// DerivationNotElementaryOverKT): the structured proof, {step, theorem, statement}.
	Certificate *NoSolutionCertificate
	// StoppedAt says where an undecided run stopped and why ("not a proof").
	StoppedAt string
}

// stepRecorder builds the step tree of one derivation run. Begin opens a step under the
// innermost open one; End closes it. All methods are no-ops on a nil recorder.
type stepRecorder struct {
	roots []*DerivationStep
	open  []*DerivationStep
	// published, when set, gets a copy of the tree each time a step opens or closes: what a caller on
	// another goroutine may read when it stops waiting for the run (deriveWithin).
	published *atomic.Pointer[[]*DerivationStep]
}

func newStepRecorder() *stepRecorder { return &stepRecorder{} }

// Begin opens a step and returns it; nil on a nil recorder.
func (r *stepRecorder) Begin(id string, alg StepAlgorithm) *DerivationStep {
	if r == nil {
		return nil
	}
	s := &DerivationStep{ID: id, Algorithm: alg}
	if n := len(r.open); n > 0 {
		parent := r.open[n-1]
		parent.Children = append(parent.Children, s)
	} else {
		r.roots = append(r.roots, s)
	}
	r.open = append(r.open, s)
	r.publish()
	return s
}

// publish stores a copy of the tree for another goroutine; a no-op unless one asked for it.
func (r *stepRecorder) publish() {
	if r.published == nil {
		return
	}
	steps := cloneDerivationSteps(r.roots)
	r.published.Store(&steps)
}

// cloneDerivationSteps copies the steps so that no later write of the recorder reaches the copy.
func cloneDerivationSteps(steps []*DerivationStep) []*DerivationStep {
	if steps == nil {
		return nil
	}
	out := make([]*DerivationStep, len(steps))
	for i, s := range steps {
		if s == nil {
			continue
		}
		c := *s
		c.Justify.Hypotheses = slices.Clone(s.Justify.Hypotheses)
		c.Input, c.Work, c.Output = slices.Clone(s.Input), slices.Clone(s.Work), slices.Clone(s.Output)
		if s.Generalize != nil {
			c.Generalize = &Template{Recipe: s.Generalize.Recipe, Bindings: slices.Clone(s.Generalize.Bindings)}
		}
		c.Children = cloneDerivationSteps(s.Children)
		out[i] = &c
	}
	return out
}

// End closes s and every step opened after it (a step left open by an early return is closed
// with its parent).
func (r *stepRecorder) End(s *DerivationStep) {
	if r == nil || s == nil {
		return
	}
	for i := len(r.open) - 1; i >= 0; i-- {
		if r.open[i] == s {
			r.open = r.open[:i]
			r.publish()
			return
		}
	}
}

// Discard closes s and removes it from the tree: for a step opened before the code knew whether it
// would apply, when it then declined.
func (r *stepRecorder) Discard(s *DerivationStep) {
	if r == nil || s == nil {
		return
	}
	r.End(s)
	remove := func(list []*DerivationStep) []*DerivationStep {
		for i := len(list) - 1; i >= 0; i-- {
			if list[i] == s {
				return append(list[:i:i], list[i+1:]...)
			}
		}
		return list
	}
	if n := len(r.open); n > 0 {
		parent := r.open[n-1]
		parent.Children = remove(parent.Children)
	} else {
		r.roots = remove(r.roots)
	}
	r.publish()
}

// Steps returns the recorded top-level steps.
func (r *stepRecorder) Steps() []*DerivationStep {
	if r == nil {
		return nil
	}
	return r.roots
}

// AddInput, AddWork, AddOutput append to a step; no-ops on a nil step.
func (s *DerivationStep) AddInput(name string, v FieldValue) {
	if s != nil {
		s.Input = append(s.Input, NamedValue{Name: name, Value: v})
	}
}

func (s *DerivationStep) AddWork(equation, value string) {
	if s != nil {
		s.Work = append(s.Work, WorkLine{Equation: equation, Value: value})
	}
}

func (s *DerivationStep) AddOutput(name string, v FieldValue) {
	if s != nil {
		s.Output = append(s.Output, NamedValue{Name: name, Value: v})
	}
}

// derivationFromResult finishes a derivation run: the recorded steps, and the verdict read from
// the core's result. "Proved not elementary" needs a certificate (spec §1.3); the bare
// IsElementary = false is undecided.
func derivationFromResult(r *stepRecorder, result *IntegrationResult, verified bool) *Derivation {
	d := &Derivation{Steps: r.Steps(), Verdict: DerivationUndecided}
	switch {
	case result == nil:
		d.StoppedAt = "the exact core returned no result"
	case result.IsElementary && verified:
		d.Verdict = DerivationElementary
	case result.IsElementary:
		d.StoppedAt = "an antiderivative was found but not verified in the field"
	case result.NonElementaryCertificate != nil:
		d.Verdict = DerivationProvedNotElementary
		d.Certificate = result.NonElementaryCertificate
	default:
		d.StoppedAt = "the algorithm declined without a certificate; this is not a proof"
	}
	return d
}

// recorder returns the field's step recorder; nil outside a derivation run.
func (df *DifferentialField) recorder() *stepRecorder {
	if df == nil {
		return nil
	}
	return df.steps
}
