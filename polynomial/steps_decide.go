package polynomial

import "strings"

// What a steps report establishes, decided once for every reader of it (steps_render_text.go,
// steps_render_json.go), so that none of them can show as a proof what another withholds.

// StepsVerdict is the verdict of a steps report.
type StepsVerdict string

const (
	// StepsElementary: the derivation found an antiderivative and verified it in the tower.
	StepsElementary StepsVerdict = "elementary"
	// StepsProvedNotElementary: there is a proof that no elementary antiderivative exists, the
	// derivation's certificate or, with ByAnswer, that of the shipped answer.
	StepsProvedNotElementary StepsVerdict = "proved_not_elementary"
	// StepsNotElementaryOverKT: the derivation's proof holds over the tower's field only, because a
	// generator of the tower is not elementary (Bronstein p.136).
	StepsNotElementaryOverKT StepsVerdict = "not_elementary_over_kt"
	// StepsUndecided: neither run proved anything about elementarity in this derivation.
	StepsUndecided StepsVerdict = "undecided"
	// StepsWithheld: the derivation claims a proof that a verified elementary answer contradicts.
	StepsWithheld StepsVerdict = "withheld"
)

// stepsDecision is the verdict of a report with what belongs to it.
type stepsDecision struct {
	Verdict StepsVerdict
	// ByAnswer: the proof is the certificate of the shipped answer (under Reconcile), not the derivation's.
	ByAnswer bool
	// Certificate is the derivation's proof; nil for a verdict that has none, and for a withheld one.
	Certificate *NoSolutionCertificate
	// StoppedAt says why the derivation decided nothing; "" where it did.
	StoppedAt string
}

func decideSteps(rep *StepsReport) stepsDecision {
	d := rep.Derivation
	if d == nil {
		return stepsDecision{Verdict: StepsUndecided, StoppedAt: "the derivation run produced no record. This is not a proof."}
	}
	switch d.Verdict {
	case DerivationElementary:
		return stepsDecision{Verdict: StepsElementary}
	case DerivationProvedNotElementary, DerivationNotElementaryOverKT:
		switch {
		case stepsHasInconsistency(rep):
			return stepsDecision{Verdict: StepsWithheld}
		case d.Verdict == DerivationNotElementaryOverKT || stepsNonElementaryGenerator(rep):
			return stepsDecision{Verdict: StepsNotElementaryOverKT, Certificate: d.Certificate}
		}
		return stepsDecision{Verdict: StepsProvedNotElementary, Certificate: d.Certificate}
	}
	if stepsShipProvesNonElementary(rep.Ship) {
		return stepsDecision{Verdict: StepsProvedNotElementary, ByAnswer: true, StoppedAt: d.StoppedAt}
	}
	return stepsDecision{Verdict: StepsUndecided, StoppedAt: d.StoppedAt}
}

// stepsNonElementaryGenerator reports a generator of the tower that is none of the elementary
// monomials or an algebraic one (stepsExtensionKind).
func stepsNonElementaryGenerator(rep *StepsReport) bool {
	for _, t := range rep.Tower {
		if t.Kind == stepsOtherGenerator {
			return true
		}
	}
	return false
}

func stepsHasInconsistency(rep *StepsReport) bool {
	for _, l := range rep.Reconcile {
		if strings.HasPrefix(l, "INCONSISTENCY") {
			return true
		}
	}
	return false
}

// stepsReduction are the steps of the derivation without the decisions about the tower, which are in
// TowerSteps.
func stepsReduction(rep *StepsReport) []*DerivationStep {
	if rep.Derivation == nil {
		return nil
	}
	var out []*DerivationStep
	for _, s := range rep.Derivation.Steps {
		if s != nil && !strings.HasPrefix(s.ID, "tower.") {
			out = append(out, s)
		}
	}
	return out
}

// stepsBoxes are the summaries of the algorithms that occur in the steps of the report, by name.
func stepsBoxes(rep *StepsReport) map[string]string {
	out := map[string]string{}
	var visit func(steps []*DerivationStep)
	visit = func(steps []*DerivationStep) {
		for _, s := range steps {
			if s == nil {
				continue
			}
			if summary, ok := stepsBoxSummaries[s.Algorithm.Name]; ok {
				out[s.Algorithm.Name] = summary
			}
			visit(s.Children)
		}
	}
	visit(rep.TowerSteps)
	visit(stepsReduction(rep))
	return out
}
