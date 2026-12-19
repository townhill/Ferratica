package cmd

import (
	"strings"

	"ferratica/polynomial"
)

// integrationAnswer returns the text to print for an indefinite integral and the unverified note
// ("" when the answer needs none; see polynomial.UnverifiedAnswerNote). The steps path ships the
// outcome the derivation already computed; otherwise the string API runs.
func integrationAnswer(stepsRep *polynomial.StepsReport, expr, varName string, mode polynomial.AlgebraicLogDisplayMode, syntax polynomial.OutputSyntax, trace bool, tracer polynomial.Tracer) (text, note string, err error) {
	text, note, _, err = integrationAnswerOutcome(stepsRep, expr, varName, mode, syntax, trace, tracer)
	return text, note, err
}

// integrationAnswerOutcome is integrationAnswer plus the outcome the text and the note were computed
// from (the steps report's ship outcome, or the string API's), for `integrate --output json`. The
// outcome is nil exactly when err is not.
func integrationAnswerOutcome(stepsRep *polynomial.StepsReport, expr, varName string, mode polynomial.AlgebraicLogDisplayMode, syntax polynomial.OutputSyntax, trace bool, tracer polynomial.Tracer) (text, note string, outcome *polynomial.IntegrationOutcome, err error) {
	if text, ok := stepsShipAnswer(stepsRep, syntax, trace); ok {
		return text, polynomial.UnverifiedAnswerNote(stepsRep.Ship), stepsRep.Ship, nil
	}
	return polynomial.IntegrateStringWithRenderModeOutcome(expr, varName, mode, syntax, tracer)
}

// noteLine formats a non-empty note as the line printed after an answer: a LaTeX comment for
// LaTeX output, the bare note otherwise. It returns "" for an empty note.
func noteLine(note string, syntax polynomial.OutputSyntax) string {
	if strings.TrimSpace(note) == "" {
		return ""
	}
	if syntax == polynomial.OutputSyntaxLaTeX {
		return "% " + note + "\n"
	}
	return note + "\n"
}
