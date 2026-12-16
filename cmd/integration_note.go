package cmd

import (
	"strings"

	"ferratica/polynomial"
)

// integrationAnswer returns the text to print for an indefinite integral and the unverified note
// ("" when the answer needs none; see polynomial.UnverifiedAnswerNote). The steps path ships the
// outcome the derivation already computed; otherwise the string API runs.
func integrationAnswer(stepsRep *polynomial.StepsReport, expr, varName string, mode polynomial.AlgebraicLogDisplayMode, syntax polynomial.OutputSyntax, trace bool, tracer polynomial.Tracer) (text, note string, err error) {
	if text, ok := stepsShipAnswer(stepsRep, syntax, trace); ok {
		return text, polynomial.UnverifiedAnswerNote(stepsRep.Ship), nil
	}
	return polynomial.IntegrateStringWithRenderModeNote(expr, varName, mode, syntax, tracer)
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
