package cmd

import (
	"fmt"

	"ferratica/polynomial"
)

// printIntegrationSteps prints the steps-mode derivation of ∫ expr d varName
// (docs/teaching_trace_report.md; Ferratica-2tlmv). The answer line is printed by the
// caller exactly as without steps: steps never changes the shipped answer.
func printIntegrationSteps(expr, varName string, mode polynomial.AlgebraicLogDisplayMode) (*polynomial.StepsReport, error) {
	rep, err := polynomial.IntegrateSteps(expr, varName, mode)
	if err != nil {
		return nil, err
	}
	fmt.Println()
	fmt.Print(polynomial.RenderStepsText(rep))
	fmt.Println()
	return rep, nil
}

// stepsShipAnswer is the answer text a steps report already holds: its ship run is the public
// API call, so a text-syntax request without a trace does not run it a second time.
func stepsShipAnswer(rep *polynomial.StepsReport, syntax polynomial.OutputSyntax, trace bool) (string, bool) {
	if rep == nil || trace || syntax != polynomial.OutputSyntaxText {
		return "", false
	}
	return rep.ShipText, true
}
