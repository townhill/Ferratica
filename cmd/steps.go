package cmd

import (
	"fmt"
	"io"
	"time"

	"ferratica/polynomial"
)

// printIntegrationSteps prints the steps-mode derivation of ∫ expr d varName
// (docs/teaching_trace_report.md; Ferratica-2tlmv). The answer line is printed by the
// caller exactly as without steps: steps never changes the shipped answer.
func printIntegrationSteps(w io.Writer, expr, varName string, mode polynomial.AlgebraicLogDisplayMode) (*polynomial.StepsReport, error) {
	rep, err := polynomial.IntegrateSteps(expr, varName, mode)
	if err != nil {
		return nil, err
	}
	printStepsReport(w, rep)
	return rep, nil
}

func printStepsReport(w io.Writer, rep *polynomial.StepsReport) {
	fmt.Fprintln(w)
	fmt.Fprint(w, polynomial.RenderStepsText(rep))
	fmt.Fprintln(w)
}

// stepsShipAnswer is the answer text a steps report already holds: its ship run is the public
// API call, so a text-syntax request without a trace does not run it a second time.
func stepsShipAnswer(rep *polynomial.StepsReport, syntax polynomial.OutputSyntax, trace bool) (string, bool) {
	if rep == nil || trace || syntax != polynomial.OutputSyntaxText {
		return "", false
	}
	return rep.ShipText, true
}

// stepsWithinTimeLimit is the derivation for an answer that was found, or stopped, since started: with a
// limit it has the time that the answer left, and none after a stopped search.
func stepsWithinTimeLimit(limit time.Duration, started time.Time, expr, varName string, mode polynomial.AlgebraicLogDisplayMode, answer timedAnswer) *polynomial.StepsReport {
	if limit <= 0 {
		return polynomial.DeriveSteps(expr, varName, mode, answer.outcome, answer.text, polynomial.StepsLimit{})
	}
	reason := fmt.Sprintf("the time limit of %s (--time-limit)", limit)
	if answer.stopped {
		return polynomial.UnderivedStepsReport(expr, varName, nil, answer.text, reason)
	}
	return polynomial.DeriveSteps(expr, varName, mode, answer.outcome, answer.text,
		polynomial.StepsLimit{Remaining: limit - time.Since(started), Reason: reason})
}

// shippedAnswer is the answer a steps run has found, in the syntax asked for, without a second integration.
func shippedAnswer(found timedAnswer, expr, varName string, syntax polynomial.OutputSyntax) timedAnswer {
	if found.stopped || syntax == polynomial.OutputSyntaxText {
		return found
	}
	found.text, found.err = polynomial.RenderShippedOutcome(expr, varName, found.outcome, syntax)
	return found
}

// tracedAfterSteps runs the integration once more for its trace, in the time that is left. When none is
// left, or the traced run is stopped, the answer is the one that was found before.
func tracedAfterSteps(found timedAnswer, limit time.Duration, started time.Time, expr, varName string, syntax polynomial.OutputSyntax, run func() timedAnswer) timedAnswer {
	if limit <= 0 {
		return run()
	}
	if remaining := limit - time.Since(started); remaining > 0 && !found.stopped {
		if answer := outcomeWithinTimeLimit(remaining, run); !answer.stopped {
			return answer
		}
	}
	return shippedAnswer(found, expr, varName, syntax)
}
