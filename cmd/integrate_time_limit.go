package cmd

import (
	"fmt"
	"strings"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The time limit of `integrate` (casbench benches F and H: seventeen integrals ran past the benchmark's 30 s).
//
// Most of the integrator's searches are bounded by structural work, not by a clock, and for some integrands that
// work is minutes: products with five symbolic exponents, towers over several parameters. The command therefore
// stops waiting after --time-limit and prints the undecided answer, with a note that names the limit. That is a
// decline and never a verdict: nothing was proved about the integral, and a longer limit may answer it.
//
// The limit is enforced here, outside the integrator. IntegrateOptions.TimeLimit is not used: it is cooperative
// (checked at stage boundaries, so one long exact operation overruns it), and a request that carries it is
// routed as a nested one and skips route chains (IntegrateOptions.isNestedIntegrationRequest), so it would change
// answers that arrive in time. The search runs in a goroutine that the process abandons at the limit; the
// command then returns and the process exits. Under --trace, and under --steps with text output, the default
// limit is not applied (an explicit --time-limit is). With --steps the answer is found first, and the derivation
// has the time that is left (stepsWithinTimeLimit).

// timeLimitNote is the note printed with the undecided answer of a stopped search.
func timeLimitNote(limit time.Duration) string {
	return fmt.Sprintf("Note: the search was stopped at the time limit of %s (--time-limit; 0 means no limit). This is not a verdict.", limit)
}

// integrateTimeLimit returns the limit of this run: the flag's value, or none for a traced run, or one that
// prints steps as text, that did not set it.
func integrateTimeLimit(cmd *cobra.Command) time.Duration {
	if (traceFlag != "" || stepsFlag && !integrateJSONOutput()) && (cmd == nil || !cmd.Flags().Changed("time-limit")) {
		return 0
	}
	return timeLimitFlag
}

func integrateJSONOutput() bool {
	return strings.EqualFold(strings.TrimSpace(outputSyntaxFlag), "json")
}

// answerWithinTimeLimit runs answer and returns what it returns, or the undecided text with timeLimitNote when
// answer has not returned after limit. limit <= 0 runs answer with no limit. After a stop answer keeps running in
// its goroutine until the process exits.
func answerWithinTimeLimit(limit time.Duration, answer func() (text, note string, err error)) (string, string, error) {
	r := outcomeWithinTimeLimit(limit, func() timedAnswer {
		text, note, err := answer()
		return timedAnswer{text: text, note: note, err: err}
	})
	return r.text, r.note, r.err
}

// timedAnswer is an integration answer as outcomeWithinTimeLimit hands it back: the text to print, the
// unverified note, the outcome both were computed from, and the error. A stopped search has the
// undecided text, timeLimitNote, stopped set, and no outcome.
type timedAnswer struct {
	text, note string
	outcome    *polynomial.IntegrationOutcome
	err        error
	stopped    bool
}

// outcomeWithinTimeLimit is answerWithinTimeLimit for a caller that also needs the outcome (`integrate
// --output json`): it runs answer and returns what it returns, or a stopped answer when answer has not
// returned after limit. limit <= 0 runs answer with no limit. After a stop answer keeps running in its
// goroutine until the process exits.
func outcomeWithinTimeLimit(limit time.Duration, answer func() timedAnswer) timedAnswer {
	if limit <= 0 {
		return answer()
	}
	done := make(chan timedAnswer, 1)
	go func() {
		done <- answer()
	}()
	timer := time.NewTimer(limit)
	defer timer.Stop()
	select {
	case r := <-done:
		return r
	case <-timer.C:
		return timedAnswer{text: polynomial.UndecidedIntegralText, note: timeLimitNote(limit), stopped: true}
	}
}
