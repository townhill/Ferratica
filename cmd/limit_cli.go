package cmd

import (
	"errors"
	"fmt"
	"runtime/metrics"
	"strings"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

func registerLimitCommand() {
	c := newAlgebraCommand("limit [expression] [x] [point]", "Limit of an expression",
		`The default is a two-sided limit at a finite point. Use --direction left (-) or
right (+) to approach from one side. The points oo and -oo take no direction.
An infinite limit prints as oo or -oo, and a limit that does not exist as undefined.
Roots, logarithms and powers use principal complex values, so sqrt(x) and x*log(x)
tend to zero even from the left at zero, and sqrt(x^2+1)/x to -1 at -oo.
At a jump of floor, ceiling, round, trunc, frac or mod the two sides differ:
floor(x) tends to 1 from the left at 2, and to 2 from the right.

A limit that is not found is "unsupported", with the reason in "error". That is no statement
about the limit. It includes a limit that was found only under a condition on a symbol, such as
sqrt(a*x^2+1)/x at oo, and a function that grows without bound and is not real, such as sqrt(x)
at -oo. --time-limit stops a computation that has not finished; it also stops, whatever the time
limit, when it has taken 2 GiB of memory.

When the limit depends on the sign of a symbol, the limits under each condition follow the reason, and are
"cases" in the JSON, each with "condition" and "result" (and both in LaTeX). The symbols are real numbers there.
"cases_complete" is false when the cases do not cover all their values, and absent when they do:
  ferratica limit "a*x" x oo
    a > 0: oo
    a < 0: -oo
    a = 0: 0
A condition is in the syntax of --assume. A list has no cases.

JSON includes direction only when requested. For an undefined two-sided limit,
it includes left and right if both one-sided values are known.
  ferratica limit "(1+1/x)^x" x oo
  ferratica limit "abs(x)/x" x 0 --direction left
  ferratica limit "1/(x+2)" x -- -2 --direction right`+entryByEntryHelp+`
The time limit holds for all of them together. The limit is undefined when that of an entry is.
  ferratica limit "[x,sin(x)/x]" x 0
  [0, 1]`,
		3, 3, entryByEntry(runLimit)) // entry_by_entry.go
	acceptAssumptions(c, `They decide the signs that a limit depends on, such as that of a in exp(-a*x) at oo:
  ferratica limit "exp(-a*x)" x oo --assume "a > 0"
  0
Those about the variable of the limit are not used.`, commandAssumptions{bound: argumentAt(1)})
	c.Flags().String("direction", "", "Approach a finite point from the left (-) or right (+)")
	c.Flags().Duration("time-limit", defaultIntegrateTimeLimit, "Stop the computation after this long and decline the limit (0: no limit)")
}

func runLimit(cmd *cobra.Command, args []string, out *algebraJSON) error {
	expr, variable, point := args[0], args[1], args[2]
	if err := errors.Join(needExpr(expr), needVar(variable), needLimitPoint(point)); err != nil {
		return errAlgebraInput{err}
	}
	if cmd.Flags().Changed("direction") {
		dir, _ := cmd.Flags().GetString("direction")
		switch dir {
		case "left", "-":
			out.Direction = "left"
		case "right", "+":
			out.Direction = "right"
		default:
			return badInput("--direction takes left (-) or right (+), got %q", dir)
		}
		switch strings.TrimLeft(strings.ToLower(strings.TrimSpace(point)), "+-") {
		case "oo", "inf", "infinity", "∞":
			return badInput("--direction requires a finite limit point, got %q", point)
		}
	}
	limit, _ := cmd.Flags().GetDuration("time-limit")
	started := time.Now()
	res, err := boundedLimit(limit, func() (string, error) {
		return polynomial.LimitString(expr, variable, point, out.Direction)
	})
	out.Result = limitResultText(res)
	if err != nil && listDeadline.IsZero() {
		rest := limit
		if limit > 0 {
			rest = max(limit-time.Since(started), time.Nanosecond)
		}
		out.Cases, out.CasesComplete = limitCases(args, out.Direction, err, rest)
	}
	output, _ := cmd.Flags().GetString("output")
	if err == nil && out.Direction == "" && out.Result == "undefined" && strings.EqualFold(strings.TrimSpace(output), "json") {
		// Optional detail must never change an already established two-sided result, so it gets
		// what is left of the time and is left out when that runs out.
		side := func(name string) (string, error) {
			rest := limit
			if limit > 0 {
				rest = max(limit-time.Since(started), time.Nanosecond)
			}
			return boundedLimit(rest, func() (string, error) { return limitSide(args, name) })
		}
		if left, err := side("left"); err == nil {
			if right, err := side("right"); err == nil {
				out.Left, out.Right = left, right
			}
		}
	}
	return err
}

// limitCaseJSON is an entry of "cases".
type limitCaseJSON struct {
	Condition      string `json:"condition"`
	Result         string `json:"result"`
	ConditionLaTeX string `json:"condition_latex,omitempty"`
	ResultLaTeX    string `json:"result_latex,omitempty"`
}

// limitCases are the cases of a limit that was declined, as far as they are found in the time that is left (0: no limit). complete is nil
// when they cover all real values of the symbols, or when there are none.
func limitCases(args []string, direction string, declined error, rest time.Duration) (cases []limitCaseJSON, complete *bool) {
	var until time.Time
	if rest > 0 {
		until = time.Now().Add(rest)
	}
	found := make(chan polynomial.LimitCase, 1000) // more than there can be, so that a computation that was given up does not block
	all, err := boundedLimit(rest, func() (string, error) {
		if polynomial.LimitCases(args[0], args[1], args[2], direction, declined, until, func(c polynomial.LimitCase) { found <- c }) {
			return "complete", nil
		}
		return "", nil
	})
	for len(found) > 0 {
		c := <-found
		cases = append(cases, limitCaseJSON{Condition: c.Condition, Result: limitResultText(c.Result)})
	}
	if len(cases) > 0 && (err != nil || all == "") {
		complete = new(bool)
	}
	return cases, complete
}

// printLimitCases prints the cases below the reason, in text output.
func printLimitCases(out *algebraJSON) {
	for _, c := range out.Cases {
		fmt.Printf("  %s: %s\n", c.Condition, c.Result)
	}
	if out.CasesComplete != nil {
		fmt.Println("  These cases do not cover all values of the symbols.")
	}
}

func attachLimitCasesLaTeX(out *algebraJSON) {
	for i, c := range out.Cases {
		out.Cases[i].ConditionLaTeX, _ = polynomial.ConditionLaTeX(c.Condition)
		out.Cases[i].ResultLaTeX = latexString(c.Result)
	}
}

// limitSide is a one-sided limit for the optional JSON detail, without the series search. A side
// without a value, finite or infinite, is an error: the pair is published only when both have one.
func limitSide(args []string, side string) (string, error) {
	value, err := polynomial.LimitStringNoSeriesFallback(args[0], args[1], args[2], side)
	value = limitResultText(value)
	if err == nil && (value == "" || value == "undefined") {
		err = errors.New("no one-sided value")
	}
	return value, err
}

// limitMemoryBound is the size of the heap at which limit gives up. A limit that is found needs far
// less, and an expansion that runs away reaches it long before the default time limit.
const limitMemoryBound = 2 << 30

// boundedLimit is compute under the time limit of --time-limit and under limitMemoryBound.
func boundedLimit(limit time.Duration, compute func() (string, error)) (string, error) {
	res, err := withinTimeLimit(limit, func() (*string, error) {
		return withinMemoryBound(limitMemoryBound, func() (*string, error) {
			s, err := compute()
			return &s, err
		})
	})
	if res == nil {
		return "", err
	}
	return *res, err
}

// withinMemoryBound runs compute and returns what it returns, or an error that declines the problem
// when the heap has grown to bound bytes. compute then keeps running until the process exits, as in
// withinTimeLimit.
func withinMemoryBound[T any](bound uint64, compute func() (*T, error)) (*T, error) {
	type answer struct {
		value *T
		err   error
	}
	done := make(chan answer, 1)
	go func() {
		defer func() {
			if r := recover(); r != nil {
				done <- answer{err: fmt.Errorf("internal error: %v", r)}
			}
		}()
		value, err := compute()
		done <- answer{value, err}
	}()
	tick := time.NewTicker(20 * time.Millisecond)
	defer tick.Stop()
	heap := []metrics.Sample{{Name: "/memory/classes/heap/objects:bytes"}}
	for {
		select {
		case a := <-done:
			return a.value, a.err
		case <-tick.C:
			if metrics.Read(heap); heap[0].Value.Uint64() >= bound {
				return nil, fmt.Errorf("the computation was stopped at the memory bound of %d MiB. This is not a verdict", bound>>20)
			}
		}
	}
}
