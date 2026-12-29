package cmd

import (
	"errors"
	"fmt"
	"strings"

	"github.com/spf13/cobra"

	"ferratica/polynomial"
)

// solveInequalitiesOp is solve for polynomial conditions on two or three unknowns: solve "x^2+y^2 < 1" "x+y > 1" --vars x,y.
func solveInequalitiesOp(cmd *cobra.Command, conditions, unknowns []string, out *algebraJSON) error {
	if err := needVar(unknowns...); err != nil {
		return err
	}
	if len(conditions) == 0 {
		return errAlgebraInput{errors.New("solve needs a condition such as \"x^2+y^2 < 1\"")}
	}
	for _, text := range conditions {
		if err := polynomial.CheckInequality(text); err != nil {
			return errAlgebraInput{err}
		}
	}
	if len(out.Assumptions) > 0 {
		return fmt.Errorf("solve reads no assumptions beside inequalities; give them as further inequalities")
	}
	limit, _ := cmd.Flags().GetDuration("time-limit")
	found, err := withinTimeLimit(limit, func() (*[]string, error) {
		solutions, err := polynomial.SolveInequalitiesInSeveralUnknowns(conditions, unknowns)
		return &solutions, err
	})
	if err != nil {
		return err
	}
	solutions := *found
	out.intervals = true
	out.Solutions, out.Result = append([]string{}, solutions...), strings.Join(solutions, " or ")
	if len(solutions) == 0 {
		out.Result = "no solution"
	}
	return nil
}

// boundsLaTeX typesets one entry of the solutions of inequalities: "1 < x <= 2", "x = 3", or several joined by "and".
func boundsLaTeX(text string) (string, bool) {
	if first, rest, ok := strings.Cut(text, " and "); ok {
		left, ok1 := boundsLaTeX(first)
		right, ok2 := boundsLaTeX(rest)
		return left + ` \text{ and } ` + right, ok1 && ok2
	}
	for _, sign := range []string{" < ", " <= "} { // the relation left of the unknown; a second one follows it
		left, right, found := strings.Cut(text, sign)
		if !found || !strings.Contains(right, " < ") && !strings.Contains(right, " <= ") {
			continue
		}
		unknown, _, _ := strings.Cut(right, " ")
		first, ok1 := polynomial.ConditionLaTeX(left + sign + unknown)
		second, ok2 := polynomial.ConditionLaTeX(right)
		name, ok3 := polynomial.ResultLaTeX(unknown)
		return strings.TrimSuffix(first, name) + second, ok1 && ok2 && ok3
	}
	return polynomial.ConditionLaTeX(text)
}
