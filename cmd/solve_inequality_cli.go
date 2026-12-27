package cmd

import (
	"fmt"
	"strings"

	"github.com/spf13/cobra"

	"ferratica/polynomial"
)

// solveInequalityOp is solve for conditions with <, <=, >, >= or !=: solve "x^2 > 1" "x < 5" x.
func solveInequalityOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	conditions, variable := args, ""
	if vars, _ := cmd.Flags().GetString("vars"); cmd.Flags().Changed("vars") {
		if strings.Contains(vars, ",") {
			return fmt.Errorf("inequalities are solved for one unknown, not for %s", vars)
		}
		variable = vars
	} else {
		if len(args) < 2 {
			return errAlgebraInput{fmt.Errorf(`usage: %s solve ["f > g"] ... [x]`, rootCmd.Name())}
		}
		conditions, variable = args[:len(args)-1], args[len(args)-1]
	}
	if err := needVar(variable); err != nil {
		return err
	}
	variable = strings.TrimSpace(variable)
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
		solutions, err := polynomial.SolveInequalitiesString(conditions, variable)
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

// attachIntervalLaTeX typesets the solution of an inequality: "1 < x <= 2" or "x = 3".
func attachIntervalLaTeX(out *algebraJSON) {
	solutions, _ := out.Solutions.([]string)
	typeset, ok := latexStrings(solutions, func(text string) (string, bool) {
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
	})
	if !ok {
		return
	}
	out.SolutionsLaTeX = typeset
	if out.ResultLaTeX = strings.Join(typeset, ` \text{ or } `); len(typeset) == 0 {
		out.ResultLaTeX = `\text{no solution}`
	}
}
