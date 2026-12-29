package cmd

import (
	"fmt"
	"strings"
	"time"

	"github.com/spf13/cobra"

	"ferratica/polynomial"
)

// solveInequalityOp is solve for conditions with <, <=, >, >= or !=: solve "x^2 > 1" "x < 5" x.
func solveInequalityOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	conditions, variable := args, ""
	if vars, _ := cmd.Flags().GetString("vars"); cmd.Flags().Changed("vars") {
		if strings.Contains(vars, ",") {
			return solveInequalitiesOp(cmd, args, splitVarsFlag(vars), out) // solve_cad_cli.go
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
	limit, _ := cmd.Flags().GetDuration("time-limit")
	if len(conditions) == 1 && polynomial.InequalityHasSymbols(conditions, variable) {
		return solveInequalityCasesOp(conditions[0], variable, limit, out)
	}
	if len(out.Assumptions) > 0 {
		return fmt.Errorf("solve reads no assumptions beside inequalities; give them as further inequalities")
	}
	found, err := withinTimeLimit(limit, func() (*polynomial.InequalitySolution, error) {
		return polynomial.SolveRealInequalities(conditions, variable)
	})
	if err != nil {
		return err
	}
	solutions := found.Solutions
	out.intervals = true
	out.Solutions, out.Result = append([]string{}, solutions...), strings.Join(solutions, " or ")
	if len(found.Parameters) > 0 {
		out.Parameters = found.Parameters
	}
	if len(solutions) == 0 {
		out.Result = "no solution"
	}
	return nil
}

// solutionCaseJSON is one case of an inequality with symbols: the solution where the condition on them holds.
type solutionCaseJSON struct {
	Condition      string   `json:"condition"`
	Solutions      []string `json:"solutions"`
	Result         string   `json:"result"`
	ConditionLaTeX string   `json:"condition_latex,omitempty"`
	LaTeX          string   `json:"latex,omitempty"`
}

// solveInequalityCasesOp is solve for one inequality with symbols in its coefficients: solve "a*x > 1" x. The
// assumptions about the symbols leave out the cases that they exclude; with one case left, "solutions" has it.
func solveInequalityCasesOp(condition, variable string, limit time.Duration, out *algebraJSON) error {
	found, err := withinTimeLimit(limit, func() (*[]polynomial.InequalityCase, error) {
		cases, err := polynomial.SolveInequalityCases(condition, variable)
		return &cases, err
	})
	if err != nil {
		return err
	}
	out.intervals = true
	var shown []string
	for _, c := range *found {
		entry := solutionCaseJSON{Condition: c.Condition, Solutions: append([]string{}, c.Solutions...), Result: strings.Join(c.Solutions, " or ")}
		if len(c.Solutions) == 0 {
			entry.Result = "no solution"
		}
		text := entry.Result
		if c.Condition != "" {
			text += " if " + c.Condition
		}
		shown = append(shown, text)
		out.SolutionCases = append(out.SolutionCases, entry)
	}
	out.Result = strings.Join(shown, "; ")
	if len(*found) == 1 && (*found)[0].Condition == "" {
		out.Solutions = out.SolutionCases[0].Solutions
		out.SolutionCases = nil
	}
	return nil
}

// piecesLaTeX typesets the pieces of one solution, joined by "or"; none is the empty set.
func piecesLaTeX(pieces []string) (string, bool) {
	if len(pieces) == 0 {
		return `\emptyset`, true
	}
	typeset, ok := latexStrings(pieces, boundsLaTeX) // solve_cad_cli.go
	return strings.Join(typeset, ` \text{ or } `), ok
}

// attachCasesLaTeX typesets the cases of an inequality with symbols, each with its condition.
func attachCasesLaTeX(out *algebraJSON) {
	rows := make([]string, len(out.SolutionCases))
	complete := true
	for i := range out.SolutionCases {
		c := &out.SolutionCases[i]
		var ok bool
		if c.LaTeX, ok = piecesLaTeX(c.Solutions); !ok {
			c.LaTeX, complete = "", false
			continue
		}
		rows[i] = c.LaTeX
		if c.Condition == "" {
			continue
		}
		if c.ConditionLaTeX, ok = polynomial.ConditionLaTeX(c.Condition); !ok {
			c.ConditionLaTeX, complete = "", false
			continue
		}
		rows[i] += ` & \text{if } ` + c.ConditionLaTeX
	}
	out.SolutionsLaTeX, out.ResultLaTeX = nil, ""
	if complete {
		out.ResultLaTeX = `\begin{cases} ` + strings.Join(rows, ` \\ `) + ` \end{cases}`
	}
}

// attachIntervalLaTeX typesets the solution of an inequality: "1 < x <= 2" or "x = 3".
func attachIntervalLaTeX(out *algebraJSON) {
	if len(out.SolutionCases) > 0 {
		attachCasesLaTeX(out)
		return
	}
	solutions, _ := out.Solutions.([]string)
	typeset, ok := latexStrings(solutions, boundsLaTeX) // solve_cad_cli.go
	if !ok {
		return
	}
	out.SolutionsLaTeX = typeset
	if out.ResultLaTeX = strings.Join(typeset, ` \text{ or } `); len(typeset) == 0 {
		out.ResultLaTeX = `\text{no solution}`
	}
}
