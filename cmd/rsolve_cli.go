package cmd

import (
	"errors"
	"fmt"
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

const rsolveLongHelp = `Solves a linear recurrence with polynomial coefficients for the sequence a(n):
  ferratica rsolve "a(n+1) = 2*a(n) + 1" a n --ic "a(0) = 0"
  a(n) = 2^n-1
  Note: this holds for n >= 0.
The arguments are the equation, the name of the sequence and its variable. An expression without "=" is solved as
expression = 0. The index of a is n plus an integer.
--ic gives an initial value, a(0) = 1, and is repeated. An equation of order J needs J values at consecutive
indices; more are checked. Without --ic the result is the general solution, and "constants" names its
arbitrary constants (C1, C2, ...):
  ferratica rsolve "a(n+2) = 4*a(n+1) - 4*a(n)" a n
  a(n) = 2^n*(C1+C2*n)
The methods are a product, and a sum in closed form, for the first order; the roots of the characteristic
polynomial for constant coefficients, with the equation's other terms polynomials times powers c^n; and Petkovsek's
algorithm Hyper for higher orders with polynomial coefficients. Roots of degree three or more are RootOf numbers.
In --output json, "result" is a(n) as an expression in n, "order" the order of the equation, and "conditions" the n for
which the solution is proved. "exceptions" lists the values at smaller indices where the formula fails ("n = 0: 1").
A sequence whose equation leaves a value open, because the leading coefficient vanishes there, is declined, and so is
a nonlinear equation. Every solution is checked in the equation and against the initial values.`

func init() {
	c := newAlgebraCommand(`rsolve ["equation"] [a] [n]`, "Solve a linear recurrence", rsolveLongHelp, 3, 3, rsolveOp)
	c.Flags().StringArray("ic", nil, `Initial value such as "a(0) = 1" (repeatable)`)
}

func rsolveSolution(args []string, raw []string) (*polynomial.RecurrenceSolution, error) {
	if err := needVar(args[1], args[2]); err != nil {
		return nil, err
	}
	sequence, n := strings.TrimSpace(args[1]), strings.TrimSpace(args[2])
	if sequence == n {
		return nil, badInput("the sequence and its variable are both %q", sequence)
	}
	var conditions []polynomial.RecurrenceCondition
	for _, text := range raw {
		c, err := polynomial.ParseRecurrenceCondition(text, sequence)
		if err != nil {
			return nil, badInput("--ic: %v", err)
		}
		conditions = append(conditions, c)
	}
	res, err := polynomial.RSolveString(args[0], sequence, n, conditions)
	if unread := (*polynomial.RecurrenceInputError)(nil); errors.As(err, &unread) {
		return nil, errAlgebraInput{err}
	}
	return res, err
}

func rsolveOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	raw, _ := cmd.Flags().GetStringArray("ic")
	res, err := rsolveSolution(args, raw)
	if err != nil {
		return err
	}
	out.Result, out.Order = res.Solution, &res.Order
	out.Solutions = []string{res.Solution}
	out.Constants = append([]string{}, res.Constants...)
	out.Text = dsolveSolutionLines(strings.TrimSpace(args[1]), strings.TrimSpace(args[2]), []string{res.Solution})
	if len(res.Conditions) > 0 {
		out.Conditions = res.Conditions
		out.Text += "\nNote: this holds for " + strings.Join(res.Conditions, " and ") + "."
	}
	if len(res.Exceptions) > 0 {
		out.recurrenceJSON = &recurrenceJSON{Exceptions: res.Exceptions}
		out.Text += "\nNote: other values: " + strings.Join(res.Exceptions, ", ") + "."
	}
	return nil
}

// rsolveRepl is rsolve(equation, a, n, a(0) = 1, ...).
func rsolveRepl(args []string, outputSyntax polynomial.OutputSyntax) (string, bool, error) {
	if len(args) < 3 {
		return "", true, fmt.Errorf("usage: rsolve(equation, a, n[, a(0) = c, ...])")
	}
	res, err := rsolveSolution(args[:3], args[3:])
	if err != nil {
		return "", true, err
	}
	return handledAssignmentRepl("rsolve("+strings.Join(args, ", ")+")", res.Solution, outputSyntax)
}
