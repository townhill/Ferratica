package cmd

import (
	"fmt"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// Functions by cases, piecewise(value, condition, ..., otherwise), are read by every command, because
// the parser reads them, but only the commands below compute with them. Any other command declines such an
// input here, with one message, before its own code meets a function it does not know.

// casesCommands are the commands of the shell that compute with functions by cases. integrate and
// evalf do too, and do not come here (they are not algebra commands).
var casesCommands = map[string]bool{
	"apart": true, "compile": true, "defint": true, "diff": true, "dsolve": true, "expand": true, "factor": true, "fit": true,
	"gradient": true, "hessian": true, "jacobian": true, "laplace": true, "limit": true, "maximize": true, "minimize": true, "multint": true,
	"ndsolve": true, "nintegrate": true, "nsolve": true, "series": true, "simplify": true, "solve": true, "subs": true, "sum": true,
	"trigsimp": true,
	"call":     true, // judged by the command it calls (casesReplCommands)
}

// casesReplCommands are the standalone calls of the REPL that do. The settings and the text conversions
// among them take the expression as it is.
var casesReplCommands = map[string]bool{
	"defint": true, "diff": true, "fourier_series": true, "from_latex": true, "int": true, "laplace_periodic": true, "latex": true, "limit": true,
	"parse_latex": true, "simplify": true, "subs": true,
}

// casesHelp is the paragraph on functions by cases in the help of a command.
var casesHelp = map[string]string{
	"solve": `

An equation with functions by cases is solved case by case, and the solutions at which their case applies
are kept: piecewise(-x, x < 0, x) = 2 has -2 and 2. So is one with abs, sign, max, min or heaviside that
no other method takes. The solutions are the real ones, and "conditions" holds what a condition leaves
open: abs(x) = a has a for a >= 0. An equation that every x of an interval solves is declined, and so is a
system with functions by cases.`,
	"nsolve": `

Of a function by cases, or one with abs, sign, max, min or heaviside, the roots of each case are kept at
which the case applies. Without --start and --interval the cases must be polynomials. A jump over 0 is
not a root.`,
	"sum": `

A summand with functions by cases or with a step (floor, max, abs) is added term by term between integer
limits, up to 5000 terms. For the upper limit oo or a symbol, the terms up to the last change of case are
added and the rest is summed in closed form; "conditions" then has the least upper limit.`,
	"laplace": `

A function by cases, or one with abs, sign, max, min or heaviside, is transformed on each interval of
t > 0: piecewise(1, t < 1, 0) gives (1 - exp(-s))/s.`,
	"dsolve": `

The terms without the function may have cases, in a linear equation: the solution of
y' = piecewise(1, t < 1, 0) is C1 + piecewise(t, t < 1, 1). It is continuous where the cases meet, with its
derivatives below the order of the equation. Steps written with heaviside stay so in the solution.`,
	"series": `

Of a function by cases it is the series of the case that applies around the point. Where the cases meet
it is declined.`,
	"gradient": casesFieldHelp, "hessian": casesFieldHelp, "jacobian": casesFieldHelp,
	"multint": `

Functions by cases are integrated case by case, and the value of an inner integral may have cases in a
later variable: that of piecewise(1, x < y, 0) for 0 < x < 1 is piecewise(y, y < 1, 1) for y > 0.`,
	"expand": casesEachHelp, "apart": casesEachHelp, "trigsimp": casesEachHelp,
	"factor":   casesEachHelp + ` There is then no "unit" and no "factors".`,
	"minimize": casesOptimizeHelp, "maximize": casesOptimizeHelp,
}

const casesOptimizeHelp = `

Of a function by cases, or one with abs, sign, max, min, floor or heaviside, the values and limits on both sides of
every point where the cases meet are compared too.`

const casesFieldHelp = `

Functions by cases are differentiated case by case, as by diff: "excluded" lists the points where the cases
meet and a derivative is left out.`

const casesEachHelp = `

Of a function by cases, piecewise(...), each value is rewritten and the conditions stay as they are.`

func casesDeclinedError(name string) error {
	return fmt.Errorf("%s does not take functions by cases (piecewise)", name)
}

// casesDeclinedBy is the refusal of a command for the texts it is given, or nil.
func casesDeclinedBy(name string, texts ...string) error {
	if casesCommands[name] || casesReplCommands[name] {
		return nil // each call of the REPL is also a command of its own
	}
	return refuseCases(name, texts)
}

func casesDeclinedByRepl(name string, args []string) error {
	if casesReplCommands[name] {
		return nil
	}
	return refuseCases(name, args)
}

// refuseCases declines functions by cases, also in one use of a command that takes them otherwise, such as
// solve with a system of equations.
func refuseCases(name string, texts []string) error {
	for _, text := range texts {
		if polynomial.HoldsCasesString(text) {
			return casesDeclinedError(name)
		}
	}
	return nil
}

// declineCases judges the arguments and the text flags of a command. A flag that names a file is judged
// where it is read (matrixFlag).
func declineCases(cmd *cobra.Command, args []string) error {
	texts := append([]string(nil), args...)
	for _, flag := range []string{"matrix", "rhs", "start", "interval"} {
		if text, err := cmd.Flags().GetString(flag); err == nil {
			texts = append(texts, text)
		}
	}
	if conditions, err := cmd.Flags().GetStringArray("ic"); err == nil {
		texts = append(texts, conditions...)
	}
	return casesDeclinedBy(cmd.Name(), texts...)
}

// overCases is an operation on an expression as one on each value of a function by cases.
func overCases(operation func(string) (string, error)) func(string) (string, error) {
	return func(expr string) (string, error) { return polynomial.MapCasesString(expr, operation) }
}
