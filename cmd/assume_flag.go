package cmd

import (
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The --assume flag. runAlgebraCommand (and integrate, which has a runner of its own) reads the
// assumptions into the registry of the engine before the operation runs, reports them in the
// "assumptions" field, and clears them afterwards.

const assumeFlagUsage = `Assumption such as "x > 0", "n integer" or "0 < x < 1" (repeatable)`

// assumeSyntaxHelp says what --assume reads; it is part of the help of every command with the flag.
const assumeSyntaxHelp = `--assume states an assumption about the symbols, and may be repeated. It is a symbol and a word,
"n integer" (real, integer, positive, negative, nonnegative, nonpositive, nonzero, unit_interval), or
expressions compared with <, <=, >, >=, = or !=, also in a chain: "x > 0", "a > 2*b", "0 < x < 1",
"x = y + 1". "x > 0 and y > 0" states both; or and not are errors. A comparison of order makes its
symbols real. Assumptions that are found to contradict each other, and words that are not known, are
errors. JSON lists the assumptions, as they were read,
in "assumptions".`

// commandAssumptions is what a command does with its assumptions.
type commandAssumptions struct {
	// bound names the variables that are bound in the problem, such as that of an integral. What is
	// assumed about the symbol of the same name outside is not used.
	bound func(args []string) []string
	// inputs are the arguments that are rewritten under the assumptions; nil for none.
	inputs func(args []string) []int
	// results says that the result is rewritten under the assumptions, and terms that it is one term at a
	// time, as for a series.
	results, terms bool
}

var assumingCommands = map[*cobra.Command]commandAssumptions{}

// acceptAssumptions gives a command the --assume flag. use says in the help what the command does with
// the assumptions.
func acceptAssumptions(c *cobra.Command, use string, how commandAssumptions) {
	c.Flags().StringArray("assume", nil, assumeFlagUsage)
	c.Long = strings.TrimRight(c.Long, "\n") + "\n\n" + assumeSyntaxHelp + "\n" + use
	assumingCommands[c] = how
}

// argumentAt is a list of the arguments at the positions, for the ones that are there.
func argumentAt(positions ...int) func([]string) []string {
	return func(args []string) []string {
		var out []string
		for _, i := range positions {
			if i < len(args) {
				out = append(out, strings.TrimSpace(args[i]))
			}
		}
		return out
	}
}

// unknownsOf are the unknowns of solve and nsolve: those of --vars, or the second argument.
func unknownsOf(c *cobra.Command, args []string) []string {
	if c.Flags().Changed("vars") {
		vars, _ := c.Flags().GetString("vars")
		return strings.Split(strings.ReplaceAll(strings.Trim(strings.TrimSpace(vars), "[]"), " ", ""), ",")
	}
	return argumentAt(1)(args)
}

// equationsOf are the positions of the equations of solve and nsolve.
func equationsOf(c *cobra.Command, args []string) []int {
	if !c.Flags().Changed("vars") {
		return []int{0}
	}
	all := make([]int, len(args))
	for i := range all {
		all[i] = i
	}
	return all
}

func inputAt(positions ...int) func([]string) []int { return func([]string) []int { return positions } }

// readAssumptions records the assumptions of --assume and returns them as they were read. The caller
// clears them with polynomial.ClearAssumptions.
func readAssumptions(cmd *cobra.Command) ([]string, error) {
	stated, err := cmd.Flags().GetStringArray("assume")
	if err != nil { // the command has no such flag
		return nil, nil
	}
	var read []string
	for _, a := range stated {
		texts, err := polynomial.AssumeStatements(a)
		if err != nil {
			return nil, badInput("--assume %q: %v", a, err)
		}
		read = append(read, texts...)
	}
	return read, nil
}

// assumingArgs prepares the arguments of a command for the assumptions that were read.
func assumingArgs(cmd *cobra.Command, args []string) []string {
	how := assumingCommands[cmd]
	if how.bound != nil {
		polynomial.ForgetAssumptions(how.bound(args)...)
	}
	if how.inputs == nil {
		return args
	}
	args = append([]string(nil), args...)
	for _, i := range how.inputs(args) {
		if i < len(args) {
			args[i] = rewriteAssuming(args[i])
		}
	}
	return args
}

// rewriteAssuming rewrites an expression, both sides of an equation, or each entry of a list under the
// assumptions.
//
// The = of a condition, x <= 0, is not that of an equation.
func rewriteAssuming(text string) string {
	if polynomial.HoldsCasesString(text) && polynomial.CheckExpressionString(text) == nil {
		return polynomial.RewriteUnderAssumptions(text)
	}
	sides := strings.Split(text, "=")
	for i, side := range sides {
		out, err := overListEntries(side, func(entry string) (string, error) {
			return polynomial.RewriteUnderAssumptions(entry), nil
		})
		if err == nil {
			sides[i] = out
		}
	}
	return strings.Join(sides, "=")
}

// rewriteResultAssuming simplifies the entries of a result that the assumptions say something about.
func rewriteResultAssuming(text string, terms bool) string {
	out, err := overListEntries(text, func(entry string) (string, error) {
		return polynomial.RewriteResultUnderAssumptions(entry, terms), nil
	})
	if err != nil {
		return text
	}
	return out
}

// resultsAssuming is rewriteResultAssuming for the fields of a finished operation.
func resultsAssuming(cmd *cobra.Command, out *algebraJSON) {
	how := assumingCommands[cmd]
	if !how.results {
		return
	}
	out.Result = rewriteResultAssuming(out.Result, how.terms)
	out.Excluded = polynomial.PointsUnderAssumptions(out.Excluded)
	for i, row := range out.Matrix {
		out.Matrix[i] = append([]string(nil), row...)
		for j, entry := range row {
			out.Matrix[i][j] = rewriteResultAssuming(entry, how.terms)
		}
	}
}
