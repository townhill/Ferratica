package cmd

import (
	"fmt"
	"regexp"
	"time"

	"github.com/spf13/cobra"
)

var evalfPointsFlag string
var evalfVariableFlag string

// evalfJSON is the object `evalf` prints.
type evalfJSON struct {
	Input          string          `json:"input"`
	Values         []evalValueJSON `json:"values"`
	ElapsedSeconds float64         `json:"elapsed_seconds"`
	Version        string          `json:"version"`
}

var evalfCmd = &cobra.Command{
	Use:   "evalf [expression] --eval-points FILE",
	Short: "Evaluate an expression numerically at given points",
	Long: `Evaluate an expression at the points of a JSON file, in 256-bit complex arithmetic, and
print one JSON object with a value (or an error) per point.

The expression may be anything 'integrate' prints, sums over roots included:
  ferratica evalf "Σ_{z: z^2 + 1 = 0} z*log(x - z)" --eval-points points.json

A line that also shows the integral, as the REPL prints it, is accepted too: the leading
"∫ f dx = " is dropped, and its variable is taken as --variable when that flag is not
given. An expression that begins with a minus sign goes after "--", like the integrand of
'integrate'.

The points file, the form of the values and the conventions of every function are those of
'integrate --eval-points' (see 'ferratica integrate --help'). Every symbol of the
expression must be bound by each point. --variable names the symbol that varies between the
points; the roots of a sum over roots are then isolated once per set of the other values.

` + exprFileHelp + `
  ferratica subs @tree.txt "a=2*sin(b)" > result.txt
  ferratica evalf @result.txt --eval-points points.json`,
	Args: func(cmd *cobra.Command, args []string) error {
		if cmd.ArgsLenAtDash() >= 0 && len(args) >= 1 {
			return nil // flags may follow the expression after "--": RunE reads them (flagsAfterDash)
		}
		return cobra.ExactArgs(1)(cmd, args)
	},
	RunE: func(cmd *cobra.Command, args []string) error {
		args, err := flagsAfterDash(cmd, args)
		if err != nil {
			return err
		}
		if len(args) != 1 {
			return fmt.Errorf("evalf takes one expression, got %d arguments", len(args))
		}
		cmd.SilenceUsage = true
		if evalfPointsFlag == "" {
			return fmt.Errorf("--eval-points is required")
		}
		points, err := readEvalPoints(evalfPointsFlag)
		if err != nil {
			return err
		}
		beginExprArgs(cmd)
		text, err := exprArgText(cmd, args[0])
		if err != nil {
			return err
		}
		started := time.Now()
		expr, variable := stripIntegralPrefix(text)
		if evalfVariableFlag != "" {
			variable = evalfVariableFlag
		}
		out := evalfJSON{Input: args[0], Version: buildVersion()}
		out.Values = evalAnswerAt(expr, variable, points)
		if out.Values == nil {
			out.Values = []evalValueJSON{}
		}
		out.ElapsedSeconds = time.Since(started).Seconds()
		enc := newStdoutJSONEncoder()
		return enc.Encode(out)
	},
}

// integralPrefix is the "∫ f dx = " that the REPL prints before an answer (as 'integrate' did in text mode
// before Ferratica-w7ilj, so saved output of older versions still reads). The integrand
// is matched lazily, so the first " d<var> = " ends it: an answer may itself contain " = " (a sum over roots).
var integralPrefix = regexp.MustCompile(`^\s*∫ .*? d([A-Za-z_][A-Za-z_0-9]*) = `)

// stripIntegralPrefix returns the answer of such a line and its variable; an input without
// the prefix is returned unchanged with no variable.
func stripIntegralPrefix(input string) (expr, variable string) {
	m := integralPrefix.FindStringSubmatchIndex(input)
	if m == nil {
		return input, ""
	}
	return input[m[1]:], input[m[2]:m[3]]
}

func init() {
	evalfCmd.Flags().StringVar(&evalfPointsFlag, "eval-points", "", "JSON file of points (required)")
	evalfCmd.Flags().StringVar(&evalfVariableFlag, "variable", "", "The symbol that varies between the points")
	rootCmd.AddCommand(evalfCmd)
}
