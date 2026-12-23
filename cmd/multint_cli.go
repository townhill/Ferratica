package cmd

import (
	"errors"
	"strings"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The multint subcommand: an iterated integral, one defint per variable with the innermost first
// (polynomial.IteratedIntegrateReport). The catalogue entries iterated_integral, double_integral,
// triple_integral and volume_integral answer through the same functions (catalogueIterated).

func init() {
	c := newAlgebraCommand("multint [expression] [x] [a] [b] [y] [c] [d] ...", "Iterated definite integral of an expression over several variables",
		`Each variable is followed by its two bounds, the innermost integral first. The bounds of a
variable may use the variables after it, not those before it, which are integrated by then:
  ferratica multint "3*x^2+y^3" x "y^2" "2*y" y 0 2
  ferratica multint "rho^2*sin(phi)" rho 0 "sin(phi)" phi 0 pi theta 0 "2*pi" --output json

Each integral is computed as by defint, on the result of the one before it. The variables after it
lie between their bounds, so a condition such as y > 0 is met when y runs from 0 to 2. The
integral is declined when a condition is not established for every value between the bounds.

Beside the common fields, --output json has:
  result       the exact value, or oo, -oo or undefined for a divergent integral.
  steps        one entry per variable, in order: variable, result (the value of the integral up to
               this variable) and result_latex. A divergent integral is the last entry.
  conditions   what the value needs of the other symbols, as for defint. Absent for none.
  convergence  as for defint: "convergent" when one of the integrals is improper, "divergent" when
               one of them diverges. Absent otherwise.
  value        the numeric value {"re": "...", "im": "..."}, as for defint.
When an integral is declined, status is "unsupported" and "error" names its variable.

--time-limit stops a computation that has not finished (20s unless given; 0 means no limit). It is
the limit of all the integrals together.`,
		4, -1, multintOp)
	acceptAssumptions(c, `They are used as by defint. Those about the variables of integration are not used.`, commandAssumptions{
		bound: func(args []string) []string {
			var out []string
			for i := 1; i < len(args); i += 3 {
				out = append(out, strings.TrimSpace(args[i]))
			}
			return out
		},
		inputs: func(args []string) []int {
			out := []int{0}
			for i := 1; i < len(args); i++ {
				if i%3 != 1 {
					out = append(out, i)
				}
			}
			return out
		},
	})
	c.Flags().Duration("time-limit", defaultIntegrateTimeLimit, "Stop the computation after this long and decline the integral (0: no limit)")
}

// multintStepJSON is one entry of "steps".
type multintStepJSON struct {
	Variable    string `json:"variable"`
	Result      string `json:"result"`
	ResultLaTeX string `json:"result_latex,omitempty"`
}

// multintOp is the operation of the multint subcommand.
func multintOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	if (len(args)-1)%3 != 0 {
		return badInput("each variable needs two bounds: multint EXPR x a b y c d")
	}
	problems := []error{needExpr(args[0])}
	for i := 1; i < len(args); i += 3 {
		problems = append(problems, needVar(args[i]), needLimitPoint(args[i+1]), needLimitPoint(args[i+2]))
	}
	if err := errors.Join(problems...); err != nil {
		return errAlgebraInput{err}
	}
	limit, _ := cmd.Flags().GetDuration("time-limit")
	report, err := iteratedIntegral(args[0], args[1:], limit)
	if err != nil {
		return err
	}
	steps := make([]multintStepJSON, len(report.Steps))
	for i, s := range report.Steps {
		result := polynomial.TidyDisplayString(s.Report.Value)
		steps[i] = multintStepJSON{Variable: s.Variable, Result: result, ResultLaTeX: latexString(result)}
	}
	out.Steps = steps
	if report.Conditions, err = polynomial.OpenConditions(report.Conditions); err != nil {
		return err
	}
	reportIterated(report, out)
	if value, ok := defintNumericValue(out.Result); ok {
		out.Value = value
	}
	return nil
}

// iteratedIntegral computes an iterated integral over triples (variable, lower, upper). An error is
// errAlgebraInput for ranges that make no sense and a decline that names the variable otherwise.
func iteratedIntegral(expr string, specs []string, limit time.Duration) (*polynomial.IteratedIntegralReport, error) {
	ranges, err := polynomial.IntegrationRanges(specs...)
	if err != nil {
		return nil, errAlgebraInput{err}
	}
	report, err := withinTimeLimit(limit, func() (*polynomial.IteratedIntegralReport, error) {
		return polynomial.IteratedIntegrateReport(expr, ranges)
	})
	var badRange *polynomial.IntegrationRangeError
	if errors.As(err, &badRange) {
		return nil, errAlgebraInput{err}
	}
	return report, err
}

// reportIterated fills the fields that an iterated integral shares with defint.
func reportIterated(report *polynomial.IteratedIntegralReport, out *algebraJSON) {
	reportDefinite(out, report.Value, report.Conditions, report.Convergence)
}

// The catalogue entries: name(expr, x, a, b, y, c, d, ...).
var iteratedCalls = map[string]struct {
	args  int // the number of arguments, 0 for any number of triples
	usage string
}{
	"iterated_integral": {0, "usage: iterated_integral(expr, var1, a1, b1[, var2, a2, b2...])"},
	"double_integral":   {7, "usage: double_integral(expr, var1, a1, b1, var2, a2, b2)"},
	"triple_integral":   {10, "usage: triple_integral(expr, var1, a1, b1, var2, a2, b2, var3, a3, b3)"},
	"volume_integral":   {10, "usage: volume_integral(expr, var1, a1, b1, var2, a2, b2, var3, a3, b3)"},
}

func iteratedCall(name string, args []string) (*polynomial.IteratedIntegralReport, error) {
	call := iteratedCalls[name]
	if call.args > 0 && len(args) != call.args || len(args) < 4 || (len(args)-1)%3 != 0 {
		return nil, badInput("%s", call.usage)
	}
	if err := needExpr(args[0]); err != nil {
		return nil, err
	}
	return iteratedIntegral(args[0], args[1:], 0)
}

// catalogueIterated answers an iterated integral with the fields of multint except steps. "value" is
// the exact result, as for every entry of the catalogue; the number is in "numeric_value".
func catalogueIterated(name string, args []string, out *algebraJSON) error {
	report, err := iteratedCall(name, args)
	if err != nil {
		return err
	}
	reportIterated(report, out)
	out.Text = iteratedCallText(name, args) + " = " + out.Result + definiteNote(out.Result, report.Conditions, report.Convergence)
	catalogueValues(out)
	return nil
}

func iteratedCallText(name string, args []string) string {
	return name + "(" + strings.Join(args, ", ") + ")"
}

// iteratedRepl is the REPL's answer to an iterated integral.
func iteratedRepl(name string, args []string, syntax polynomial.OutputSyntax) (string, bool, error) {
	report, err := iteratedCall(name, args)
	if err != nil {
		return "", true, err
	}
	return definiteAssignment(iteratedCallText(name, args), report.Value, report.Conditions, report.Convergence, syntax)
}
