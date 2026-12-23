package cmd

import (
	"errors"
	"fmt"
	"regexp"
	"strings"
	"time"

	_ "ferratica/algebraic"
	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

var traceFlag string
var stepsFlag bool
var algebraicLogDisplayFlag string
var outputSyntaxFlag string
var evalPointsFlag string
var timeLimitFlag time.Duration
var assumeFlag []string

// defaultIntegrateTimeLimit is the default of --time-limit.
const defaultIntegrateTimeLimit = 20 * time.Second

// integrateCmd is the integrate subcommand. Its alias "int" and its text output, the antiderivative
// alone, follow suggestions by Nasser M. Abbasi, with thanks (Ferratica-w7ilj).
var integrateCmd = &cobra.Command{
	Use:     "integrate [expression] [variable]",
	Aliases: []string{"int"},
	Short:   "Compute the indefinite integral of an expression",
	Long: `Compute the indefinite integral of a mathematical expression. "int" is short for "integrate":
  ferratica int "x*exp(x)" x

The output is the antiderivative alone, on one line:
  (x - 1)*exp(x)
A note follows on the next line when the answer could not be verified. "Non-elementary integral"
means the program proved that no elementary antiderivative exists, and "Undecided: no elementary
antiderivative found" that it decided neither way (or the time limit stopped it).
--output latex prints the whole equation, \int f\,dx = F.

Supports the int(expr, var) syntax for convenience:
  ferratica integrate "int(x*sin(x), x)"

Or separate expression and variable:
  ferratica integrate "x^2" x
The variable is one identifier (a letter, _ or $, then letters, digits, _ or $) and not one of the
constants e, i, I, pi or π; any other is an error.

Use --trace to see step-by-step integration details, and --trace=debug to also
see progress lines and simplification stages that changed nothing.
Use --steps to see how Bronstein's (or Trager's) algorithm decides the integral,
with the theorems.

Examples:
  ferratica integrate "x^2" x
  ferratica integrate "sin(x)" x
  ferratica integrate "int(x*sin(x), x)"
  ferratica integrate "1/(x^2+1)" x
  ferratica integrate "1/x" x --trace

An expression that starts with a minus sign must follow "--", or it is read as a flag. Flags may
still be given after the expression and the variable:
  ferratica integrate -- "-x*sin(x)" x
  ferratica integrate -- "-x*sin(x)" x --output latex

An integrand may also be read from a file, as @path, or from standard input, as @-:
  ferratica integrate @integrand.txt x --output json
White space around the contents is ignored; "input" in --output json is then the integrand read.

Time limit. A search that has not finished after --time-limit (20s unless given; 0 means no limit) is
stopped, and the integral is reported as undecided, with a note that says so: a stopped search is
never a verdict. With --trace or --steps there is no limit unless the flag is given.
  ferratica integrate "sqrt(a+a*csc(c+d*x))/csc(c+d*x)^(2/3)" x --time-limit 5m

JSON. --output json prints one JSON object on one line:
  input, variable   the integrand and the variable of integration
  status            "antiderivative", "non_elementary", "undecided" or "error"; "non_elementary" only
                    when semantics is proved_non_elementary or certified_abelian_integral. For a
                    function by cases, or one with floor, ceiling, round, trunc, frac or mod, also
                    "unsupported", with the reason in error: no antiderivative was found, which is
                    not a verdict
  answer, note      the two lines of the text output (note is "" when none is printed)
  answer_latex      the answer in LaTeX: the antiderivative alone, without "\int ... =" and without
                    $ delimiters; with status "antiderivative" only. It is written in the notation
                    of the other subcommands' *_latex fields (abs(x) as |x|, cbrt(x) as a cube
                    root, C1 as C_{1}), which --output latex does not use
  stopped_at_time_limit
                    true exactly when the search was stopped at --time-limit (status "undecided");
                    false for a search that ran to its end, whatever its status
  verified          true exactly when an antiderivative is printed with no "unverified" note
  semantics         what the integrator established: proved_elementary, elementary_pending_review,
                    certified_special_function, certified_abelian_integral, proved_non_elementary,
                    partial_residual, unsupported_special_function or unsupported; absent for a
                    search stopped at the time limit and for an error
  verification      {"verdict": ...}, the verdict of the answer's verification record: verified,
                    refuted, inconclusive, skipped, route-recomputation, pending-review,
                    instantiated or numerically-consistent; absent when there is none
  residuals         with semantics partial_residual only: the residual integrals the integrator
                    recorded, [{"integrand", "variable", "reason"}], the integrand in its own
                    notation; absent when it recorded none
  values            with --eval-points only (below)
  error             with status "error" only (an invalid variable, or a failed integration); the
                    exit status is then non-zero
  elapsed_seconds, version

Functions by cases. The antiderivative of piecewise(value, condition, ..., otherwise) is given by
cases, with constants that make it continuous where the integrand is; it takes one antiderivative
of each value. max, min and heaviside are integrated by their cases:
  ferratica integrate "piecewise(x^2, x < 1, x)" x

Numeric values. --eval-points FILE evaluates the antiderivative at the points of a JSON file; with
--output json the values are the object's "values":
  ferratica integrate -- "1/(a+b*cos(x)^5)" x --eval-points points.json --output json
The file is a list of points. A point binds the variable and every parameter to a number, written
as a [re, im] pair or as a bare real number:
  [{"x": [0.21, 0.0], "a": 1.7, "b": 0.6}, {"x": [0.57, 0.125], "a": 1.7, "b": 0.6}]
Each value is {"re": "...", "im": "..."} with 25 significant digits, or {"error": "..."} for a
point where the answer has no value (a pole, an unbound symbol); the other points keep theirs.
The values are computed in 256-bit complex arithmetic; the roots of a sum over roots are isolated
once per set of parameter values. The elliptic integrals, polylog, HypergeometricPFQ and the gamma
function of a complex argument are in general evaluated in float64 arithmetic (about 15 digits).

Conventions of the evaluator, the ones the integrator's answers are written in:
  sqrt, log, powers   principal branch, -pi < arg z <= pi (the value on a cut is the one from above)
  cbrt(z)             the principal z^(1/3); for a negative real z it is NOT the real cube root
  arcsin, arctan, ... principal branch; on a cut the counter-clockwise limit, so
                      arctanh(2) = 0.5493 - i*pi/2 and arcsin(2) = pi/2 - 1.3170*i
  elliptic_f(phi, m), elliptic_e(phi, m), elliptic_pi(n, phi, m)
                      the amplitude phi and the parameter m = k^2; the root of 1 - m*sin(t)^2 is
                      +i*sqrt(...) where it is negative; elliptic_pi is the Cauchy principal value
                      past a pole 1 - n*sin(t)^2 = 0 of its integrand on the real axis
  FresnelS, FresnelC  the integrals of sin(pi*t^2/2) and cos(pi*t^2/2)
  Ei, li, Ci, Chi     principal branch, closed on top: Ei(-1) = -0.2194 + i*pi
  polylog(s, z)       principal branch, cut [1, oo)
  Hypergeometric2F1, HypergeometricPFQ, AppellF1
                      principal branch, cut [1, oo) in each argument; ON the cut polylog and these
                      three take the limit from below (Im z -> 0-). AppellF1(a, b, b', c, x, y) is
                      evaluated only for c = a + 1, the form the integrator prints
  floor, ceiling      of the real part of the argument
  abs(z)              the modulus; sign, max, min and heaviside take real arguments, and
                      heaviside(0) has no value
  piecewise(...)      the value of the first condition that holds; an error where none does. Two
                      sides that agree to 15 digits are compared exactly, a coordinate being the
                      number its shortest decimal form writes
  GAMMA(s, z), GammaInc(s, z)  the upper incomplete gamma function; gamma(s, z) the lower one
  lambert_w(z)        the principal branch W_0
  omega(n, k)         exp(2*pi*i*k/n)
  e, i, pi            Euler's number, the imaginary unit and pi`,
	Args: func(cmd *cobra.Command, args []string) error {
		if cmd.ArgsLenAtDash() >= 0 && len(args) >= 1 {
			return nil // flags may follow the expression after "--": RunE reads them (flagsAfterDash)
		}
		return cobra.RangeArgs(1, 2)(cmd, args)
	},
	RunE: func(cmd *cobra.Command, args []string) error {
		args, err := flagsAfterDash(cmd, args)
		if err != nil {
			return err
		}
		beginExprArgs(cmd)
		if args, err = expandExprArgs(cmd, args); err != nil {
			return err
		}
		jsonOutput := strings.EqualFold(strings.TrimSpace(outputSyntaxFlag), "json")
		argsStarted := time.Now()
		expr, varName, err := parseIntegralArgs(args)
		if err != nil {
			if jsonOutput {
				// An invalid variable is reported as a failed integration is: the JSON object with
				// status "error", and a non-zero exit status.
				cmd.SilenceUsage, cmd.SilenceErrors = true, true
				out := integrateJSON{Input: expr, Variable: varName, Status: "error", Error: err.Error(), Version: buildVersion()}
				out.ElapsedSeconds = time.Since(argsStarted).Seconds()
				if printErr := printIntegrateJSON(out); printErr != nil {
					return printErr
				}
			}
			return err
		}
		var assumptions []string
		if len(assumeFlag) > 0 {
			defer polynomial.ClearAssumptions()
			if assumptions, err = readAssumptions(cmd); err != nil {
				cmd.SilenceUsage = true
				if jsonOutput {
					cmd.SilenceErrors = true
					out := integrateJSON{Input: expr, Variable: varName, Status: "error", Error: err.Error(), Version: buildVersion()}
					out.ElapsedSeconds = time.Since(argsStarted).Seconds()
					if printErr := printIntegrateJSON(out); printErr != nil {
						return printErr
					}
				}
				return err
			}
			polynomial.ForgetAssumptions(varName)
		}
		// The integrand under the assumptions; without any it is expr itself.
		integrand := polynomial.RewriteUnderAssumptions(expr)

		// The arguments are well formed: a failure from here on is about the integrand, and is
		// reported as one line without the usage text.
		cmd.SilenceUsage = true

		if jsonOutput && (traceFlag != "" || stepsFlag) {
			return fmt.Errorf("--output json cannot be combined with --trace or --steps")
		}
		var evalPoints []map[string]complex128
		if evalPointsFlag != "" {
			if evalPoints, err = readEvalPoints(evalPointsFlag); err != nil {
				return err
			}
		}
		started := time.Now()
		if jsonOutput {
			out := integrateJSON{Input: expr, Variable: varName, Assumptions: assumptions, Version: buildVersion()}
			mode, err := polynomial.ParseAlgebraicLogDisplayMode(algebraicLogDisplayFlag)
			if err != nil {
				return err
			}
			answer := outcomeWithinTimeLimit(integrateTimeLimit(cmd), func() timedAnswer {
				text, note, outcome, err := integrationAnswerOutcome(nil, integrand, varName, mode, polynomial.OutputSyntaxText, false, nil)
				return timedAnswer{text: text, note: note, outcome: outcome, err: err}
			})
			text := answer.text
			if intErr := answer.err; integrationDeclined(intErr) {
				out.Status, out.Error = "unsupported", intErr.Error()
				out.ElapsedSeconds = time.Since(started).Seconds()
				return printIntegrateJSON(out)
			} else if intErr != nil {
				out.Status, out.Error = "error", intErr.Error()
				out.ElapsedSeconds = time.Since(started).Seconds()
				if err := printIntegrateJSON(out); err != nil {
					return err
				}
				cmd.SilenceErrors = true
				return fmt.Errorf("integration failed: %w", intErr)
			}
			out.Status, out.Answer, out.Note = outcomeStatus(text, answer.outcome), text, strings.TrimSpace(answer.note)
			if out.Status == "undecided" {
				// The text is never a verdict the status does not give.
				out.Answer = polynomial.UndecidedIntegralText
			}
			out.StoppedAtTimeLimit = answer.stopped
			if out.Status == "antiderivative" {
				// Typeset from the answer already computed: no second integration.
				out.AnswerLaTeX = polynomial.AnswerLaTeX(text)
			}
			out.reportOutcome(answer.outcome)
			if evalPointsFlag != "" {
				out.Values = evalAnswerAt(text, varName, evalPoints)
				if out.Values == nil {
					out.Values = []evalValueJSON{}
				}
			}
			out.ElapsedSeconds = time.Since(started).Seconds()
			return printIntegrateJSON(out)
		}

		tracer, err := consoleTracerForLevel(traceFlag)
		if err != nil {
			return err
		}
		if tracer != nil {
			fmt.Println()
		}

		mode, err := polynomial.ParseAlgebraicLogDisplayMode(algebraicLogDisplayFlag)
		if err != nil {
			return err
		}

		outputSyntax, err := polynomial.ParseOutputSyntax(outputSyntaxFlag)
		if err != nil {
			return err
		}

		var stepsRep *polynomial.StepsReport
		if stepsFlag {
			if stepsRep, err = printIntegrationSteps(integrand, varName, mode); err != nil {
				return fmt.Errorf("steps failed: %w", err)
			}
		}

		result, note, err := answerWithinTimeLimit(integrateTimeLimit(cmd), func() (string, string, error) {
			return integrationAnswer(stepsRep, integrand, varName, mode, outputSyntax, traceFlag != "", tracer)
		})
		if integrationDeclined(err) {
			fmt.Println("unsupported: " + err.Error())
			return nil
		}
		if err != nil {
			return fmt.Errorf("integration failed: %w", err)
		}
		noteText := noteLine(note, outputSyntax)

		if outputSyntax == polynomial.OutputSyntaxLaTeX {
			exprLaTeX := polynomial.FormatExpressionInlineLaTeX(expr)
			varLaTeX := polynomial.FormatExpressionInlineLaTeX(varName)
			fmt.Printf("$\\int %s\\,d%s = %s$\n%s", exprLaTeX, varLaTeX, result, noteText)
			return nil
		}
		if outputSyntax == polynomial.OutputSyntaxPNG {
			fmt.Printf("PNG saved: %s\n%s", result, noteText)
			return nil
		}

		// The antiderivative alone, so that the line can be read back as an expression; the REPL
		// prints the whole equation.
		fmt.Printf("%s\n%s", result, noteText)
		if evalPointsFlag != "" {
			for i, v := range evalAnswerAt(result, varName, evalPoints) {
				if v.Error != "" {
					fmt.Printf("value %d: error: %s\n", i, v.Error)
					continue
				}
				fmt.Printf("value %d: %s + %s*i\n", i, v.Re, v.Im)
			}
		}
		return nil
	},
}

// flagsAfterDash lets flags follow the expression after "--", as in
//
//	integrate -- "-x*sin(x)" x --eval-points points.json --output json
//
// where "--" is needed so that an expression starting with a minus sign is not read as a flag, and cobra
// then stops reading flags altogether. The expression is the first argument and is never read as a flag.
// From the first later argument that starts with "--" on, the arguments are parsed as this command's
// flags. It returns the positional arguments.
func flagsAfterDash(cmd *cobra.Command, args []string) ([]string, error) {
	if cmd.ArgsLenAtDash() < 0 {
		return args, nil
	}
	for i := 1; i < len(args); i++ {
		if !strings.HasPrefix(args[i], "--") {
			continue
		}
		positional := args[:i]
		if err := cmd.Flags().Parse(args[i:]); err != nil {
			return nil, err
		}
		if extra := cmd.Flags().Args(); len(extra) > 0 {
			return nil, fmt.Errorf("unexpected argument %q after the flags", extra[0])
		}
		return positional, cobra.RangeArgs(1, 2)(cmd, positional)
	}
	return args, cobra.RangeArgs(1, 2)(cmd, args)
}

// consoleTracerForLevel returns the console tracer for a --trace level: none for "" (no flag), the
// default trace for a bare --trace, and the debug trace for --trace=debug.
func consoleTracerForLevel(level string) (polynomial.Tracer, error) {
	switch strings.ToLower(strings.TrimSpace(level)) {
	case "", "off", "false":
		return nil, nil
	case "on", "true":
		return polynomial.NewConsoleTracer(), nil
	case "debug":
		return polynomial.NewDebugConsoleTracer(), nil
	}
	return nil, fmt.Errorf("--trace takes no value or =debug, got %q", level)
}

// parseIntegralArgs handles both:
//
//	integrate "expr" var
//	integrate "int(expr, var)"
//
// and checks the variable with validateIntegrationVariable. With an invalid variable it returns the
// error together with the expression and the variable it read, for the JSON error object.
func parseIntegralArgs(args []string) (expr, varName string, err error) {
	input := strings.TrimSpace(args[0])
	switch matches := intCallPattern.FindStringSubmatch(input); {
	case len(args) == 2:
		expr, varName = args[0], args[1]
	case matches != nil:
		expr, varName = strings.TrimSpace(matches[1]), matches[2]
	default:
		// Default to x if only expression given
		return input, "x", nil
	}
	return expr, varName, validateIntegrationVariable(varName)
}

// intCallPattern splits `integrate "int(expr, var)"` at its last comma into the expression and the
// variable. The variable part is anything without a comma or parenthesis, so that an invalid variable
// (int(x, 1x)) is reported by validateIntegrationVariable; a pattern that took only identifiers read
// the whole text as an integrand in x instead.
var intCallPattern = regexp.MustCompile(`^int\s*\(\s*(.+),\s*([^,()]*?)\s*\)$`)

func init() {
	integrateCmd.Flags().StringVar(&traceFlag, "trace", "", "Show step-by-step integration details (--trace=debug adds progress lines and unchanged stages)")
	integrateCmd.Flags().Lookup("trace").NoOptDefVal = "on"
	integrateCmd.Flags().BoolVar(&stepsFlag, "steps", false, "Show how Bronstein's/Trager's algorithm decides the integral (steps mode)")
	integrateCmd.Flags().StringVar(&algebraicLogDisplayFlag, "algebraic-log-display", "explicit", "Algebraic log rendering: explicit|canonical|both")
	integrateCmd.Flags().StringVar(&outputSyntaxFlag, "output", "text", "Output syntax: text|latex|png|json")
	integrateCmd.Flags().StringVar(&evalPointsFlag, "eval-points", "", "JSON file of points at which to evaluate the antiderivative (see the long help)")
	integrateCmd.Flags().DurationVar(&timeLimitFlag, "time-limit", defaultIntegrateTimeLimit, "Stop the search after this long and report the integral as undecided (0: no limit)")
	integrateCmd.Flags().StringArrayVar(&assumeFlag, "assume", nil, assumeFlagUsage)
	integrateCmd.Long += "\n\n" + assumeSyntaxHelp + `
Those about the other symbols simplify the integrand, and the antiderivative is that of the integrand
under them. Those about the variable are not used: an antiderivative of abs(x) is one for every x.`
	rootCmd.AddCommand(integrateCmd)
}

// integrationDeclined reports an integrand that was read and that no method takes. It is no verdict.
func integrationDeclined(err error) bool {
	return errors.Is(err, polynomial.ErrCasesDeclined) || errors.Is(err, polynomial.ErrFunctionNotIntegrated)
}
