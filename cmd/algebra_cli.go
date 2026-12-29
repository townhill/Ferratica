package cmd

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"regexp"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"time"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// Scriptable command-line access to the algebra operations of the REPL: one subcommand per
// operation, each with --output json printing exactly one JSON object, in the conventions of
// 'integrate --output json'. Every subcommand goes through runAlgebraCommand, so the status rules,
// the timing and the handling of "--" are the same everywhere.

// algebraJSON is the object every algebra subcommand prints with --output json.
type algebraJSON struct {
	Integration *integrateJSON `json:"integration,omitempty"`
	// Steps is the text of the steps of an integral for call, a list with one entry per
	// variable for multint (multint_cli.go), the number of steps for ndsolve (ndsolve_cli.go), and the
	// rules of the derivative for diff --steps ([]*polynomial.DiffStep).
	Steps     any      `json:"steps,omitempty"`
	Command   string   `json:"command,omitempty"`
	Arguments []string `json:"arguments,omitempty"`
	Value     any      `json:"value,omitempty"`
	// NumericValue is the value of an iterated integral as a number, for call, whose Value is the
	// exact result. For minimize and maximize it is Value as a number, absent when that is infinite or holds a symbol.
	NumericValue any             `json:"numeric_value,omitempty"`
	Trace        []catalogueStep `json:"trace,omitempty"`
	Input        any             `json:"input"`
	// Assumptions are those of --assume, as the engine read them (assume_flag.go).
	Assumptions []string `json:"assumptions,omitempty"`
	Status      string   `json:"status"` // ok, unsupported or error
	Result      string   `json:"result"`
	// The _latex fields: the mathematical fields once more, in LaTeX (algebra_latex.go).
	algebraLaTeX
	Error      string `json:"error,omitempty"`
	Unit       string `json:"unit,omitempty"`
	Factors    any    `json:"factors,omitempty"`
	Solutions  any    `json:"solutions,omitempty"`
	Parameters any    `json:"parameters,omitempty"`
	// Conditions is parallel to Solutions: the values of the integer parameter that a general
	// solution excludes ("n != 0"), "" for none. Present only when some solution has one.
	// For sum, defint and multint it lists what the result needs ("r != 1", "abs(r) < 1"), and is
	// absent for none.
	Conditions any `json:"conditions,omitempty"`
	// Note is that of a transform: the sense in which it holds when the integral does not converge absolutely.
	Note string `json:"note,omitempty"`
	// Excluded is that of diff: the points, as equations ("x = 3"), where a function by cases has a
	// value and the result says nothing about its derivative. For critical --interval it holds the points
	// where the function has a value and no derivative.
	Excluded  []string `json:"excluded,omitempty"`
	Constants any      `json:"constants,omitempty"`
	Family    string   `json:"family,omitempty"`
	Basis     any      `json:"basis,omitempty"`
	// Order and SingularSolutions are those of dsolve, and Order that of rsolve: the order of the equation, and solutions
	// outside the family in Solutions (y = 0 of a Bernoulli equation). For dsolve, Conditions
	// lists what the solution needs ("t != 0").
	Order             *int     `json:"order,omitempty"`
	SingularSolutions []string `json:"singular_solutions,omitempty"`
	// Implicit is that of dsolve: an equation in the function and its variable, given when it could
	// not be solved for the function. Result is then the same equation, and Solutions is empty.
	Implicit string `json:"implicit,omitempty"`
	// FirstIntegral is that of dsolve, beside the status "unsupported": a relation between the function, its derivative
	// and the variable with the constant C1, which every solution satisfies. It is not a solution.
	FirstIntegral string `json:"first_integral,omitempty"`
	// Matrix to Variables are those of the matrix commands and of solve --vars (linalg_cli.go);
	// there Conditions is a list of conditions on the symbols under which the whole result holds.
	Matrix      [][]string `json:"matrix,omitempty"`
	Determinant string     `json:"determinant,omitempty"`
	Rank        *int       `json:"rank,omitempty"`
	Pivots      any        `json:"pivots,omitempty"`
	Consistent  *bool      `json:"consistent,omitempty"`
	Particular  any        `json:"particular,omitempty"`
	// Free and SolutionConditions are those of solve --vars, one list for each entry of Solutions:
	// the unknowns it leaves free, and what it needs of them and of the integer parameters.
	Free               [][]string `json:"free,omitempty"`
	SolutionConditions [][]string `json:"solution_conditions,omitempty"`
	Eigenspaces        any        `json:"eigenspaces,omitempty"`
	// Orthogonal and DependentRows are those of orthogonalize, Q and R of qr, and S, J and Blocks of
	// jordan (matrix_forms_cli.go).
	Orthogonal    [][]string        `json:"orthogonal,omitempty"`
	DependentRows []int             `json:"dependent_rows,omitempty"`
	Q             [][]string        `json:"q,omitempty"`
	R             [][]string        `json:"r,omitempty"`
	S             [][]string        `json:"s,omitempty"`
	J             [][]string        `json:"j,omitempty"`
	Blocks        []jordanBlockJSON `json:"blocks,omitempty"`
	// Points are the critical points of critical (vector_calculus_cli.go), and the places of the value of
	// minimize and maximize (optimize_cli.go).
	Points       any      `json:"points,omitempty"`
	Variable     string   `json:"variable,omitempty"`
	Coefficients []string `json:"coefficients,omitempty"`
	Variables    []string `json:"variables,omitempty"`
	Terms        *int     `json:"terms,omitempty"`
	Direction    string   `json:"direction,omitempty"`
	Left         string   `json:"left,omitempty"`
	Right        string   `json:"right,omitempty"`
	// Antiderivative and Method are those of defint (defint.go).
	Antiderivative string `json:"antiderivative,omitempty"`
	Method         string `json:"method,omitempty"`
	// The fields of nsolve and nintegrate (nsolve_cli.go). Their method is Method, above.
	*numericJSON
	*fitJSON // fit_cli.go; its parameters are Parameters, and its iterations those of numericJSON
	// The fields of minimize and maximize (optimize_cli.go). Their value, numeric_value, points, variables and method are above.
	*optimizeJSON
	// intervals is set when Solutions are intervals and points of an inequality (solve_inequality_cli.go).
	intervals bool
	// The fields of ndsolve (ndsolve_cli.go). Its steps, order, method and error estimate, by component,
	// are in the fields above, and its values, a list for each component, in Values.
	*ndsolveJSON
	*recurrenceJSON // sum_cli.go: the fields of sum and rsolve
	// TimeLimitReached is true when --time-limit ended the search of simplify, whose Result is then the best form
	// found so far, or the numeric search of minimize and maximize.
	TimeLimitReached bool `json:"time_limit_reached,omitempty"`
	// Cases and CasesComplete are those of limit (limit_cli.go): the limits under conditions on the symbols, when the status is
	// unsupported because the limit depends on them.
	Cases         []limitCaseJSON `json:"cases,omitempty"`
	CasesComplete *bool           `json:"cases_complete,omitempty"`
	// SolutionCases are those of solve for one inequality with symbols in its coefficients (solve_inequality_cli.go): the
	// solution under each condition on the symbols. The cases cover every value of the symbols and exclude each other.
	// Solutions is then absent, unless the assumptions leave one case without a condition.
	SolutionCases []solutionCaseJSON `json:"solution_cases,omitempty"`
	// Ramification is that of series: q > 1 when the exponents are integers divided by q. For a list it is the least common
	// multiple of those of its entries.
	Ramification int `json:"ramification,omitempty"`
	// Convergence is that of sum with an infinite upper limit (sum_cli.go) and of an improper integral
	// (defint.go).
	Convergence string `json:"convergence,omitempty"`
	// Values, CompileSeconds and EvalSeconds are those of compile.
	Values         any      `json:"values,omitempty"`
	CompileSeconds *float64 `json:"compile_seconds,omitempty"`
	EvalSeconds    *float64 `json:"eval_seconds,omitempty"`
	// Definition is the name that a line of the shell defined, Definitions what definitions() lists, or the names of a line that
	// defined several. Line and Column are the place of a statement or an error in a file (shell_json.go).
	Definition     *definitionJSON  `json:"definition,omitempty"`
	Definitions    []definitionJSON `json:"definitions,omitempty"`
	File           string           `json:"file,omitempty"`
	Line           int              `json:"line,omitempty"`
	Column         int              `json:"column,omitempty"`
	ElapsedSeconds float64          `json:"elapsed_seconds"`
	Version        string           `json:"version"`
	// Text, when set, is what text output prints for status "ok" in place of Result; it is not in
	// the JSON object.
	Text string `json:"-"`
	// listsCalculated are the operations on lists that were calculated in the input (list_args.go).
	listsCalculated []*polynomial.ListCalculation
}

type factorJSON struct {
	Factor string `json:"factor"`
	// FactorLaTeX is Factor in LaTeX (algebra_latex.go); the multiplicity is not part of it.
	FactorLaTeX  string `json:"factor_latex,omitempty"`
	Multiplicity int    `json:"multiplicity"`
}

// errAlgebraInput marks an input the program cannot read (status "error", exit status 1). Any
// other failure of an operation means the program declines the problem (status "unsupported").
type errAlgebraInput struct{ err error }

func (e errAlgebraInput) Error() string { return e.err.Error() }

func badInput(format string, a ...any) error {
	return errAlgebraInput{fmt.Errorf(format, a...)}
}

// algebraOp runs one operation on its positional arguments and fills out.Result and the
// structured fields.
type algebraOp func(cmd *cobra.Command, args []string, out *algebraJSON) error

// newAlgebraCommand registers a subcommand. minArgs/maxArgs bound the positional arguments
// (maxArgs < 0: no upper bound).
func newAlgebraCommand(use, short, long string, minArgs, maxArgs int, op algebraOp) *cobra.Command {
	c := &cobra.Command{
		Use:   use,
		Short: short,
		Long: short + ".\n\n" + long + casesHelp[strings.Fields(use)[0]] + `

--output json prints one JSON object: input, status ("ok", "unsupported" when the program
declines the problem, "error" when it cannot read the input), result, elapsed_seconds, version,
and the structured fields of the operation. The exit status is 1 only for status "error".
Where the results are exact expressions, each also comes as LaTeX in a field of the same name
with _latex added: result_latex beside result, solutions_latex beside solutions, factor_latex in
each entry of factors, and so on. The LaTeX is the same expression as the text, has no $ or \[
around it, and is what a frontend should render. oo is \infty. A LaTeX field is left out when
its text cannot be typeset faithfully: "undefined", a decimal number, or more than 20000
characters.
An expression that starts with a minus sign goes after "--"; flags may still follow it.

` + exprFileHelp,
		Args:          cobra.ArbitraryArgs,
		SilenceUsage:  true,
		SilenceErrors: true,
		RunE: func(cmd *cobra.Command, args []string) error {
			return runAlgebraCommand(cmd, args, minArgs, maxArgs, op)
		},
	}
	c.Flags().String("output", "text", "Output syntax: text|json")
	rootCmd.AddCommand(c)
	algebraCommands[c.Name()] = algebraCommand{c, minArgs, maxArgs, op}
	return c
}

// algebraCommand is a registered subcommand, for the shell (shell_commands.go).
type algebraCommand struct {
	*cobra.Command
	minArgs, maxArgs int
	op               algebraOp
}

var algebraCommands = map[string]algebraCommand{}

var algebraFlagLike = regexp.MustCompile(`^--[a-z]`)

// groebnerGCPercent is the garbage-collector target of the groebner command when GOGC is unset.
const groebnerGCPercent = 200

// splitFlagsAfterDash is flagsAfterDash for any number of positional arguments: after "--", the
// first argument is always positional, and from the first later argument that looks like a long
// flag on, the arguments are parsed as flags.
func splitFlagsAfterDash(cmd *cobra.Command, args []string) ([]string, error) {
	if cmd.ArgsLenAtDash() < 0 {
		return args, nil
	}
	for i := 1; i < len(args); i++ {
		if !algebraFlagLike.MatchString(args[i]) {
			continue
		}
		if err := cmd.Flags().Parse(args[i:]); err != nil {
			return nil, err
		}
		if extra := cmd.Flags().Args(); len(extra) > 0 {
			return nil, fmt.Errorf("unexpected argument %q after the flags", extra[0])
		}
		return args[:i], nil
	}
	return args, nil
}

func runAlgebraCommand(cmd *cobra.Command, args []string, minArgs, maxArgs int, op algebraOp) error {
	out := algebraJSON{Command: cmd.Name(), Version: buildVersion()}
	var runErr error
	args, runErr = splitFlagsAfterDash(cmd, args)
	if len(args) == 1 {
		out.Input = args[0]
	} else {
		out.Input = args
	}
	output, _ := cmd.Flags().GetString("output")
	jsonOutput := strings.EqualFold(strings.TrimSpace(output), "json")
	if runErr == nil && !jsonOutput && !strings.EqualFold(strings.TrimSpace(output), "text") {
		runErr = fmt.Errorf("--output takes text or json, got %q", output)
	}
	if runErr == nil && (len(args) < minArgs || (maxArgs >= 0 && len(args) > maxArgs)) {
		runErr = fmt.Errorf("usage: %s %s", rootCmd.Name(), cmd.Use)
	}
	beginExprArgs(cmd)
	if runErr == nil {
		args, runErr = expandExprArgs(cmd, args)
	}
	if runErr != nil {
		runErr = errAlgebraInput{runErr}
	}
	started := time.Now()
	if runErr == nil {
		runErr = answerAlgebra(cmd, args, op, &out)
	}
	out.ElapsedSeconds = time.Since(started).Seconds()

	out.conclude(runErr)
	if jsonOutput {
		attachLaTeX(cmd.Name(), &out) // algebra_latex.go
		if err := newStdoutJSONEncoder().Encode(out); err != nil {
			return err
		}
	} else {
		switch out.Status {
		case "ok":
			if steps, ok := out.Steps.([]*polynomial.DiffStep); ok {
				fmt.Println(polynomial.RenderDiffSteps(steps))
			}
			if out.Text != "" {
				fmt.Println(out.Text)
			} else {
				fmt.Println(out.Result)
			}
		case "unsupported":
			fmt.Println("unsupported: " + out.Error)
			printLimitCases(&out) // limit_cli.go
		default:
			fmt.Fprintln(cmd.ErrOrStderr(), "Error: "+out.Error)
		}
	}
	if out.Status == "error" {
		return runErr // exit status 1; the message is already printed
	}
	return nil
}

// conclude sets the status of an answer from the error of its operation.
func (out *algebraJSON) conclude(err error) {
	switch {
	case err == nil:
		out.Status = "ok"
	case errors.As(err, new(errAlgebraInput)):
		out.Status, out.Error, out.Result = "error", oneLine(err.Error()), ""
	default:
		out.Status, out.Error, out.Result = "unsupported", oneLine(err.Error()), ""
	}
}

// answerAlgebra runs an operation on its arguments with what surrounds each: lists, assumptions and functions by cases.
func answerAlgebra(cmd *cobra.Command, args []string, op algebraOp, out *algebraJSON) error {
	args, err := calculateListArgs(cmd, args, out) // list_args.go
	if err != nil {
		return err
	}
	if cmd.Flags().Changed("assume") {
		defer polynomial.ClearAssumptions()
		if out.Assumptions, err = readAssumptions(cmd); err != nil {
			return err
		}
		args = assumingArgs(cmd, args)
	}
	if err := declineCases(cmd, args); err != nil {
		return err
	}
	if err := guardedAlgebraOp(op, cmd, args, out); err != nil {
		return err
	}
	if len(out.Assumptions) > 0 {
		before := out.Result
		resultsAssuming(cmd, out)
		if steps, ok := out.Steps.([]*polynomial.DiffStep); ok && out.Result != before {
			simplified := polynomial.DiffSimplifyStep(before, out.Result)
			simplified.Variable = steps[len(steps)-1].Variable
			out.Steps = append(steps, simplified)
		}
	}
	reportCalculatedLists(cmd, out)
	return nil
}

// guardedAlgebraOp turns a panic of the operation into an input-independent error report instead
// of a stack trace on stderr and no JSON.
func guardedAlgebraOp(op algebraOp, cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("internal error: %v", r)
		}
	}()
	return op(cmd, args, out)
}

func oneLine(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

// needExpr and needVar validate the arguments before the operation runs, so that an unreadable
// input is an input error and whatever fails later is a declined problem.
func needExpr(args ...string) error {
	for _, a := range args {
		if err := polynomial.CheckExpressionString(a); err != nil {
			if errors.Is(err, polynomial.ErrUndefinedInput) {
				// It reads, and has no value anywhere (0/0).
				return badInput("%s: %v", quoteBrief(a), err)
			}
			return badInput("cannot read %s: %v", quoteBrief(a), err)
		}
	}
	return nil
}

func needVar(args ...string) error {
	for _, a := range args {
		if !polynomial.IsIdentifierString(a) || a == "e" || a == "pi" || a == "i" {
			return badInput("%q is not a variable name", a)
		}
	}
	return nil
}

// transformVariablesInput checks the two variables of a transform subcommand: the variable of
// the function and the variable of the answer must differ, and the function must not contain
// the variable of the answer. With the same name for both, the parameter and the new variable
// would be one symbol in the answer: laplace "s*t" t s read s*t as a function of t with the
// parameter s and printed s/s^2 as 1/s.
func transformVariablesInput(expr, inVar, outVar, what, outRole string) error {
	in, out := strings.TrimSpace(inVar), strings.TrimSpace(outVar)
	if in == out {
		return badInput("the variable of the %s and the %s are both %q", what, outRole, in)
	}
	if symbols, _, err := polynomial.ExprSymbolsString(expr); err == nil {
		for _, sym := range symbols {
			if sym == out {
				return badInput("the %s already contains the %s %q: name another one", what, outRole, sym)
			}
		}
	}
	return nil
}

// limitResultText translates the REPL's limit values to the CLI spelling.
func limitResultText(s string) string {
	switch strings.TrimSpace(s) {
	case "Infinity", "+Infinity":
		return "oo"
	case "-Infinity":
		return "-oo"
	case "Does not exist":
		return "undefined"
	}
	return s
}

func init() {
	expandCmd := newAlgebraCommand("expand [expression]", "Expand an expression into a flat sum of terms",
		`Products are distributed over sums and integer powers are multiplied out, in every symbol at
once; "terms" is the number of terms of the sum. Whole powers of roots of numbers are numbers:
sqrt(2)^2 is 2. Each entry of a list or matrix, [a, b] or
[[a, b], [c, d]], is expanded on its own, and "terms" is then the total.
  ferratica expand "(x+y+z)^6" --output json`,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			terms := 0
			text, err := overListEntries(args[0], overCases(func(entry string) (string, error) {
				text, n, err := polynomial.ExpandReducingRootsString(entry)
				terms += n
				return text, err
			}))
			out.Result, out.Terms = text, &terms
			return err
		})
	acceptAssumptions(expandCmd, `The expression is rewritten under them first: abs(x) is x for x > 0.`, commandAssumptions{inputs: inputAt(0)})

	factorCmd := newAlgebraCommand("factor [expression]", "Factor a polynomial or rational function over the rationals",
		`The factors are irreducible over Q, in any number of symbols. "unit" is the constant factor
and "factors" lists each irreducible factor with its multiplicity (negative in a denominator).
A function is a symbol of its own: sin(x)^2-cos(x)^2 is factored as a polynomial in sin(x) and
cos(x), and the factors are irreducible as polynomials in these functions. No identity between
functions is used, except that exp(2*x) is exp(x)^2.
Roots of numbers that do not cancel, as in x^2-2*sqrt(2)*x+2, are allowed for one symbol or
function: the factors are then irreducible over Q with these roots, and "unit" may hold a root. A
polynomial without them is factored over Q, so x^2-2 stays as it is.
--complex factors a univariate polynomial over Q(i) instead. Each entry of a list or matrix is
factored on its own; there is then no "unit" and no "factors".
--time-limit stops a computation that has not finished (20s unless given; 0 means no limit). The problem is
then "unsupported", which is not a verdict.
  ferratica factor "x^6-y^6" --output json`,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			factor := polynomial.FactorWithFunctionsString
			if overQi, _ := cmd.Flags().GetBool("complex"); overQi {
				factor = polynomial.FactorGaussianString
			}
			// One time limit for all entries of a list.
			limit, _ := cmd.Flags().GetDuration("time-limit")
			if _, isList := polynomial.ListEntriesString(args[0]); isList || polynomial.HoldsCasesString(args[0]) {
				// One unit and one list of factors cannot describe several entries: only the text.
				text, err := withinTimeLimit(limit, func() (*string, error) {
					text, err := overListEntries(args[0], overCases(func(entry string) (string, error) {
						res, err := factor(entry)
						if err != nil {
							return "", err
						}
						return res.Text, nil
					}))
					return &text, err
				})
				if err != nil {
					return err
				}
				out.Result = *text
				return nil
			}
			res, err := withinTimeLimit(limit, func() (*polynomial.FactorResult, error) { return factor(args[0]) })
			if err != nil {
				return err
			}
			return fillFactors(out, res)
		})
	acceptAssumptions(factorCmd, `The expression is rewritten under them first: abs(x) is x for x > 0.`, commandAssumptions{inputs: inputAt(0)})
	factorCmd.Flags().Bool("complex", false, "Factor over Q(i)")
	factorCmd.Flags().Duration("time-limit", defaultIntegrateTimeLimit, "Stop the computation after this long and decline the factorization (0: no limit)")

	simplifyCmd := newAlgebraCommand("simplify [expression]", "Simplify an expression",
		`The base variable is chosen automatically. The inverse trigonometric functions are evaluated
where the value is a known multiple of pi, and perfect powers are taken out of the roots of
rational numbers:
  ferratica simplify "arcsin(1)"
  pi/2
  ferratica simplify "sqrt(9/2)"
  3*sqrt(2)/2
Each entry of a list or matrix is simplified on its own:
  ferratica simplify "[x+x, y*y]"
  [2*x, y^2]
`+listArithmeticHelp+`
Every answer is the same function as the input, on principal branches and for complex values of the
symbols; --assume says what may be used beyond that:
  ferratica simplify "sqrt(x^2)" --assume "x > 0"
  x
  ferratica simplify "cos(n*pi)" --assume "n integer"
  (-1)^n
--time-limit stops a search that has not finished (20s unless given; 0 means no limit), for all entries
of a list together. The result is then the shortest form found so far, or the input, and in JSON
"time_limit_reached" is true.`,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			simplify := polynomial.SimplifyExactWithin
			if len(out.listsCalculated) > 0 {
				simplify = polynomial.SimplifyListEntryWithin
			}
			limit, _ := cmd.Flags().GetDuration("time-limit")
			end := time.Now().Add(limit)
			res, err := overListEntries(args[0], func(entry string) (string, error) {
				left := limit
				if limit > 0 {
					left = max(time.Until(end), time.Nanosecond)
				}
				text, stopped, err := simplify(entry, left)
				out.TimeLimitReached = out.TimeLimitReached || stopped
				return text, err
			})
			if out.Result = res; out.TimeLimitReached {
				out.Text = res + "\nNote: stopped at the time limit of " + limit.String() + " (--time-limit). It equals the input, and may have a simpler form."
			}
			return err
		})
	simplifyCmd.Flags().Duration("time-limit", defaultIntegrateTimeLimit, "Stop the search after this long and give the best form so far (0: no limit)")
	acceptAssumptions(simplifyCmd, `The answer agrees with the input wherever the assumptions hold. An expression that cannot be
simplified under them is returned as it is.`, commandAssumptions{})

	trigsimpCmd := newAlgebraCommand("trigsimp [expression]", "Simplify with the trigonometric identities",
		`Each entry of a list or matrix is simplified on its own.
  ferratica trigsimp "2*sin(x)*cos(x)"`,
		1, 2, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			variable, err := optionalVariable(args, 1)
			if err != nil {
				return err
			}
			if err := needExpr(args[0]); err != nil {
				return err
			}
			out.Result, err = overListEntries(args[0], overCases(func(entry string) (string, error) {
				return polynomial.TrigSimplifyShortString(entry, variable)
			}))
			return err
		})

	acceptAssumptions(trigsimpCmd, `The expression is rewritten under them before and after: sin(n*pi) is 0 for an integer n.`,
		commandAssumptions{inputs: inputAt(0), results: true})

	solveCmd := newAlgebraCommand(`solve ["lhs = rhs"] [x]`, "Solve an equation for one unknown, or a system with --vars",
		`"solutions" lists the solutions. An equation with infinitely many solutions gets its general
solution, with the integer parameter named in "parameters":
  ferratica solve "cos(x) = 1/2" x
With symbols in the equation, "conditions" says what each solution needs of them, for the divisors of the
equation and its own not to be 0. A sum of logarithms is solved for real symbols:
  ferratica solve "1/x = a" x                      [1/a (a != 0)]
  ferratica solve "log(y)-log(y-1) = t" y          [exp(t)/(exp(t) - 1) (t real and t != 0)]
Up to three square roots of the unknown are eliminated, and each solution is checked in the equation as
given, with principal roots. With symbols, which are then real, the signs it needs are conditions:
  ferratica solve "sqrt(x+1)+sqrt(x+6) = 5" x      3
  ferratica solve "sqrt(x)+sqrt(x+a) = b" x
A general solution that leaves out some values of the parameter prints them beside it,
"2*n*pi (n != 0)", and "conditions" lists them, one entry per solution:
  ferratica solve "sin(x)/x = 0" x
Members that are not real are left out the same way, "sqrt(4*n*pi + pi)/2 (n >= 0)":
  ferratica solve "tan(x^2) = 1" x
A solution that is not real for any value of the parameter, or that is written with i, is listed
as a complex solution: exp(x) = 1 gives 2*i*n*pi.
Equations of the form (a*x + b)^q*exp(c*x) = d, q = 1 or 2, and those with x and log(x) or x^x that come to it, are
solved by Lambert's function: lambertw(n, z) is its branch n, lambertw(z) the principal one. All branches are
listed, or those whose logarithm is the principal one:
  ferratica solve "x*exp(x) = 3" x                 [lambertw(n, 3)]
  ferratica solve "2^x = 3*x" x                    [-lambertw(n, -log(2)/3)/log(2)]
  ferratica solve "x*log(x) = 2" x                 [exp(lambertw(2))]
With a real unknown the real solutions are those of the branches 0 and -1:
  ferratica solve "2^x = x^2" x --assume "x real"  [-2*lambertw(log(2)/2)/log(2), 2, 4]
A sum of exponentials and a multiple of x whose derivative has one sign has at most one real zero. For a real
unknown a rational number that satisfies the equation exactly is then the solution; without the assumption the
equation has complex solutions too and stays "unsupported":
  ferratica solve "2^x+3^x = 13" x --assume "x real"                     [2]
An expression without "=" is solved as expression = 0.
Inequalities (<, <=, >, >=, !=) between polynomials or quotients of them in one real unknown, with rational
coefficients, are solved exactly. Several mean "and"; one may hold "and", "or" and a chain as 0 < x < 1:
  ferratica solve "s-11*s^2/10 > 0" "(9-11*s)*s/(10*(s-1)) > 0" s        9/11 < s < 10/11
  ferratica solve "x^2 >= 2" x                     x <= -sqrt(2) or x >= sqrt(2)
"solutions" lists the intervals and points, and is empty when there is no solution; "x real" is every number.
With exp, log, roots, abs or sin, cos and tan of the unknown, the real zeros and the ends of the domain split the
line, and every sign is proved at a point of each piece. A periodic solution has the integer n of "parameters":
  ferratica solve "log(x) < 1" x                   0 < x < e
  ferratica solve "exp(x) > x+2" x                 x < -2 - lambertw(-exp(-2)) or x > -2 - lambertw(-1, -exp(-2))
  ferratica solve "sin(x) > 1/2" x                 pi/6 + 2*n*pi < x < 5*pi/6 + 2*n*pi
An inequality whose real zeros are not all found is "unsupported".
One inequality of degree up to 2 in the unknown, with real symbols in its coefficients, is solved by cases on
their signs. "solution_cases" lists the cases, each with "condition", "solutions" (empty for no solution) and
"result"; they cover every value of the symbols. --assume leaves out the cases that it excludes, and with one case
left "solutions" has it:
  ferratica solve "a*x > 1" x                      x > 1/a if a > 0; x < 1/a if a < 0; no solution if a = 0
  ferratica solve "x^2+b*x+c > 0" x --assume "b^2 < 4*c"                 x real
Two or three real unknowns in --vars are bounded one after the other, each by functions of those before it
(cylindrical algebraic decomposition; conditions with "=" may stand beside the inequalities):
  ferratica solve "x^2+y^2 < 1" "x+y > 1" --vars x,y
  0 < x < 1 and 1 - x < y < sqrt(1 - x^2)
Write "x != 6" with a space: "x!=6" alone is the equation x! = 6.
An equation between two lists or matrices of the same size is one equation for each entry, and more
than one of them is a system, with the unknowns in --vars:
  ferratica solve "[[1,2],[3,4]]*[x,y] = [5,6]" --vars x,y
  x = -4, y = 9/2
--time-limit stops a computation that has not finished (20s unless given; 0 means no limit). The problem is
then "unsupported", which is not a verdict.
`+solveSystemHelp,
		1, -1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if slices.ContainsFunc(args, polynomial.HasInequality) {
				return solveInequalityOp(cmd, args, out) // solve_inequality_cli.go
			}
			if cmd.Flags().Changed("vars") {
				return solveSystemOp(cmd, args, out) // linalg_cli.go
			}
			if len(args) != 2 {
				return errAlgebraInput{fmt.Errorf("usage: %s %s", rootCmd.Name(), cmd.Use)}
			}
			if err := needVar(args[1]); err != nil {
				return err
			}
			sides := polynomial.EquationSides(args[0])
			if len(sides) > 2 {
				return badInput("more than one = in %s", quoteBrief(args[0]))
			}
			if err := needExpr(sides...); err != nil {
				return err
			}
			limit, _ := cmd.Flags().GetDuration("time-limit")
			// A real unknown: the real solutions that the solver worked out on its own (Lambert's function), and the
			// equations that are solved for a real unknown only (solve_monotone.go).
			realUnknown := polynomial.AssumesRealUnknown(args[1], out.Assumptions)
			res, err := withinTimeLimit(limit, func() (*polynomial.SolveResult, error) {
				res, err := polynomial.SolveEquationString(args[0], args[1])
				if err != nil && realUnknown && errors.Is(err, polynomial.ErrSolveDeclined) {
					if real, realErr := polynomial.SolveRealEquationString(args[0], args[1]); realErr == nil {
						return real, nil
					} else if !errors.Is(realErr, polynomial.ErrNoRealMethod) {
						return nil, realErr
					}
				}
				if err == nil && realUnknown {
					err = res.UseRealSolutions()
				}
				return res, err
			})
			if err != nil {
				return err
			}
			if len(out.Assumptions) > 0 {
				polynomial.ForgetAssumptions(res.Parameters...)
				for i, s := range res.Solutions {
					res.Solutions[i] = rewriteResultAssuming(s, false)
				}
				res.Assume(args[1], out.Assumptions)
			}
			out.Solutions, out.Parameters = res.Solutions, res.Parameters
			if needed := takeListConditions(out); len(needed) > 0 && len(res.Solutions) > 0 {
				// What the lists in the equation needed belongs to every solution.
				own := res.Conditions
				res.Conditions = make([]string, len(res.Solutions))
				for j := range res.Solutions {
					var all []string
					if j < len(own) && own[j] != "" {
						all = strings.Split(own[j], " and ")
					}
					for _, condition := range needed { // the equation without the lists may have asked for it too
						if !slices.Contains(all, condition) {
							all = append(all, condition)
						}
					}
					res.Conditions[j] = strings.Join(all, " and ")
				}
			}
			// An excluded member is printed beside its family: "2*n*pi (n != 0)"
			// (Ferratica-dh7bu).
			shown, conditional := make([]string, len(res.Solutions)), false
			for j, sol := range res.Solutions {
				shown[j] = sol
				if j < len(res.Conditions) && res.Conditions[j] != "" {
					shown[j], conditional = sol+" ("+res.Conditions[j]+")", true
				}
			}
			if conditional {
				out.Conditions = res.Conditions
			}
			out.Result = "[" + strings.Join(shown, ", ") + "]"
			return nil
		})
	solveCmd.Flags().String("vars", "", "The unknowns of a system, in order: x,y (every argument is then an equation)")
	solveCmd.Flags().Duration("time-limit", defaultIntegrateTimeLimit, "Stop the computation after this long and decline the problem (0: no limit)")

	acceptAssumptions(solveCmd, `Those about the other symbols simplify the equations and the solutions, and conditions that follow
from them are left out: x^2 = a^2 has the solutions a and -a. A solution that those about an unknown
exclude is left out, and one for which this is not decided is listed with the condition that remains:
  ferratica solve "x^2 = 4" x --assume "x > 0"             [2]
  ferratica solve "x^2 = a" x --assume "x > 1"             [sqrt(a) (sqrt(a) > 1), ...]
An order, and "x real", leave out the complex solutions. A family with a parameter keeps the members
that satisfy the assumptions, and when there are at most 12 they are listed one by one:
  ferratica solve "sin(x) = 0" x --assume "0 < x < 7"      [pi, 2*pi]`, commandAssumptions{
		bound:  func(args []string) []string { return unknownsOf(solveCmd, args) },
		inputs: func(args []string) []int { return equationsOf(solveCmd, args) },
	})

	laplaceCmd := newAlgebraCommand("laplace [expression] [t] [s]", "Laplace transform",
		`  ferratica laplace "exp(-2*t)*sin(3*t)" t s
  ferratica laplace "dirac(t - 2*pi)" t s
dirac is the unit impulse; delta and impulse are read as well. One at t = 0 counts in full.`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1], args[2])); err != nil {
				return errAlgebraInput{err}
			}
			if err := transformVariablesInput(args[0], args[1], args[2], "function", "transform variable"); err != nil {
				return err
			}
			res, err := polynomial.LaplaceWithConditions(args[0], args[1], args[2])
			reportTransform(res, out)
			return err
		})

	acceptAssumptions(laplaceCmd, `Those about the symbols other than the two variables simplify the function and the transform.`,
		commandAssumptions{bound: argumentAt(1, 2), inputs: inputAt(0), results: true})

	ilaplaceCmd := newAlgebraCommand("ilaplace [expression] [s] [t]", "Inverse Laplace transform",
		`  ferratica ilaplace "1/(s^2+1)" s t
  ferratica ilaplace "1/((s+a)*(s+b))" s t
  ferratica ilaplace "exp(-a*s)/s" s t --assume "a > 0"

Other symbols may stand for any numbers. What the answer needs of them, such as a != b, is printed
as a note and listed in the JSON field conditions. A factor exp(-a*s) is a delay for a > 0 only,
and is declined when the sign of a is not known.`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1], args[2])); err != nil {
				return errAlgebraInput{err}
			}
			if err := transformVariablesInput(args[0], args[1], args[2], "transform", "time variable"); err != nil {
				return err
			}
			res, err := polynomial.InverseLaplaceWithConditions(args[0], args[1], args[2])
			reportTransform(polynomial.TransformResult{Result: res.Result, Conditions: res.Conditions}, out)
			return err
		})

	acceptAssumptions(ilaplaceCmd, `Those about the symbols other than the two variables simplify the transform and the function,
settle the sign of a delay and drop the conditions that they decide.`,
		commandAssumptions{bound: argumentAt(1, 2), inputs: inputAt(0), results: true})

	newAlgebraCommand("hilbert [expression] [t] [x]", "Hilbert transform of a rational function",
		hilbertLongHelp(), // algebra_cli_hilbert_help.go: description and tested examples
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1], args[2])); err != nil {
				return errAlgebraInput{err}
			}
			if strings.TrimSpace(args[1]) == strings.TrimSpace(args[2]) {
				return badInput("the integration variable and the transform variable are both %q", args[1])
			}
			for _, v := range args[1:3] {
				if strings.TrimSpace(v) == "I" { // needVar lets I through; the parser reads it as i
					return badInput("%q is not a variable name: it is the imaginary unit", v)
				}
			}
			if symbols, _, symErr := polynomial.ExprSymbolsString(args[0]); symErr == nil {
				for _, sym := range symbols {
					if sym == strings.TrimSpace(args[2]) {
						return badInput("the function already contains the transform variable %q", sym)
					}
				}
			}
			out.Result, err = polynomial.HilbertTransformString(args[0], args[1], args[2])
			return err
		})

	newAlgebraCommand("ztrans [expression] [n] [z]", "Unilateral Z-transform",
		`The sum over n >= 0 of f(n) * z^(-n), as a rational function of z (valid outside the largest
pole). The sequence may be any sum of products of: constants, powers of n, exponentials a^n,
exp(a*n), sinh and cosh of a multiple of n, and sin and cos of b*n + c, plus constant multiples
of kroneckerdelta(n - j) (1 at n = j, 0 elsewhere). Anything else is declined with status
"unsupported"; the result is never an unevaluated transform. iztrans is the inverse: the last
example below inverts the one before it.

`+helpExamples(ztransHelpExamples),
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1], args[2])); err != nil {
				return errAlgebraInput{err}
			}
			if strings.TrimSpace(args[1]) == strings.TrimSpace(args[2]) {
				return badInput("the index and the transform variable are both %q", args[1])
			}
			if symbols, _, symErr := polynomial.ExprSymbolsString(args[0]); symErr == nil {
				for _, sym := range symbols {
					if sym == strings.TrimSpace(args[2]) {
						return badInput("the sequence already contains the transform variable %q", sym)
					}
				}
			}
			out.Result, err = polynomial.ZTransformString(args[0], args[1], args[2])
			return err
		})

	newAlgebraCommand("iztrans [expression] [z] [n]", "Unilateral inverse Z-transform",
		`The sequence f(n), n >= 0, whose Z-transform sum f(n) * z^(-n) is the given rational function
of z (outside its largest pole). The transform must be analytic at infinity (degree of the
numerator <= degree of the denominator); anything else is declined with status "unsupported".
Poles at the roots of a quadratic print as c^n*cos(w*n) and c^n*sin(w*n) when an exact angle is
at hand and in the two roots otherwise; roots of higher-degree factors print as a root sum
Σ_{r: q(r) = 0}. kroneckerdelta(m) is 1 at m = 0 and 0 elsewhere. Every answer is checked
exactly against the series of the transform in 1/z before it is printed.

`+helpExamples(iztransHelpExamples),
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1], args[2])); err != nil {
				return errAlgebraInput{err}
			}
			if strings.TrimSpace(args[1]) == strings.TrimSpace(args[2]) {
				return badInput("the transform and the index variable are both %q", args[1])
			}
			if symbols, _, symErr := polynomial.ExprSymbolsString(args[0]); symErr == nil {
				for _, sym := range symbols {
					if sym == strings.TrimSpace(args[2]) {
						return badInput("the transform already contains the index variable %q", sym)
					}
				}
			}
			out.Result, err = polynomial.InverseZTransformString(args[0], args[1], args[2])
			return err
		})

	dsolveCmd := newAlgebraCommand(`dsolve ["equation"] [y] [t]`, "Solve an ordinary differential equation, or a linear system with --vars",
		`Solves the equation for the function y of t. Derivatives are written y', y'' (or
y'(t), y''(t), or diff(y(t), t), diff(y(t), t, 2)), and y may be written y(t); an expression without
"=" is solved as expression = 0. An equation with y at another argument, y(t - 1) or y(0), is
declined; a product needs the *, as in y'*(t + 1).
Text output prints the solution as an equation, y(t) = ..., one line for each branch:
  ferratica dsolve "y' = t" y t
  y(t) = C1 + (1/2)*t^2
In --output json, "result" is the solution y(t) as an expression in t, without "y(t) =".
  ferratica dsolve "y' = -2*y" y t --ic "y(0) = 1" --output json
--ic gives a condition, y(t0) = value or a derivative of any order, y'(t0) = value,
y''(t0) = value, and is repeated for an equation of higher order:
  ferratica dsolve "y'' + y = 0" y t --ic "y(0) = 1" --ic "y'(0) = 0"
Without --ic the result is the general solution, and "constants" names its arbitrary constants
(C1, C2, ...). "solutions" lists the solution, or each branch when there are several, "family" is
the class that was recognised and "order" the order of the equation.
The classes are those of the REPL's dsolve: first-order linear, separable, exact, Bernoulli and
homogeneous equations, and linear equations with constant coefficients of any order:
  ferratica dsolve "y''' + y' = sin(t)" y t
  y(t) = C1 + C2*cos(t) + C3*sin(t) - 1/2*t*sin(t)
There the characteristic polynomial is factored over the rationals, and factors of degree one
to four are solved exactly, in radicals; an equation with a factor of higher degree is
declined, and the reason names the factor. Coefficients with parameters are accepted
when the solution has one form for every value of the parameters. The forcing function may be
a sum of polynomials times exponentials, sines and cosines; other forcing functions are tried
by variation of parameters. For a linear equation fewer conditions than the order leave the
remaining constants in the result, redundant conditions are accepted, and conditions that no
solution satisfies, or that are given where the equation is not defined, are declined.
For a Bernoulli equation "singular_solutions" lists y = 0, which no member of the family
equals, and "conditions" says where the family is valid (t != 0 when the equation was divided
by t). For a separable equation, y' = g(t)*h(y), it lists the zeros of h, those of one period when h
is periodic. A separable or exact equation is solved for y from its implicit solution; when that
fails, "implicit" and "result" are the equation in y and t, and "solutions" is empty:
  ferratica dsolve "y' = t^2/(1+y^4)" y t
  1/5*y^5 + y = 1/3*t^3 + C1
Other nonlinear equations of the first order are solved by a substitution: y' = f(a*t + b*y + c), a
function of a quotient of two linear forms, Riccati's equation, Clairaut's, and equations that are solved
for y' first. "singular_solutions" lists the solutions that no value of C1 gives:
  ferratica dsolve "y = t*y' + y'^2" y t
  y(t) = C1*t+C1^2
  y(t) = -1/4*t^2
A nonlinear equation y'' = f(t, y') or y'' = f(y, y') takes two integrations. Initial values are those of y and y' at
one place. When only the first integration has a closed form, the status is "unsupported" and "first_integral" has
its result, a relation between y, y' and t that is not a solution:
  ferratica dsolve "y'' + sin(y) = 0" y t --output json
  "first_integral":"1/2*y'^2 - cos(y) = C1"
Second-order linear equations with quotients of polynomials as coefficients are tried by the first two cases of
Kovacic's algorithm, and as Kummer's equation.
A linear first-order equation may have functions that are only named; its solution then has
integrals that are not evaluated:
  ferratica dsolve "y' + p(t)*y = q(t)" y t
The right side of a linear equation may have impulses, dirac(t - p):
  ferratica dsolve "y'' + y = dirac(t - 1)" y t --ic "y(0) = 0" --ic "y'(0) = 0"
  y(t) = heaviside(t - 1)*sin(t - 1)
Conditions at the very moment of an impulse hold just before it, and "conditions" says so.
When the equation is outside these classes, the status is "unsupported".
Euler-Cauchy equations of any order, a_n*t^n*y^(n) + ... + a_1*t*y' + a_0*y = f(t), are solved
for t > 0 through the roots of their auxiliary polynomial:
  ferratica dsolve "t^2*y'' - 5*t*y' + 9*y = 0" y t
  y(t) = C1*t^3 + C2*t^3*log(t)
Bessel's equation, the modified one, their multiples and the equations that a power of t in the argument or
in front turns into them are solved for t > 0, with besselj and bessely or besseli and besselk:
  ferratica dsolve "t^2*y'' + t*y' + (t^2-n^2)*y = 0" y t
  y(t) = C1*besselj(n, t) + C2*bessely(n, t)
--known gives one solution of the homogeneous equation of a linear equation with variable
coefficients, which is then solved by reduction of order:
  ferratica dsolve "(t^2 - t)*y'' - t*y' + y = 0" y t --known t
  y(t) = t*C1 + (log(t)*t + 1)*C2
`+dsolveSystemHelp+`
Every solution printed was substituted into the equation and into the conditions and checked
numerically at several points.`,
		2, -1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if cmd.Flags().Changed("vars") {
				return dsolveSystemOp(cmd, args, out) // dsolve_system_cli.go
			}
			if len(args) != 3 {
				return errAlgebraInput{fmt.Errorf("usage: %s %s", rootCmd.Name(), cmd.Use)}
			}
			if err := needVar(args[1], args[2]); err != nil {
				return err
			}
			dependent, variable := strings.TrimSpace(args[1]), strings.TrimSpace(args[2])
			if dependent == variable {
				return badInput("the function and its variable are both %q", dependent)
			}
			if err := polynomial.CheckODEString(args[0], dependent, variable); err != nil {
				return badInput("cannot read %q: %v", args[0], err)
			}
			raw, _ := cmd.Flags().GetStringArray("ic")
			conditions := make([]polynomial.ODECondition, 0, len(raw))
			for _, c := range raw {
				cond, err := polynomial.ParseODEConditionString(c, dependent)
				if err != nil {
					return badInput("--ic: %v", err)
				}
				conditions = append(conditions, cond)
			}
			var res *polynomial.DSolveSolution
			var err error
			if known, _ := cmd.Flags().GetString("known"); strings.TrimSpace(known) != "" {
				if err := refuseCases("dsolve --known", args); err != nil {
					return err
				}
				res, err = polynomial.DSolveWithKnownSolutionString(args[0], dependent, variable, known, conditions)
			} else {
				res, err = polynomial.DSolveExplicitString(args[0], dependent, variable, conditions)
			}
			var first *polynomial.DSolveFirstIntegral
			if errors.As(err, &first) {
				out.FirstIntegral, out.Family, out.Order = first.Integral, first.Class, &first.Order
			}
			if err != nil {
				return err
			}
			constants := res.Constants
			if constants == nil {
				constants = []string{}
			}
			out.Solutions, out.Constants, out.Family = res.Solutions, constants, res.Type
			if res.Order > 0 {
				out.Order = &res.Order
			}
			out.SingularSolutions = res.Singular
			if len(res.ValidWhere) > 0 {
				out.Conditions = res.ValidWhere
			}
			switch {
			case res.Implicit != "":
				out.Implicit, out.Result, out.Solutions = res.Implicit, res.Implicit, []string{}
			case len(res.Solutions) == 1:
				out.Result = res.Solutions[0]
			default:
				out.Result = "[" + strings.Join(res.Solutions, ", ") + "]"
			}
			out.Text = dsolveSolutionLines(dependent, variable, append(append([]string(nil), res.Solutions...), res.Singular...))
			if res.Implicit != "" {
				out.Text = strings.TrimSuffix(res.Implicit+"\n"+out.Text, "\n")
			}
			return nil
		})
	acceptAssumptions(dsolveCmd, `They decide whether characteristic roots are real: the solutions of y'' - a*y = 0 are exponential
functions for a > 0 and sines and cosines for a < 0. For a system (--vars) they also drop the
conditions that they decide. Those about the function and its variable are not used.`, commandAssumptions{})
	dsolveCmd.Flags().StringArray("ic", nil, `Initial condition such as "y(0) = 1" or "y'(0) = 0" (repeatable)`)
	dsolveCmd.Flags().String("vars", "", "The unknown functions of a system, in order: x,y (the arguments are then the equations and the variable)")
	dsolveCmd.Flags().String("known", "", "One solution of the homogeneous linear equation, such as x: the equation is solved by reduction of order")

	apartCmd := newAlgebraCommand("apart [expression] [x]", "Partial fraction decomposition",
		`Each entry of a list or matrix is decomposed on its own.
  ferratica apart "x/(x^2-1)" x`,
		1, 2, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			variable, err := optionalVariable(args, 1)
			if err != nil {
				return err
			}
			if err := needExpr(args[0]); err != nil {
				return err
			}
			out.Result, err = overListEntries(args[0], overCases(func(entry string) (string, error) {
				res, err := polynomial.ApartString(entry, variable)
				return polynomial.TidyDisplayString(res), err
			}))
			return err
		})
	acceptAssumptions(apartCmd, `The expression is rewritten under them first: abs(a) is a for a > 0.`, commandAssumptions{inputs: inputAt(0)})

	registerLimitCommand()

	seriesCmd := newAlgebraCommand("series [expression] [x] [point] [order]", "Truncated series expansion",
		`The result is the series up to and including (x - point)^order, without an order term.
  ferratica series "exp(x)" x 0 6
At a branch point of roots the series is in fractional powers, and holds the terms with exponents up to and
including the order. "ramification" is then the q of the exponents n/q; it is absent for a series in integer powers:
  ferratica series "sqrt(x)*exp(x)" x 0 2          x^(1/2) + x^(3/2)
It is given only when it is the function, with principal roots, on both sides of the point: sqrt(x^2+x^3) is
x*sqrt(1+x) for x > 0 and -x*sqrt(1+x) for x < 0, and is declined. So is a logarithm of x.`+entryByEntryHelp+`
  ferratica series "[exp(x),x]" x 0 2`,
		4, 4, entryByEntry(func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0], args[2]), needVar(args[1])); err != nil {
				return errAlgebraInput{err}
			}
			if n, convErr := strconv.Atoi(strings.TrimSpace(args[3])); convErr != nil || n < 0 {
				return badInput("the order %q is not a nonnegative integer", args[3])
			}
			var ramification int
			out.Result, ramification, err = polynomial.SeriesFractionalString(args[0], args[1], args[2], args[3])
			if ramification > 1 {
				out.Ramification = ramification
			}
			return err
		}))

	acceptAssumptions(seriesCmd, `Those about the symbols other than the variable of the expansion simplify the expression, the point
and the coefficients.`, commandAssumptions{bound: argumentAt(1), inputs: inputAt(0, 2), results: true, terms: true})

	newAlgebraCommand("gcd [p] [q] [x]", "Greatest common divisor of two polynomials",
		`Multivariate over Q, primitive with a positive leading term. With a variable the gcd is taken
in that variable over the field of the other symbols.
  ferratica gcd "(x^2-1)*(x+2)" "(x+1)*(x+2)^2"`,
		2, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			variable := ""
			if len(args) == 3 {
				if err := needVar(args[2]); err != nil {
					return err
				}
				variable = args[2]
			}
			if err := needExpr(args[0], args[1]); err != nil {
				return err
			}
			out.Result, err = polynomial.GCDExprString(args[0], args[1], variable)
			return err
		})

	newAlgebraCommand("resultant [p] [q] [x]", "Resultant of two polynomials with respect to a variable",
		`  ferratica resultant "x^2+a*x+1" "x^2+b*x+1" x`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := errors.Join(needExpr(args[0], args[1]), needVar(args[2])); err != nil {
				return errAlgebraInput{err}
			}
			res, err := polynomial.ResultantString(args[0], args[1], args[2])
			if err != nil {
				return err
			}
			out.Result = expandedOr(res)
			return nil
		})

	newAlgebraCommand("discriminant [p] [x]", "Discriminant of a polynomial with respect to a variable",
		`  ferratica discriminant "x^2+b*x+c" x`,
		2, 2, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := errors.Join(needExpr(args[0]), needVar(args[1])); err != nil {
				return errAlgebraInput{err}
			}
			res, err := polynomial.DiscriminantString(args[0], args[1])
			if err != nil {
				return err
			}
			out.Result = expandedOr(res)
			return nil
		})

	subsCmd := newAlgebraCommand(`subs [expression] ["a=value"]...`, "Substitute expressions for symbols",
		`All substitutions are made at once. Operations on numbers are then carried out, and what holds a
symbol is left as it is written: x^2*y at x = 1, y = 2 is 2, and x*y at x = 1 is 1*y. An operation
without a value (1/0) is left as well. Substitution reaches every entry of a list or matrix, and
operations on lists are calculated and their entries simplified (see simplify):
  ferratica subs "2*v+w" "v=[1,2]" "w=[3,4]"
  [5, 8]
The text of the result is read back by every command, evalf included, however long it is.
  ferratica subs "x^2+a" "a=2*sin(b)"
  ferratica subs @tree.txt "a=2*sin(b)" "c=@value.txt" > result.txt
A rule may name a file for its value (a=@path), or the whole rule may come from one (@path).`,
		2, -1, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			bindings := map[string]string{}
			for _, b := range args[1:] {
				name, value, found := strings.Cut(b, "=")
				name = strings.TrimSpace(name)
				if !found || !polynomial.IsIdentifierString(name) {
					return badInput("substitution %s is not of the form name=expression", quoteBrief(b))
				}
				if value, err = exprArgText(cmd, value); err != nil {
					return errAlgebraInput{err}
				}
				if err := needExpr(value); err != nil {
					return err
				}
				bindings[name] = value
			}
			text, calculated, err := polynomial.SubsListsString(args[0], bindings)
			if calculated != nil {
				out.listsCalculated = append(out.listsCalculated, calculated)
				text, err = overListEntries(text, polynomial.SimplifyListEntryString)
			}
			out.Result = text
			return err
		})
	acceptAssumptions(subsCmd, `The result is simplified under them: sqrt(x^2) with x = a is a for a > 0.`, commandAssumptions{results: true})

	newAlgebraCommand("factorint [n]", "Prime factorization of an integer",
		`"factors" lists each prime with its multiplicity.
  ferratica factorint 1000000007000000063
  ferratica factorint 632459103267572196107100983820469021721602147490918660274601
Small factors are removed first (trial division, Pollard p-1 and rho, Fermat); what is left is
split by a self-initialising quadratic sieve, whose cost depends on the size of the number and
not on that of its smallest factor: about 2 seconds for a product of two 30-digit primes, half a
minute at 70 digits. A composite of more than 72 digits with no factor the first methods find is
declined with status "unsupported".
Each factor is proved prime when it is below 2^63, and otherwise passed a strong probable-prime
test (Fermat, Miller-Rabin to fixed bases, Lehmann, and Baillie-PSW); the product of the factors
is checked against n before anything is printed.`,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			res, err := polynomial.FactorIntString(args[0])
			if err != nil {
				return err
			}
			// "p^k * q": split the prime powers for the structured list.
			out.Result = strings.ReplaceAll(res, " * ", "*")
			var factors []factorJSON
			for _, p := range strings.Split(out.Result, "*") {
				prime, power, _ := strings.Cut(p, "^")
				m := 1
				if power != "" {
					if m, err = strconv.Atoi(power); err != nil {
						return fmt.Errorf("unexpected factor %q", p)
					}
				}
				factors = append(factors, factorJSON{Factor: prime, Multiplicity: m})
			}
			out.Factors = factors
			return nil
		})

	groebnerCmd := newAlgebraCommand("groebner [p1] [p2]... --vars x,y,z", "Reduced Groebner basis of a polynomial ideal",
		`"basis" lists the reduced Groebner basis, each polynomial monic and fully expanded, by
increasing leading monomial. The order is degrevlex (default), deglex or lex, with the variables
ranked as given in --vars; --modulus p computes over GF(p) instead of the rationals.
  ferratica groebner "x^2+y^2-2" "x-y" --vars x,y

Algorithm. --method f4 (the default) runs Faugere's F4 algorithm with the Gebauer-Moller pair
criteria, for degrevlex and deglex, over GF(p) for primes p below 2^31. Over the rationals it
computes the basis modulo several random 31-bit primes, combines them by Chinese
remaindering and recovers the rational coefficients by rational reconstruction; primes whose
leading monomials differ from the majority are discarded. The result is then checked against
the basis computed modulo one further random prime. That check makes a wrong basis very
unlikely, but it is a probabilistic check, not a proof. Alongside, Buchberger's algorithm runs
exactly over the rationals, at full speed for a short while and then for at most a quarter of
the time until the modular method finishes; whichever finishes first answers. On a single
processor (GOMAXPROCS=1) it waits, after its full-speed start, until the modular method has
used 128 primes, since the two would only take turns on the one core. On a small system, and
on one whose coefficients are too large for the modular method, the answer is usually
Buchberger's, and then the result is exact (proved). The basis printed is the same either way.
--method buchberger runs Buchberger's algorithm with the Gebauer-Moller criteria instead,
exactly over the rationals, so its result is always proved; it is much slower on large systems.
The lex order and moduli of 2^31 and above always use Buchberger's algorithm.`,
		1, -1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			varsFlag, _ := cmd.Flags().GetString("vars")
			order, _ := cmd.Flags().GetString("order")
			modulusFlag, _ := cmd.Flags().GetString("modulus")
			method, _ := cmd.Flags().GetString("method")
			vars := splitVarsFlag(varsFlag)
			if len(vars) == 0 {
				return badInput("--vars is required, for example --vars x,y,z")
			}
			if err := errors.Join(needVar(vars...), needExpr(args...)); err != nil {
				return errAlgebraInput{err}
			}
			switch strings.ToLower(strings.TrimSpace(order)) {
			case "degrevlex", "grevlex", "deglex", "grlex", "lex":
			default:
				return badInput("--order takes degrevlex, deglex or lex, got %q", order)
			}
			switch strings.ToLower(strings.TrimSpace(method)) {
			case polynomial.GroebnerMethodF4, polynomial.GroebnerMethodBuchberger:
			default:
				return badInput("--method takes f4 or buchberger, got %q", method)
			}
			var modulus *big.Int
			if modulusFlag != "" {
				var ok bool
				if modulus, ok = new(big.Int).SetString(strings.TrimSpace(modulusFlag), 10); !ok || modulus.Sign() <= 0 {
					return badInput("--modulus takes a prime, got %q", modulusFlag)
				}
			}
			if os.Getenv("GOGC") == "" {
				// The engines allocate heavily, and a command this short spends much of its time in
				// the collector at the default target. Twice the target saves about a tenth of the
				// time of the small bench G systems for about a quarter more peak memory on the
				// largest (katsura9 over Q: 348 MB instead of 279 MB).
				defer debug.SetGCPercent(debug.SetGCPercent(groebnerGCPercent))
			}
			basis, err := polynomial.GroebnerBasisStringsMethod(args, vars, order, modulus, method)
			if err != nil {
				return err
			}
			out.Basis = basis
			out.Result = "[" + strings.Join(basis, ", ") + "]"
			return nil
		})
	groebnerCmd.Flags().String("vars", "", "The variables, in ranking order: x,y,z")
	groebnerCmd.Flags().String("order", "degrevlex", "Monomial order: degrevlex|deglex|lex")
	groebnerCmd.Flags().String("modulus", "", "Compute over GF(p) for this prime p")
	groebnerCmd.Flags().String("method", polynomial.GroebnerMethodF4, "Algorithm: f4 (modular over Q, checked probabilistically) | buchberger (exact)")

	sumCmd := newAlgebraCommand("sum [expression] [k] [lo] [hi]", "Closed form of a sum", sumLongHelp, 4, 4, entryByEntry(runSum)) // entry_by_entry.go
	acceptAssumptions(sumCmd, `Conditions that follow from them are left out: r^k from 0 to oo needs no condition for 0 < r < 1. A
sum that was found only under a condition they contradict is declined. Those about the summation
index are not used.`, commandAssumptions{bound: argumentAt(1), inputs: inputAt(0, 2, 3)})

	newAlgebraCommand("diophantine [a] [b] [c]", "Integer solutions of a*x + b*y = c",
		`"solutions" holds x and y, in that order, in terms of the integer parameter.
  ferratica diophantine 3 5 1`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args...); err != nil {
				return err
			}
			res, err := polynomial.LinearDiophantineString(args[0], args[1], args[2])
			if err != nil && strings.Contains(err.Error(), "no solution") {
				out.Solutions, out.Parameters, out.Result = []string{}, []string{}, "[]"
				return nil
			}
			if err != nil {
				return err
			}
			// "x = 2 + 5*k, y = -1 - 3*k, k in Z"
			parts := strings.Split(res, ", ")
			if len(parts) != 3 || !strings.HasPrefix(parts[0], "x = ") || !strings.HasPrefix(parts[1], "y = ") {
				return fmt.Errorf("%s", res)
			}
			out.Solutions = []string{strings.TrimPrefix(parts[0], "x = "), strings.TrimPrefix(parts[1], "y = ")}
			out.Parameters = []string{strings.TrimSuffix(parts[2], " in Z")}
			out.Result = "[" + strings.Join(out.Solutions.([]string), ", ") + "]"
			return nil
		})

	eigenCmd := newAlgebraCommand("eigenvalues --matrix MATRIX", "Eigenvalues of a symbolic matrix",
		`"solutions" lists the distinct eigenvalues, the roots of the characteristic polynomial.
  ferratica eigenvalues --matrix "[[a,b],[c,x]]"
`+numericEigenvaluesHelp,
		0, 0, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			matrix, err := matrixFlag(cmd, out)
			if err != nil {
				return err
			}
			if numeric, _ := cmd.Flags().GetBool("numeric"); numeric {
				return numericEigenvalues(cmd, matrix, out) // matrix_cli.go
			}
			solutions, err := polynomial.MatrixEigenvaluesExact(matrix)
			if err != nil {
				return err
			}
			out.Solutions = solutions
			out.Result = "[" + strings.Join(solutions, ", ") + "]"
			return nil
		})
	eigenCmd.Flags().String("matrix", "", `The matrix, as rows: "[[a,b],[c,d]]"`)
	eigenCmd.Flags().Bool("numeric", false, "Decimal eigenvalues of a matrix of numbers")
	eigenCmd.Flags().Int("digits", 15, "Significant digits of the values with --numeric")

	detCmd := newAlgebraCommand("det --matrix MATRIX", "Determinant of a symbolic matrix",
		`  ferratica det --matrix "[[a,b],[c,x]]"`,
		0, 0, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			matrix, err := matrixFlag(cmd, out)
			if err != nil {
				return err
			}
			res, err := polynomial.MatrixDetString(matrix)
			if err != nil {
				return err
			}
			out.Result = expandedOr(res)
			return nil
		})
	detCmd.Flags().String("matrix", "", `The matrix, as rows: "[[a,b],[c,d]]"`)

	compileCmd := newAlgebraCommand("compile [expression] --vars x,y --points FILE",
		"Compile an expression once and evaluate it in float64 at many points",
		`The expression is compiled once into postfix bytecode run on a stack of float64 values, with every
subexpression free of the variables folded into one constant. Each call then runs the
instructions only: it neither reads the text nor walks or rewrites the tree again. --vars gives
the order of the arguments, and --points names a JSON file with a list of points, each a list of
numbers in that order:
  ferratica compile @tree.txt --vars x,y,z,a,b,c --points points.json --output json
  points.json: [[0.37, 0.83, 1.21, 0.9, 1.3, 0.7], [0.1, 0.2, 0.3, 0.4, 0.5, 0.6]]
The functions of lists whose value is a number, dot, norm, det, trace and rank, are written out before
the expression is compiled: norm(cross([1,2*t,3*t^2],[0,2,6*t])). A point where a condition of that
fails has null, as x = 0 for rank([[x]]).
"values" holds one value per point, printed with 17 significant digits so that it reads back as
the same float64, or null where the value is not finite. "compile_seconds" is the time to read
and compile the expression, once, and "eval_seconds" that of the calls alone. "result" is the
list of values, which text output prints.
The arithmetic is IEEE double, operation by operation in the order the expression is written: the
value of a plain double-precision evaluation of the tree, not the certain digits of evalf. The
functions are these of evalf, with its conventions, and
round, trunc, frac and mod:
  `+strings.Join(append(f64eval.Functions(), f64eval.FurtherNames()...), ", ")+`
The constants are pi, e, EulerGamma and Catalan. Each function takes its principal value, as in evalf; a point
where some value is not real on that branch (sqrt or log of a negative number, cbrt of a negative
number, which is the principal z^(1/3), a negative number to a non-integer power, arcsin(2),
bessely(n,x) and besselk(n,x) for x < 0, and besselj(n,x) and besseli(n,x) there unless n is an integer,
polylog(2,x) for x > 1, and Ei(x), Ci(x), Chi(x) and loggamma(x) for x < 0 and li(x) for
0 < x < 1, whose definitions contain a logarithm) or not finite (a pole) gets null.
The special functions agree with evalf to a relative error below 1e-12, usually 1e-15, except next to
their zeros. Most calls take about a microsecond. The following have no float64 formula here and
are evaluated by evalf's own evaluator, which takes 15 microseconds to 2 milliseconds a call:
EllipticPi, zeta(s,x) for s <= 0, polylog(s,x) for a non-integer s, psi(n,x) for n <= -2, and
HypergeometricPFQ with one more upper parameter than lower ones for |x| near or above 1.
Hypergeometric2F1 and AppellF1 may need it next to their singular points, where a call takes up to
0.1 seconds, and IncompleteBeta for parameters in the hundreds or more.
Functions of several arguments: GammaInc(s,x), GAMMA(s,x) and Gamma(s,x) are the upper incomplete
gamma function (gamma(s,x) is declined), Ei(n,x) is E_n(x), psi(n,x) and polygamma(n,x) the n-th
derivative of digamma, zeta(s,x) the Hurwitz zeta function, polylog(n,x), EllipticF(phi,m),
EllipticE(phi,m) and EllipticPi(n,phi,m) with the parameter m = k^2, Hypergeometric1F1(a,b,x),
besselj(n,x), bessely(n,x), besseli(n,x) and besselk(n,x) of any real order n,
besselj_zero(n,k) and bessely_zero(n,k), the k-th positive zeros of J_n and Y_n, for numbers n and k,
Hypergeometric2F1(a,b,c,x), HypergeometricPFQ([a,...],[b,...],x), AppellF1(a,b1,b2,a+1,x,y), and
IncompleteBeta(a,b,x), the integral of t^(a-1)*(1-t)^(b-1) from 0 to x.
round(x) is the nearest integer, and the even one for a half: round(5/2) is 2. trunc(x) goes
towards 0, and frac(x) is x - trunc(x), with the sign of x. mod(x,m) is x - m*floor(x/m), with the
sign of m, and null for m = 0.
max and min take any number of arguments, and a function by cases, piecewise(value,
condition, ..., otherwise), has the value of the first condition that holds; it is null where none
does, and where a side of a condition that decides has no finite value. = and != compare float64
values exactly. heaviside(0) is null. An expression with any other function, or with the imaginary
unit i, is declined with status "unsupported". A symbol that is not in
--vars, or a point with the wrong number of coordinates, is an error.

`+compileComplexHelp,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			varsFlag, _ := cmd.Flags().GetString("vars")
			vars := splitVarsFlag(varsFlag)
			if err := needVar(vars...); err != nil {
				return err
			}
			seen := map[string]bool{}
			for _, v := range vars {
				if seen[v] {
					return badInput("--vars names %s twice", v)
				}
				seen[v] = true
			}
			pointsPath, _ := cmd.Flags().GetString("points")
			if strings.TrimSpace(pointsPath) == "" {
				return badInput("--points is required: a JSON file with a list of points, such as [[0.5, 1.25]]")
			}
			if complexValues, _ := cmd.Flags().GetBool("complex"); complexValues {
				return complexCompileOp(args[0], pointsPath, varsFlag, vars, out) // compile_complex.go
			}
			points, err := readCompilePoints(pointsPath, len(vars))
			if err != nil {
				return errAlgebraInput{err}
			}

			started := time.Now()
			prog, err := f64eval.CompileStringWith(args[0], vars, compileElsewhere)
			var needs compiledNeeds
			if err == nil {
				needs, err = compileListNeeds(out.listsCalculated, vars) // evalf_lists.go
			}
			compileSeconds := time.Since(started).Seconds()
			if err != nil {
				return compileError(err, args[0], varsFlag)
			}

			values := make([]float64, len(points))
			started = time.Now()
			for i, p := range points {
				if values[i] = prog.Eval(p); !needs.hold(p) {
					values[i] = math.NaN()
				}
			}
			evalSeconds := time.Since(started).Seconds()

			list := make([]json.RawMessage, len(values))
			texts := make([]string, len(values))
			for i, v := range values {
				texts[i] = "null"
				if !math.IsNaN(v) && !math.IsInf(v, 0) {
					texts[i] = strconv.FormatFloat(v, 'g', 17, 64)
				}
				list[i] = json.RawMessage(texts[i])
			}
			if len(list) > 0 {
				out.Values = list
			}
			out.Result = "[" + strings.Join(texts, ", ") + "]"
			out.CompileSeconds, out.EvalSeconds = &compileSeconds, &evalSeconds
			return nil
		})
	compileCmd.Flags().String("vars", "", "The variables, in the order of the coordinates of a point: x,y,z")
	compileCmd.Flags().String("points", "", "JSON file: a list of points, each a list of numbers in the order of --vars")
	compileCmd.Flags().Bool("complex", false, "Complex variables and values: a coordinate is a number or [re, im], and a value is [re, im]")
}

// compileError is the error of the compile command for an expression that did not compile.
func compileError(err error, expr, varsFlag string) error {
	var syntaxErr *f64eval.SyntaxError
	var unboundErr *f64eval.UnboundError
	switch {
	case errors.As(err, &syntaxErr):
		return badInput("cannot read %s: %v", quoteBrief(expr), err)
	case errors.As(err, &unboundErr):
		return badInput("the symbol %s is not in --vars %q", unboundErr.Name, varsFlag)
	}
	return err
}

// dsolveSolutionLines writes each solution of dsolve as the equation "y(t) = solution", one line per
// branch, which is the text output of dsolve. Printing the equation rather than its right-hand side
// was suggested by Nasser M. Abbasi, with thanks (Ferratica-w7ilj).
func dsolveSolutionLines(dependent, variable string, solutions []string) string {
	lines := make([]string, len(solutions))
	for i, s := range solutions {
		lines[i] = dependent + "(" + variable + ") = " + s
	}
	return strings.Join(lines, "\n")
}

// splitVarsFlag reads a comma-separated --vars.
func splitVarsFlag(flag string) []string {
	var vars []string
	for _, v := range strings.Split(flag, ",") {
		if v = strings.TrimSpace(v); v != "" {
			vars = append(vars, v)
		}
	}
	return vars
}

// readCompilePoints reads the --points of compile: a JSON list of points, each a list of nvars numbers.
func readCompilePoints(path string, nvars int) ([][]float64, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("--points: %w", err)
	}
	var raw [][]*float64
	if err := json.Unmarshal(data, &raw); err != nil {
		return nil, fmt.Errorf("--points: %s is not a JSON list of lists of numbers: %w", path, err)
	}
	points := make([][]float64, len(raw))
	for i, p := range raw {
		if len(p) != nvars {
			return nil, fmt.Errorf("--points: point %d has %d coordinates, but --vars names %d variables", i, len(p), nvars)
		}
		points[i] = make([]float64, nvars)
		for j, v := range p {
			if v == nil {
				return nil, fmt.Errorf("--points: point %d, coordinate %d is null, not a number", i, j)
			}
			points[i][j] = *v
		}
	}
	return points, nil
}

func fillFactors(out *algebraJSON, res *polynomial.FactorResult) error {
	out.Result, out.Unit = res.Text, res.Unit
	factors := make([]factorJSON, len(res.Factors))
	for i, f := range res.Factors {
		factors[i] = factorJSON{Factor: f.Factor, Multiplicity: f.Multiplicity}
	}
	out.Factors = factors
	return nil
}

// optionalVariable reads the variable at args[at], or picks x.
func optionalVariable(args []string, at int) (string, error) {
	if len(args) <= at {
		return "x", nil
	}
	return args[at], needVar(args[at])
}

func needLimitPoint(point string) error {
	switch strings.TrimSpace(point) {
	case "oo", "+oo", "-oo", "inf", "-inf", "infinity", "-infinity":
		return nil
	}
	return needExpr(point)
}

// expandedOr prints a polynomial result as a flat expanded sum; a result that is not readable as
// an expression is returned as it is.
func expandedOr(s string) string {
	if text, _, err := polynomial.ExpandFlatString(s); err == nil {
		return text
	}
	return s
}

// matrixFlag is the matrix of --matrix, which may be an expression whose value is one.
func matrixFlag(cmd *cobra.Command, out *algebraJSON) (string, error) {
	given, _ := cmd.Flags().GetString("matrix")
	out.Input = given
	matrix, err := exprArgText(cmd, given)
	if err != nil {
		return "", errAlgebraInput{err}
	}
	if err := casesDeclinedBy(cmd.Name(), matrix); err != nil {
		return "", err
	}
	calculated, err := calculateLists([]string{matrix}, out)
	if err != nil {
		return "", err
	}
	matrix = calculated[0]
	if !strings.HasPrefix(strings.TrimSpace(matrix), "[[") {
		return "", badInput(`--matrix takes rows such as "[[a,b],[c,d]]", got %q`, matrix)
	}
	return matrix, nil
}
