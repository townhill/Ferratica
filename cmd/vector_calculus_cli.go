package cmd

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/big"
	"regexp"
	"strconv"
	"strings"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// diff, gradient, hessian, jacobian and critical. The mathematics is in polynomial/diff_partial.go,
// diff_collect.go and critical_points.go.
//
// gradient, hessian and jacobian are also REPL commands, and their direct form
//
//	gradient 'x*y' '[x,y]'
//
// is older than --vars. Without --vars they still run the REPL command, with the object it has
// always had, without LaTeX (evaluateCatalogue).

// criticalPointJSON is one entry of "points".
type criticalPointJSON struct {
	Point      orderedValues  `json:"point"`
	PointLaTeX *orderedValues `json:"point_latex,omitempty"`
	Value      string         `json:"value"`
	ValueLaTeX string         `json:"value_latex,omitempty"`
	// Classification is local_minimum, local_maximum, saddle or undecided.
	Classification string `json:"classification"`
	// Determinant is that of the Hessian at the point, absent where a second derivative has no value.
	Determinant      string `json:"determinant,omitempty"`
	DeterminantLaTeX string `json:"determinant_latex,omitempty"`
	// Conditions is what the assumptions about the variables (--assume) leave open at the point.
	Conditions      []string `json:"conditions,omitempty"`
	ConditionsLaTeX []string `json:"conditions_latex,omitempty"`
	// Residual is the size of the derivative at a point that is given as a decimal number (--interval).
	Residual json.RawMessage `json:"residual,omitempty"`
}

// attachPointLaTeX fills the _latex fields of the critical points, each kind for all of them or none.
// Decimal numbers have none.
func attachPointLaTeX(points []criticalPointJSON) {
	if len(points) > 0 && points[0].Residual != nil {
		return
	}
	at, values, determinants := make([][]string, len(points)), make([]string, len(points)), make([]string, len(points))
	okAt, okValues, okDeterminants := true, true, true
	for i, p := range points {
		var ok bool
		at[i], ok = latexStrings(p.Point.values, polynomial.ResultLaTeX)
		okAt = okAt && ok
		values[i], ok = polynomial.ResultLaTeX(p.Value)
		okValues = okValues && ok
		if p.Determinant != "" {
			determinants[i], ok = polynomial.ResultLaTeX(p.Determinant)
			okDeterminants = okDeterminants && ok
		}
	}
	for i := range points {
		points[i].ConditionsLaTeX, _ = latexStrings(points[i].Conditions, polynomial.ConditionLaTeX)
		if okAt {
			points[i].PointLaTeX = &orderedValues{keys: points[i].Point.keys, values: at[i]}
		}
		if okValues {
			points[i].ValueLaTeX = values[i]
		}
		if okDeterminants {
			points[i].DeterminantLaTeX = determinants[i]
		}
	}
}

var diffOrderPattern = regexp.MustCompile(`^(.*)\^([0-9]+)$`)

// diffMaxOrder bounds an order on the command line, so that x^1000000000 is not written out. The
// engine's own bound on the whole derivative is lower.
const diffMaxOrder = 1000

// diffVariables reads the variables of diff: x y x, with x^2 for x x.
func diffVariables(args []string) ([]string, error) {
	var vars []string
	for _, a := range args {
		name, order := strings.TrimSpace(a), 1
		if m := diffOrderPattern.FindStringSubmatch(name); m != nil {
			n, err := strconv.Atoi(m[2])
			if err == nil && n == 0 {
				return nil, badInput("%s: the order of a derivative is a positive integer", quoteBrief(a))
			}
			if err != nil || n > diffMaxOrder {
				return nil, fmt.Errorf("%s: the order is too large", quoteBrief(a))
			}
			name, order = strings.TrimSpace(m[1]), n
		}
		if err := needVar(name); err != nil {
			return nil, err
		}
		for ; order > 0; order-- {
			vars = append(vars, name)
		}
	}
	return vars, nil
}

// functionVars reads --vars for gradient, hessian, jacobian and critical.
func functionVars(cmd *cobra.Command) ([]string, error) {
	flag, _ := cmd.Flags().GetString("vars")
	vars := splitVarsFlag(flag)
	if len(vars) == 0 {
		return nil, badInput("--vars names no variable: give them as --vars x,y")
	}
	seen := map[string]bool{}
	for _, v := range vars {
		if seen[v] {
			return nil, badInput("--vars names %s twice", v)
		}
		seen[v] = true
	}
	return vars, needVar(vars...)
}

// fieldVariables are the names in --vars, as they stand there.
func fieldVariables(c *cobra.Command) []string {
	flag, _ := c.Flags().GetString("vars")
	return splitVarsFlag(flag)
}

// newFieldCommand registers a command on a function of the variables of --vars. repl names the REPL
// command that runs without --vars, "" for none.
func newFieldCommand(use, repl, short, long string, op func(cmd *cobra.Command, expr string, vars []string, out *algebraJSON) error) *cobra.Command {
	maxArgs := 1
	if repl != "" {
		maxArgs = -1
	}
	c := newAlgebraCommand(use, short, long, 0, maxArgs, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
		if !cmd.Flags().Changed("vars") {
			// The arguments may also be written as one: gradient 'x*y,[x,y]'.
			if repl != "" && (len(args) != 1 || len(splitTopLevelComma(args[0])) > 1) {
				return evaluateCatalogue(repl+"("+strings.Join(args, ",")+")", out) // catalogue.go
			}
			return badInput("name the variables: --vars x,y")
		}
		if len(args) != 1 {
			return badInput("usage: %s %s", rootCmd.Name(), cmd.Use)
		}
		vars, err := functionVars(cmd)
		if err != nil {
			return err
		}
		if err := needExpr(args[0]); err != nil {
			return err
		}
		out.Variables = vars
		return op(cmd, args[0], vars, out)
	})
	c.Flags().String("vars", "", "The variables, separated by commas: x,y")
	return c
}

// setMatrixResult fills "matrix", and "result" with its text.
func setMatrixResult(out *algebraJSON, rows [][]string) {
	out.Matrix, out.Result = rows, matrixText(rows)
}

// The values of "method" of critical with --interval.
const (
	methodCriticalExact   = "symbolic"
	methodCriticalNumeric = "interval arithmetic"
)

// criticalExactLimit is the time for the symbolic way with --interval, where there is another one.
const criticalExactLimit = 5 * time.Second

// criticalBetween finds the critical points of --interval.
func criticalBetween(cmd *cobra.Command, expr string, vars []string, out *algebraJSON) (*polynomial.IntervalCriticalPoints, error) {
	if len(vars) != 1 {
		return nil, badInput("--interval is for a function of one variable")
	}
	raw, _ := cmd.Flags().GetString("interval")
	ends := splitTopLevelComma(raw)
	if len(ends) != 2 {
		return nil, badInput("--interval takes two ends separated by a comma, such as 1,2, got %q", raw)
	}
	if err := needExpr(ends...); err != nil {
		return nil, badInput("--interval: %v", err)
	}
	ends, err := calculateLists(ends, out) // list_args.go
	if err != nil {
		return nil, err
	}
	started := time.Now()
	points, why := withinTimeLimit(criticalExactLimit, func() (*polynomial.IntervalCriticalPoints, error) { // defint.go
		return polynomial.CriticalPointsBetween(expr, vars[0], ends[0], ends[1])
	})
	if why == nil || errors.Is(why, polynomial.ErrNumericInput) {
		return points, numericOpError(why)
	}
	if time.Since(started) >= criticalExactLimit {
		why = fmt.Errorf("the symbolic solution was not finished in %s", criticalExactLimit)
	}
	points, err = polynomial.NumericCriticalPoints(expr, vars[0], ends[0], ends[1])
	if err != nil {
		return nil, fmt.Errorf("%w; and numerically: %w", why, err)
	}
	return points, nil
}

func reportNumericCriticalPoints(points []polynomial.NumericCriticalPoint, vars []string, out *algebraJSON) {
	list, rows, lines := []criticalPointJSON{}, [][]string{}, []string{}
	for _, p := range points {
		exact := new(big.Rat).SetFloat64(p.At).RatString() // the float64 itself, not its shortest decimal form
		open, excluded := polynomial.PointUnderAssumptions(out.Assumptions, vars, []string{exact}, nil, nil)
		if excluded {
			continue
		}
		at, value := []string{float64Text(p.At)}, float64Text(p.Value)
		entry := criticalPointJSON{Point: orderedValues{keys: vars, values: at}, Value: value, Classification: p.Classification,
			Conditions: open, Residual: json.RawMessage(float64Text(p.Residual))}
		if !math.IsNaN(p.Second) {
			entry.Determinant = float64Text(p.Second)
		}
		list, rows = append(list, entry), append(rows, at)
		lines = append(lines, vars[0]+" = "+at[0]+": "+strings.ReplaceAll(p.Classification, "_", " ")+", value "+value)
	}
	out.Points, out.Result, out.Text, out.Method = list, matrixText(rows), strings.Join(lines, "\n"), methodCriticalNumeric
	if len(list) == 0 {
		out.Text = "no critical point"
	}
}

func init() {
	diffCmd := newAlgebraCommand("diff [expression] [x]...", "Derivative of an expression",
		`Differentiates by the chain rule on the expression as written; the result is not simplified
beyond removing zeros and ones, multiplying the numbers in each product into one coefficient and
writing a + -b as a - b.
  ferratica diff "x*sin(x)" x
Several variables are differentiated in turn, and x^2 is short for x x. The like terms are
collected after every step, and factors that appear above and below a fraction are cancelled:
  ferratica diff "exp(x*y)*sin(y)" x x y
  ferratica diff "exp(x*y)*sin(y)" x^2 y
A function the program does not have, such as f(x) or f(x,y), is one without a definition. Its
derivative is written in Mathematica's notation, which every command reads back:
Derivative(1)(f)(x) is f'(x), and Derivative(1, 0)(f)(x, y) the derivative of f in its first
argument. So y(x) gives implicit differentiation:
  ferratica diff "f(x)*g(x)" x
  ferratica diff "x^2 + y(x)^2" x
A list or a matrix is differentiated entry by entry; for a matrix, "matrix" holds the entries:
  ferratica diff "[x^2, sin(x)]" x
A function by cases is differentiated case by case. A point where two cases meet belongs to a case of
the derivative when the function is differentiable there; otherwise it is left out, and "excluded"
names it (["x = 3"]). max and min are differentiated by their cases:
  ferratica diff "piecewise(x^2, x < 0, 1-x)" x
floor, ceiling, round, trunc, frac and mod are constant, or straight, between their jumps, and
"excluded" says where these may lie: diff "floor(x)" x is 0, with ["floor(x) = x"], the integers.
--steps shows the rules, a line for each part of the expression, before the result:
  ferratica diff "x^2*sin(x^3)" x --steps
In JSON they are "steps", a list with an entry for each derivative, in the order of the variables:
  rule              constant, variable, constant_factor, sum, product, quotient, power (x^a),
                    exponential (exp(x) and a^x), chain, table (a known function of x alone), cases,
                    or simplify: "result" is "of" written another way, as the like terms are collected
                    or under --assume. It follows the entry whose result it rewrites
  variable          the variable of the derivative, on the entries of the list only
  of, result        the part, and its derivative as diff prints it
  children          the steps of its parts. In a sum, a term that is subtracted is differentiated without
                    its sign, and all terms without the variable are one constant step
  factor            of constant_factor
  outer, inner      of chain, each with "function" and "derivative"; inner_name is the symbol that stands
                    for the inner function in the outer one
  rewritten         the form that the rule was applied to: exp(x*log(x)) for x^x
  condition         in the children of cases; absent for the last case, which holds otherwise
Each expression has LaTeX beside it, in the field with _latex added. Every step is checked against the
derivative that diff computes. There are no steps, and no field, where that is not possible or no such rules
were used: for a function without a definition; for floor, ceiling, round, trunc, frac, mod, sign and
heaviside; for re, im, conjugate and abs of what may not be real; for a function by cases inside another
expression or in several variables; for a function with the variable in two arguments; for lists and
matrices; and for more than 2000 parts.
Declined ("unsupported"): a function of the program that has no derivative rule (lambertw), a name that
is both a symbol and a function, as in x(x+1), which reads as the function x at x+1, and a
derivative of more than 200 steps or 4000 terms.`,
		2, -1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			vars, err := diffVariables(args[1:])
			if err != nil {
				return err
			}
			res, err := polynomial.DiffPartialString(args[0], vars)
			if err != nil {
				return err
			}
			out.Result, out.Matrix, out.Excluded = res.Text, res.Matrix, res.Excluded
			if steps, _ := cmd.Flags().GetBool("steps"); steps {
				// Assigned only when there are some: an empty list in the interface is not omitted.
				if list := polynomial.DiffSteps(args[0], vars, res.Text); len(list) > 0 {
					out.Steps = list
				}
			}
			return nil
		})
	diffCmd.Flags().Bool("steps", false, "Show the rules that lead to the derivative")

	acceptAssumptions(diffCmd, `The derivative is taken without them and then simplified under them: that of abs(x) is 1 for x > 0.`,
		commandAssumptions{results: true})

	gradientCmd := newFieldCommand("gradient [expression] --vars x,y", "gradient", "Gradient of a function",
		`"result" is the list of the first derivatives, in the order of --vars, with like terms collected
as diff collects them. "matrix" holds them as a matrix of one row, the Jacobian matrix of the
function, and "result_latex" is that row:
  ferratica gradient "x^2*y" --vars x,y
--direction gives the directional derivative instead: "result" is the gradient times the unit vector
along the list, and "matrix" is still the gradient. Symbols in the direction are taken to be
real, and "conditions" says when it is not zero:
  ferratica gradient "x^2*y" --vars x,y --direction "[3,4]"
Without --vars this is the REPL command: gradient "x*y" "[x,y]".`,
		func(cmd *cobra.Command, expr string, vars []string, out *algebraJSON) error {
			if !cmd.Flags().Changed("direction") {
				d, err := polynomial.GradientByCases(expr, vars)
				if err != nil {
					return err
				}
				out.Matrix, out.Result, out.Excluded = d.Rows, vectorText(d.Rows[0]), d.Excluded
				return nil
			}
			if err := refuseCases("gradient --direction", []string{expr}); err != nil {
				return err
			}
			flag, _ := cmd.Flags().GetString("direction")
			direction, err := exprArgText(cmd, flag)
			if err != nil {
				return errAlgebraInput{err}
			}
			res, err := polynomial.DirectionalDerivativeStrings(expr, direction, vars)
			if err != nil {
				return exactErr(err)
			}
			out.Matrix, out.Result = [][]string{res.Gradient}, res.Derivative
			setConditions(out, res.Conditions)
			return nil
		})
	acceptAssumptions(gradientCmd, `The derivatives are taken without them and then simplified under them: that of abs(x) is 1 for x > 0.`,
		commandAssumptions{results: true})
	gradientCmd.Flags().String("direction", "", `Give the derivative along this vector: "[3,4]"`)

	hessianCmd := newFieldCommand("hessian [expression] --vars x,y", "hessian", "Hessian matrix of a function",
		`"matrix" holds the second derivatives, a row and a column for each variable of --vars, and
"result" is the same matrix as text. Like terms are collected as diff collects them, and each mixed
derivative is computed once, so the matrix is symmetric:
  ferratica hessian "sin(sqrt(x^2+y^2+1))" --vars x,y
Without --vars this is the REPL command: hessian "x^2*y" "[x,y]".`,
		func(_ *cobra.Command, expr string, vars []string, out *algebraJSON) error {
			d, err := polynomial.HessianByCases(expr, vars)
			if err != nil {
				return err
			}
			setMatrixResult(out, d.Rows)
			out.Excluded = d.Excluded
			return nil
		})
	acceptAssumptions(hessianCmd, `The derivatives are taken without them and then simplified under them: that of abs(x) is 1 for x > 0.`,
		commandAssumptions{results: true})

	jacobianCmd := newFieldCommand(`jacobian "[f, g]" --vars x,y`, "jacobian", "Jacobian matrix of a list of functions",
		`"matrix" has a row for each function of the list and a column for each variable of --vars, and
"result" is the same matrix as text:
  ferratica jacobian "[x*y, x^2+y]" --vars x,y
Without --vars this is the REPL command: jacobian "[x*y,x]" "[x,y]".`,
		func(_ *cobra.Command, expr string, vars []string, out *algebraJSON) error {
			d, err := polynomial.JacobianByCases(expr, vars)
			if err != nil {
				return err
			}
			setMatrixResult(out, d.Rows)
			out.Excluded = d.Excluded
			return nil
		})
	acceptAssumptions(jacobianCmd, `The derivatives are taken without them and then simplified under them: that of abs(x) is 1 for x > 0.`,
		commandAssumptions{results: true})

	criticalCmd := newFieldCommand("critical [expression] --vars x,y", "", "Critical points of a function, classified",
		`Solves gradient = 0 as solve --vars does and keeps the real points at which the function has a real
value. "points" lists, for each, "point" (the variables with their values), "value" (of the function),
"classification" and "determinant" (of the Hessian matrix there):
  ferratica critical -- "-2*x^2+x^4+3*y-y^3" --vars x,y
The classification is by the signs of the eigenvalues of the Hessian matrix: "local_minimum" when all
are positive, "local_maximum" when all are negative, "saddle" when there are both, and "undecided"
otherwise. It is then not known here what the point is: the Hessian test fails, as for
x^2+x^2*y^2+y^4 at the origin, or the signs depend on another symbol, or a second derivative has
no value there, and then "determinant" is absent.
Other symbols are taken to be real, and "conditions" lists what the points need of them. An empty
"points" means that there is no critical point.
A function that is not known to be real around a point, such as x^2+y^2+log(a), is declined.
Declined ("unsupported"), since not all points can be listed: critical points that are not isolated or
are infinitely many, over the complex numbers too; equations that solve --vars declines; a solution
not known to be real or not; and a function whose gradient may have no value where the function has
one, such as sqrt(x^2+y^2) at the origin.
--interval a,b lists the points of a function of one variable from a to b, both included:
  ferratica critical "exp(-2*(x-2)^2)+exp(-(x-4)^2)" --vars x --interval 0,6
"method" is then "symbolic" for the points of the list above, or "interval arithmetic" where that is
declined. The points are decimal numbers in this case, "determinant" is the second derivative, and
"residual" the size of the first. Interval arithmetic proves that no point is missing. The points where
the function has a value and no derivative are in "excluded" (["x = 1"]). A point where the first and the second
derivative are both 0 is declined, unless the symbolic way finds it.`,
		func(cmd *cobra.Command, expr string, vars []string, out *algebraJSON) error {
			points, conditions, err := []polynomial.CriticalPoint(nil), []string(nil), error(nil)
			if cmd.Flags().Changed("interval") {
				var between *polynomial.IntervalCriticalPoints
				if between, err = criticalBetween(cmd, expr, vars, out); err != nil {
					return err
				}
				if out.Excluded = between.Excluded; between.Numeric != nil {
					reportNumericCriticalPoints(between.Numeric, vars, out)
					return nil
				}
				points, conditions, out.Method = between.Exact, between.Conditions, methodCriticalExact
			} else if points, conditions, err = polynomial.CriticalPointsStrings(expr, vars); err != nil {
				return err
			}
			list, rows, lines := []criticalPointJSON{}, [][]string{}, []string{}
			for _, p := range points {
				open, excluded := polynomial.PointUnderAssumptions(out.Assumptions, vars, p.Coordinates, nil, nil)
				if excluded {
					continue
				}
				list = append(list, criticalPointJSON{Point: orderedValues{keys: vars, values: p.Coordinates}, Value: p.Value,
					Classification: p.Classification, Determinant: p.Determinant, Conditions: open})
				rows = append(rows, p.Coordinates)
				at := make([]string, len(vars))
				for j, v := range vars {
					at[j] = v + " = " + p.Coordinates[j]
				}
				line := strings.Join(at, ", ") + ": " + strings.ReplaceAll(p.Classification, "_", " ") + ", value " + p.Value
				if len(open) > 0 {
					line += " (" + strings.Join(open, ", ") + ")"
				}
				lines = append(lines, line)
			}
			out.Points, out.Result, out.Text = list, matrixText(rows), strings.Join(lines, "\n")
			if len(list) == 0 {
				out.Text = "no critical point"
			}
			if conditions, err = polynomial.OpenConditions(conditions); err != nil {
				return err
			}
			setConditions(out, conditions)
			return nil
		})
	criticalCmd.Flags().String("interval", "", "Only the points from a to b, as numbers if need be: a,b (one variable)")
	acceptAssumptions(criticalCmd, `Those about the other symbols decide signs, and conditions that follow from them are left out. A point
that those about the variables exclude is left out, and "conditions" of a point says what they leave open.`, commandAssumptions{
		bound:  func([]string) []string { return fieldVariables(criticalCmd) },
		inputs: inputAt(0),
	})
}
