package cmd

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"regexp"
	"slices"
	"strings"
	"time"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The subcommands minimize and maximize. The exact methods are in polynomial/optimize.go, and the numeric search,
// which takes over when they decline, in polynomial/optimize_numeric.go.

// optimizeJSON holds the fields of minimize and maximize in algebraJSON. value, numeric_value, points, variables and method are
// the fields of that name there.
type optimizeJSON struct {
	// Where are the conditions as they were read, a chain as several; [] for none.
	Where []string `json:"where"`
	// Feasible is false when no point satisfies the conditions, and absent otherwise.
	Feasible *bool `json:"feasible,omitempty"`
	// Attained says whether the value is one of the function. Otherwise it is the least upper (greatest lower) bound.
	Attained   *bool  `json:"attained,omitempty"`
	ValueLaTeX string `json:"value_latex,omitempty"`
	// AllPoints is false when the value may be attained at other points than those in points as well.
	AllPoints *bool `json:"all_points,omitempty"`
	// Approached is a place where a value that is not attained is approached.
	Approached      *orderedValues `json:"approached,omitempty"`
	ApproachedLaTeX *orderedValues `json:"approached_latex,omitempty"`
	// Global is true only when it is proved that no value is beyond this one.
	Global *bool `json:"global,omitempty"`
	// Bound is that of a numeric search: it is proved that no value is beyond it. Absent when nothing is proved.
	Bound *float64 `json:"bound,omitempty"`
	// TimeLimitReached is true when --time-limit ended the numeric search.
	TimeLimitReached bool `json:"time_limit_reached,omitempty"`
	// numeric says that the numbers are decimal ones, which have no LaTeX.
	numeric bool
}

// optimumPointJSON is one entry of "points".
type optimumPointJSON struct {
	Point      orderedValues  `json:"point"`
	PointLaTeX *orderedValues `json:"point_latex,omitempty"`
	OnBoundary bool           `json:"on_boundary"`
	// Periodic is the period of a periodic function: the value is attained a whole number of periods away as well.
	Periodic      string `json:"periodic,omitempty"`
	PeriodicLaTeX string `json:"periodic_latex,omitempty"`
	// Residual is that of the numeric search, absent for an exact point.
	Residual json.RawMessage `json:"residual,omitempty"`
}

// attachOptimumLaTeX fills the _latex fields of an exact answer.
func attachOptimumLaTeX(out *algebraJSON) {
	o := out.optimizeJSON
	if value, ok := out.Value.(string); ok {
		o.ValueLaTeX = latexString(value)
	}
	like := func(v orderedValues) *orderedValues {
		if values, ok := latexStrings(v.values, polynomial.ResultLaTeX); ok {
			return &orderedValues{keys: v.keys, values: values}
		}
		return nil
	}
	if o.Approached != nil {
		o.ApproachedLaTeX = like(*o.Approached)
	}
	points, _ := out.Points.([]optimumPointJSON)
	all := make([]*orderedValues, len(points))
	for i, p := range points {
		all[i] = like(p.Point)
		points[i].PeriodicLaTeX = latexString(p.Periodic)
	}
	if !slices.Contains(all, nil) {
		for i := range points {
			points[i].PointLaTeX = all[i]
		}
	}
}

func optimizeLongHelp(command, largest string) string {
	return fmt.Sprintf(`Finds the %[2]s value of a function of the variables in --vars, and where it has it:
  ferratica %[1]s "x/(x^2+1)" --vars x
  ferratica %[1]s "x^4-x^2" --vars x --where "-1/2 <= x" --where "x <= 2"
  ferratica %[1]s "x*y" --vars x,y --where "x^2+y^2 = 1"
--where states a condition, and may be repeated. It compares expressions with <, <=, >, >= or =, also in a chain
("0 <= x <= 6"), and "x > 0 and y > 0" states both; @path and @- work as for the function. Points where the function or a
side of a condition has no real value do not count.

"value" is the %[2]s value, "numeric_value" the same as a number, and "points" the places, each with "point",
"on_boundary" (a condition is tight there, or the function ends there) and, for a periodic function of one variable,
"periodic", its period. "all_points" is false when there may be more places than those listed.
When there is no %[2]s value, "attained" is false and "points" is empty; "value" is then the bound that the values come
close to, oo or -oo when there is none, and "approached" says where: {"x": "oo"} or {"x": "2"}.
When no point satisfies the conditions, "feasible" is false, "result" is infeasible and there is no value.
"global" is true only when it is proved that no other value is beyond this one.

"method" says how the answer was found. The exact ones come first:
  critical points and limits                 one variable: the values at the critical points, at the ends and where the
                                             derivative does not exist, and the limits at infinity and at poles
  simplex                                    a linear function under linear conditions, in rational numbers
  critical points and Lagrange multipliers   several variables: the critical points inside and on each part of the edge
When they decline, or with --numeric, a numeric search follows. "value" and "points" then hold decimal numbers, each point
has a "residual" (the largest amount by which a condition, or the condition for an extreme, fails there), and "bound" is a
number that no value is beyond, when one is proved. With "global" true it agrees with the value to about 10 digits:
  branch and bound with interval arithmetic  "global" is true: every part of the set was excluded or searched
  local searches from many starting points   the best value found; "global" is false
  local search                               with --start x=2,y=1: a local extreme near that point; "global" is false
The numeric search ends after --time-limit with the best point so far; "time_limit_reached" is then true.

Declined ("unsupported"), with the reason: a function whose %[2]s value depends on the sign of a symbol that --assume does
not settle, and one that neither way can decide.`, command, largest)
}

func init() {
	for _, c := range []struct {
		name, largest string
		maximize      bool
	}{{"minimize", "smallest", false}, {"maximize", "largest", true}} {
		command := newAlgebraCommand(c.name+" [expression] --vars x,y", strings.ToUpper(c.largest[:1])+c.largest[1:]+" value of a function, on its domain or under conditions",
			optimizeLongHelp(c.name, c.largest), 1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
				return optimizeOp(cmd, args[0], c.maximize, out)
			})
		command.Flags().String("vars", "", "The variables, separated by commas: x,y")
		command.Flags().StringArray("where", nil, `Condition such as "x+y <= 1" or "0 <= x <= 6" (repeatable)`)
		command.Flags().Bool("numeric", false, "Search numerically without trying the exact methods")
		command.Flags().String("start", "", "Search numerically for a local extreme near this point: x=2,y=1")
		command.Flags().Duration("time-limit", 20*time.Second, "Stop the search after this long (0: no limit)")
		acceptAssumptions(command, `They are about the other symbols, and decide signs. What the variables have to satisfy goes into --where.`,
			commandAssumptions{bound: func([]string) []string { return fieldVariables(command) }})
	}
}

var optimizeSymbol = regexp.MustCompile(`[A-Za-z_][A-Za-z_0-9]*`)

// optimizeProblem reads the function, the variables and the conditions.
func optimizeProblem(cmd *cobra.Command, expr string, maximize bool, out *algebraJSON) (*polynomial.OptimizeProblem, error) {
	if !cmd.Flags().Changed("vars") {
		return nil, badInput("name the variables: --vars x,y")
	}
	vars, err := functionVars(cmd)
	if err != nil {
		return nil, err
	}
	if err := needExpr(expr); err != nil {
		return nil, err
	}
	for _, a := range out.Assumptions {
		for _, name := range optimizeSymbol.FindAllString(a, -1) {
			if slices.Contains(vars, name) {
				return nil, badInput("--assume %q is about the variable %s: --assume is for the other symbols, and --where for the variables", a, name)
			}
		}
	}
	statements, _ := cmd.Flags().GetStringArray("where")
	texts := make([]string, len(statements))
	for i, s := range statements {
		if texts[i], err = exprArgText(cmd, s); err != nil {
			return nil, badInput("--where: %v", err)
		}
	}
	conditions, err := polynomial.ReadOptimizeConditions(texts)
	if err != nil {
		return nil, badInput("--where: %v", err)
	}
	out.Variables, out.optimizeJSON = vars, &optimizeJSON{Where: make([]string, len(conditions))}
	for i, c := range conditions {
		if err := needExpr(c.Left, c.Right); err != nil {
			return nil, badInput("--where: %v", err)
		}
		out.Where[i] = c.String()
		given := len(out.listsCalculated)
		sides, err := calculateLists([]string{c.Left, c.Right}, out) // list_args.go
		if err != nil {
			return nil, err
		}
		if err := listsNeedNothingOf(strings.Join(vars, ","), out, given); err != nil {
			return nil, err
		}
		conditions[i].Left, conditions[i].Right = sides[0], sides[1]
	}
	return &polynomial.OptimizeProblem{Expr: expr, Variables: vars, Where: conditions, Maximize: maximize}, nil
}

func optimizeOp(cmd *cobra.Command, expr string, maximize bool, out *algebraJSON) error {
	problem, err := optimizeProblem(cmd, expr, maximize, out)
	if err != nil {
		return err
	}
	limit, _ := cmd.Flags().GetDuration("time-limit")
	if limit < 0 {
		return badInput("--time-limit is negative")
	}
	options := polynomial.NumericOptimizeOptions{Limit: limit}
	numeric, _ := cmd.Flags().GetBool("numeric")
	if cmd.Flags().Changed("start") {
		numeric = true
		if options.Start, err = optimizeStart(cmd, problem.Variables); err != nil {
			return err
		}
	}
	started := time.Now()
	var why error
	if !numeric {
		// The exact methods get half of the time at most, so that the numeric search has some.
		var exact *polynomial.Optimum
		exact, why = withinTimeLimit(limit/2, func() (*polynomial.Optimum, error) { // defint.go
			return withinMemoryBound(limitMemoryBound, problem.Optimize) // limit_cli.go
		})
		if why == nil {
			reportOptimum(problem, exact, out)
			return nil
		}
		if limit > 0 {
			options.Limit = max(limit-time.Since(started), time.Millisecond)
		}
	}
	found, err := problem.OptimizeNumerically(options)
	switch {
	case err == nil:
		reportNumericOptimum(problem, found, out)
		return nil
	case why == nil:
		return err
	case errors.Is(err, polynomial.ErrOptimizeNeedsNumbers):
		return why
	}
	if err.Error() == why.Error() {
		return why
	}
	return fmt.Errorf("%w; and the numeric search: %w", why, err)
}

// optimizeStart reads --start: a real number for every variable.
func optimizeStart(cmd *cobra.Command, vars []string) ([]float64, error) {
	raw, _ := cmd.Flags().GetString("start")
	texts, err := namedStartValues(raw, "a value for every variable") // nsolve_cli.go
	if err != nil {
		return nil, err
	}
	start := make([]float64, len(vars))
	for k, name := range vars {
		text, given := texts[name]
		if !given {
			return nil, badInput("--start gives no value for %s", name)
		}
		delete(texts, name)
		program, err := f64eval.CompileStringWith(text, nil, compileElsewhere)
		if err != nil {
			return nil, badInput("--start: %s: %v", name, err)
		}
		if start[k] = program.Eval(nil); math.IsNaN(start[k]) || math.IsInf(start[k], 0) {
			return nil, badInput("--start: %s has no finite real value", name)
		}
	}
	for name := range texts {
		return nil, badInput("--start names %s, which is not in --vars", name)
	}
	return start, nil
}

func reportOptimum(problem *polynomial.OptimizeProblem, res *polynomial.Optimum, out *algebraJSON) {
	out.Method = res.Method
	if !res.Feasible {
		reportInfeasible(out)
		return
	}
	points := make([]optimumPointJSON, len(res.Points))
	for i, p := range res.Points {
		points[i] = optimumPointJSON{Point: orderedValues{problem.Variables, p.Coordinates}, OnBoundary: p.OnBoundary, Periodic: p.Periodic}
	}
	if value, ok := res.NumericValue(); ok {
		out.NumericValue = value
	}
	reportValue(problem, res.Value, points, res.AllPoints, res.Approached, res.Global, out)
}

func reportNumericOptimum(problem *polynomial.OptimizeProblem, res *polynomial.NumericOptimum, out *algebraJSON) {
	out.Method, out.numeric = res.Method, true
	if !res.Feasible {
		reportInfeasible(out)
		return
	}
	texts := func(x []float64) []string {
		if x == nil {
			return nil
		}
		s := make([]string, len(x))
		for k, v := range x {
			s[k] = float64Text(v)
		}
		return s
	}
	points := make([]optimumPointJSON, len(res.Points))
	for i, p := range res.Points {
		points[i] = optimumPointJSON{Point: orderedValues{problem.Variables, texts(p.Coordinates)}, OnBoundary: p.OnBoundary, Periodic: p.Periodic,
			Residual: json.RawMessage(float64Text(p.Residual))}
	}
	value := float64Text(res.Value)
	switch {
	case math.IsInf(res.Value, 1):
		value = "oo"
	case math.IsInf(res.Value, -1):
		value = "-oo"
	default:
		out.NumericValue = res.Value
	}
	if !math.IsInf(res.Bound, 0) && !math.IsNaN(res.Bound) {
		out.Bound = &res.Bound
	}
	out.TimeLimitReached = res.TimeOut
	reportValue(problem, value, points, res.AllPoints, texts(res.Approached), res.Global, out)
}

func reportInfeasible(out *algebraJSON) {
	feasible := false
	out.Feasible = &feasible
	out.Result, out.Text = "infeasible", "no point satisfies the conditions"
}

func reportValue(problem *polynomial.OptimizeProblem, value string, points []optimumPointJSON, all bool, approached []string, global bool, out *algebraJSON) {
	attained := len(points) > 0
	out.Value, out.Result, out.Points = value, value, points
	out.Attained, out.Global = &attained, &global
	place := func(values []string, sign string) string {
		parts := make([]string, len(values))
		for k, v := range values {
			parts[k] = problem.Variables[k] + sign + v
		}
		return strings.Join(parts, ", ")
	}
	lines := []string{value}
	if attained {
		out.AllPoints = &all
		for i, p := range points {
			at := "at " + place(p.Point.values, " = ")
			if p.Periodic != "" {
				at += ", with the period " + p.Periodic
			}
			if i == 0 && len(points) == 1 {
				lines[0] += " " + at
			} else {
				lines = append(lines, at)
			}
		}
		if !all && global {
			lines = append(lines, "there may be more places with this value")
		}
	} else {
		out.Approached = &orderedValues{problem.Variables, approached}
		lines[0] += ", not attained: approached for " + place(approached, " -> ")
	}
	if !global {
		lines = append(lines, "not proved to be the best value of all")
	}
	out.Text = strings.Join(lines, "\n")
}
