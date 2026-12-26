package cmd

import (
	"encoding/json"
	"slices"
	"strconv"
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// ndsolveJSON holds the fields of ndsolve in algebraJSON that no other command has. "variables", "order",
// "values", "method" and "error_estimate" are fields of algebraJSON.
type ndsolveJSON struct {
	// T are the evenly spaced places of "values".
	T []float64 `json:"t,omitempty"`
	// At has an entry for each place of --at, in the order given.
	At []ndsolveAtJSON `json:"at,omitempty"`
	// Reached is the last place of the solution, and Stopped the reason when it is not the upper bound.
	Reached *float64 `json:"reached,omitempty"`
	Stopped string   `json:"stopped,omitempty"`
	// ReachedLeft and StoppedLeft are present when the solution stops above the lower bound.
	ReachedLeft *float64 `json:"reached_left,omitempty"`
	StoppedLeft string   `json:"stopped_left,omitempty"`
	// CertainTo is the last place up to which the digits of the solution are certain, and CertainFrom the
	// first one. They are present when that is not the whole solution.
	CertainTo   *float64 `json:"certain_to,omitempty"`
	CertainFrom *float64 `json:"certain_from,omitempty"`
	// Tolerance is present when the problem was solved again with a smaller one than the default.
	Tolerance *float64 `json:"tolerance,omitempty"`
}

// ndsolveAtJSON is the solution at one place. Values is null beyond the place where the solution stops.
type ndsolveAtJSON struct {
	T      float64 `json:"t"`
	Values any     `json:"values"`
	// Errors has the estimate for each of Values.
	Errors any `json:"errors,omitempty"`
}

// orderedNumbers is a JSON object of numbers or lists of numbers whose keys keep their order.
type orderedNumbers[T float64 | []float64] struct {
	keys   []string
	values []T
}

func (o orderedNumbers[T]) MarshalJSON() ([]byte, error) {
	out := []byte{'{'}
	for i, k := range o.keys {
		if i > 0 {
			out = append(out, ',')
		}
		key, err := json.Marshal(k)
		if err != nil {
			return nil, err
		}
		value, err := json.Marshal(o.values[i])
		if err != nil {
			return nil, err
		}
		out = append(append(append(out, key...), ':'), value...)
	}
	return append(out, '}'), nil
}

const (
	ndsolvePoints    = 401
	ndsolveTolerance = "1e-9"
)

func init() {
	c := newAlgebraCommand(`ndsolve ["equation"]... [y] [t] [from] [to]`, "Solve differential equations numerically",
		`Solves initial and boundary value problems, for one equation or a system, of any order:
  ferratica ndsolve "y'' + sin(y) = cos(2*t)" y t 0 50 --ic "y(0) = 0" --ic "y'(0) = 0"
  ferratica ndsolve "x' = y" "y' = -x - 2/3*(x^2-1)*y" t 0 30 --vars x,y \
    --ic "x(0) = 1" --ic "y(0) = 0" --at 1
The equations, --vars and --ic are as in dsolve, and the two bounds of the interval follow the
variable. No symbol may be left without a value.
Bounds, places and values are exact expressions (4*pi, 1/3, 1e-9). With a negative bound put the
flags first and then "--":
  ferratica ndsolve --ic "y(0) = 1" -- "y' = -y" y t -1 1

An equation need not be solved for its highest derivative: t*y' + y = t^2 is, and so are systems that are
linear in the highest derivatives of all functions together. An equation in which it is not
linear is solved for it as by solve, and declined when that has several solutions; the reason names them.

"values" has the solution at --points evenly spaced places, listed in "t", and "at" at those of --at. Both are
interpolated between the solver's own steps to the accuracy of the solution. The keys are the
functions and, for an equation of higher order, the derivatives below the highest: "y", "y'". Text
output prints the values at the places of --at, or at the upper bound.

--tolerance is the error allowed in a step, relative and absolute (1e-12 to 1e-2). "error_estimate"
is about the whole solution: the problem is solved a second time with a tenth of the tolerance, that
solution is printed, and the estimate is the largest difference between the two at any place. It is an
estimate and not a bound. For a chaotic system it grows with the time, up to the size of the solution.
"errors" in "at" has the largest difference between the conditions and that place.

Text output prints the digits that these errors leave. When there is a value without any, the problem is
solved again with the tolerance 1e-12, unless --tolerance is given, and "tolerance" says so. A value that
still has none is not printed. "certain_to" is then the last place up to which the error of every function is
below a tenth of its size ("certain_from" to the left of the conditions); "values" beyond it show the shape of
the solution, and not its values.

The conditions may be anywhere; the solution goes both ways from there. With conditions outside the
interval it starts at them, and only the interval is given back. Where it stops
before the upper bound, "reached" is the last place, "t" and "values" end there, and "stopped" says why:
  the solution grows without bound: y
  the right side has no real value beyond this place
  the derivative of y grows without bound
  y is beyond the largest float64 number
  the limit on the number of steps was reached
  no step is short enough here: the right side may jump where the solution reaches it
"reached_left" and "stopped_left" say the same of the lower bound, and are absent when it is reached. A
place of --at beyond the end has the values null.

"method" is dormand-prince-5(4), explicit, or radau-iia-5, implicit, which is taken when the problem is
stiff. "steps" counts the steps. A step ends where a condition on the variable changes, as in
piecewise(1, t < 1, 0), heaviside(t - 1), abs(t - 1) and floor(t).

Boundary values. Conditions at different places are met by shooting:
  ferratica ndsolve "y'' + y = 0" y t 0 pi/2 --ic "y(0) = 0" --ic "y(pi/2) = 1"
"method" is then "shooting with dormand-prince-5(4)", or "multiple-shooting with ..." where one piece is
too sensitive. --start is a first guess for the slope, or for each value that is open at the first
place: --start "y'=1". ONE solution is found; a nonlinear problem may have others, and the result says
nothing about them. Where none is found the problem is declined, which does not prove that there is none.
--ic and --at take @path too.`,
		1, -1, ndsolveOp)
	c.Flags().String("vars", "", "The unknown functions of a system, in order: x,y (the arguments before the variable are then all equations)")
	c.Flags().StringArray("ic", nil, `A condition such as "y(0) = 1" or "y'(0) = 0"; repeat it for each`)
	c.Flags().StringArray("at", nil, "A place to give the solution at, or several separated by commas; may be repeated")
	c.Flags().Int("points", ndsolvePoints, "Number of evenly spaced places in values")
	c.Flags().String("tolerance", ndsolveTolerance, "Error allowed in a step, relative and absolute")
	c.Flags().String("start", "", `First guess for boundary values: a slope, or "y'=1,y''=0"`)
}

func ndsolveOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	var functions []string
	if cmd.Flags().Changed("vars") {
		vars, _ := cmd.Flags().GetString("vars")
		if functions = splitVarsFlag(vars); len(functions) == 0 {
			return badInput("--vars names no function: give them as --vars x,y")
		}
		if len(args) < 4 {
			return badInput(`with --vars give the equations, the variable and the bounds: ndsolve "x' = y" "y' = -x" t 0 1 --vars x,y`)
		}
	} else {
		if len(args) != 5 {
			return badInput(`give the equation, the function, the variable and the bounds: ndsolve "y' = -y" y t 0 1 (a system takes --vars)`)
		}
		functions = []string{strings.TrimSpace(args[1])}
		args = append([]string{args[0]}, args[2:]...)
	}
	n := len(args)
	equations, variable, from, to := args[:n-3], strings.TrimSpace(args[n-3]), args[n-2], args[n-1]
	if err := needVar(append(append([]string(nil), functions...), variable)...); err != nil {
		return err
	}
	named := map[string]bool{}
	for _, name := range append(append([]string(nil), functions...), variable) {
		if named[name] {
			return badInput("the name %s is used twice among the functions and the variable", name)
		}
		named[name] = true
	}
	opts := polynomial.NDSolveOptions{Elsewhere: compileElsewhere}
	conditions, _ := cmd.Flags().GetStringArray("ic")
	opts.Start, _ = cmd.Flags().GetString("start")
	places, _ := cmd.Flags().GetStringArray("at")
	var err error
	if opts.Conditions, err = expandExprArgs(cmd, conditions); err != nil {
		return errAlgebraInput{err}
	}
	if places, err = expandExprArgs(cmd, places); err != nil {
		return errAlgebraInput{err}
	}
	for _, p := range places {
		opts.At = append(opts.At, splitTopLevelComma(p)...)
	}
	if opts.Points, _ = cmd.Flags().GetInt("points"); opts.Points < 2 || opts.Points > polynomial.NDSolveMaxPoints {
		return badInput("--points takes a number from 2 to %d", polynomial.NDSolveMaxPoints)
	}
	tolerance, _ := cmd.Flags().GetString("tolerance")
	if opts.Tolerance, err = strconv.ParseFloat(strings.TrimSpace(tolerance), 64); err != nil ||
		!(opts.Tolerance >= polynomial.NDSolveMinTolerance && opts.Tolerance <= polynomial.NDSolveMaxTolerance) {
		return badInput("--tolerance takes a number from %g to %g, got %q", polynomial.NDSolveMinTolerance, polynomial.NDSolveMaxTolerance, tolerance)
	}
	if !cmd.Flags().Changed("tolerance") {
		opts.Smaller = polynomial.NDSolveMinTolerance
	}
	res, err := polynomial.NDSolveStrings(equations, functions, variable, from, to, opts)
	if err != nil {
		return numericOpError(err)
	}
	estimate, err := json.Marshal(orderedNumbers[float64]{res.Names, res.ErrorEstimate})
	if err != nil {
		return err
	}
	out.Variables, out.Order, out.Method, out.Steps = res.Functions, &res.Order, res.Method, res.Steps
	out.Values = orderedNumbers[[]float64]{res.Names, res.Values}
	out.numericJSON = &numericJSON{ErrorEstimate: estimate}
	extra := &ndsolveJSON{T: res.Times, Reached: &res.Reached, Stopped: res.Stopped, StoppedLeft: res.StoppedLeft}
	if res.StoppedLeft != "" {
		extra.ReachedLeft = &res.ReachedLeft
	}
	if res.CertainTo < res.Reached {
		extra.CertainTo = &res.CertainTo
	}
	if res.CertainFrom > res.ReachedLeft {
		extra.CertainFrom = &res.CertainFrom
	}
	if res.Tolerance != opts.Tolerance {
		extra.Tolerance = &res.Tolerance
	}
	out.ndsolveJSON = extra
	shown := res.At
	if len(shown) == 0 {
		shown = []polynomial.NDSolvePoint{res.Last}
	}
	var lines, notes []string
	for _, p := range shown {
		entry, parts := ndsolveAtJSON{T: p.Time}, make([]string, len(res.Names))
		for i, name := range res.Names {
			if parts[i] = name + "(" + float64Text(p.Time) + ")"; p.Values == nil {
				parts[i] += " = none"
			} else if digits := p.Digits(i); digits > 0 {
				parts[i] += " = " + strconv.FormatFloat(p.Values[i], 'g', digits, 64)
			} else {
				parts[i] += ": no digit is certain"
				notes = append(notes, ndsolveUncertain(res, variable, p, i))
			}
		}
		if p.Values != nil {
			entry.Values, entry.Errors = orderedNumbers[float64]{res.Names, p.Values}, orderedNumbers[float64]{res.Names, p.Errors}
		}
		if len(res.At) > 0 {
			extra.At = append(extra.At, entry)
		}
		lines = append(lines, strings.Join(parts, ", "))
	}
	out.Result = "[" + strings.Join(lines, ", ") + "]"
	lines = append(lines, slices.Compact(notes)...)
	if res.StoppedLeft != "" {
		lines = append(lines, "stopped at "+variable+" = "+float64Text(res.ReachedLeft)+": "+res.StoppedLeft)
	}
	if res.Stopped != "" {
		lines = append(lines, "stopped at "+variable+" = "+float64Text(res.Reached)+": "+res.Stopped)
	}
	out.Text = strings.Join(lines, "\n")
	return nil
}

// ndsolveUncertain says why component i has no certain digit at p: the place is beyond those where the solution is
// known, or the value is smaller than its error.
func ndsolveUncertain(res *polynomial.NDSolveResult, variable string, p polynomial.NDSolvePoint, i int) string {
	if p.Time > res.CertainTo {
		return "the solution is certain up to " + variable + " = " + ndsolvePlace(res.CertainTo)
	}
	if p.Time < res.CertainFrom {
		return "the solution is certain down to " + variable + " = " + ndsolvePlace(res.CertainFrom)
	}
	return res.Names[i] + "(" + float64Text(p.Time) + ") is smaller than its error, " + strconv.FormatFloat(p.Errors[i], 'g', 1, 64)
}

// ndsolvePlace is a place found by samples, for which a few digits do.
func ndsolvePlace(t float64) string { return strconv.FormatFloat(t, 'g', 4, 64) }
