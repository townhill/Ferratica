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

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// numericJSON holds the fields of the numeric subcommands (nsolve, nintegrate) in algebraJSON. Every
// number in it is what the method measured, printed as a JSON number with no more digits than a
// float64 carries.
type numericJSON struct {
	// Iterations counts the steps of nsolve's method; absent where the method does not count them.
	Iterations *int `json:"iterations,omitempty"`
	// Residual is the largest |f| at the roots nsolve prints.
	Residual json.RawMessage `json:"residual,omitempty"`
	// Converged is true for every result nsolve prints: a method that did not converge is declined. It is
	// false for a value of nintegrate whose error estimate did not reach the tolerance, and absent otherwise.
	Converged *bool `json:"converged,omitempty"`
	// Roots holds the roots of nsolve once more, each as {"re", "im"} in the form of evalf's values.
	Roots []evalValueJSON `json:"roots,omitempty"`
	// ErrorEstimate is nintegrate's estimate of the absolute error of its value.
	ErrorEstimate json.RawMessage `json:"error_estimate,omitempty"`
	// Evaluations counts nintegrate's evaluations of the integrand.
	Evaluations *int `json:"evaluations,omitempty"`
}

// numericOpError sorts an error of the numeric engine into an unreadable input (status "error") and
// a declined problem (status "unsupported").
func numericOpError(err error) error {
	if errors.Is(err, polynomial.ErrNumericInput) {
		return badInput("%s", strings.TrimPrefix(err.Error(), polynomial.ErrNumericInput.Error()+": "))
	}
	return err
}

// float64Text prints a float64 with the fewest digits that read back as the same number.
func float64Text(v float64) string { return strconv.FormatFloat(v, 'g', -1, 64) }

// splitTopLevelComma splits s at the commas outside parentheses.
func splitTopLevelComma(s string) []string {
	var parts []string
	depth, start := 0, 0
	for i, r := range s {
		switch r {
		case '(', '[':
			depth++
		case ')', ']':
			depth--
		case ',':
			if depth == 0 {
				parts = append(parts, s[start:i])
				start = i + 1
			}
		}
	}
	return append(parts, s[start:])
}

// nsolveRootText writes a root as nsolve's "solutions" do: a real number, or re + im*i, which the
// engine reads back as an expression.
func nsolveRootText(r polynomial.NSolveRoot) string {
	if r.Im == 0 {
		return float64Text(r.Re)
	}
	sign := " + "
	if r.Im < 0 {
		sign = " - "
	}
	return float64Text(r.Re) + sign + float64Text(math.Abs(r.Im)) + "*i"
}

func init() {
	c := newAlgebraCommand(`nsolve ["lhs = rhs"] [x]`, "Solve an equation for one unknown numerically, or a system with --vars",
		`Finds roots as float64 numbers, for an equation that solve declines or whose exact solution
is not wanted. An expression without "=" is solved as expression = 0. The equation may contain
no symbol but the unknown.
  ferratica nsolve "x^5-x-1" x --start 1        one root near a starting value
  ferratica nsolve "cos(x) = x" x --interval 0,1 one root bracketed by a sign change
  ferratica nsolve "x^5-x-1" x                   every root of a polynomial
--start and --interval take expressions with a real value (1, pi/2, -3/2).

"solutions" lists the roots as strings, as solve does: a real root such as
"1.1673039782614187", a complex one as "0.5 - 0.25*i". "roots" lists them again, each as an
object {"re": "...", "im": "..."} in the form of evalf's values, and "result" is the list as
text. "method" names the algorithm, "iterations" counts its steps, "residual" is the largest
|f| at the numbers printed, as measured, and "converged" is true for every result printed: a
method that did not establish a root is declined with status "unsupported" and the reason,
never answered with a number.

Arithmetic. The function is evaluated in 256-bit complex arithmetic, with the functions of 'compile'
and the principal branches of evalf, and each value is rounded to float64; the iteration itself
runs on float64 numbers, and a root is printed with the digits of a float64 and no more.
A point where the value is not real is treated as outside the domain.

--interval a,b (method "bisection"). The function must have opposite signs at a and b. The
interval is halved until no float64 number lies between its ends, and the end with the smaller
|f| is printed. The sign change is then checked not to be a pole or a jump: the change of f
across the final bracket must be at most a quarter of its change between two probes at
relative distance 1.5e-8 on either side. For a continuous function this locates a root to the
last digit of float64. No sign change, or no value at an end or at a midpoint: declined.

--start x0 (method "newton", or "newton-finite-difference" when the derivative had to be taken
by a central difference). Newton's iteration with the symbolic derivative, each step halved
until |f| decreases, for at most 200 iterations. The point it stops at is printed only if (1) f
is exactly zero there, or (2) f changes sign within 2^26 rounding units of it, in which case
that sign change is bisected and checked as for --interval, or (3) f does not change sign and
|f| there is below 1e-10 of |f| at relative distance 1.5e-8 on both sides (a root of even
multiplicity; this shows that f comes that close to zero, not that it reaches it). Otherwise
it is declined: an equation with no real root, such as x^2 + 1 = 0, is declined from every
real start.

Neither flag (method "polynomial-roots"): every root, real and complex, of a polynomial of
degree at most 18 with numeric coefficients, by the root isolation of evalf's sums over roots:
Durand-Kerner starting values, each polished by Newton's iteration at 256 bits. It returns
exactly as many roots as the degree, pairwise separated by at least 1e-6 of the largest
modulus, each with a residual below 2^-190 of the size of the polynomial's terms there; a
polynomial with a repeated root is declined. These are numerical checks at 256 bits, not a
proved enclosure of each root. The roots are rounded to float64, real roots first, and
"residual" is measured at the rounded numbers; "iterations" is absent.
`+nsolveSystemHelp,
		1, -1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if cmd.Flags().Changed("vars") {
				return nsolveSystemOp(cmd, args, out)
			}
			if len(args) != 2 {
				return errAlgebraInput{fmt.Errorf("usage: %s %s", rootCmd.Name(), cmd.Use)}
			}
			return runNSolve(cmd, args, out)
		})
	acceptAssumptions(c, `An equation such as a = 2 gives another symbol its value. A root that those about an unknown exclude
is left out: x^2-4 has the root 2 under x > 0. A root that is the only one looked for (--start,
--interval, --vars) and is excluded is declined.`, commandAssumptions{
		bound:  func(args []string) []string { return unknownsOf(c, args) },
		inputs: func(args []string) []int { return equationsOf(c, args) },
	})
	c.Flags().String("vars", "", "The unknowns of a system, in order: x,y (every argument is then an equation)")
	c.Flags().String("start", "", "Starting value for Newton's iteration; with --vars, one for each unknown: x=-1,y=-0.25")
	c.Flags().String("interval", "", "Interval a,b with a sign change, for bisection")
}

// nsolveSystemHelp is the part of the long help of nsolve about --vars.
const nsolveSystemHelp = `
Systems. With --vars the arguments are all equations, as many as there are unknowns, and --start
gives every unknown a starting value:
  ferratica nsolve "x^2+4*x*y+y^2 = 4" "5*x^2-4*x*y+2*y^2 = 8" --vars x,y --start "x=-1,y=-0.25"
  x = -1.3926212476455828, y = -0.3481553119113957
A starting value is an expression with a real value, such as pi/2 or 1e-9.
ONE solution is found, the one Newton's method reaches from this starting point. Other solutions
may exist, real or complex: the result says nothing about them. Other starting points may lead
to other solutions, and solve --vars lists all of them where it can.
"solutions" is a list with one object, the value of every unknown as a string, as in
solve --vars: [{"x": "-1.39...", "y": "-0.34..."}]; "variables" repeats the unknowns, "residual"
is the largest |lhs - rhs| at the numbers printed, "method", "iterations" and "converged" are as
for one equation, and there is no "roots".
Newton's method for systems takes the symbolic partial derivatives (central differences where
there are none, method "newton-finite-difference") and halves each step until the Euclidean
norm of the residuals decreases, for at most 200 iterations. The point it stops at is printed
only if every equation is exactly zero there, or if (1) the next Newton correction is below
1e-12 of the size of the point and (2) one Newton step from each neighbour, one unknown moved
by 1.5e-8 of that size, returns to within a hundredth of that distance, as it does around a
solution where the matrix of partial derivatives is invertible. Otherwise the system is
declined with status "unsupported" and the reason: no convergence, a point outside the domain, a
singular matrix of partial derivatives (also at a multiple solution), or a different number of
equations and unknowns. --interval is for one equation only.`

// exponentNumber matches a decimal number with an exponent.
var exponentNumber = regexp.MustCompile(`^\s*[+-]?(\d+\.?\d*|\.\d+)[eE][+-]?\d+\s*$`)

// namedStartValues reads a --start with names, "x=1,y=2", as an expression for each. takes says in an error
// what the flag takes.
func namedStartValues(raw, takes string) (map[string]string, error) {
	start := map[string]string{}
	for _, part := range splitTopLevelComma(raw) {
		name, value, ok := strings.Cut(part, "=")
		if name = strings.TrimSpace(name); !ok || needVar(name) != nil {
			return nil, badInput("--start takes %s, as \"x=1,y=2\", got %q", takes, raw)
		}
		if err := needExpr(value); err != nil {
			return nil, badInput("--start: %s: %v", name, err)
		}
		if _, twice := start[name]; twice {
			return nil, badInput("--start gives %s two values", name)
		}
		// A starting value in this form is the float64 nearest to it; 1E-9, which an expression reads as 1*E-9, is one too.
		if exponentNumber.MatchString(value) {
			v, err := strconv.ParseFloat(strings.TrimSpace(value), 64)
			if err != nil {
				return nil, badInput("--start: %s: %v", name, err)
			}
			value = new(big.Rat).SetFloat64(v).RatString()
		}
		start[name] = value
	}
	return start, nil
}

// nsolveSystemOp is nsolve with --vars.
func nsolveSystemOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	vars, err := systemArgs(cmd, args) // linalg_cli.go
	if err != nil {
		return err
	}
	if cmd.Flags().Changed("interval") {
		return badInput("--interval is for one equation: a system takes --start \"x=1,y=2\"")
	}
	if !cmd.Flags().Changed("start") {
		return badInput("a system needs a starting point: --start \"x=1,y=2\" with a value for every unknown")
	}
	raw, _ := cmd.Flags().GetString("start")
	start, err := namedStartValues(raw, "a value for every unknown")
	if err != nil {
		return err
	}
	res, err := polynomial.NSolveSystemStrings(args, vars, start)
	if err != nil {
		return numericOpError(err)
	}
	values, shown := make([]string, len(res.Values)), make([]string, len(res.Values))
	for j, v := range res.Values {
		values[j] = float64Text(v)
		shown[j] = res.Variables[j] + " = " + values[j]
	}
	exact := make([]string, len(res.Values)) // the float64 itself, not its shortest decimal form
	for j, v := range res.Values {
		exact[j] = new(big.Rat).SetFloat64(v).RatString()
	}
	if _, excluded := polynomial.PointUnderAssumptions(out.Assumptions, res.Variables, exact, nil, nil); excluded {
		return fmt.Errorf("the solution found, %s, is excluded by the assumptions; another starting point may lead to one that is not", strings.Join(shown, ", "))
	}
	converged := true
	out.Variables, out.Method = res.Variables, res.Method
	out.Solutions = []orderedValues{{keys: res.Variables, values: values}}
	out.Result, out.Text = matrixText([][]string{values}), strings.Join(shown, ", ")
	out.numericJSON = &numericJSON{Residual: json.RawMessage(float64Text(res.Residual)), Converged: &converged, Iterations: &res.Iterations}
	return nil
}

func runNSolve(cmd *cobra.Command, args []string, out *algebraJSON) error {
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
	var opts polynomial.NSolveOptions
	if opts.HasStart = cmd.Flags().Changed("start"); opts.HasStart {
		opts.Start, _ = cmd.Flags().GetString("start")
		if err := needExpr(opts.Start); err != nil {
			return badInput("--start: %v", err)
		}
	}
	if opts.HasInterval = cmd.Flags().Changed("interval"); opts.HasInterval {
		raw, _ := cmd.Flags().GetString("interval")
		ends := splitTopLevelComma(raw)
		if len(ends) != 2 {
			return badInput("--interval takes two ends separated by a comma, such as 1,2, got %q", raw)
		}
		if err := needExpr(ends...); err != nil {
			return badInput("--interval: %v", err)
		}
		opts.IntervalLo, opts.IntervalHi = ends[0], ends[1]
	}
	res, err := polynomial.NSolveString(args[0], args[1], opts)
	if err != nil {
		return numericOpError(err)
	}
	if len(out.Assumptions) > 0 && len(res.Roots) > 0 {
		first := nsolveRootText(res.Roots[0])
		if res.Assume(args[1], out.Assumptions); len(res.Roots) == 0 && (opts.HasStart || opts.HasInterval) {
			return fmt.Errorf("the root found, %s, is excluded by the assumptions; another start or interval may lead to one that is not", first)
		}
	}
	if math.IsNaN(res.Residual) || math.IsInf(res.Residual, 0) {
		return fmt.Errorf("the residual at the root found is not finite")
	}
	solutions := make([]string, len(res.Roots))
	roots := make([]evalValueJSON, len(res.Roots))
	for i, r := range res.Roots {
		solutions[i] = nsolveRootText(r)
		roots[i] = evalValueJSON{Re: float64Text(r.Re), Im: float64Text(r.Im)}
	}
	converged := true
	out.Solutions = solutions
	out.Result = "[" + strings.Join(solutions, ", ") + "]"
	out.Method = res.Method
	out.numericJSON = &numericJSON{Residual: json.RawMessage(float64Text(res.Residual)), Converged: &converged, Roots: roots}
	if res.Iterations >= 0 {
		out.Iterations = &res.Iterations
	}
	return nil
}
