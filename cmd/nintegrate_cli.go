package cmd

import (
	"context"
	"encoding/json"
	"errors"
	"math"
	"strconv"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

func init() {
	c := newAlgebraCommand("nintegrate [expression] [x] [a] [b] [y] [c] [d] ...", "Integrate numerically in one or several variables",
		`The value of the definite integral of the expression for x from a to b, as a float64 number,
for an integral that integrate cannot do in closed form. nint is another name for the command.
  ferratica nintegrate "exp(-x^2)*cos(x^3)" x 0 "pi^(1/3)"
  ferratica nint "sin(x)/x" x 0 1
  ferratica nintegrate "exp(x)" x -- -1 1
  ferratica nintegrate "exp(-x^2)" x -- -oo oo
More variables with their bounds give a multiple integral, the innermost first, as for multint. The
bounds of a variable may use the variables after it:
  ferratica nintegrate "exp(sin(x*y))" x 0 pi y 0 pi
  ferratica nintegrate "3*x^2+y^3" y 0 x x 0 1
The bounds are expressions with a finite real value (0, pi/2, pi^(1/3)), or infinite (oo, -oo); a
negative bound goes after "--". The expression may contain no symbol but the variables.

"value" is the number and "result" the same number as text. "method" is
"adaptive-gauss-kronrod-7-15" in one variable between finite bounds,
"transformed-adaptive-gauss-kronrod-10-21" in one variable with an infinite bound, and
"iterated-adaptive-gauss-kronrod-10-21" in several variables. "error_estimate" is the method's estimate of the absolute error
of the value, and "evaluations" counts the evaluations of the integrand.

Method in one variable between finite bounds. Each panel is integrated by the 15-point Kronrod rule, and the difference from the
embedded 7-point Gauss rule is the panel's error estimate (never less than 50 rounding units of
the panel's integral of |f|). The panel with the largest estimate is halved until the estimates
add up to at most 1e-12 times the integral of |f|. "error_estimate" is that sum. It is an
estimate from the samples taken, not a bound: for a smooth integrand it is far above the true
error, and a feature narrower than the spacing of the samples that every sample misses is not
seen. The value is printed with the digits the estimate supports, and never more than a
float64 carries.

Arithmetic: float64. The integrand is evaluated in 256-bit complex arithmetic, with the functions
of 'compile' (special functions included) and evalf's principal branches, and each value is
rounded to float64; the sums are float64 sums.

The rule does not evaluate the integrand at the ends of a panel, so a bound where the integrand
has no value but the integral exists (sin(x)/x at 0, log(x) at 0, 1/sqrt(x) at 0) is integrated.
Declined with status "unsupported" and the reason, never answered with a number: a sample point
where the integrand has no real value (a pole that a sample hits, such as 1/x on -1..1, or a
branch where the value is complex), and an estimate that does not reach the tolerance within
200000 evaluations or before the panel with the largest estimate is 128 rounding units wide (a
pole or another non-integrable singularity that no sample hits, such as 1/x on -1..2 or tan(x)
on 0..2, or an integrand that oscillates too fast). An integrable singularity inside the
interval should be made a bound: integrate the two parts and add them.

A function by cases, piecewise(value, condition, ..., otherwise), is integrated in one variable over
each part of the interval on which one case holds, and the parts are added; "error_estimate" and
"evaluations" are the sums, and "method" names the methods of the parts, joined by " + ". So are max,
min and heaviside. When the points where the case changes are not found exactly, the halving closes in
on them. Declined: an interval on part of which no case applies.
In several variables the range of each variable is cut where the integrand jumps on that line, which may
depend on the variables further out:
  ferratica nintegrate "piecewise(1, x^2+y^2 < 1, 0)" x -- -1 1 y -1 1
A point without a value, such as x = y in heaviside(y-x), is left out. For these integrands the
work is bounded: when the tolerance is not reached, the value is given with the "error_estimate" that was
reached and "converged" is false, if the estimate is at most 1/1000 of the integral of |f|, and the
integral is declined otherwise.

Infinite bounds and several variables. Each integral is taken over (0, 1) after a change of
variable, which carries an infinite range to a finite one and makes a square root at a finite bound
smooth. The panels are halved as above, with the 21-point Kronrod and the 10-point Gauss rule. In
several variables each sample of an integral is the integral over the variables before it, and its
error estimate is added to that of the panel: "error_estimate" covers the errors of the inner
integrals. The tolerance is 1e-12 times the integral of |f| in one variable, 1e-10 in two and 1e-8
in three or more, and ten times smaller for each integral further in. The integrand is evaluated in
float64 where a bound on the rounding error shows that this is as good, and in 256-bit arithmetic
elsewhere.

There the integral is declined as well when an estimate stops decreasing (the integral diverges, or
has a singularity inside its bounds), when an integral over an infinite range does not converge
absolutely (sin(x)/x from 0 to oo), when every sample is 0, and when the tolerance is not reached
within 200000 evaluations in one variable or 100000000 in several, or within --time-limit (20s
unless given; 0 means no limit). In one variable between finite bounds there is no time limit
unless --time-limit is given.`,
		4, -1, runNIntegrate)
	c.Aliases = []string{"nint"}
	acceptAssumptions(c, `An equation such as a = 2 gives a symbol its value. Those about the variables of integration are
not used.`, commandAssumptions{
		bound: func(args []string) []string {
			var variables []string
			for i := 1; i < len(args); i += 3 {
				variables = append(variables, args[i])
			}
			return variables
		},
		inputs: func(args []string) []int {
			positions := []int{0}
			for i := 1; i+2 < len(args); i += 3 {
				positions = append(positions, i+1, i+2)
			}
			return positions
		},
	})
	c.Flags().Duration("time-limit", defaultIntegrateTimeLimit, "Stop the computation after this long and decline the integral (0: no limit; one variable between finite bounds has none unless the flag is given)")
}

func runNIntegrate(cmd *cobra.Command, args []string, out *algebraJSON) error {
	if (len(args)-1)%3 != 0 {
		return badInput("each variable needs two bounds: nintegrate EXPR x a b y c d")
	}
	problems := []error{needExpr(args[0])}
	var ranges []polynomial.IntegrationRange
	finite := true
	for i := 1; i < len(args); i += 3 {
		problems = append(problems, needVar(args[i]))
		for _, bound := range args[i+1 : i+3] {
			if polynomial.NIntegrateInfiniteBound(bound) {
				finite = false
			} else {
				problems = append(problems, needExpr(bound))
			}
		}
		ranges = append(ranges, polynomial.IntegrationRange{Variable: args[i], Lower: args[i+1], Upper: args[i+2]})
	}
	if err := errors.Join(problems...); err != nil {
		return errAlgebraInput{err}
	}
	limit, _ := cmd.Flags().GetDuration("time-limit")
	if len(ranges) == 1 && finite && !cmd.Flags().Changed("time-limit") {
		limit = 0
	}
	// The cancellation ends the computation that withinTimeLimit leaves behind when it stops waiting.
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	res, err := withinTimeLimit(limit, func() (*polynomial.NIntegrateResult, error) {
		return polynomial.NIntegrateRanges(ctx, args[0], ranges)
	})
	if err != nil {
		return numericOpError(err)
	}
	out.Result = numericValueText(res.Value, res.ErrorEstimate)
	out.Value = json.RawMessage(out.Result)
	out.Method = res.Method
	out.numericJSON = &numericJSON{
		ErrorEstimate: json.RawMessage(errorEstimateText(res.ErrorEstimate)),
		Evaluations:   &res.Evaluations,
	}
	if res.Rough {
		out.Converged = new(bool)
	}
	return nil
}

// numericValueText prints a value with the digits its absolute error estimate supports, one guard
// digit included, and never more than the 17 a float64 carries.
func numericValueText(value, errorEstimate float64) string {
	if value == 0 || errorEstimate <= 0 {
		return float64Text(value)
	}
	digits := int(math.Ceil(math.Log10(math.Abs(value)/errorEstimate))) + 1
	if digits >= 17 {
		return float64Text(value)
	}
	if digits < 1 {
		digits = 1
	}
	return strconv.FormatFloat(value, 'g', digits, 64)
}

// errorEstimateText prints an error estimate with two significant digits, rounded up.
func errorEstimateText(e float64) string {
	if e <= 0 {
		return "0"
	}
	text := strconv.FormatFloat(e, 'e', 1, 64)
	if rounded, _ := strconv.ParseFloat(text, 64); rounded < e {
		unit := math.Pow(10, math.Floor(math.Log10(e))-1)
		text = strconv.FormatFloat(rounded+unit, 'e', 1, 64)
	}
	return text
}
