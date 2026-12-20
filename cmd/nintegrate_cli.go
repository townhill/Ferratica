package cmd

import (
	"encoding/json"
	"errors"
	"math"
	"strconv"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

func init() {
	c := newAlgebraCommand("nintegrate [expression] [x] [a] [b]", "Integrate numerically over a finite interval",
		`The value of the definite integral of the expression for x from a to b, as a float64 number,
for an integral that integrate cannot do in closed form. nint is another name for the command.
  ferratica nintegrate "exp(-x^2)*cos(x^3)" x 0 "pi^(1/3)"
  ferratica nint "sin(x)/x" x 0 1
  ferratica nintegrate "exp(x)" x -- -1 1
The bounds are expressions with a finite real value (0, pi/2, pi^(1/3)); a negative bound goes
after "--". The expression may contain no symbol but x. Infinite bounds are declined.

"value" is the number and "result" the same number as text. "method" is
"adaptive-gauss-kronrod-7-15", "error_estimate" is the method's estimate of the absolute error
of the value, and "evaluations" counts the evaluations of the integrand.

Method. Each panel is integrated by the 15-point Kronrod rule, and the difference from the
embedded 7-point Gauss rule is the panel's error estimate (never less than 50 rounding units of
the panel's integral of |f|). The panel with the largest estimate is halved until the estimates
add up to at most 1e-12 times the integral of |f|. "error_estimate" is that sum. It is an
estimate from the samples taken, not a bound: for a smooth integrand it is far above the true
error, and a feature narrower than the spacing of the samples that every sample misses is not
seen. The value is printed with the digits the estimate supports, and never more than a
float64 carries.

Arithmetic: float64. The integrand is evaluated in the 256-bit complex arithmetic of evalf,
with evalf's functions (special functions included) and principal branches, and each value is
rounded to float64; the sums are float64 sums.

The rule does not evaluate the integrand at the ends of a panel, so a bound where the integrand
has no value but the integral exists (sin(x)/x at 0, log(x) at 0, 1/sqrt(x) at 0) is integrated.
Declined with status "unsupported" and the reason, never answered with a number: a sample point
where the integrand has no real value (a pole that a sample hits, such as 1/x on -1..1, or a
branch where the value is complex), and an estimate that does not reach the tolerance within
200000 evaluations or before the panel with the largest estimate is 128 rounding units wide (a
pole or another non-integrable singularity that no sample hits, such as 1/x on -1..2 or tan(x)
on 0..2, or an integrand that oscillates too fast). An integrable singularity inside the
interval should be made a bound: integrate the two parts and add them.`,
		4, 4, runNIntegrate)
	c.Aliases = []string{"nint"}
}

func runNIntegrate(_ *cobra.Command, args []string, out *algebraJSON) error {
	if err := errors.Join(needExpr(args[0], args[2], args[3]), needVar(args[1])); err != nil {
		return errAlgebraInput{err}
	}
	res, err := polynomial.NIntegrateString(args[0], args[1], args[2], args[3])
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
