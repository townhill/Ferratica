package cmd

import (
	"errors"
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

func registerLimitCommand() {
	c := newAlgebraCommand("limit [expression] [x] [point]", "Limit of an expression",
		`The default is a two-sided limit at a finite point. Use --direction left (-) or
right (+) to approach from one side. The points oo and -oo take no direction.
An infinite limit prints as oo or -oo, and a limit that does not exist as undefined.
Roots, logarithms and powers use principal complex values, so sqrt(x) tends to
zero even from the left at zero.

JSON includes direction only when requested. For an undefined two-sided limit,
it includes left and right if both one-sided values are known.
  ferratica limit "(1+1/x)^x" x oo
  ferratica limit "abs(x)/x" x 0 --direction left
  ferratica limit "1/(x+2)" x -- -2 --direction right`,
		3, 3, runLimit)
	c.Flags().String("direction", "", "Approach a finite point from the left (-) or right (+)")
}

func runLimit(cmd *cobra.Command, args []string, out *algebraJSON) error {
	expr, variable, point := args[0], args[1], args[2]
	if err := errors.Join(needExpr(expr), needVar(variable), needLimitPoint(point)); err != nil {
		return errAlgebraInput{err}
	}
	if cmd.Flags().Changed("direction") {
		dir, _ := cmd.Flags().GetString("direction")
		switch dir {
		case "left", "-":
			out.Direction = "left"
		case "right", "+":
			out.Direction = "right"
		default:
			return badInput("--direction takes left (-) or right (+), got %q", dir)
		}
		switch strings.TrimLeft(strings.ToLower(strings.TrimSpace(point)), "+-") {
		case "oo", "inf", "infinity", "∞":
			return badInput("--direction requires a finite limit point, got %q", point)
		}
	}
	res, err := polynomial.LimitString(expr, variable, point, out.Direction)
	out.Result = limitResultText(res)
	output, _ := cmd.Flags().GetString("output")
	if err == nil && out.Direction == "" && out.Result == "undefined" && strings.EqualFold(strings.TrimSpace(output), "json") {
		// Optional detail must never change an already established two-sided result.
		_ = guardedAlgebraOp(limitSides, cmd, args, out)
	}
	return err
}

// limitSides skips the series search for optional JSON detail. Publish the pair
// only if both sides have values, including signed infinities.
func limitSides(_ *cobra.Command, args []string, out *algebraJSON) error {
	left, err := polynomial.LimitStringNoSeriesFallback(args[0], args[1], args[2], "left")
	left = limitResultText(left)
	if err != nil || left == "" || left == "undefined" {
		return err
	}
	right, err := polynomial.LimitStringNoSeriesFallback(args[0], args[1], args[2], "right")
	right = limitResultText(right)
	if err == nil && right != "" && right != "undefined" {
		out.Left, out.Right = left, right
	}
	return err
}
