package cmd

import (
	"fmt"
	"strings"

	"ferratica/polynomial"
)

// hilbertCommandRepl is the REPL form of the `hilbert` subcommand: hilbert(expr[, t[, x]]),
// H f(x) = (1/pi) PV int f(t)/(t - x) dt for a rational f (polynomial.HilbertTransformString).
// The variables default to t and x, as fourier's default to t and w; a function that uses x as
// a parameter is answered in x1 (the first numbered name it leaves unused).
func hilbertCommandRepl(args []string, outputSyntax polynomial.OutputSyntax) (string, bool, error) {
	if len(args) < 1 || len(args) > 3 {
		return "", true, fmt.Errorf("usage: hilbert(expr[, t[, x]])")
	}
	// A transform variable left out is "": polynomial.HilbertTransformString then takes x, or
	// the first of x1, x2, ... that the function leaves unused.
	vars := []string{"t", ""}
	for k := 1; k < len(args); k++ {
		v, err := parseStandaloneVariableRepl(args[k], "hilbert")
		if err != nil {
			return "", true, err
		}
		vars[k-1] = v
	}
	res, err := polynomial.HilbertTransformString(args[0], vars[0], vars[1])
	if err != nil {
		return "", true, err
	}
	renderArgs := append([]string{args[0]}, vars[:len(args)-1]...)
	return handledAssignmentRepl("hilbert("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)
}
