package f64eval

import (
	"fmt"
	"math"
	"strings"
)

// Elsewhere builds the evaluation of a call through another evaluator, for the functions and the
// arguments that have no kernel in this package. function is the name as it was written, and text the
// call with the symbols names as its arguments, "EllipticPi(q1,q2,q3)" or
// "Hypergeometric([q1,q2],[q3],q4)". The function it returns gets the values of names, in that order,
// all finite, and gives NaN where there is no value or it is not real.
//
// The caller supplies it (cmd does, with the evaluator behind evalf), because that evaluator is in
// package polynomial, which imports this package.
type Elsewhere func(text string, names []string) (func(values []float64) float64, error)

// elsewhereCall is the evaluation of the call name(layout) of n arguments through e, built when a value
// first needs it: most calls never do. layout is the text of the arguments, or "" for q1,q2,...,qn.
func elsewhereCall(e Elsewhere, name, layout string, n int) evaluator {
	if e == nil {
		return func([]float64) float64 { return math.NaN() }
	}
	text, names := elsewhereText(name, layout, n)
	var built func([]float64) float64
	return func(values []float64) float64 {
		if built == nil {
			var err error
			if built, err = e(text, names); err != nil {
				built = func([]float64) float64 { return math.NaN() }
			}
		}
		return built(values)
	}
}

// elsewhereText is a call as an Elsewhere reads it, with its symbols; see elsewhereCall.
func elsewhereText(name, layout string, n int) (text string, names []string) {
	names = make([]string, n)
	for i := range names {
		names[i] = fmt.Sprintf("q%d", i+1)
	}
	if layout == "" {
		layout = strings.Join(names, ",")
	}
	return name + "(" + layout + ")", names
}
