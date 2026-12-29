package polynomial

import (
	"math/big"
	"strings"
	"sync"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// The values of the Bessel functions and of their zeros in the 256-bit evaluator (answer_numeric_eval.go). They are those
// of evalf's digits, from package ball, whose error bound says when the 256 bits are reached.

// besselValueFunction is the function of the digits evaluator for a lower-case name, nil for a name of another.
func besselValueFunction(name string) digitsFunction {
	if !strings.HasPrefix(name, "bessel") {
		return nil
	}
	return digitsFunctions[2][ast.FunctionKey(name, 2)]
}

// besselZeroValues keeps the zeros by their name, order and index: an integrand has the same one at every point.
var besselZeroValues = struct {
	sync.Mutex
	known map[string]bigC
}{known: map[string]bigC{}}

const maxBesselZeroValues = 4096

// besselValue is f(nu, z) to rsBigPrec bits, relative to its size, or the reason there is no value.
func besselValue(name string, f digitsFunction, nu, z bigC) (bigC, string) {
	key := ""
	if strings.HasSuffix(name, "_zero") {
		key = name
		for _, part := range []*big.Float{nu.re, nu.im, z.re, z.im} {
			key += "," + part.Text('p', 0)
		}
		besselZeroValues.Lock()
		v, seen := besselZeroValues.known[key]
		besselZeroValues.Unlock()
		if seen {
			return v, ""
		}
	}
	for _, part := range []*big.Float{nu.re, nu.im, z.re, z.im} {
		if part.IsInf() {
			return bigC{}, "an argument of a Bessel function is not finite"
		}
	}
	args := []ball.Complex{ballComplex(nu), ballComplex(z)}
	v, _, reason := ballValue(digitsWork, func(c ball.Ctx) ball.Complex { return f(c, args) })
	if reason == "" && key != "" {
		besselZeroValues.Lock()
		if len(besselZeroValues.known) >= maxBesselZeroValues {
			clear(besselZeroValues.known)
		}
		besselZeroValues.known[key] = v
		besselZeroValues.Unlock()
	}
	return v, reason
}

// ballHasBits reports a ball whose error is below 2^-bits of the larger part of the number.
func ballHasBits(v ball.Complex, bits int) bool {
	size := func(x *big.Float) int {
		if x.Sign() == 0 {
			return big.MinExp
		}
		return x.MantExp(nil)
	}
	largest := max(size(v.Re.Mid()), size(v.Im.Mid()))
	for _, part := range []ball.Real{v.Re, v.Im} {
		if part.Exact() {
			continue
		}
		lo, hi, ok := part.Ends()
		if !ok {
			return false
		}
		width := new(big.Float).Sub(hi, lo)
		if width.Sign() != 0 && width.MantExp(nil) > largest-bits+2 {
			return false
		}
	}
	return true
}
