package polynomial

import (
	"math/big"
	"strings"
	"sync"

	"ferratica/internal/ball"
)

// The values of the Bessel functions and of their zeros in the 256-bit evaluator (answer_numeric_eval.go). They are those
// of evalf's digits, from package ball, whose error bound says when the 256 bits are reached.

// besselValueFunction is the function of the digits evaluator for a lower-case name, nil for a name of another.
func besselValueFunction(name string) digitsFunction {
	if !strings.HasPrefix(name, "bessel") {
		return nil
	}
	return digitsFunctions[2][name]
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
	args := []ball.Complex{
		{Re: ball.BigFloat(nu.re), Im: ball.BigFloat(nu.im)},
		{Re: ball.BigFloat(z.re), Im: ball.BigFloat(z.im)},
	}
	// A value next to a zero loses the bits that a second or a third attempt adds.
	reason := "the Bessel function was not evaluated to enough digits"
	for prec := uint(rsBigPrec + 32); prec <= 8*rsBigPrec; prec *= 2 {
		var value ball.Complex
		if stopped := ball.Catch(func() { value = f(ball.NewCtx(prec, digitsWork), args) }); stopped != nil {
			reason = stopped.Reason
			if stopped.Kind != ball.Precision {
				break
			}
			continue
		}
		if !ballHasBits(value, rsBigPrec) {
			continue
		}
		v := bigC{rsBFloat().Set(value.Re.Mid()), rsBFloat().Set(value.Im.Mid())}
		if key != "" {
			besselZeroValues.Lock()
			if len(besselZeroValues.known) >= maxBesselZeroValues {
				clear(besselZeroValues.known)
			}
			besselZeroValues.known[key] = v
			besselZeroValues.Unlock()
		}
		return v, ""
	}
	return bigC{}, reason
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
