package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
	"time"

	"ferratica/ast"
)

// Iteration z -> f(z) with decimals, and the guard of the exact iteration against numbers that grow too long.
//
// Each step is evaluated in interval arithmetic with outward rounding (ivCtx, constant_enclosure.go), so the
// value after n steps lies in the interval found, whatever the map does to rounding errors: a chaotic map
// only makes the interval wider. The precision is doubled until both ends of every interval that is printed
// round to the same decimals. A complex iterate is a pair of intervals.

const (
	iterationMaxDigits = 1000
	iterationBudget    = 20 * time.Second
	iterationMaxPrec   = 1 << 21
	// iterationMaxExponent bounds the binary exponent of an iterate. big.Float ends at 2^31, and one step
	// may take a power up to ivMaxExponent.
	iterationMaxExponent = 1 << 18
	// iterationExactDigits is the longest exact number, and iterationExactText the longest expression with
	// symbols, that an exact iteration may reach.
	iterationExactDigits = 1_500_000
	iterationExactText   = 4_000_000
	// iterationExactSeconds is the longest time foreseen for writing out one iterate with symbols.
	iterationExactSeconds = 40
	// iterationGrowthSteps are the steps after which the length of an expression with symbols is measured.
	iterationGrowthSteps = 40
)

// aroundZero reports whether a contains 0 and other numbers, all of them very small.
func (a fiv) aroundZero() bool {
	return !a.isZero() && a.lo.Sign()*a.hi.Sign() <= 0 && absUpper(a).MantExp(nil) < -4000
}

type civ struct{ re, im fiv }

func (a fiv) isZero() bool { return a.lo.Sign() == 0 && a.hi.Sign() == 0 }

// complexEval evaluates e with the variable at z. A function other than + - * / and integer powers needs a
// real argument.
func (c *ivCtx) complexEval(e ast.Expr, variable string, z civ) civ {
	zero := c.fromInt(0)
	real := func(a fiv) civ { return civ{a, zero} }
	if z.im.isZero() {
		if !holdsImaginaryUnit(e) {
			c.box = map[string]fiv{variable: z.re}
			return real(c.eval(e, nil))
		}
	}
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		// The parser makes this literal only of parts that it holds exactly; 0.74i is the product (37/50)*i.
		var parts [2]fiv
		for i, x := range []*big.Float{n.Real, n.Imag} {
			q, _ := x.Rat(nil)
			if q == nil {
				c.fail("a complex number that is not finite")
			}
			parts[i] = c.fromRat(q)
		}
		return civ{parts[0], parts[1]}
	case *ast.Symbol:
		switch n.Name {
		case variable:
			return z
		case "i", "I":
			return civ{zero, c.fromInt(1)}
		}
	case *ast.UnaryExpr:
		a := c.complexEval(n.Expr, variable, z)
		if n.Op == ast.UnaryMinus {
			return civ{c.neg(a.re), c.neg(a.im)}
		}
		return a
	case *ast.BinaryExpr:
		a := c.complexEval(n.Left, variable, z)
		if n.Op == ast.BinaryPow {
			q, ok := evalNumericRationalConstant(n.Right)
			k, small := int64(0), false
			if ok {
				k, small = c.ratIsSmallInt(q)
			}
			if small {
				return c.complexPower(a, k)
			}
			break
		}
		b := c.complexEval(n.Right, variable, z)
		switch n.Op {
		case ast.BinaryAdd:
			return civ{c.add(a.re, b.re), c.add(a.im, b.im)}
		case ast.BinarySub:
			return civ{c.sub(a.re, b.re), c.sub(a.im, b.im)}
		case ast.BinaryMul:
			return c.complexMul(a, b)
		case ast.BinaryDiv:
			return c.complexMul(a, c.complexInv(b))
		}
	}
	if containsVariable(e, variable) || holdsImaginaryUnit(e) {
		c.fail("a function of a complex number")
	}
	return real(c.eval(e, nil))
}

func holdsImaginaryUnit(e ast.Expr) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		switch n := n.(type) {
		case *ast.ComplexLiteral:
			found = true
		case *ast.Symbol:
			found = found || n.Name == "i" || n.Name == "I"
		}
		return n
	})
	return found
}

func (c *ivCtx) complexMul(a, b civ) civ {
	return civ{c.sub(c.mul(a.re, b.re), c.mul(a.im, b.im)), c.add(c.mul(a.re, b.im), c.mul(a.im, b.re))}
}

func (c *ivCtx) complexInv(a civ) civ {
	size := c.inv(c.add(c.sqr(a.re), c.sqr(a.im)))
	return civ{c.mul(a.re, size), c.neg(c.mul(a.im, size))}
}

func (c *ivCtx) complexPower(a civ, k int64) civ {
	if k < 0 {
		return c.complexInv(c.complexPower(a, -k))
	}
	out := civ{c.fromInt(1), c.fromInt(0)}
	for ; k > 0; k >>= 1 {
		if k&1 == 1 {
			out = c.complexMul(out, a)
		}
		if k > 1 {
			// (x + iy)^2 with squares, which keep the interval narrower than products do
			cross := c.mul(a.re, a.im)
			a = civ{c.sub(c.sqr(a.re), c.sqr(a.im)), c.add(cross, cross)}
		}
	}
	return out
}

// decimals prints the interval with that many significant digits; ok is false when its ends round apart.
func (a fiv) decimals(digits int) (string, bool) {
	lo, hi := a.lo.Text('g', digits), a.hi.Text('g', digits)
	if lo != hi {
		// A value that lies on the border between two decimals never separates; either is right to
		// within half a unit of the last digit then.
		width := new(big.Float).Sub(a.hi, a.lo)
		size := absUpper(a)
		if a.lo.Sign()*a.hi.Sign() <= 0 || width.Sign() > 0 && size.MantExp(nil)-width.MantExp(nil) < 4*digits+200 {
			return "", false
		}
	}
	mantissa, exponent, scientific := strings.Cut(hi, "e")
	if !scientific {
		return hi, true
	}
	power, err := strconv.Atoi(exponent)
	if err != nil {
		return "", false
	}
	return fmt.Sprintf("%s*10^(%d)", mantissa, power), true
}

func (z civ) decimals(digits int) (string, bool) {
	re, ok := z.re.decimals(digits)
	if !ok || z.im.isZero() {
		return re, ok
	}
	im, ok := z.im.decimals(digits)
	if !ok {
		return "", false
	}
	size, negative := strings.CutPrefix(im, "-")
	if size += "*i"; size == "1*i" {
		size = "i"
	}
	switch {
	case z.re.isZero() && negative:
		return "-" + size, true
	case z.re.isZero():
		return size, true
	case negative:
		return re + " - " + size, true
	}
	return re + " + " + size, true
}

var (
	errIterationSize      = errors.New("size")
	errIterationTime      = errors.New("time")
	errIterationPrecision = errors.New("precision")
)

// smallerEnd is a lower bound of |x| in a.
func smallerEnd(a fiv) *big.Float {
	if a.lo.Sign()*a.hi.Sign() <= 0 {
		return new(big.Float)
	}
	return floatMin(floatAbs(a.lo), floatAbs(a.hi))
}

// numericOrbit iterates with intervals of precision prec. all keeps every iterate, not only the last one.
func numericOrbit(f, start ast.Expr, variable string, n int, all bool, prec uint, until time.Time) (orbit []civ, err error) {
	step := 0
	defer func() {
		if r := recover(); r != nil {
			abort, ok := r.(ivAbort)
			if !ok {
				panic(r)
			}
			err = fmt.Errorf("the value after step %d was not found: %s", step, abort.why)
		}
	}()
	c := &ivCtx{p: prec}
	z := c.complexEval(start, variable, civ{c.fromInt(0), c.fromInt(0)})
	orbit = append(orbit, z)
	for step = 1; step <= n; step++ {
		if time.Now().After(until) {
			return nil, errIterationTime
		}
		c.work = 0
		z = c.complexEval(f, variable, z)
		for _, part := range []fiv{z.re, z.im} {
			size := absUpper(part)
			if size.Sign() == 0 {
				continue
			}
			switch exponent := size.MantExp(nil); {
			case exponent < -iterationMaxExponent && part.lo.Sign()*part.hi.Sign() <= 0:
				c.fail("it cannot be told from 0")
			case exponent > iterationMaxExponent && smallerEnd(part).MantExp(nil) < exponent-1:
				return nil, errIterationPrecision // the interval grew, not the value
			case exponent > iterationMaxExponent || exponent < -iterationMaxExponent:
				return nil, fmt.Errorf("%w: %d", errIterationSize, step)
			}
		}
		if all {
			orbit = append(orbit, z)
		} else {
			orbit[0] = z
		}
	}
	return orbit, nil
}

// iterateDecimals gives the iterates with digitsText significant digits.
func iterateDecimals(command, exprText, startText string, n int, variable, digitsText string, all bool) ([]string, error) {
	digits, err := parseStandalonePositiveInt(digitsText)
	if err != nil || digits > iterationMaxDigits {
		return nil, fmt.Errorf("the number of digits must be a whole number from 1 to %d, not %s", iterationMaxDigits, strings.TrimSpace(digitsText))
	}
	f, err := parseStandaloneExpr(exprText)
	if err != nil {
		return nil, err
	}
	start, err := parseStandaloneExpr(startText)
	if err != nil {
		return nil, err
	}
	for _, e := range []ast.Expr{f, start} {
		names := map[string]bool{}
		collectSymbolNames(e, names)
		for _, name := range sortedKeys(names) {
			if name != "pi" && name != "e" && name != "i" && name != "I" && (name != variable || e == start) {
				return nil, declineCommand("%s with decimals needs numbers, and %s has no value", command, name)
			}
		}
	}
	if out, ok := shortRationalOrbit(f, start, variable, n, digits, all); ok {
		return out, nil
	}
	until := time.Now().Add(iterationBudget)
	const guard = 64
	for prec := uint(4*digits + 2*guard); prec <= iterationMaxPrec; prec *= 2 {
		orbit, err := numericOrbit(f, start, variable, n, all, prec, until)
		switch {
		case errors.Is(err, errIterationTime):
			return nil, declineCommand("%d digits after %d steps were not certain within %v", digits, n, iterationBudget)
		case errors.Is(err, errIterationSize):
			return nil, declineCommand("the iterates leave the range of the numbers (step%s)", strings.TrimPrefix(err.Error(), "size:"))
		case errors.Is(err, errIterationPrecision):
			continue
		case err != nil: // such as a division by an interval that contains 0, which a narrower one may not
			if prec >= 1<<14 {
				return nil, declineCommand("%v", err)
			}
			continue
		}
		out := make([]string, len(orbit))
		certain := true
		for i, z := range orbit {
			if out[i], certain = z.decimals(digits); !certain {
				if prec >= 1<<13 && (z.re.aroundZero() || z.im.aroundZero()) {
					return nil, declineCommand("the value after %d steps cannot be told from 0", n-len(orbit)+1+i)
				}
				break
			}
		}
		if certain {
			return out, nil
		}
	}
	return nil, declineCommand("%d digits after %d steps were not certain with %d bits", digits, n, iterationMaxPrec)
}

// shortRationalOrbit rounds the exact iterates when they are rational numbers that stay short. It finds the
// values that are exactly 0, which no interval around 0 shows.
func shortRationalOrbit(f, start ast.Expr, variable string, n, digits int, all bool) ([]string, bool) {
	const maxBits, maxSteps = 20000, 10000
	z, err := sumEvalExact(start, nil)
	if err != nil || n > maxSteps {
		return nil, false
	}
	var out []string
	for step := 0; ; step++ {
		if z.Num().BitLen()+z.Denom().BitLen() > maxBits {
			return nil, false
		}
		if all || step == n {
			value := new(big.Float).SetPrec(uint(4*digits + 256)).SetRat(z)
			text, _ := fiv{value, value}.decimals(digits)
			out = append(out, text)
		}
		if step == n {
			return out, true
		}
		if z, err = sumEvalExact(f, map[string]*big.Rat{variable: z}); err != nil {
			return nil, false
		}
	}
}

// iterateExact is the exact orbit z0, f(z0), .... It declines when an iterate would grow too long.
func iterateExact(command, exprText, startText string, n int, variable string) ([]string, error) {
	f, err := parseQuadraticDynamicsExpr(exprText, variable)
	if err != nil {
		return nil, err
	}
	start, err := parseQuadraticDynamicsExpr(startText, variable)
	if err != nil {
		return nil, err
	}
	growth := iterationGrowth{command: command, steps: n}
	if z, err := sumEvalExact(start, nil); err == nil {
		out := []string{z.RatString()}
		const bitsPerDigit = 3.3219
		growth.limit, growth.unit, growth.settled = iterationExactDigits, "digits", iterationSettled
		for step := 1; step <= n; step++ {
			if z, err = sumEvalExact(f, map[string]*big.Rat{variable: z}); err != nil {
				break
			}
			if err := growth.check(step, float64(z.Num().BitLen()+z.Denom().BitLen())/bitsPerDigit); err != nil {
				return nil, err
			}
			out = append(out, "")
			if command == "orbit" || step == n {
				out[step] = z.RatString()
			}
		}
		if len(out) == n+1 {
			return out, nil
		}
		growth = iterationGrowth{command: command, steps: n}
	}
	growth.limit, growth.unit, growth.settled = iterationExactText, "characters", iterationSettled
	duration := iterationGrowth{command: command, steps: n, limit: iterationExactSeconds, unit: "seconds", settled: 0.02}
	current := normalizeStandaloneExpr(cloneExprAST(start), variable)
	out := []string{quadraticDynamicsFormatExpr(current, variable)}
	for step := 1; step <= n; step++ {
		current = iterateDynamicsAST(f, variable, current, 1)[1]
		out = append(out, "")
		// The printed form is multiplied out, so only it shows the growth. One that doubles does so early.
		if command == "orbit" || step == n || step <= iterationGrowthSteps {
			begin := time.Now()
			out[step] = quadraticDynamicsFormatExpr(current, variable)
			if err := duration.check(step, time.Since(begin).Seconds()); err != nil {
				return nil, err
			}
			if err := growth.check(step, float64(len(out[step]))); err != nil {
				return nil, err
			}
		}
	}
	return out, nil
}

// iterationSettled is the length below which an iterate says nothing about the later ones.
const iterationSettled = 5000

// iterationGrowth foresees the length of the last iterate, or the seconds it takes, from the last three.
type iterationGrowth struct {
	command      string
	steps        int
	limit        float64
	unit         string
	settled      float64
	last, before float64
}

func (g *iterationGrowth) check(step int, size float64) error {
	before, last := g.before, g.last
	g.before, g.last = last, size
	expected := size
	if before > g.settled && last > 1.2*before && size > 1.2*last {
		rate := math.Min(size/last, last/before)
		for i := step; i < g.steps && expected <= g.limit; i++ {
			expected *= rate
		}
	}
	if expected <= g.limit {
		return nil
	}
	verb := "have"
	if g.unit == "seconds" {
		verb = "take"
	}
	return declineCommand("the exact value after %d steps would %s more than %d %s; a last argument with a number of digits gives decimals: %s(f, z0, n, z, 10)", g.steps, verb, int(g.limit), g.unit, g.command)
}
