package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// Series in fractional powers of h = x - point, for the command series at a branch point: sqrt(x)*exp(x) is
// x^(1/2) + x^(3/2) + ...
//
// The engine of series_taylor.go expands in u with h = u^q, u the principal root h^(1/q). A rational power g^r of a series
// g = c*u^v*(1 + ...) is c^r*u^(v*r)*(1 + ...)^r up to a factor exp(2*pi*i*k*r), k an integer that depends on the side of the point
// (Corless-Jeffrey 1996, Theorem 5, p. 31: the unwinding number). For small h > 0, u is positive and the argument of g is that of c.
// For h < 0 the argument of u is pi/q, and that of g is near arg(c) + pi*v/q. In both cases k is what brings this into
// (-pi, pi]. The power is expanded only when the factor is 1 on both sides:
//
//	sqrt(x*g(x)) = sqrt(x)*sqrt(g(x)) for g(0) > 0     k = 0 on both sides
//	sqrt(x^2 + x^3)                                    k = 1 for x < 0, so the factor is -1 there: declined
//	sqrt(-x)                                           not i*sqrt(x) for x < 0: declined
//
// When the argument is pi, or -pi, the higher terms decide on which side of the cut g is, unless g is real there: then its argument is pi.
// Symbols stand for real numbers here, as in the other series (series_real_branch.go).
//
// A logarithm of h is no series in powers of h, and is declined. At the end the series, one order longer than asked, is compared
// with the function on both sides of the point (checkSeriesText). An inverse function at a value on its cut, or that is not known
// to be off it, is accepted only when that comparison was made.

// maxSeriesRamification bounds q.
const maxSeriesRamification = 24

// errSeriesRamify asks for the powers of h^(1/(q*factor)).
type errSeriesRamify struct{ factor int }

func (e *errSeriesRamify) Error() string {
	return fmt.Sprintf("series: more roots are needed (%d)", e.factor)
}

// fractionalSeries is the series of expr through h^order in powers of h^(1/ramification). ramification is 1 when all exponents are
// integers.
func fractionalSeries(expr, variable, pointExpr, orderExpr string) (text string, ramification int, err error) {
	order, err := parseNonNegativeIntExpr(orderExpr, "series order")
	if err != nil {
		return "", 0, err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", 0, err
	}
	point, err := parseStandaloneExpr(pointExpr)
	if err != nil || containsVariable(point, variable) || laurentPointIsInfinite(point) || !analyticFunctionsOnly(parsed, variable) {
		return "", 0, errSeriesDeclined
	}
	q := 1
	for extra := 1; extra <= 3*order+8; {
		t := &tsEngine{g: newSpGens(), variable: variable, work: (order + extra) * q, ramification: q}
		at, err := spFromAST(point, t.g, true)
		if err != nil {
			return "", 0, errSeriesDeclined
		}
		t.point = t.reduce(at)
		x := &tsSeries{c: []*spPoly{t.point}, prec: tsUnbounded}
		for len(x.c) < q {
			x.c = append(x.c, spZero())
		}
		x.c = append(x.c, spConst(big.NewRat(1, 1)))
		s, err := t.eval(parsed, map[string]*tsSeries{variable: t.trim(x)})
		var ramify *errSeriesRamify
		switch {
		case errors.As(err, &ramify):
			if q *= ramify.factor; q > maxSeriesRamification {
				return "", 0, errSeriesDeclined
			}
			continue
		case errors.Is(err, errSeriesWiden):
			extra += order + 2
			continue
		case err != nil:
			return "", 0, err
		case s.prec < (order+1)*q:
			extra += order + 1 - s.prec/q
			continue
		}
		for i, c := range s.c {
			s.c[i] = t.reduce(reduceNumberRoots(c, t.g))
		}
		switch checkSeriesText(parsed, t.format(s, (order+1)*q), variable, point, order) {
		case seriesRefuted:
			return "", 0, errSeriesDeclined
		case seriesUnchecked: // the 256-bit evaluator does not have a function: erf of an imaginary number
			if t.nearCut {
				return "", 0, errSeriesDeclined
			}
		}
		ramification = 1
		for k := s.val; k <= order*q; k++ {
			if c := s.at(k); c != nil && !c.isZero() {
				denominator := int(big.NewRat(int64(k), int64(q)).Denom().Int64())
				ramification = lcmInt(ramification, denominator)
			}
		}
		return t.format(s, order*q), ramification, nil
	}
	return "", 0, errSeriesDeclined
}

// analyticFunctionsOnly reports that the functions of the variable in expr are analytic where they have no branch point or pole. abs(u) and
// floor(u) have a derivative on the real line and are not analytic, and u is not real where it has a root of a negative number in it.
func analyticFunctionsOnly(expr ast.Expr, variable string) bool {
	analytic := true
	mapExprAST(expr, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && containsVariable(n, variable) {
			switch strings.ToLower(call.Callee.Name) {
			case "exp", "log", "ln", "sqrt", "cbrt",
				"sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch",
				"arcsin", "asin", "arccos", "acos", "arctan", "atan", "arcsinh", "asinh", "arccosh", "acosh", "arctanh", "atanh",
				"erf", "erfc", "erfi":
			default:
				analytic = false
			}
		}
		return n
	})
	return analytic
}

// awayFromCut reports that the function name is analytic at the number g0.
func (t *tsEngine) awayFromCut(name string, g0 *spPoly) bool {
	switch name {
	case "erf", "erfc", "erfi":
		return true
	}
	text, _ := g0.format(t.g)
	value, known := systemValue(text, nil)
	if !known || !t.realCoefficient(g0) {
		return false
	}
	switch name {
	case "arctan", "atan", "arcsinh", "asinh":
		return true
	case "arcsin", "asin", "arccos", "acos", "arctanh", "atanh":
		return math.Abs(real(value)) < 1-1e-10
	case "arccosh", "acosh":
		return real(value) > 1+1e-10
	}
	return false
}

// rationalPower is base^r for a series in u, r a rational number that is not an integer.
func (t *tsEngine) rationalPower(base *tsSeries, r *big.Rat) (*tsSeries, error) {
	if len(base.c) == 0 {
		if base.prec != tsUnbounded {
			return nil, errSeriesWiden
		}
		return nil, errSeriesDeclined
	}
	lead := t.reduce(base.c[0])
	if err := t.nonzero(lead); err != nil {
		return nil, err
	}
	if !t.principalPower(base, r) {
		return nil, errSeriesDeclined
	}
	exponent := new(big.Rat).Mul(r, big.NewRat(int64(base.val), 1))
	if !exponent.IsInt() {
		if !exponent.Denom().IsInt64() || exponent.Denom().Int64() > maxSeriesRamification {
			return nil, errSeriesDeclined
		}
		return nil, &errSeriesRamify{int(exponent.Denom().Int64())}
	}
	if !exponent.Num().IsInt64() || absInt64(exponent.Num().Int64()) > int64(t.work)+math.MaxUint16 {
		return nil, errSeriesDeclined
	}
	// base = u^val*g, g with a constant term.
	g := &tsSeries{c: base.c, prec: base.prec}
	if base.prec != tsUnbounded {
		g.prec -= base.val
	}
	power, err := t.powerOfUnit(t.trim(g), spConst(r))
	if err != nil {
		return nil, err
	}
	shift := int(exponent.Num().Int64())
	out := &tsSeries{val: power.val + shift, c: power.c, prec: power.prec}
	if power.prec != tsUnbounded {
		out.prec += shift
	}
	return t.trim(out), nil
}

// principalPower reports that s^r is c^r*u^(v*r)*(1 + ...)^r with principal powers on both sides of the point.
func (t *tsEngine) principalPower(s *tsSeries, r *big.Rat) bool {
	lead := t.reduce(s.c[0])
	text, _ := lead.format(t.g)
	c, known := systemValue(text, nil)
	if !known {
		return s.val == 0 // a symbol: it has no value at which the function has a branch point here
	}
	argument := cmplx.Phase(c)
	if !t.realCoefficient(lead) && math.Abs(imag(c)) < 1e-12*cmplx.Abs(c) {
		return false
	}
	if t.realCoefficient(lead) {
		argument = 0
		if real(c) < 0 {
			argument = math.Pi
		}
	}
	for _, left := range []bool{false, true} {
		theta := argument
		if left {
			theta += math.Pi * float64(s.val) / float64(t.ramification)
		}
		turns := math.Ceil((theta-math.Pi)/(2*math.Pi) - 1e-9) // theta - 2*pi*turns is in (-pi, pi]
		if math.Abs(math.Remainder(theta-math.Pi, 2*math.Pi)) < 1e-9 && !t.realOnSide(s, left) {
			return false
		}
		if factor := new(big.Rat).Mul(r, big.NewRat(int64(turns), 1)); !factor.IsInt() {
			return false
		}
	}
	return true
}

// realOnSide reports that the values of s are real for small h > 0, or for small h < 0 (left).
func (t *tsEngine) realOnSide(s *tsSeries, left bool) bool {
	for i, c := range s.c {
		if c == nil || c.isZero() {
			continue
		}
		if !t.realCoefficient(c) || left && (s.val+i)%t.ramification != 0 {
			return false
		}
	}
	return true
}

// realCoefficient reports that a coefficient is real for real symbols.
func (t *tsEngine) realCoefficient(p *spPoly) bool {
	text, _ := t.reduce(p).format(t.g)
	e, err := parseStandaloneExpr(text)
	return err == nil && newSolveSigns().real(e)
}

// powerOfNumber is c^r for rational numbers c > 0 and r, as a rational number times at most one root: 2^(-1/2) is sqrt(2)/2. ok is
// false for any other c.
func (t *tsEngine) powerOfNumber(c *spPoly, r *big.Rat) (p *spPoly, ok bool, err error) {
	if len(c.terms) != 1 || c.terms[""] == nil || c.terms[""].Sign() <= 0 {
		return nil, false, nil
	}
	value := new(big.Rat).SetFrac(c.terms[""], c.den)
	if exact, rational := rationalPowerOfRational(gaussianRat{re: value, im: new(big.Rat)}, r); rational {
		return spConst(exact), true, nil
	}
	whole := new(big.Int).Div(r.Num(), r.Denom()) // rounds down
	if !whole.IsInt64() || absInt64(whole.Int64()) > maxRootIndex {
		return nil, false, nil
	}
	rest := new(big.Rat).Sub(r, new(big.Rat).SetInt(whole))
	factor := ratPower(value, int(whole.Int64()))
	text := spParen(value.RatString()) + "^(" + rest.RatString() + ")"
	if rest.Cmp(big.NewRat(1, 2)) == 0 { // sqrt(a/b) = sqrt(a*b)/b
		text = "sqrt(" + new(big.Int).Mul(value.Num(), value.Denom()).String() + ")"
		factor.Quo(factor, new(big.Rat).SetInt(value.Denom()))
	}
	root, err := t.g.intern(text, false, false)
	if err != nil {
		return nil, false, err
	}
	return spScaled(spGen(root), factor), true, nil
}
