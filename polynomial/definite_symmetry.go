package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// Definite integrals without an antiderivative of the integrand itself, for what the pieces between singular
// points (definite_improper.go) decline.

const (
	// DefiniteMethodReflection: half of the integral of f(x) + f(a + b - x), which is simpler than f.
	DefiniteMethodReflection DefiniteIntegralMethod = "reflection"
	// DefiniteMethodLogSine: the logarithm of a sine or cosine, by Clausen's function.
	DefiniteMethodLogSine DefiniteIntegralMethod = "log_sine"
)

// definiteBySymmetry tries both methods on an interval with constant finite bounds.
func definiteBySymmetry(parsed ast.Expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, bool) {
	if isInfiniteBound(lower) || isInfiniteBound(upper) {
		return nil, false
	}
	v := newDfEnv()
	v.knowAssumedIntegers()
	v.facts.set(append([]dfFact(nil), given...))
	v.facts.variable = variable
	var f *dfForm
	var r dfRange
	sign := int64(1)
	if _, ok := dfTry(func() {
		// Without a fact about the variable: log(sin(x)) is not split by a sign of its argument.
		f = v.substitute(v.fromAST(parsed), variable, dfSymbolForm(dfVariableName))
		lo, okLo := v.readForm(lower)
		hi, okHi := v.readForm(upper)
		if !okLo || !okHi || !lo.isConstant() || !hi.isConstant() || !v.isReal(lo) || !v.isReal(hi) {
			v.fail("the bounds are not real constants")
		}
		switch v.sign(v.sub(hi, lo)) {
		case 0:
			v.fail("the order of the bounds could not be decided")
		case -1:
			lo, hi, sign = hi, lo, -1
		}
		r = dfRange{lo, hi}
	}); !ok {
		return nil, false
	}
	if report, ok := v.logSineIntegral(f, r, sign); ok {
		tracer.AddStep("Clausen's function", "The integral of log(abs(2*sin(t))) is -Cl_2(2*t)/2, continuous for every real t.", report.Value)
		return report, true
	}
	return v.reflectedIntegral(f, r, sign, given, tracer)
}

// reflectedIntegral integrates (f(x) + f(a + b - x))/2 where that is simpler: f must be continuous on the closed
// interval, so that a sum in which singular points cancel is never used.
func (v *dfEnv) reflectedIntegral(f *dfForm, r dfRange, sign int64, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, bool) {
	var half *dfForm
	x := dfSymbolForm(dfVariableName)
	if _, ok := dfTry(func() {
		half = v.scale(v.add(f, v.substitute(f, dfVariableName, v.sub(v.add(r.lo, r.hi), x))), dfHalfRat)
		if !dfSimplerInVariable(half, f) {
			v.fail("the reflected integrand is not simpler")
		}
		list, blocked := v.criticalFunctions(f)
		if blocked != "" {
			v.fail(blocked)
		}
		for _, c := range list {
			if c.g.onlyVariable() && (v.isReal(c.g) && v.signSet(c.g)&dfNil == 0 || len(v.zerosOn(c.g, r)) == 0) {
				continue
			}
			v.fail("the integrand may not be continuous between the bounds")
		}
		if !v.continuousAt(f, r.lo) || !v.continuousAt(f, r.hi) {
			v.fail("the integrand may not be continuous at a bound")
		}
		if len(v.facts.assumed) > 0 {
			v.fail("the continuity of the integrand needs a condition")
		}
	}); !ok {
		return nil, false
	}
	text := v.format(v.scale(v.substitute(half, dfVariableName, dfSymbolForm(v.facts.variable)), big.NewRat(sign, 1)))
	lo, hi := v.format(r.lo), v.format(r.hi)
	tracer.PushSection("Reflection")
	defer tracer.PopSection()
	tracer.AddStep("Integrand", "The integral of f(x) is half of that of f(x) + f("+lo+" + "+hi+" - x).", text)
	report, err := definiteIntegrateWhole(text, v.facts.variable, lo, hi, given, tracer)
	if err != nil || report.Convergence != "" {
		return nil, false
	}
	return &DefiniteIntegralReport{Method: DefiniteMethodReflection, Value: report.Value, Conditions: report.Conditions, needs: report.needs}, true
}

// dfSimplerInVariable reports whether u has no power of the variable as a factor of a term, and w has one, or
// whether u is free of the variable.
func dfSimplerInVariable(u, w *dfForm) bool {
	powers := func(u *dfForm) int {
		n := 0
		for _, t := range u.terms {
			for _, f := range t.f {
				if f.a.kind == dfSymbol && f.a.name == dfVariableName {
					n++
				}
			}
		}
		return n
	}
	return !u.hasSymbol(dfVariableName) && w.hasSymbol(dfVariableName) || powers(u) == 0 && powers(w) > 0
}

// dfLogSine is c*log(abs(2*sin(rate*x + shift))) with a rate > 0.
type dfLogSine struct{ c, rate, shift *dfForm }

const dfMaxQuadrants = 400

// logSineIntegral integrates a sum of constants and of constant multiples of log(g(u)), u linear in x, where
// g is one of
//
//	an integer power of c*sin, c*cos, c*tan, c*cot, c*sec, c*csc,  1 + cos, 1 - cos, 1 + sin, 1 - sin,
//
// by the integral of log(abs(2*sin(t))) from 0 to t, which is -Cl_2(2*t)/2 for every real t (NIST Handbook 25.12.9).
// Where g is negative the principal logarithm has the imaginary part pi: the lengths of those intervals are
// added. The logarithmic singularities are integrable.
func (v *dfEnv) logSineIntegral(f *dfForm, r dfRange, sign int64) (*DefiniteIntegralReport, bool) {
	var value *dfForm
	singular := false
	_, ok := dfTry(func() {
		total := dfZeroForm
		length := v.sub(r.hi, r.lo)
		found := false
		for _, t := range f.terms {
			front := dfRatForm(t.c)
			var logarithm *dfAtom
			for _, g := range t.f {
				switch {
				case !g.a.hasSymbol(dfVariableName):
					front = v.mul2(front, dfAtomForm(g.a, g.e))
				case logarithm == nil && g.a.kind == dfCall && g.a.name == "log" && g.e.Cmp(dfOneRat) == 0:
					logarithm = g.a
				default:
					v.fail("the integrand is not a sum of logarithms of sines")
				}
			}
			if logarithm == nil {
				total = v.add(total, v.mul2(front, length))
				continue
			}
			found = true
			part, unbounded := v.logSineOf(logarithm.args[0], r)
			singular = singular || unbounded
			total = v.add(total, v.mul2(front, part))
		}
		if !found {
			v.fail("the integrand has no logarithm")
		}
		value = v.scale(total, big.NewRat(sign, 1))
		if len(v.facts.assumed) > 0 {
			v.fail("the value needs a condition")
		}
	})
	if !ok {
		return nil, false
	}
	report := &DefiniteIntegralReport{Method: DefiniteMethodLogSine, Value: v.format(value)}
	if singular {
		report.Convergence = DefiniteConvergent
	}
	return report, true
}

// logSineOf is the integral of log(g) over the range, and whether g has a zero or pole on it.
func (v *dfEnv) logSineOf(g *dfForm, r dfRange) (value *dfForm, singular bool) {
	name, u, scale, constant, exponent := "", (*dfForm)(nil), dfOneRat, dfOneRat, dfOneRat // scale*name(u)^exponent
	switch len(g.terms) {
	case 1:
		t := g.terms[0]
		if len(t.f) != 1 || t.f[0].a.kind != dfCall || !t.f[0].e.IsInt() {
			v.fail("the logarithm is not that of a sine")
		}
		name, u, scale, exponent = t.f[0].a.name, t.f[0].a.args[0], t.c, t.f[0].e
		if !dfLogSineNames[name] {
			v.fail("the logarithm is not that of a sine")
		}
	case 2: // c*(1 +- cos(u)) and c*(1 +- sin(u)) for c > 0
		a, b := g.terms[0], g.terms[1]
		if len(a.f) != 0 {
			a, b = b, a
		}
		if len(a.f) != 0 || a.c.Sign() <= 0 || len(b.f) != 1 || b.f[0].a.kind != dfCall || b.f[0].e.Cmp(dfOneRat) != 0 ||
			b.f[0].a.name != "sin" && b.f[0].a.name != "cos" || new(big.Rat).Abs(b.c).Cmp(a.c) != 0 {
			v.fail("the logarithm is not that of a sine")
		}
		name, u, constant = "1+cos", b.f[0].a.args[0], a.c
		if b.f[0].a.name == "sin" { // sin(u) = cos(u - pi/2)
			u = v.sub(u, v.scale(dfPiForm, dfHalfRat))
		}
		if b.c.Sign() < 0 { // -cos(u) = cos(u + pi)
			u = v.add(u, dfPiForm)
		}
	default:
		v.fail("the logarithm is not that of a sine")
	}
	rate, shift, ok := v.linearIn(u, dfVariableName)
	if !ok || !rate.isConstant() || !shift.isConstant() || !v.isReal(rate) || !v.isReal(shift) || v.sign(rate) == 0 {
		v.fail("the argument of a sine is not linear")
	}
	odd := exponent.Num().Bit(0) == 1
	if v.sign(rate) < 0 { // g(-u): even for cos and sec, odd for the others
		rate, shift = v.neg(rate), v.neg(shift)
		if odd && name != "cos" && name != "sec" && name != "1+cos" {
			scale = new(big.Rat).Neg(scale)
		}
	}
	quarter := v.scale(dfPiForm, dfHalfRat)
	length := v.sub(r.hi, r.lo)
	sine := func(rate, shift *dfForm) *dfForm { // the integral of log(abs(sin(rate*x + shift)))
		at := func(x *dfForm) *dfForm {
			return v.call(dfClausen2, []*dfForm{v.scale(v.add(v.mul2(rate, x), shift), big.NewRat(2, 1))})
		}
		clausen := v.div(v.scale(v.sub(at(r.lo), at(r.hi)), dfHalfRat), rate)
		return v.sub(clausen, v.mul2(v.log(dfIntForm(2)), length))
	}
	if name == "1+cos" { // c*(1 + cos(u)) = 2*c*cos(u/2)^2
		half, middle := v.scale(rate, dfHalfRat), v.add(v.scale(shift, dfHalfRat), quarter)
		value = v.add(v.scale(sine(half, middle), big.NewRat(2, 1)), v.mul2(v.logRat(new(big.Rat).Mul(constant, big.NewRat(2, 1))), length))
		_, zeros := v.quadrants(half, middle, r, "sin")
		return value, zeros
	}
	sin, cos := func() *dfForm { return sine(rate, shift) }, func() *dfForm { return sine(rate, v.add(shift, quarter)) }
	switch name {
	case "sin":
		value = sin()
	case "csc":
		value = v.neg(sin())
	case "cos":
		value = cos()
	case "sec":
		value = v.neg(cos())
	case "tan":
		value = v.sub(sin(), cos())
	case "cot":
		value = v.sub(cos(), sin())
	}
	value = v.add(v.scale(value, exponent), v.mul2(v.logRat(new(big.Rat).Abs(scale)), length))
	negative, zeros := v.quadrants(rate, shift, r, name)
	if !odd {
		negative = dfZeroForm
	}
	if scale.Sign() < 0 {
		negative = v.sub(length, negative)
	}
	return v.add(value, v.mul(dfImagUnit, dfPiForm, negative)), zeros
}

var dfLogSineNames = map[string]bool{"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true}

// quadrants returns the total length of the parts of the range where name(rate*x + shift) is negative, for a
// positive rate, and whether the function has a zero or pole on the closed range.
func (v *dfEnv) quadrants(rate, shift *dfForm, r dfRange, name string) (negative *dfForm, singular bool) {
	quarter := v.scale(dfPiForm, dfHalfRat)
	angle := func(x *dfForm) *dfForm { return v.div(v.add(v.mul2(rate, x), shift), quarter) }
	first, ok1 := v.floorOfAngle(angle(r.lo))
	last, ok2 := v.floorOfAngle(angle(r.hi))
	if !ok1 || !ok2 || new(big.Int).Sub(last, first).Cmp(big.NewInt(dfMaxQuadrants)) > 0 {
		v.fail("the quadrants of an angle could not be counted")
	}
	place := func(k *big.Int) *dfForm { // the x at which the angle is k*pi/2
		return v.div(v.sub(v.scale(quarter, new(big.Rat).SetInt(k)), shift), rate)
	}
	isNegative := map[string][4]bool{
		"sin": {false, false, true, true}, "csc": {false, false, true, true},
		"cos": {false, true, true, false}, "sec": {false, true, true, false},
		"tan": {false, true, false, true}, "cot": {false, true, false, true},
	}[name]
	critical := func(k *big.Int) bool {
		odd := k.Bit(0) == 1
		switch name {
		case "sin", "csc":
			return !odd
		case "cos", "sec":
			return odd
		}
		return true
	}
	negative = dfZeroForm
	one := big.NewInt(1)
	for k := new(big.Int).Set(first); k.Cmp(last) <= 0; k = new(big.Int).Add(k, one) {
		from, to := r.lo, r.hi
		if start := place(k); k.Cmp(first) > 0 || v.sub(start, r.lo).isZero() {
			from = start
			singular = singular || critical(k)
		}
		if k.Cmp(last) < 0 {
			to = place(new(big.Int).Add(k, one))
		}
		if isNegative[new(big.Int).Mod(k, big.NewInt(4)).Int64()] {
			negative = v.add(negative, v.sub(to, from))
		}
	}
	return negative, singular
}

// floorOfAngle is the floor of a constant that may be an integer.
func (v *dfEnv) floorOfAngle(u *dfForm) (*big.Int, bool) {
	if q, ok := u.rat(); ok {
		return new(big.Int).Div(q.Num(), q.Denom()), true
	}
	return v.floorOfConstant(u)
}
