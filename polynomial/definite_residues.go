package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// DefiniteMethodResidues: the integral over the real line of a rational function times sines and cosines, by
// the residues of its exponential terms.
const DefiniteMethodResidues DefiniteIntegralMethod = "residues"

// Integrals over the real line of
//
//	f(x) = sum of R_k(x)*exp(i*a_k*x),  R_k rational, a_k real,
//
// such as cos(a*x)/(1+x^2) and sin(x)/(x*(1+x^2)), and over a half-line for an even f.
//
// f is analytic near the real line when the principal parts of the terms cancel at every real pole, which is
// verified exactly; otherwise nothing is answered (a principal value is not an integral). The path is then moved a little
// below the real axis, where every term is integrated on its own. For a_k > 0 and deg(R_k) <= -1 the arc
// above tends to 0 by Jordan's lemma, so that the term gives 2*pi*i times the sum of its residues in
// Im z >= 0; for a_k < 0 the arc below gives -2*pi*i times the sum over Im z < 0; and for a_k = 0 the
// degree must be at most -2, and either arc serves. The same conditions make the integral converge: a
// rational function of negative degree is monotone near infinity, so that Dirichlet's test applies.
//
// The poles are found in closed form: of factors of degree 1 and 2, and of degree 4 without odd powers, with
// coefficients that may hold parameters, and of polynomials over Q with such factors.

// dfComplex is a complex number with its real and imaginary part written apart.
type dfComplex struct{ re, im *dfForm }

func (v *dfEnv) cxAdd(a, b dfComplex) dfComplex {
	return dfComplex{v.add(a.re, b.re), v.add(a.im, b.im)}
}

func (v *dfEnv) cxSub(a, b dfComplex) dfComplex {
	return dfComplex{v.sub(a.re, b.re), v.sub(a.im, b.im)}
}

func (v *dfEnv) cxMul(a, b dfComplex) dfComplex {
	return dfComplex{v.sub(v.mul2(a.re, b.re), v.mul2(a.im, b.im)), v.add(v.mul2(a.re, b.im), v.mul2(a.im, b.re))}
}

func (v *dfEnv) cxInv(a dfComplex) dfComplex {
	if a.im.isZero() {
		return dfComplex{v.inv(a.re), dfZeroForm}
	}
	if a.re.isZero() {
		return dfComplex{dfZeroForm, v.neg(v.inv(a.im))}
	}
	norm := v.inv(v.add(v.powInt(a.re, 2), v.powInt(a.im, 2)))
	return dfComplex{v.mul2(a.re, norm), v.neg(v.mul2(a.im, norm))}
}

func cxReal(u *dfForm) dfComplex { return dfComplex{u, dfZeroForm} }

// dfWave is polynomial*exp(i*rate*x)/denominator, where all waves of an integrand share the denominator.
type dfWave struct {
	rate *dfForm
	p    []dfComplex // the numerator, lowest power first
}

type dfPole struct {
	at    dfComplex
	order int
}

const (
	dfWaveMaxTerms  = 64
	dfWaveMaxDegree = 24
)

// definiteByResidues is the integral over (-oo, oo), (0, oo) or (-oo, 0) by residues. ok is false when the integrand
// is not of the kind above, is rational, or has no pole off the real line.
func definiteByResidues(parsed ast.Expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, bool) {
	low, high := isInfiniteBound(lower), isInfiniteBound(upper)
	if !low && !high || low && !negativeInfinity(lower) || high && negativeInfinity(upper) ||
		!low && !isZeroBound(lower) || !high && !isZeroBound(upper) {
		return nil, false
	}
	v := newDfEnv()
	v.knowAssumedIntegers()
	v.facts.set(append([]dfFact(nil), given...))
	v.facts.variable = variable
	var value *dfForm
	var conditions []string
	var needs []dfFact
	_, ok := dfTry(func() {
		f := v.substitute(v.fromAST(parsed), variable, dfSymbolForm(dfVariableName))
		if !low || !high {
			mirrored := v.substitute(f, dfVariableName, v.neg(dfSymbolForm(dfVariableName)))
			if !v.sub(f, mirrored).isZero() {
				v.fail("the integrand is not even")
			}
		}
		waves, denominator := v.waves(f)
		oscillating := false
		for _, w := range waves {
			oscillating = oscillating || !w.rate.isZero()
		}
		if !oscillating {
			v.fail("a rational integrand has an elementary antiderivative")
		}
		value = v.waveIntegral(waves, denominator)
		if !low || !high {
			value = v.scale(value, dfHalfRat)
		}
		needs, conditions = v.conditions()
	})
	if !ok {
		return nil, false
	}
	text := v.format(value)
	tracer.PushSection("Residues")
	tracer.AddStep("Value", "The integrand is analytic on the real line, and its terms R(x)*exp(i*a*x) are closed in the upper half-plane "+
		"for a >= 0 and in the lower one for a < 0. An integral of an even function over a half-line is half of that over the line.", text)
	tracer.PopSection()
	return &DefiniteIntegralReport{Method: DefiniteMethodResidues, Value: text, Conditions: conditions, needs: needs, Convergence: DefiniteConvergent}, true
}

func negativeInfinity(bound string) bool {
	for _, r := range bound {
		if r != ' ' {
			return r == '-'
		}
	}
	return false
}

// waves writes f as a sum of waves over a common denominator, a product of powers of polynomials.
func (v *dfEnv) waves(f *dfForm) ([]dfWave, map[string]dfFactor) {
	x := newDfAtom(dfSymbol, dfVariableName, nil)
	denominator := map[string]dfFactor{} // with positive exponents
	base := func(a *dfAtom) []*dfForm {
		p, ok := v.polynomialIn(a.base(), dfVariableName)
		if !ok || len(p) > dfWaveMaxDegree {
			v.fail("the integrand is not a rational function times sines and cosines")
		}
		for _, c := range p {
			if !v.isReal(c) {
				v.fail("a coefficient of the integrand is not real")
			}
		}
		return p
	}
	for _, t := range f.terms {
		for _, g := range t.f {
			if !g.a.hasSymbol(dfVariableName) || g.e.Sign() > 0 || g.a.kind != dfSymbol && g.a.kind != dfBase {
				continue
			}
			if !g.e.IsInt() || g.e.Cmp(big.NewRat(-8, 1)) < 0 {
				v.fail("the integrand is not a rational function times sines and cosines")
			}
			base(g.a)
			e := new(big.Rat).Neg(g.e)
			if old, ok := denominator[g.a.key]; !ok || old.e.Cmp(e) < 0 {
				denominator[g.a.key] = dfFactor{g.a, e}
			}
		}
	}
	var out []dfWave
	for _, t := range f.terms {
		term := []dfWave{{rate: dfZeroForm, p: []dfComplex{cxReal(dfOneForm)}}}
		front := dfRatForm(t.c)
		missing := map[string]int64{} // the powers of the denominator that the term lacks
		for k, g := range denominator {
			missing[k] = g.e.Num().Int64()
		}
		polynomial := func(p []*dfForm, n int64) {
			q := make([]dfComplex, len(p))
			for i, c := range p {
				q[i] = cxReal(c)
			}
			for ; n > 0; n-- {
				for i := range term {
					term[i].p = v.cxPolynomialMul(term[i].p, q)
				}
			}
		}
		for _, g := range t.f {
			switch {
			case !g.a.hasSymbol(dfVariableName):
				front = v.mul2(front, dfAtomForm(g.a, g.e))
			case g.a.kind == dfSymbol || g.a.kind == dfBase:
				if !g.e.IsInt() {
					v.fail("the integrand is not a rational function times sines and cosines")
				}
				if g.e.Sign() < 0 {
					missing[g.a.key] += g.e.Num().Int64()
					continue
				}
				polynomial(base(g.a), g.e.Num().Int64())
			case g.a.kind == dfCall && (g.a.name == "sin" || g.a.name == "cos") && g.e.IsInt() && g.e.Sign() > 0 && g.e.Cmp(big.NewRat(8, 1)) <= 0:
				rate, shift, ok := v.linearIn(g.a.args[0], dfVariableName)
				if !ok || !v.isReal(rate) || !v.isReal(shift) {
					v.fail("the argument of a sine or cosine is not linear")
				}
				for n := g.e.Num().Int64(); n > 0; n-- {
					term = v.timesCircular(term, g.a.name == "sin", rate, shift)
				}
			default:
				v.fail("the integrand is not a rational function times sines and cosines")
			}
		}
		if !v.isReal(front) {
			v.fail("a coefficient of the integrand is not real")
		}
		for k, n := range missing {
			if n > 0 {
				g := denominator[k]
				if g.a.key == x.key {
					polynomial([]*dfForm{dfZeroForm, dfOneForm}, n)
				} else {
					polynomial(base(g.a), n)
				}
			}
		}
		for _, w := range term {
			for i := range w.p {
				w.p[i] = v.cxMul(w.p[i], cxReal(front))
			}
			out = v.addWave(out, w)
		}
	}
	return out, denominator
}

func (v *dfEnv) addWave(list []dfWave, w dfWave) []dfWave {
	for i, u := range list {
		if !v.sub(u.rate, w.rate).isZero() {
			continue
		}
		sum := make([]dfComplex, max(len(u.p), len(w.p)))
		for k := range sum {
			sum[k] = cxReal(dfZeroForm)
			if k < len(u.p) {
				sum[k] = v.cxAdd(sum[k], u.p[k])
			}
			if k < len(w.p) {
				sum[k] = v.cxAdd(sum[k], w.p[k])
			}
		}
		list[i].p = sum
		return list
	}
	if len(list) >= dfWaveMaxTerms {
		v.fail("the integrand holds too many frequencies")
	}
	return append(list, w)
}

// timesCircular multiplies by sin(u) = (exp(i*u) - exp(-i*u))/(2*i) or cos(u) = (exp(i*u) + exp(-i*u))/2.
func (v *dfEnv) timesCircular(term []dfWave, sine bool, rate, shift *dfForm) []dfWave {
	c, s := v.scale(v.trig("cos", shift), dfHalfRat), v.scale(v.trig("sin", shift), dfHalfRat)
	up, down := dfComplex{c, s}, dfComplex{c, v.neg(s)} // exp(+-i*shift)/2
	if sine {
		up, down = dfComplex{s, v.neg(c)}, dfComplex{s, c} // divided by i, and by -i
	}
	var out []dfWave
	for _, w := range term {
		for _, side := range []struct {
			c    dfComplex
			rate *dfForm
		}{{up, v.add(w.rate, rate)}, {down, v.sub(w.rate, rate)}} {
			p := make([]dfComplex, len(w.p))
			for i, a := range w.p {
				p[i] = v.cxMul(a, side.c)
			}
			out = v.addWave(out, dfWave{side.rate, p})
		}
	}
	return out
}

func (v *dfEnv) cxPolynomialMul(a, b []dfComplex) []dfComplex {
	if len(a)+len(b) > 2*dfWaveMaxDegree {
		v.fail("a polynomial of the integrand has too high a degree")
	}
	out := make([]dfComplex, len(a)+len(b)-1)
	for i := range out {
		out[i] = cxReal(dfZeroForm)
	}
	for i, s := range a {
		for j, t := range b {
			out[i+j] = v.cxAdd(out[i+j], v.cxMul(s, t))
		}
	}
	return out
}

// waveIntegral is the integral over the real line.
func (v *dfEnv) waveIntegral(waves []dfWave, denominator map[string]dfFactor) *dfForm {
	lead := dfOneForm
	degree := 0
	var poles []dfPole
	var keys []string
	for k := range denominator {
		keys = append(keys, k)
	}
	sortStrings(keys)
	for _, k := range keys {
		g := denominator[k]
		p, _ := v.polynomialIn(g.a.base(), dfVariableName)
		n := int(g.e.Num().Int64())
		v.requireNonzero(p[len(p)-1])
		lead = v.mul2(lead, v.powInt(p[len(p)-1], int64(n)))
		degree += n * (len(p) - 1)
		for _, z := range v.polynomialRoots(p) {
			poles = v.addPole(poles, z, n)
		}
	}
	upper := false
	for _, z := range poles {
		upper = upper || !z.at.im.isZero()
	}
	if !upper {
		v.fail("the integrand has no pole off the real line")
	}
	signs := make([]int, len(waves))
	for i, w := range waves {
		top := len(w.p) - 1
		for top >= 0 && w.p[top].re.isZero() && w.p[top].im.isZero() {
			top--
		}
		if top < 0 {
			signs[i] = 2 // the wave vanishes
			continue
		}
		signs[i] = v.chooseSign(w.rate)
		if signs[i] == 0 && top-degree > -2 || top-degree > -1 {
			v.fail("the integral does not converge absolutely or by Dirichlet's test")
		}
	}
	total := cxReal(dfZeroForm)
	for j, z := range poles {
		principal := make([]dfComplex, z.order)
		for m := range principal {
			principal[m] = cxReal(dfZeroForm)
		}
		for i, w := range waves {
			if signs[i] == 2 {
				continue
			}
			part := v.principalPart(w, poles, j)
			for m, c := range part {
				principal[m] = v.cxAdd(principal[m], c)
			}
			side := 1
			if !z.at.im.isZero() {
				side = v.chooseSign(z.at.im)
			}
			switch {
			case side > 0 && signs[i] >= 0:
				total = v.cxAdd(total, part[0])
			case side < 0 && signs[i] < 0:
				total = v.cxSub(total, part[0])
			}
		}
		if z.at.im.isZero() {
			for _, c := range principal {
				if !c.re.isZero() || !c.im.isZero() {
					v.fail("the integrand is not bounded on the real line")
				}
			}
		}
	}
	// The integral of a real function: 2*pi*i*total is real, and is -2*pi*Im(total).
	return v.refresh(v.scale(v.mul(dfPiForm, total.im, v.inv(lead)), big.NewRat(-2, 1)))
}

func (v *dfEnv) addPole(poles []dfPole, z dfComplex, n int) []dfPole {
	for i, p := range poles {
		gap := v.cxSub(p.at, z)
		if gap.re.isZero() && gap.im.isZero() {
			poles[i].order += n
			return poles
		}
		// Two poles that may be equal for some values of the parameters are taken as different ones.
		if v.signSet(gap.re)&dfNil != 0 && v.signSet(gap.im)&dfNil != 0 {
			if gap.im.isZero() {
				v.requireNonzero(gap.re)
			} else {
				v.requireNonzero(gap.im)
			}
		}
	}
	return append(poles, dfPole{z, n})
}

// principalPart returns the coefficients of 1/(x - z), 1/(x - z)^2, ... at the pole number j of the wave
// over the monic denominator, from the power series in t = x - z of its factors.
func (v *dfEnv) principalPart(w dfWave, poles []dfPole, j int) []dfComplex {
	z, n := poles[j].at, poles[j].order
	multiply := func(a, b []dfComplex) []dfComplex { // modulo t^n
		out := make([]dfComplex, n)
		for i := range out {
			out[i] = cxReal(dfZeroForm)
			for k := 0; k <= i; k++ {
				out[i] = v.cxAdd(out[i], v.cxMul(a[k], b[i-k]))
			}
		}
		return out
	}
	constant := func(c dfComplex) []dfComplex {
		out := make([]dfComplex, n)
		for i := range out {
			out[i] = cxReal(dfZeroForm)
		}
		out[0] = c
		return out
	}
	// The numerator, by Horner's rule.
	step := constant(z)
	if n > 1 {
		step[1] = cxReal(dfOneForm)
	}
	series := constant(cxReal(dfZeroForm))
	for i := len(w.p) - 1; i >= 0; i-- {
		series = multiply(series, step)
		series[0] = v.cxAdd(series[0], w.p[i])
	}
	// exp(i*rate*(z + t))
	size := v.exp(v.neg(v.mul2(w.rate, z.im)))
	angle := v.mul2(w.rate, z.re)
	wave := constant(dfComplex{v.mul2(size, v.trig("cos", angle)), v.mul2(size, v.trig("sin", angle))})
	for i := 1; i < n; i++ {
		wave[i] = v.cxMul(wave[i-1], dfComplex{dfZeroForm, v.scale(w.rate, big.NewRat(1, int64(i)))})
	}
	series = multiply(series, wave)
	// 1/(z - q + t)^m = sum of C(-m, i)*(z - q)^(-m-i)*t^i
	for k, q := range poles {
		if k == j {
			continue
		}
		inverse := v.cxInv(v.cxSub(z, q.at))
		factor := constant(cxReal(dfOneForm))
		for i := 1; i < n; i++ {
			factor[i] = v.cxMul(factor[i-1], v.cxMul(inverse, cxReal(dfIntForm(-1))))
		}
		for i := range factor {
			factor[i] = v.cxMul(factor[i], inverse)
		}
		for m := 0; m < q.order; m++ {
			series = multiply(series, factor)
		}
	}
	out := make([]dfComplex, n)
	for i := range out {
		out[i] = series[n-1-i]
	}
	return out
}

// polynomialRoots are all complex roots of a polynomial with real coefficients, lowest power first, with
// their multiplicities.
func (v *dfEnv) polynomialRoots(p []*dfForm) []dfComplex {
	degree := len(p) - 1
	if degree == 0 {
		return nil
	}
	if p[0].isZero() {
		return append([]dfComplex{cxReal(dfZeroForm)}, v.polynomialRoots(p[1:])...)
	}
	if degree == 1 {
		return []dfComplex{cxReal(v.neg(v.div(p[0], p[1])))}
	}
	if degree == 2 {
		return v.quadraticRoots(p[2], p[1], p[0])
	}
	if degree == 4 && p[1].isZero() && p[3].isZero() {
		return v.biquadraticRoots(p[4], p[2], p[0])
	}
	rational := make([]*big.Rat, len(p))
	for i, c := range p {
		q, ok := c.rat()
		if !ok {
			v.fail("the poles of the integrand were not found in closed form")
		}
		rational[i] = q
	}
	factors, err := FactorUnivariateQ(polyOverFieldFromDescendingRationalCoeffs(dfDescending(rational), "x"))
	if err != nil {
		v.fail("a polynomial in the integrand could not be factored")
	}
	var out []dfComplex
	for _, f := range factors {
		coeffs, ok := v.rationalCoefficients(f)
		if !ok || len(coeffs) == len(p) {
			v.fail("the poles of the integrand were not found in closed form")
		}
		forms := make([]*dfForm, len(coeffs))
		for i, c := range coeffs {
			forms[i] = dfRatForm(c)
		}
		out = append(out, v.polynomialRoots(forms)...)
	}
	if len(out) != degree {
		v.fail("a polynomial in the integrand could not be factored")
	}
	return out
}

func (v *dfEnv) quadraticRoots(a, b, c *dfForm) []dfComplex {
	half := v.inv(v.scale(a, big.NewRat(2, 1)))
	centre := v.neg(v.mul2(b, half))
	disc := v.sub(v.powInt(b, 2), v.scale(v.mul2(a, c), big.NewRat(4, 1)))
	sign := 0
	switch set := v.signSet(disc); {
	case set == dfNil:
		return []dfComplex{cxReal(centre), cxReal(centre)}
	case set&dfNeg == 0:
		sign = 1
	case set&dfPos == 0:
		sign = -1
	default:
		v.fail("the sign of a discriminant is not known")
	}
	v.requireNonzero(disc)
	root := v.mul2(v.pow(v.scale(disc, big.NewRat(int64(sign), 1)), dfHalfRat), half)
	if sign > 0 {
		return []dfComplex{cxReal(v.add(centre, root)), cxReal(v.sub(centre, root))}
	}
	return []dfComplex{{centre, root}, {centre, v.neg(root)}}
}

// biquadraticRoots solves a*x^4 + b*x^2 + c = 0 by the square roots of the roots in x^2: that of u + i*w is
// sqrt((r + u)/2) + i*sqrt((r - u)/2) for w > 0 and r = abs(u + i*w).
func (v *dfEnv) biquadraticRoots(a, b, c *dfForm) []dfComplex {
	squares := v.quadraticRoots(a, b, c)
	var out []dfComplex
	if squares[0].im.isZero() {
		for _, s := range squares {
			switch v.sign(s.re) {
			case 1:
				root := v.pow(s.re, dfHalfRat)
				out = append(out, cxReal(root), cxReal(v.neg(root)))
			case -1:
				root := v.pow(v.neg(s.re), dfHalfRat)
				out = append(out, dfComplex{dfZeroForm, root}, dfComplex{dfZeroForm, v.neg(root)})
			default:
				v.fail("the poles of the integrand were not found in closed form")
			}
		}
		return out
	}
	size := v.pow(v.div(c, a), dfHalfRat)
	re := v.pow(v.scale(v.add(size, squares[0].re), dfHalfRat), dfHalfRat)
	im := v.pow(v.scale(v.sub(size, squares[0].re), dfHalfRat), dfHalfRat)
	return []dfComplex{{re, im}, {re, v.neg(im)}, {v.neg(re), im}, {v.neg(re), v.neg(im)}}
}
