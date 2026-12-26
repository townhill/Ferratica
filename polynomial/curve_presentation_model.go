package polynomial

// curve_presentation_model.go (Ferratica-kxyhr): the monomial under the curve of a second
// presentation, the orientation of a new exponential, and the multiplier that makes the curve's
// generator integral over k[theta] (Bronstein 1990, p.130). The argument is in
// curve_presentation_plan.go.

// curveCoefficients returns a_0..a_(n-1) of the monic relation Y0^n + sum a_j*Y0^j of Y0 over k(theta).
func (cp *curvePresentation) curveCoefficients(relNum *PolyMV) ([]*RationalFunc, bool) {
	q, _, ok := cp.forward(relNum)
	if !ok {
		return nil, false
	}
	rel, err := polyMVToPolyOverFieldByVar(q, cp.curve0)
	if err != nil || rel.Degree() != cp.degree {
		return nil, false
	}
	lead := rel.LeadingCoeff()
	if lead == nil || lead.IsZero() {
		return nil, false
	}
	out := make([]*RationalFunc, cp.degree)
	for j := range out {
		out[j] = coeffAtPolyOverField(rel, j).Div(lead).Simplify()
	}
	if out[0].IsZero() {
		return nil, false // Y0 would divide its relation
	}
	return out, true
}

// chooseMonomial returns the monomial the curve is to be integral over (topMonomial of the symbols
// in the relation of Y0).
func (cp *curvePresentation) chooseMonomial(coeffs []*RationalFunc) (name string, row int, exponential bool) {
	symbols := map[string]bool{}
	for _, c := range coeffs {
		addRationalFuncVariables(c, symbols)
	}
	return cp.topMonomial(symbols)
}

// topMonomial returns the highest generator of the new field among symbols that is not a constant,
// when it is a logarithm or an exponential monomial: the base variable integrateAlgebraicWrapper
// chooses for a curve whose relation has these symbols (algebraicWrapperBaseVar). The thetas stand
// above the kept generators; row is the generator's index among the thetas, or -1. name is "" when
// there is no such generator or it is of another kind (algebraic, for one), and the curve is then
// left as it is over it.
func (cp *curvePresentation) topMonomial(symbols map[string]bool) (name string, row int, exponential bool) {
	for j := len(cp.thetas) - 1; j >= 0; j-- {
		if symbols[cp.thetas[j].Var] {
			return cp.thetas[j].Var, j, true
		}
	}
	for i := len(cp.lower) - 1; i >= 0; i-- {
		g := cp.lower[i]
		if d := cp.source.DerivOp.VarDeriv[g.Var]; !symbols[g.Var] || d == nil || d.IsZero() {
			continue
		}
		switch {
		case g.OpenDerivative:
		case g.Type == ExtensionExp:
			return g.Var, -1, true
		case g.Type == ExtensionLog:
			return g.Var, -1, false
		}
		return "", -1, false
	}
	return "", -1, false
}

// minimalPower returns the least c with (n-j)*c + ord(a_j) >= 0 for every nonzero a_j: the power of
// theta by which Y0 must be multiplied for its relation to be regular where ord is taken, and no more.
func (cp *curvePresentation) minimalPower(coeffs []*RationalFunc, ord func(*RationalFunc) int) int {
	c, any := 0, false
	for j, a := range coeffs {
		if a.IsZero() {
			continue
		}
		if need := latticeCeilDiv(-ord(a), cp.degree-j); !any || need > c {
			c, any = need, true
		}
	}
	return c
}

func (cp *curvePresentation) orderAtZero(a *RationalFunc) int {
	numLo, _ := symbolDegrees(a.Num, cp.monomial)
	denLo, _ := symbolDegrees(a.Den, cp.monomial)
	return numLo - denLo
}

func (cp *curvePresentation) orderAtInfinity(a *RationalFunc) int {
	_, numHi := symbolDegrees(a.Num, cp.monomial)
	_, denHi := symbolDegrees(a.Den, cp.monomial)
	return denHi - numHi
}

// chooseOrientation reports whether the exponential theta under the curve is to be replaced by
// 1/theta. Each orientation is given the cost 2 when the constant coefficient is not a unit at its
// zero place after the minimal power, plus 1 when a power is needed; the inverse is taken only when
// it costs less. Only a theta of the lattice can be replaced: a kept exponential has other users.
func (cp *curvePresentation) chooseOrientation(coeffs []*RationalFunc) bool {
	cost := func(ord func(*RationalFunc) int) int {
		c := cp.minimalPower(coeffs, ord)
		total := 0
		if cp.degree*c+ord(coeffs[0]) != 0 {
			total += 2
		}
		if c != 0 {
			total++
		}
		return total
	}
	return cost(cp.orderAtInfinity) < cost(cp.orderAtZero)
}

// integralScale returns s = theta^c * a(theta) (file comment): c the minimal power at theta = 0 for an
// exponential and 0 for a logarithm, a the monic least common multiple of the denominators that are
// left. Y = s*Y0 is then integral over k[theta] (Bronstein 1990, p.130). normalPlace reports that
// a != 1: the tower's generator has a pole at a normal place of theta.
func (cp *curvePresentation) integralScale(coeffs []*RationalFunc, exponential bool) (scale *RationalFunc, normalPlace, ok bool) {
	power := 0
	if exponential {
		power = cp.minimalPower(coeffs, cp.orderAtZero)
	}
	var common *PolyOverField
	for j, a := range coeffs {
		if a.IsZero() {
			continue
		}
		regular := a.Mul(symbolPower(cp.monomial, (cp.degree-j)*power)).Simplify()
		den, err := polyMVToPolyOverFieldByVar(regular.Den, cp.monomial)
		if err != nil {
			return nil, false, false
		}
		if den.Degree() < 1 {
			continue
		}
		if den, err = den.DivByCoeff(den.LeadingCoeff()); err != nil {
			return nil, false, false
		}
		if common == nil {
			common = den
			continue
		}
		if common, err = PolyLCM(common, den); err != nil {
			return nil, false, false
		}
	}
	scale = symbolPower(cp.monomial, power)
	if common != nil {
		monic, err := common.DivByCoeff(common.LeadingCoeff())
		if err != nil {
			return nil, false, false
		}
		a, err := polyOverFieldToRationalFuncMultivariate(monic)
		if err != nil {
			return nil, false, false
		}
		scale = scale.Mul(a)
	}
	return scale.Simplify(), common != nil, true
}
