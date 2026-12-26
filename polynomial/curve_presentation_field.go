package polynomial

import (
	"fmt"
	"strings"
)

// curve_presentation_field.go (Ferratica-kxyhr): the field of a second presentation, the map
// of the integrand into it, the map back into the source tower, and the exact check that the two
// agree. The argument is in curve_presentation_plan.go.

// buildField builds K': the kept generators, shared with the source (so an open derivative stays
// open), the theta_j, then Y with the derivation its relation forces. The request context travels
// with it; TopLevelRequest does not (it belongs to the outermost request only), and neither does the
// record of how the input's radicals were read, which is about the source tower's generators: left
// unset it reads "not proved exact", so the nested-tower stage declines on this field.
func (cp *curvePresentation) buildField() string {
	src := cp.source
	nf := NewDifferentialField(src.BaseVar)
	nf.ConstField = src.ConstField
	nf.FreeParameters = src.FreeParameters
	nf.CanonicalConstantArithmetic = src.CanonicalConstantArithmetic
	nf.AdjoinDependentPrimitivesForZeroTest = src.AdjoinDependentPrimitivesForZeroTest
	nf.routeWork = src.routeWork
	nf.steps = src.steps
	nf.faithful = src.faithful
	nf.secondPresentation = true
	leftOut := map[string]bool{cp.top.Var: true}
	for _, g := range cp.dropped {
		leftOut[g.Var] = true
	}
	for _, e := range cp.exps {
		leftOut[e.Var] = true
	}
	for j, theta := range cp.thetas {
		if !cp.fresh[j] {
			delete(leftOut, theta.Var)
		}
	}
	for v, d := range src.DerivOp.VarDeriv {
		if !leftOut[v] {
			nf.DerivOp.VarDeriv[v] = d
		}
	}
	if src.DerivOp.ConstantVars != nil {
		nf.DerivOp.ConstantVars = make(map[string]bool, len(src.DerivOp.ConstantVars))
		for v, c := range src.DerivOp.ConstantVars {
			nf.DerivOp.ConstantVars[v] = c
		}
	}
	nf.Extensions = append(nf.Extensions, cp.lower...)
	for j, theta := range cp.thetas {
		nf.Extensions = append(nf.Extensions, theta)
		if cp.fresh[j] {
			nf.DerivOp.VarDeriv[theta.Var] = theta.Deriv
		}
	}
	if err := nf.AddAlgebraicExtension(cp.minimalPoly, cp.curveVar); err != nil {
		return fmt.Sprintf("the rescaled generator could not be adjoined: %v", err)
	}
	cp.field = nf

	cp.thetaImages = make([]*RationalFunc, len(cp.rows))
	for j, row := range cp.rows {
		if cp.fresh[j] {
			cp.thetaImages[j] = cp.exponentialMonomial(row)
		}
	}
	cp.curveImage = cp.scale.Mul(symbolPower(cp.top.Var, 1)).Mul(cp.exponentialMonomial(cp.shift))
	return ""
}

// exponentialMonomial is prod e_l^v_l as a fraction.
func (cp *curvePresentation) exponentialMonomial(v []int) *RationalFunc {
	out := rationalOne
	for l, e := range v {
		if e != 0 {
			out = out.Mul(symbolPower(cp.exps[l].Var, e))
		}
	}
	return out
}

// mapIntegrand writes the integrand in the symbols of the new field.
func (cp *curvePresentation) mapIntegrand(f *RationalFunc) string {
	num, zNum, okNum := cp.forward(f.Num)
	den, zDen, okDen := cp.forward(f.Den)
	if !okNum || !okDen || den.IsZero() {
		return "the integrand was not written in the subfield"
	}
	c, ok := latticeCoordinates(cp.rows, subInts(zNum, zDen))
	if !ok {
		return "the integrand was not written in the subfield"
	}
	onCurve := NewRationalFunc(num, den)
	for j, e := range c {
		onCurve = onCurve.Mul(symbolPower(cp.thetas[j].Var, e))
	}
	// Y0 = Y/s.
	cp.integrand = substituteVarInRationalFunc(onCurve, cp.curve0, symbolPower(cp.curveVar, 1).Div(cp.scale)).Simplify()
	if rationalFuncDependsOnVar(cp.integrand, cp.curve0) {
		return "the integrand was not written with the rescaled generator"
	}
	return ""
}

// integrandOnCurve returns the integrand as numerator and denominator in Y over the new field.
func (cp *curvePresentation) integrandOnCurve() (num, den *PolyOverField, err error) {
	if num, err = polyMVToPolyOverFieldByVar(cp.integrand.Num, cp.curveVar); err != nil {
		return nil, nil, err
	}
	if den, err = polyMVToPolyOverFieldByVar(cp.integrand.Den, cp.curveVar); err != nil {
		return nil, nil, err
	}
	if den.IsZero() {
		return nil, nil, fmt.Errorf("the integrand has a zero denominator on the curve")
	}
	return num, den, nil
}

// toSource is the map K' -> K: Y and the new theta_j are replaced by the elements of K they are.
func (cp *curvePresentation) toSource(r *RationalFunc) *RationalFunc {
	if r == nil {
		return nil
	}
	out := substituteVarInRationalFunc(r, cp.curveVar, cp.curveImage)
	for j, theta := range cp.thetas {
		if cp.fresh[j] {
			out = substituteVarInRationalFunc(out, theta.Var, cp.thetaImages[j])
		}
	}
	return out
}

// newSymbols lists the symbols of the new field that the source does not have.
func (cp *curvePresentation) newSymbols() []string {
	out := []string{cp.curveVar, cp.curve0}
	for j, theta := range cp.thetas {
		if cp.fresh[j] {
			out = append(out, theta.Var)
		}
	}
	return out
}

// mentionsNewSymbol reports whether r still has a symbol of the new field after toSource.
func (cp *curvePresentation) mentionsNewSymbol(r *RationalFunc) bool {
	for _, s := range cp.newSymbols() {
		if rationalFuncDependsOnVar(r, s) {
			return true
		}
	}
	return false
}

// verify checks by exact arithmetic in the source field what the file comment relies on: the image
// of the mapped integrand is the integrand, the image of Y satisfies its relation, and the two
// derivations agree on every new generator. A failure is "not proved", and the plan is dropped.
func (cp *curvePresentation) verify(f *RationalFunc) string {
	src := cp.source
	zero := func(r *RationalFunc) bool {
		return r != nil && !cp.mentionsNewSymbol(r) && (r.Simplify().IsZero() || IsZeroInField(r, src))
	}
	if !zero(cp.toSource(cp.integrand).Sub(f)) {
		return "the integrand written in the subfield was not shown equal to the integrand"
	}
	rel, err := polyOverFieldToRationalFuncMultivariate(cp.minimalPoly)
	if err != nil || !zero(cp.toSource(rel)) {
		return "the rescaled generator was not shown to satisfy its relation in the tower"
	}
	for j, theta := range cp.thetas {
		if !cp.fresh[j] {
			continue
		}
		if !zero(src.DerivOp.DerivRationalFunc(cp.thetaImages[j]).Sub(cp.toSource(theta.Deriv))) {
			return fmt.Sprintf("the derivation of the tower was not shown to agree with that of %s", theta.Var)
		}
	}
	curve := cp.toSource(symbolPower(cp.curveVar, 1))
	if !zero(src.DerivOp.DerivRationalFunc(curve).Sub(cp.toSource(cp.field.DerivOp.VarDeriv[cp.curveVar]))) {
		return "the derivation of the tower was not shown to agree with that of the rescaled generator"
	}
	return ""
}

// droppedAreElementary reports whether every generator of the source that the new field leaves out,
// or replaces, is a logarithm, an exponential or algebraic: the source is then an elementary
// extension of the new field, and a proof that no elementary integral exists over the new field
// holds over the source (file comment).
func (cp *curvePresentation) droppedAreElementary() bool {
	for _, g := range cp.dropped {
		switch g.Type {
		case ExtensionLog, ExtensionExp, ExtensionAlgebraic:
			if g.OpenDerivative {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// describe names the presentation for trace steps and reasons.
func (cp *curvePresentation) describe() string {
	var parts []string
	for j, theta := range cp.thetas {
		if cp.fresh[j] {
			parts = append(parts, fmt.Sprintf("%s = %s = exp(%s)", theta.Var, cp.thetaImages[j].String(), theta.Operand.String()))
		}
	}
	parts = append(parts, fmt.Sprintf("%s = %s", cp.curveVar, cp.toSource(symbolPower(cp.curveVar, 1)).Simplify().String()))
	over := "k"
	if len(cp.thetas) > 0 {
		names := make([]string, len(cp.thetas))
		for j, theta := range cp.thetas {
			names[j] = theta.Var
		}
		over = "k(" + strings.Join(names, ", ") + ")"
	}
	return fmt.Sprintf("the subfield %s(%s) with %s, where %s = 0", over, cp.curveVar, strings.Join(parts, " and "), cp.minimalPoly.String())
}

// beginStep opens the steps-mode record of the second presentation and returns it; nil outside steps
// mode. The steps of the inner run are nested below it and are written in the subfield's generators,
// which are defined here and nowhere else in the derivation.
func (cp *curvePresentation) beginStep(rec *stepRecorder, num, den *PolyOverField) *DerivationStep {
	if rec == nil {
		return nil
	}
	s := rec.Begin("alg.presentation", StepAlgorithm{Name: "Second presentation of the curve"})
	s.Why = "the algebraic integrator left the integrand undecided in the tower as it was built; " + cp.changes()
	if cp.barePower {
		s.Why += "; only the mixed case (Bronstein 1990) runs on the rescaled curve, because Trager's pipeline rescales such a generator by itself and has already run"
	}
	s.Justify = Justification{
		Theorem:    "the new generators are elements of the tower, and the integrand, the relation and the derivation of the subfield were checked exactly against the tower's",
		Guarantees: "an identity D(G) + sum c*D(v)/v = f certified in the subfield holds in the tower for the images",
	}
	s.Deviation = "not a box of the book: the steps nested below run in the subfield, and their result is written back in the tower's generators"
	for j, theta := range cp.thetas {
		if cp.fresh[j] {
			s.AddWork(theta.Var, cp.thetaImages[j].String()+" = exp("+theta.Operand.String()+")")
		}
	}
	s.AddWork(cp.curveVar, cp.toSource(symbolPower(cp.curveVar, 1)).Simplify().String())
	s.AddWork("relation", cp.minimalPoly.String()+" = 0")
	if f, err := polyOverFieldFracToRationalFuncMultivariate(num, den); err == nil && f != nil {
		s.AddInput("f", FieldValue{Tower: f.String()})
	}
	return s
}

// changes says in words what the presentation changes, for the trace.
func (cp *curvePresentation) changes() string {
	var parts []string
	if r, m := len(cp.rows), len(cp.exps); r < m {
		parts = append(parts, fmt.Sprintf("the integrand and the curve of %s need %d exponential(s) where the tower has %d", cp.top.Var, r, m))
	}
	if cp.flipped {
		parts = append(parts, "the top exponential is replaced by its inverse, which moves the curve's pole at zero to a regular place")
	}
	if !cp.scale.IsOne() {
		parts = append(parts, fmt.Sprintf("the generator is multiplied by %s, which makes it integral over k[%s] (Bronstein 1990, p.130)", cp.scale.String(), cp.monomial))
	}
	return strings.Join(parts, "; ")
}
