package polynomial

import "fmt"

// This file adds exact verification support for Rothstein–Trager log parts whose
// residue polynomial (CoeffPoly) has degree 2 in the auxiliary variable z.
//
// Verification needs D( Σ_{s(α)=0} α·log(v(x,α)) ) = Σ_{s(α)=0} α·D(v(x,α))/v(x,α).
//
// For quadratic s, we avoid explicit root extraction (which would require √ and i)
// by working in the quadratic extension K(z)/(s) and taking the trace via
// conjugation: Tr(u) = u + ū. This yields an element of the base field K.

type quadRel struct {
	zVar string

	// Relation: z² = r1·z + r0  in the quotient field.
	r1 *RationalFunc
	r0 *RationalFunc
}

type quadElem struct {
	// a + b·z
	a *RationalFunc
	b *RationalFunc
}

func quadZero() quadElem { return quadElem{a: rationalZero, b: rationalZero} }
func quadOne() quadElem  { return quadElem{a: rationalOne, b: rationalZero} }
func quadZ() quadElem    { return quadElem{a: rationalZero, b: rationalOne} }

func (e quadElem) isZero() bool {
	return (e.a == nil || e.a.IsZero()) && (e.b == nil || e.b.IsZero())
}

func (e quadElem) add(f quadElem) quadElem {
	a := rfOrZero(e.a).Add(rfOrZero(f.a))
	b := rfOrZero(e.b).Add(rfOrZero(f.b))
	return quadElem{a: a, b: b}
}

func (e quadElem) mul(f quadElem, rel quadRel) quadElem {
	// (a + b z)(c + d z) = ac + (ad+bc)z + bd z²
	// Reduce z² using z² = r1 z + r0.
	a := rfOrZero(e.a)
	b := rfOrZero(e.b)
	c := rfOrZero(f.a)
	d := rfOrZero(f.b)

	ac := a.Mul(c)
	ad := a.Mul(d)
	bc := b.Mul(c)
	bd := b.Mul(d)

	constPart := ac.Add(bd.Mul(rfOrZero(rel.r0)))
	zPart := ad.Add(bc).Add(bd.Mul(rfOrZero(rel.r1)))
	return quadElem{a: constPart, b: zPart}
}

func (e quadElem) scale(s *RationalFunc) quadElem {
	if s == nil || s.IsOne() {
		return e
	}
	return quadElem{a: rfOrZero(e.a).Mul(s), b: rfOrZero(e.b).Mul(s)}
}

// conj applies the quadratic conjugation: z ↦ (sumRoots - z).
// For relation z² = r1 z + r0, the roots satisfy α+β = r1, so conj(z)=r1 - z.
func (e quadElem) conj(rel quadRel) quadElem {
	// conj(a + b z) = a + b(r1 - z) = (a + b r1) - b z
	b := rfOrZero(e.b)
	return quadElem{
		a: rfOrZero(e.a).Add(b.Mul(rfOrZero(rel.r1))),
		b: b.Neg(),
	}
}

func (e quadElem) inv(rel quadRel) (quadElem, error) {
	if e.isZero() {
		return quadElem{}, fmt.Errorf("quadratic element inverse of zero")
	}
	conj := e.conj(rel)
	norm := e.mul(conj, rel)
	// Norm must land in base field: z-part should cancel.
	if norm.b != nil && !norm.b.IsZero() {
		return quadElem{}, fmt.Errorf("quadratic norm had non-zero z part: %s", norm.b)
	}
	if norm.a == nil || norm.a.IsZero() {
		return quadElem{}, fmt.Errorf("quadratic norm is zero")
	}
	return conj.scale(norm.a.Inv()), nil
}

type quadPoly struct {
	Var    string
	coeffs map[int]quadElem // exp -> coeff
}

func newQuadPoly(varName string) *quadPoly {
	return &quadPoly{Var: varName, coeffs: make(map[int]quadElem)}
}

// resolveQuadPolyVar chooses the polynomial variable name for operations that combine two
// quadPolys. This mirrors PolyOverField's behaviour: constants (Var="") are compatible
// with any variable and adopt the other operand's variable.
func resolveQuadPolyVar(p, q *quadPoly) string {
	if p == nil || p.Var == "" {
		if q != nil {
			return q.Var
		}
		return ""
	}
	if q == nil || q.Var == "" || q.Var == p.Var {
		return p.Var
	}
	// Incompatible variables: keep p's variable (should not happen in our usage).
	return p.Var
}

func (p *quadPoly) addTerm(exp int, coeff quadElem, rel quadRel) {
	if p.coeffs == nil {
		p.coeffs = make(map[int]quadElem)
	}
	if coeff.isZero() {
		return
	}
	if existing, ok := p.coeffs[exp]; ok {
		sum := existing.add(coeff)
		if sum.isZero() {
			delete(p.coeffs, exp)
		} else {
			p.coeffs[exp] = sum
		}
		return
	}
	p.coeffs[exp] = coeff
}

func (p *quadPoly) add(q *quadPoly, rel quadRel) *quadPoly {
	if p == nil || len(p.coeffs) == 0 {
		if q == nil {
			return newQuadPoly("")
		}
		return q.clone()
	}
	if q == nil || len(q.coeffs) == 0 {
		return p.clone()
	}

	varName := resolveQuadPolyVar(p, q)
	out := newQuadPoly(varName)
	for exp, c := range p.coeffs {
		out.coeffs[exp] = c
	}
	for exp, c := range q.coeffs {
		out.addTerm(exp, c, rel)
	}
	return out
}

func (p *quadPoly) mulConst(c quadElem, rel quadRel) *quadPoly {
	if p == nil || len(p.coeffs) == 0 || c.isZero() {
		return newQuadPoly(p.varName())
	}
	out := newQuadPoly(p.varName())
	for exp, coeff := range p.coeffs {
		out.coeffs[exp] = coeff.mul(c, rel)
	}
	out.Var = p.varName()
	return out
}

func (p *quadPoly) mul(q *quadPoly, rel quadRel) *quadPoly {
	if p == nil || q == nil || len(p.coeffs) == 0 || len(q.coeffs) == 0 {
		return newQuadPoly(resolveQuadPolyVar(p, q))
	}
	varName := resolveQuadPolyVar(p, q)
	out := newQuadPoly(varName)
	for e1, c1 := range p.coeffs {
		for e2, c2 := range q.coeffs {
			out.addTerm(e1+e2, c1.mul(c2, rel), rel)
		}
	}
	out.Var = varName
	return out
}

func (p *quadPoly) conj(rel quadRel) *quadPoly {
	if p == nil {
		return nil
	}
	out := newQuadPoly(p.varName())
	for exp, c := range p.coeffs {
		out.coeffs[exp] = c.conj(rel)
	}
	return out
}

func (p *quadPoly) clone() *quadPoly {
	if p == nil {
		return nil
	}
	out := newQuadPoly(p.varName())
	for exp, c := range p.coeffs {
		out.coeffs[exp] = c
	}
	return out
}

func (p *quadPoly) varName() string {
	if p == nil {
		return ""
	}
	return p.Var
}

func (p *quadPoly) toBasePolyOverField() (*PolyOverField, error) {
	if p == nil || len(p.coeffs) == 0 {
		return NewPolyOverFieldZero(), nil
	}

	// Find max exponent to decide whether this is constant.
	maxExp := 0
	for exp := range p.coeffs {
		if exp > maxExp {
			maxExp = exp
		}
	}

	// Constant polynomial: keep Var empty to avoid accidental dependency.
	if maxExp == 0 {
		c0, ok := p.coeffs[0]
		if !ok {
			return NewPolyOverFieldZero(), nil
		}
		if c0.b != nil && !c0.b.IsZero() {
			return nil, fmt.Errorf("expected base-field constant, got z-part %s", c0.b)
		}
		return NewPolyOverFieldConst(rfOrZero(c0.a)), nil
	}

	if p.Var == "" {
		return nil, fmt.Errorf("cannot convert non-constant quadPoly with empty variable")
	}

	res := NewPolyOverFieldZero()
	// Constant term first (if any)
	if c0, ok := p.coeffs[0]; ok && !c0.isZero() {
		if c0.b != nil && !c0.b.IsZero() {
			return nil, fmt.Errorf("expected base-field constant term, got z-part %s", c0.b)
		}
		res = res.Add(NewPolyOverFieldConst(rfOrZero(c0.a)))
	}

	for exp, c := range p.coeffs {
		if exp == 0 || c.isZero() {
			continue
		}
		if c.b != nil && !c.b.IsZero() {
			return nil, fmt.Errorf("expected base-field coeff at exp=%d, got z-part %s", exp, c.b)
		}
		res = res.Add(NewPolyOverFieldMonomial(p.Var, rfOrZero(c.a), exp))
	}

	return res, nil
}

func rfOrZero(r *RationalFunc) *RationalFunc {
	if r == nil {
		return rationalZero
	}
	return r
}

// polyMVToQuadElem reduces a multivariate polynomial modulo the quadratic relation in zVar.
// The result is an element a + b·z, with a,b ∈ K where K is the rational function field
// in all variables except zVar.
func polyMVToQuadElem(p *PolyMV, rel quadRel) (quadElem, error) {
	if p == nil || p.IsZero() {
		return quadZero(), nil
	}

	// Start with the (separately stored) constant term.
	res := quadZero()
	if p.Const != nil && p.Const.Sign() != 0 {
		res = res.add(quadElem{a: NewRationalConst(p.Const), b: rationalZero})
	}

	// Main variable element
	varElem := quadOne()
	if p.Var != "" {
		if p.Var == rel.zVar {
			varElem = quadZ()
		} else {
			// Treat as base-field element.
			varElem = quadElem{a: NewRationalFunc(NewPolyVar(p.Var), polyOne), b: rationalZero}
		}
	}

	// Add each term: coeff * (varElem^exp)
	for t := p.Head; t != nil; t = t.Next {
		coeffElem, err := polyMVToQuadElem(t.Coeff, rel)
		if err != nil {
			return quadElem{}, err
		}

		pow := quadOne()
		for i := 0; i < t.Exp; i++ {
			pow = pow.mul(varElem, rel)
		}

		res = res.add(coeffElem.mul(pow, rel))
	}

	return res, nil
}

func rationalFuncToQuadElem(r *RationalFunc, rel quadRel) (quadElem, error) {
	if r == nil || r.IsZero() {
		return quadZero(), nil
	}
	if !rationalFuncDependsOnVar(r, rel.zVar) {
		return quadElem{a: r, b: rationalZero}, nil
	}

	num, err := polyMVToQuadElem(r.Num, rel)
	if err != nil {
		return quadElem{}, err
	}
	den, err := polyMVToQuadElem(r.Den, rel)
	if err != nil {
		return quadElem{}, err
	}
	denInv, err := den.inv(rel)
	if err != nil {
		return quadElem{}, err
	}
	return num.mul(denInv, rel), nil
}

func polyOverFieldToQuadPoly(p *PolyOverField, rel quadRel) (*quadPoly, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return newQuadPoly(""), nil
	}

	out := newQuadPoly(p.Var)

	if p.Const != nil && !p.Const.IsZero() {
		c0, err := rationalFuncToQuadElem(p.Const, rel)
		if err != nil {
			return nil, err
		}
		out.addTerm(0, c0, rel)
	}

	for t := p.Head; t != nil; t = t.Next {
		ci, err := rationalFuncToQuadElem(t.Coeff, rel)
		if err != nil {
			return nil, err
		}
		out.addTerm(t.Exp, ci, rel)
	}

	return out, nil
}

func extractQuadraticRelFromCoeffPoly(coeff *PolyOverField, zVar string) (quadRel, error) {
	coeff = normalizePolyOverFieldInput(coeff)
	if coeff == nil || coeff.Degree() != 2 {
		return quadRel{}, fmt.Errorf("expected quadratic CoeffPoly")
	}
	if coeff.Var != zVar {
		// Be tolerant: some polys might have Var="z" while arg uses "z1".
		// Still, the relation is in whatever variable coeff.Var uses.
		zVar = coeff.Var
	}

	var a2, a1, a0 *RationalFunc
	a0 = coeff.Const
	for t := coeff.Head; t != nil; t = t.Next {
		switch t.Exp {
		case 2:
			a2 = t.Coeff
		case 1:
			a1 = t.Coeff
		}
	}
	if a2 == nil || a2.IsZero() {
		return quadRel{}, fmt.Errorf("quadratic CoeffPoly has zero leading coefficient")
	}
	if a1 == nil {
		a1 = rationalZero
	}
	if a0 == nil {
		a0 = rationalZero
	}

	// z² = -(a1/a2)·z -(a0/a2)
	r1 := a1.Neg().Div(a2)
	r0 := a0.Neg().Div(a2)
	return quadRel{zVar: zVar, r1: r1, r0: r0}, nil
}

// differentiateQuadraticLogPartByTrace returns the derivative contribution of a single
// Rothstein–Trager LogPart with degree-2 CoeffPoly, computed exactly in the base field.
func differentiateQuadraticLogPartByTrace(lp LogPart, D *DiffOperator, zVar string) (*logDerivContribution, error) {
	if lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return nil, fmt.Errorf("nil CoeffPoly/ArgPoly")
	}
	rel, err := extractQuadraticRelFromCoeffPoly(lp.CoeffPoly, zVar)
	if err != nil {
		return nil, err
	}

	// D(arg) with z treated as constant (zVar is not in VarDeriv)
	dArg, err := D.DerivPolyOverField(lp.ArgPoly)
	if err != nil {
		return nil, fmt.Errorf("D(arg) failed: %w", err)
	}

	denQ, err := polyOverFieldToQuadPoly(lp.ArgPoly, rel)
	if err != nil {
		return nil, err
	}
	dArgQ, err := polyOverFieldToQuadPoly(dArg, rel)
	if err != nil {
		return nil, err
	}

	// u = z * D(arg) / arg
	numQ := dArgQ.mulConst(quadZ(), rel)

	denConj := denQ.conj(rel)
	numConj := numQ.conj(rel)

	// Tr(u) = u + ū = num/den + num̄/den̄ = (num·den̄ + num̄·den) / (den·den̄)
	numTrace := numQ.mul(denConj, rel).add(numConj.mul(denQ, rel), rel)
	denNorm := denQ.mul(denConj, rel)

	numBase, err := numTrace.toBasePolyOverField()
	if err != nil {
		return nil, fmt.Errorf("trace numerator not in base field: %w", err)
	}
	denBase, err := denNorm.toBasePolyOverField()
	if err != nil {
		return nil, fmt.Errorf("norm denominator not in base field: %w", err)
	}

	return &logDerivContribution{num: numBase, den: denBase}, nil
}
