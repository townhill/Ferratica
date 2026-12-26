package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// The algebraic part of the exponential mixed case over an ALGEBRAIC coefficient field
// (Ferratica-l50jz): θ = exp(η), y^n = a(θ) over k = Q(x)(s_1, …, s_m) with every s_i
// algebraic, for example sqrt(x² + exp(s)), s = sqrt(x²+1).
//
// Source: M. Bronstein, "Integration of elementary functions", JSC 9 (1990) 117–173. The algebraic
// part comes first and makes f reduced (pp.148–152); the logarithms are those of the reduced
// remainder (Props 2.22–2.24, pp.154–155). The logarithm constructions of mixed_exponential_case.go
// ran on f itself, so an f with both parts was left undecided.
//
//  1. (S_exp2) at θ = 0, Hermite reduction at the normal places, (S_exp2) at θ = 0 and θ = ∞:
//     the steps of mixedExponentialGeneralCase, with the equations γ' + F·γ = b solved in k below.
//  2. The logarithm constructions on the reduced remainder.
//  3. Exact differentiation of the whole answer against f.
//
// THE EQUATION OVER k. In the power basis e_1..e_d of k over Q(x) (d = Π deg s_i), γ = Σ Y_j·e_j
// turns γ' + F·γ = b into the system Y' + A·Y = B over Q(x), column j of A holding the coordinates of
// e_j' + F·e_j. mrCurve.rationalSystem solves it with bounds from a scalar equation for every
// coordinate, and the solution is substituted into the original equation.
//
// ONLY ANSWERS. No failure here is a verdict. The relations of the s_i may be reducible
// (mixedAlgebraicPrefix), and the residue divisor step over such a k is not implemented: a remainder
// that the constructions do not integrate stays undecided (CLAUDE.md §7; the complete version is
// Prop 2.24 over k, epic Ferratica-2aa4f). A tower with a logarithm or an exponential below
// θ beside the s_i is declined too, since rationalSystem works over Q(x).

// maxMixedAlgebraicBaseDegree bounds d = [k : Q(x)]. rationalSystem forms scalar equations of order d
// in d coordinates, and their coefficients grow fast with d.
//
// maxMixedAlgebraicBaseUnknowns bounds the linear system of one equation. Its size is the degree bound,
// which an exceptional order makes as large as an exponent of the input: sqrt(x^2000+exp(s)) gives
// γ' + (1000/x + …)·γ = b.
//
// Both are hang guards (CLAUDE.md §7): the method has no bound, and above either one the case declines.
const (
	maxMixedAlgebraicBaseDegree   = 6
	maxMixedAlgebraicBaseUnknowns = 400
)

// mixedAlgebraicBase is k = Q(x)(s_1, …, s_m) below θ.
type mixedAlgebraicBase struct {
	x      string
	lower  []*polynomial.Extension
	field  *polynomial.DifferentialField // k
	degree int
}

// newMixedAlgebraicBase returns k when every generator below θ is algebraic and certified
// (mixedAlgebraicPrefix), and nil otherwise.
func newMixedAlgebraicBase(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *mixedAlgebraicBase {
	lower, _, ok := mixedAlgebraicPrefix(ext, D, field)
	if !ok || len(field.Extensions) <= len(lower) || field.Extensions[len(lower)].Var != ext.BaseVar {
		return nil
	}
	degree := 1
	for _, e := range lower {
		degree *= e.MinimalPoly.Degree()
	}
	if degree > maxMixedAlgebraicBaseDegree {
		return nil
	}
	k := field
	for len(k.Extensions) > len(lower) {
		k = k.GetSubField()
	}
	return &mixedAlgebraicBase{x: field.BaseVar, lower: lower, field: k, degree: degree}
}

// coordinates returns the coordinates of r ∈ k in the power basis, s_1 varying fastest.
func (b *mixedAlgebraicBase) coordinates(r *polynomial.RationalFunc) (mxPoly, bool) {
	r, ok := mixedReduceModuloLower(r, b.lower, b.field)
	if !ok {
		return nil, false
	}
	return b.split(r, len(b.lower))
}

func (b *mixedAlgebraicBase) split(r *polynomial.RationalFunc, m int) (mxPoly, bool) {
	if m == 0 {
		return mxPoly{r}, true
	}
	e := b.lower[m-1]
	p, err := mxPolyFromRF(r, e.Var)
	if err != nil || mxDeg(p) >= e.MinimalPoly.Degree() {
		return nil, false
	}
	var out mxPoly
	for i := 0; i < e.MinimalPoly.Degree(); i++ {
		part, ok := b.split(mxAt(p, i), m-1)
		if !ok {
			return nil, false
		}
		out = append(out, part...)
	}
	return out, true
}

// powerBasis returns e_1..e_d in the order of coordinates.
func (b *mixedAlgebraicBase) powerBasis() mxPoly {
	out := mxPoly{polynomial.NewRationalOne()}
	for _, e := range b.lower {
		var next mxPoly
		for i := 0; i < e.MinimalPoly.Degree(); i++ {
			for _, v := range out {
				next = append(next, v.Mul(powRationalFunc(mxVarRF(e.Var), i)))
			}
		}
		out = next
	}
	return out
}

// solve returns γ ∈ k with γ' + F·γ = g, checked by substitution. ok = false is a decline.
func (b *mixedAlgebraicBase) solve(F, g *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	rhs, ok := b.coordinates(g)
	if !ok {
		return nil, false
	}
	basis := b.powerBasis()
	A := make([]mxPoly, len(basis))
	for i := range A {
		A[i] = make(mxPoly, len(basis))
	}
	operator := func(v *polynomial.RationalFunc) *polynomial.RationalFunc {
		return b.field.DerivOp.DerivRationalFunc(v).Add(F.Mul(v))
	}
	for j, e := range basis {
		column, ok := b.coordinates(operator(e))
		if !ok {
			return nil, false
		}
		for i := range A {
			A[i][j] = column[i]
		}
	}
	cv := &mrCurve{x: b.x, baseField: polynomial.NewDifferentialField(b.x), maxUnknowns: maxMixedAlgebraicBaseUnknowns}
	solutions, ok := cv.rationalSystem(A, []mxPoly{rhs})
	if !ok {
		return nil, false
	}
	for _, s := range solutions {
		if s.c[0].Sign() == 0 {
			continue // a solution of the homogeneous equation
		}
		gamma := polynomial.NewRationalZero()
		for i, e := range basis {
			gamma = gamma.Add(mxAt(s.y, i).Mul(e))
		}
		gamma = gamma.Mul(polynomial.NewRationalConst(new(big.Rat).Inv(s.c[0]))).Simplify()
		return gamma, mixedVanishesInField(operator(gamma).Sub(g), b.field)
	}
	return nil, false
}

// canonical returns c ∈ k(θ) with a monic denominator in θ and every coefficient reduced modulo the
// relations of k. Pole orders at θ = 0 and θ = ∞ are read off representatives, and x² + 1 − s² is a
// zero that Simplify does not see.
func (b *mixedAlgebraicBase) canonical(c *polynomial.RationalFunc, theta string) (*polynomial.RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	num, den, ok := thetaFraction(c, theta)
	if !ok {
		return nil, false
	}
	reduce := func(p *polynomial.PolyOverField, scale *polynomial.RationalFunc) (mxPoly, bool) {
		out := coeffsFromPoly(p, p.Degree()+1)
		for i, v := range out {
			if out[i], ok = mixedReduceModuloLower(v.Mul(scale).Simplify(), b.lower, b.field); !ok {
				return nil, false
			}
		}
		return mxDense(out), true
	}
	d, ok := reduce(den, polynomial.NewRationalOne())
	if !ok || mxIsZero(d) || !mixedFibreUnit(mxLC(d).Num, b.lower) {
		return nil, false
	}
	inverse := mxLC(d).Inv()
	if d, ok = reduce(den, inverse); !ok {
		return nil, false
	}
	n, ok := reduce(num, inverse)
	if !ok {
		return nil, false
	}
	return mxToRF(n, theta).Div(mxToRF(d, theta)).Simplify(), true
}

// canonicalFunction applies canonical to every coefficient of f in the power basis of y.
func (b *mixedAlgebraicBase) canonicalFunction(f *AlgebraicFunction) (*AlgebraicFunction, bool) {
	out := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	for i, c := range coeffsFromPoly(f.Rep, f.Extension.MinimalPoly.Degree()) {
		c, ok := b.canonical(c, f.Extension.BaseVar)
		if !ok {
			return nil, false
		}
		if c.IsZero() {
			continue
		}
		term := polynomial.NewPolyOverFieldConst(c)
		if i > 0 {
			term = polynomial.NewPolyOverFieldMonomial(f.Extension.ExtVar, c, i)
		}
		out = out.Add(NewAlgebraicFunction(term, f.Extension))
	}
	return out, true
}

// mixedExponentialAlgebraicBaseCase integrates f by the steps in the file comment. It returns an
// answer verified exactly against f, or declines.
func mixedExponentialAlgebraicBaseCase(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	if f == nil || f.Rep == nil || f.Extension == nil || basis == nil || !isRadicalMinimalPoly(f.Extension) {
		return nil, false
	}
	base := newMixedAlgebraicBase(f.Extension, D, field)
	if base == nil || !mixedExponentialFibreScope(f, D, field) {
		return nil, false
	}
	start, ok := base.canonicalFunction(f)
	if !ok {
		return nil, false
	}
	prob, _ := newMixedExpProblemOver(start, D, field, base.field, base)
	if prob == nil {
		return nil, false
	}
	G, rest, steps, ok := prob.reduceOverAlgebraicBase(start, basis)
	if !ok {
		return nil, false
	}
	// Hermite reduction leaves common factors that only the relations of k show, such as
	// (x²+1)·(x²−2s) in D(1/y): a removable singularity in the printed answer.
	if G, ok = base.canonicalFunction(G); !ok {
		return nil, false
	}
	res := &IntegrationResult{IsElementary: true, RationalPart: G}
	if !rest.Rep.IsZero() {
		if steps == 0 {
			return nil, false // the constructions have already seen f
		}
		logs, ok := mixedExponentialFibreLogs(rest, basis, D, field, false, nil)
		if !ok {
			return nil, false
		}
		res = logs
		if res.RationalPart != nil {
			G = G.Add(res.RationalPart)
		}
		res.RationalPart = G
	}
	res, ok = verifyMixedCaseResult(f, res, basis, D, field)
	if ok && tracer != nil {
		tracer.AddStep("Exponential mixed case over an algebraic coefficient field",
			fmt.Sprintf("Bronstein 1990: with k = %s, the algebraic part was removed first, in %d step(s): terms at the special places by (S_exp2), p.151, each solved as a differential system over Q(%s), and Hermite reduction where there is a multiple pole at a normal place. The reduced remainder is zero or was integrated by logarithms; verified by exact differentiation.",
				mixedExpFieldName(base.field), steps, base.x), "")
	}
	return res, ok
}

// reduceOverAlgebraicBase returns f = G' + rest with rest integral at every place over θ = 0 and θ = ∞, and
// normal as far as componentsNormal sees: its squarefree test does not know the relations of k, and a
// miss can only make the later steps decline. steps counts the terms of G, a Hermite part as one.
func (p *mixedExpProblem) reduceOverAlgebraicBase(f *AlgebraicFunction, basis *IntegralBasis) (G, rest *AlgebraicFunction, steps int, ok bool) {
	first, _ := p.reduceSpecialPoles(f, false)
	if first == nil || first.Proof != nil {
		return nil, nil, 0, false
	}
	G, steps = first.V, first.Steps
	if rest, ok = p.algebraicBase.canonicalFunction(first.Rest); !ok {
		return nil, nil, 0, false
	}
	comps, _ := p.components(rest)
	if comps == nil {
		return nil, nil, 0, false
	}
	if !p.componentsNormal(comps) {
		g, h, err := HermiteReduceWithField(rest, basis, p.D, p.field)
		if err != nil || g == nil || h == nil || !decomposesExactly(rest, g, h, p.D, p.field) {
			return nil, nil, 0, false
		}
		if rest, ok = p.algebraicBase.canonicalFunction(h); !ok {
			return nil, nil, 0, false
		}
		G, steps = G.Add(g), steps+1
	}
	second, _ := p.reduceSpecialPoles(rest, true)
	if second == nil || second.Proof != nil {
		return nil, nil, 0, false
	}
	rest, ok = p.algebraicBase.canonicalFunction(second.Rest)
	return G.Add(second.V), rest, steps + second.Steps, ok
}
