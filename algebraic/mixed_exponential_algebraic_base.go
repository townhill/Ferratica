package algebraic

import (
	"fmt"
	"slices"

	"ferratica/polynomial"
)

// The algebraic part of the exponential mixed case over a coefficient field k with ALGEBRAIC
// generators: θ = exp(η), y^n = a(θ) over k = Q(x)(s_1, …, s_m), for example sqrt(x² + exp(s)),
// s = sqrt(x²+1) (Ferratica-l50jz). k may have logarithms and exponentials as well, below or
// above the s_i, for example sqrt(x² + exp(s + log(x)²)) (Ferratica-wmv7q).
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
// THE EQUATION OVER k, every generator algebraic. In the power basis e_1..e_d of k over Q(x)
// (d = Π deg s_i), γ = Σ Y_j·e_j turns γ' + F·γ = b into the system Y' + A·Y = B over Q(x), column j of
// A holding the coordinates of e_j' + F·e_j. mrCurve.rationalSystem solves it with bounds from a scalar
// equation for every coordinate.
//
// THE EQUATION OVER k, a logarithm or an exponential among the generators. For n-th roots (S_exp2) is
// one scalar Risch equation in k (p.152), and any solution will do. Let t be the top generator of k.
//   - t = log(u) or exp(u): mixedAlgebraicPrefix certifies that t is a monomial over the field below
//     it, and mixed_exponential_tower_equation.go solves the equation by Bronstein, Symbolic
//     Integration I, Ch. 6, with coefficients reduced modulo the relations of the s_i.
//     mixedAlgebraicGeneratorsFirst puts such a t on top whenever it can.
//   - For a dependent algebraic top generator, curveSystem restricts scalars to the field of the
//     logarithms and exponentials and descends through it (mixed_risch_tower.go).
//   - When the coefficient system declines, polynomial.RischDEGeneral remains a fallback.
//
// Either way the solution is substituted into the original equation, modulo the relations of the s_i.
//
// ONLY ANSWERS. No failure here is a verdict: the relations of the s_i may be reducible
// (mixedAlgebraicPrefix; coefficient_family.go adds the certificate that makes an empty family a proof),
// and the residue divisor step over such a k is not implemented: a remainder that the
// constructions do not integrate stays undecided (CLAUDE.md §7; the complete version is Prop 2.24
// over k, epic Ferratica-2aa4f).

// maxMixedAlgebraicBaseDegree bounds d = Π deg s_i. rationalSystem forms scalar equations of order d
// in d coordinates, and their coefficients grow fast with d. A tower with logarithms or exponentials
// leads to such systems for the coefficients.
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

// mixedAlgebraicBase is the field k below θ, with at least one algebraic generator.
type mixedAlgebraicBase struct {
	x      string
	lower  []*polynomial.Extension       // the algebraic generators s_i
	field  *polynomial.DifferentialField // k
	degree int                           // Π deg s_i
}

// newMixedAlgebraicBase returns k when the generators below θ are certified and one of them is
// algebraic (mixedAlgebraicPrefix), and nil otherwise.
func newMixedAlgebraicBase(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *mixedAlgebraicBase {
	lower, _, ok := mixedAlgebraicPrefix(ext, D, field)
	if !ok {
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
	for k.GetExtension(ext.BaseVar) != nil {
		k = k.GetSubField()
	}
	return &mixedAlgebraicBase{x: field.BaseVar, lower: lower, field: mixedAlgebraicGeneratorsFirst(k), degree: degree}
}

// mixedGeneratorsBelowTheta returns field with every generator that does not depend on θ or on y moved
// below θ, the relative order unchanged, or field itself when there is none to move. The builder orders
// independent generators by where it meets them, so log(x) is above θ = exp(s) when it occurs only in a
// coefficient. The derivation is the same in both orders, and mixedAlgebraicPrefix certifies the new one.
func mixedGeneratorsBelowTheta(ext *AlgebraicExtension, field *polynomial.DifferentialField) *polynomial.DifferentialField {
	at := -1
	for i, e := range field.Extensions {
		if e == nil {
			return field
		}
		if e.Var == ext.BaseVar {
			at = i
		}
	}
	if at < 0 || field.DerivOp == nil {
		return field
	}
	above := map[string]bool{ext.BaseVar: true, ext.ExtVar: true}
	var moved, kept []*polynomial.Extension
	for _, e := range field.Extensions[at+1:] {
		if above[e.Var] || mixedGeneratorMentions(e, field, above) {
			above[e.Var] = true
			kept = append(kept, e)
			continue
		}
		moved = append(moved, e)
	}
	if len(moved) == 0 {
		return field
	}
	return mixedReorderedField(field, field.Extensions[:at], moved, field.Extensions[at:at+1], kept)
}

// mixedAlgebraicGeneratorsFirst returns k with every algebraic generator moved below the logarithms and
// exponentials that it does not depend on, so that as few equations as possible have an algebraic
// generator on top.
func mixedAlgebraicGeneratorsFirst(k *polynomial.DifferentialField) *polynomial.DifferentialField {
	order := make([]*polynomial.Extension, 0, len(k.Extensions))
	for _, e := range k.Extensions {
		at := len(order)
		for e.Type == polynomial.ExtensionAlgebraic && at > 0 && order[at-1].Type != polynomial.ExtensionAlgebraic &&
			!mixedGeneratorMentions(e, k, map[string]bool{order[at-1].Var: true}) {
			at--
		}
		order = append(order[:at], append([]*polynomial.Extension{e}, order[at:]...)...)
	}
	return mixedReorderedField(k, order)
}

// mixedGeneratorMentions reports whether the definition of e contains one of vars.
func mixedGeneratorMentions(e *polynomial.Extension, field *polynomial.DifferentialField, vars map[string]bool) bool {
	parts := []*polynomial.RationalFunc{e.Operand, field.DerivOp.VarDeriv[e.Var]}
	if e.MinimalPoly != nil {
		parts = append(parts, polyOverFieldCoefficients(e.MinimalPoly)...)
	}
	for _, r := range parts {
		for v := range vars {
			if rationalFuncHasVar(r, v) {
				return true
			}
		}
	}
	return false
}

// mixedReorderedField returns field with the given sequence of generators. field is not changed.
func mixedReorderedField(field *polynomial.DifferentialField, parts ...[]*polynomial.Extension) *polynomial.DifferentialField {
	out := *field
	out.TopLevelRequest = false // never copied (DifferentialField.TopLevelRequest)
	out.Extensions = slices.Concat(parts...)
	return &out
}

// onlyAlgebraic reports that k is an algebraic extension of Q(x).
func (b *mixedAlgebraicBase) onlyAlgebraic() bool { return len(b.field.Extensions) == len(b.lower) }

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
	var gamma *polynomial.RationalFunc
	var ok bool
	if b.onlyAlgebraic() {
		gamma, ok = b.solveSystem(F, g)
	} else {
		gamma, ok = b.solveOverTower(F, g)
	}
	if !ok || !mixedVanishesInField(b.operator(F, gamma).Sub(g), b.field) {
		return nil, false
	}
	return gamma, true
}

// operator returns v' + F·v.
func (b *mixedAlgebraicBase) operator(F, v *polynomial.RationalFunc) *polynomial.RationalFunc {
	return b.field.DerivOp.DerivRationalFunc(v).Add(F.Mul(v))
}

// solveOverTower proposes a solution when k has a logarithm or an exponential.
func (b *mixedAlgebraicBase) solveOverTower(F, g *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if gamma, ok := b.solveSystem(F, g); ok {
		return gamma, true
	}
	F, okF := mixedReduceModuloLower(F, b.lower, b.field)
	g, okG := mixedReduceModuloLower(g, b.lower, b.field)
	if !okF || !okG {
		return nil, false
	}
	res, err := polynomial.RischDEGeneral(F, g, b.field.DerivOp, b.field, b.field.GetTopVariable())
	if err != nil || res == nil || !res.HasSolution {
		return nil, false
	}
	if res.Y == nil {
		return polynomial.NewRationalZero(), true
	}
	if !mixedExpElementOf(res.Y, b.field) {
		return nil, false
	}
	return mixedReduceModuloLower(res.Y, b.lower, b.field)
}

// solveSystem takes a particular solution from the complete coefficient family.
func (b *mixedAlgebraicBase) solveSystem(F, g *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	var sols []mrSystemSolution
	err := mxFieldGuard(func() error {
		sols = b.family(F, mxPoly{g})
		return nil
	})
	if err != nil {
		return nil, false
	}
	return mixedParticular(sols)
}

// family keeps the homogeneous part and all dependencies between forcing
// terms. At an algebraic level restrict scalars simultaneously for all
// columns, differentiating the basis as well as its coordinates.
func (b *mixedAlgebraicBase) family(F *polynomial.RationalFunc, gs mxPoly) []mrSystemSolution {
	if !b.onlyAlgebraic() {
		if l := b.level(); l != nil {
			return l.family(F, gs)
		}
	}
	B := make([]mxPoly, len(gs))
	for i, g := range gs {
		var ok bool
		if B[i], ok = b.coordinates(g); !ok {
			panic(mxFieldFailure{fmt.Errorf("missing forcing coordinates")})
		}
	}
	basis := b.powerBasis()
	A := make([]mxPoly, len(basis))
	for i := range A {
		A[i] = make(mxPoly, len(basis))
	}
	for j, e := range basis {
		column, ok := b.coordinates(b.operator(F, e))
		if !ok {
			panic(mxFieldFailure{fmt.Errorf("missing connection coordinates")})
		}
		for i := range A {
			A[i][j] = column[i]
		}
	}
	cv := &mrCurve{x: b.x, baseField: polynomial.NewDifferentialField(b.x), maxUnknowns: maxMixedAlgebraicBaseUnknowns}
	var solutions []mrSystemSolution
	if b.onlyAlgebraic() {
		var ok bool
		solutions, ok = cv.rationalSystem(A, B)
		if !ok {
			panic(mxFieldFailure{fmt.Errorf("could not solve rational coefficient system")})
		}
	} else {
		// Restrict scalars to the differential subfield generated by
		// the lower monomials, in their original dependency order.
		cv = mrTowerCurve(b.monomialField())
		// curveSystem starts from the forcing coordinates. Retain a
		// zero column so even a homogeneous equation has an initial
		// direction while it descends through the scalar equations.
		B = append(B, make(mxPoly, len(A)))
		var reason string
		solutions, _, reason = cv.curveSystem(A, B)
		if reason != "" {
			panic(mxFieldFailure{fmt.Errorf("coefficient system: %s", reason)})
		}
		kept := solutions[:0]
		for _, v := range solutions {
			v.c = v.c[:len(gs)]
			if !mxIsZero(v.y) || !hzIsZero(v.c) {
				kept = append(kept, v)
			}
		}
		solutions = kept
	}
	for j, v := range solutions {
		gamma := polynomial.NewRationalZero()
		for i, e := range basis {
			gamma = gamma.Add(mxAt(v.y, i).Mul(e))
		}
		solutions[j].y = mxPoly{gamma.Simplify()}
	}
	return solutions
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
	field = mixedGeneratorsBelowTheta(f.Extension, field)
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
			fmt.Sprintf("Bronstein 1990: with k = %s, the algebraic part was removed first, in %d step(s): terms at the special places by (S_exp2), p.151, each a Risch equation in k %s, and Hermite reduction where there is a multiple pole at a normal place. The reduced remainder is zero or was integrated by logarithms; verified by exact differentiation.",
				mixedExpFieldName(base.field), steps, base.solverNote()), "")
	}
	return res, ok
}

// solverNote says in a derivation how the equations over k were solved.
func (b *mixedAlgebraicBase) solverNote() string {
	if b.onlyAlgebraic() {
		return fmt.Sprintf("solved as a differential system over Q(%s)", b.x)
	}
	return "solved by Risch equations over its generators"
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
