package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

var errCzichowskiStructuralBudget = errors.New("Czichowski eliminant structural budget exceeded")

type bivarMonomial struct {
	X int
	Z int
}

type bivarPoly struct {
	terms map[bivarMonomial]*RationalFunc
}

const (
	maxCzichowskiWork           = 50000
	maxCzichowskiTerms          = 512
	maxCzichowskiBasisSize      = 64
	maxCzichowskiPairs          = 1024
	maxCzichowskiReductionSteps = 4096
)

type czichowskiWorkBudget struct {
	work           int
	pairs          int
	reductionSteps int
}

func (b *czichowskiWorkBudget) charge(work int) error {
	if work < 1 {
		work = 1
	}
	if b.work >= maxCzichowskiWork || work > maxCzichowskiWork-b.work {
		return fmt.Errorf("%w: coefficient work", errCzichowskiStructuralBudget)
	}
	b.work += work
	return nil
}

func (b *czichowskiWorkBudget) chargePair() error {
	b.pairs++
	if b.pairs > maxCzichowskiPairs {
		return fmt.Errorf("%w: S-pair count", errCzichowskiStructuralBudget)
	}
	return nil
}

func (b *czichowskiWorkBudget) chargeReduction() error {
	b.reductionSteps++
	if b.reductionSteps > maxCzichowskiReductionSteps {
		return fmt.Errorf("%w: reduction steps", errCzichowskiStructuralBudget)
	}
	return nil
}

func newBivarPoly() *bivarPoly {
	return &bivarPoly{terms: make(map[bivarMonomial]*RationalFunc)}
}

func bivarFromTerm(xExp, zExp int, coeff *RationalFunc) *bivarPoly {
	p := newBivarPoly()
	if coeff != nil && !coeff.IsZero() {
		p.terms[bivarMonomial{X: xExp, Z: zExp}] = coeff.Simplify()
	}
	return p
}

func (p *bivarPoly) clone() *bivarPoly {
	if p == nil {
		return newBivarPoly()
	}
	q := newBivarPoly()
	for m, c := range p.terms {
		q.terms[m] = c.Simplify()
	}
	return q
}

func (p *bivarPoly) isZero() bool {
	return p == nil || len(p.terms) == 0
}

func (p *bivarPoly) add(q *bivarPoly) *bivarPoly {
	r := p.clone()
	if q == nil {
		return r
	}
	for m, c := range q.terms {
		if cur, ok := r.terms[m]; ok {
			sum := cur.Add(c).Simplify()
			if sum.IsZero() {
				delete(r.terms, m)
			} else {
				r.terms[m] = sum
			}
		} else if c != nil && !c.IsZero() {
			r.terms[m] = c.Simplify()
		}
	}
	return r
}

func (p *bivarPoly) sub(q *bivarPoly) *bivarPoly {
	if q == nil {
		return p.clone()
	}
	return p.add(q.mulScalar(NewRationalConst(big.NewRat(-1, 1))))
}

func (p *bivarPoly) mulScalar(s *RationalFunc) *bivarPoly {
	r := newBivarPoly()
	if p == nil || s == nil || s.IsZero() {
		return r
	}
	for m, c := range p.terms {
		v := c.Mul(s).Simplify()
		if !v.IsZero() {
			r.terms[m] = v
		}
	}
	return r
}

func (p *bivarPoly) mulMonomial(dx, dz int) *bivarPoly {
	r := newBivarPoly()
	if p == nil || dx < 0 || dz < 0 {
		return r
	}
	for m, c := range p.terms {
		r.terms[bivarMonomial{X: m.X + dx, Z: m.Z + dz}] = c.Simplify()
	}
	return r
}

func compareLexXThenZ(a, b bivarMonomial) int {
	if a.X != b.X {
		if a.X > b.X {
			return 1
		}
		return -1
	}
	if a.Z != b.Z {
		if a.Z > b.Z {
			return 1
		}
		return -1
	}
	return 0
}

func (p *bivarPoly) leadingTerm() (bivarMonomial, *RationalFunc, bool) {
	if p == nil || len(p.terms) == 0 {
		return bivarMonomial{}, nil, false
	}
	var lm bivarMonomial
	var lc *RationalFunc
	first := true
	for m, c := range p.terms {
		if first || compareLexXThenZ(m, lm) > 0 {
			first = false
			lm = m
			lc = c
		}
	}
	if first {
		return bivarMonomial{}, nil, false
	}
	return lm, lc.Simplify(), true
}

func monomialDivides(a, b bivarMonomial) bool {
	return a.X <= b.X && a.Z <= b.Z
}

func monomialLCM(a, b bivarMonomial) bivarMonomial {
	return bivarMonomial{
		X: max(a.X, b.X),
		Z: max(a.Z, b.Z),
	}
}

func sPolynomial(f, g *bivarPoly, budget *czichowskiWorkBudget) (*bivarPoly, error) {
	lmf, lcf, okF := f.leadingTerm()
	lmg, lcg, okG := g.leadingTerm()
	if !okF || !okG {
		return newBivarPoly(), nil
	}
	lcm := monomialLCM(lmf, lmg)
	fScale := lcf.Inv().Simplify()
	gScale := lcg.Inv().Simplify()
	if err := budget.charge(bivarScaleWorkEstimate(f, fScale)); err != nil {
		return nil, err
	}
	if err := budget.charge(bivarScaleWorkEstimate(g, gScale)); err != nil {
		return nil, err
	}

	sf := f.mulMonomial(lcm.X-lmf.X, lcm.Z-lmf.Z).mulScalar(fScale)
	sg := g.mulMonomial(lcm.X-lmg.X, lcm.Z-lmg.Z).mulScalar(gScale)
	if err := budget.charge(bivarAddWorkEstimate(sf, sg)); err != nil {
		return nil, err
	}
	result := sf.sub(sg)
	if err := checkCzichowskiSize(result); err != nil {
		return nil, err
	}
	return result, nil
}

func reduceByBasis(f *bivarPoly, basis []*bivarPoly, budget *czichowskiWorkBudget) (*bivarPoly, error) {
	p := f.clone()
	r := newBivarPoly()

	for !p.isZero() {
		if err := budget.chargeReduction(); err != nil {
			return nil, err
		}
		lmp, lcp, ok := p.leadingTerm()
		if !ok {
			break
		}
		reduced := false
		for _, g := range basis {
			if g == nil || g.isZero() {
				continue
			}
			lmg, lcg, okg := g.leadingTerm()
			if !okg || !monomialDivides(lmg, lmp) {
				continue
			}
			if err := budget.charge(saturatingProduct(
				rationalFuncCoefficientWeight(lcp),
				rationalFuncCoefficientWeight(lcg),
				maxCzichowskiWork,
			)); err != nil {
				return nil, err
			}
			coeff := lcp.Div(lcg).Simplify()
			if err := budget.charge(bivarScaleWorkEstimate(g, coeff)); err != nil {
				return nil, err
			}
			subtrahend := g.mulMonomial(lmp.X-lmg.X, lmp.Z-lmg.Z).mulScalar(coeff)
			if err := budget.charge(bivarAddWorkEstimate(p, subtrahend)); err != nil {
				return nil, err
			}
			p = p.sub(subtrahend)
			if err := checkCzichowskiSize(p); err != nil {
				return nil, err
			}
			reduced = true
			break
		}
		if reduced {
			continue
		}
		term := bivarFromTerm(lmp.X, lmp.Z, lcp)
		if err := budget.charge(bivarAddWorkEstimate(r, term)); err != nil {
			return nil, err
		}
		r = r.add(term)
		delete(p.terms, lmp)
	}
	return r, nil
}

func buchbergerLexXThenZ(gens []*bivarPoly) ([]*bivarPoly, error) {
	budget := &czichowskiWorkBudget{}
	basis := make([]*bivarPoly, 0, len(gens))
	for _, g := range gens {
		if g != nil && !g.isZero() {
			monic, err := makeBivarMonicWithBudget(g, budget)
			if err != nil {
				return nil, err
			}
			basis = append(basis, monic)
		}
	}
	if len(basis) == 0 {
		return basis, nil
	}

	type pair struct{ i, j int }
	pairs := make([]pair, 0)
	for i := 0; i < len(basis); i++ {
		for j := i + 1; j < len(basis); j++ {
			pairs = append(pairs, pair{i: i, j: j})
		}
	}

	for len(pairs) > 0 {
		if err := budget.chargePair(); err != nil {
			return nil, err
		}
		p := pairs[0]
		pairs = pairs[1:]
		s, err := sPolynomial(basis[p.i], basis[p.j], budget)
		if err != nil {
			return nil, err
		}
		r, err := reduceByBasis(s, basis, budget)
		if err != nil {
			return nil, err
		}
		if r.isZero() {
			continue
		}
		r, err = makeBivarMonicWithBudget(r, budget)
		if err != nil {
			return nil, err
		}
		newIdx := len(basis)
		if newIdx >= maxCzichowskiBasisSize {
			return nil, fmt.Errorf("%w: basis size", errCzichowskiStructuralBudget)
		}
		basis = append(basis, r)
		for i := 0; i < newIdx; i++ {
			pairs = append(pairs, pair{i: i, j: newIdx})
		}
	}

	reduced := make([]*bivarPoly, 0, len(basis))
	for i := 0; i < len(basis); i++ {
		others := make([]*bivarPoly, 0, len(basis)-1)
		for j := 0; j < len(basis); j++ {
			if i == j {
				continue
			}
			others = append(others, basis[j])
		}
		r, err := reduceByBasis(basis[i], others, budget)
		if err != nil {
			return nil, err
		}
		r, err = makeBivarMonicWithBudget(r, budget)
		if err != nil {
			return nil, err
		}
		if !r.isZero() {
			reduced = append(reduced, r)
		}
	}

	return reduced, nil
}

func makeBivarMonicWithBudget(p *bivarPoly, budget *czichowskiWorkBudget) (*bivarPoly, error) {
	_, lc, ok := p.leadingTerm()
	if !ok {
		return newBivarPoly(), nil
	}
	inv := lc.Inv().Simplify()
	if err := budget.charge(bivarScaleWorkEstimate(p, inv)); err != nil {
		return nil, err
	}
	result := p.mulScalar(inv)
	if err := checkCzichowskiSize(result); err != nil {
		return nil, err
	}
	return result, nil
}

func checkCzichowskiSize(p *bivarPoly) error {
	if p == nil {
		return nil
	}
	if len(p.terms) > maxCzichowskiTerms {
		return fmt.Errorf("%w: polynomial terms", errCzichowskiStructuralBudget)
	}
	if bivarCoefficientWeight(p, maxCzichowskiWork) > maxCzichowskiWork {
		return fmt.Errorf("%w: coefficient size", errCzichowskiStructuralBudget)
	}
	return nil
}

func bivarScaleWorkEstimate(p *bivarPoly, scalar *RationalFunc) int {
	return saturatingProduct(
		bivarCoefficientWeight(p, maxCzichowskiWork),
		rationalFuncCoefficientWeight(scalar),
		maxCzichowskiWork,
	)
}

func bivarAddWorkEstimate(p, q *bivarPoly) int {
	if p == nil || q == nil {
		return 1
	}
	work := 0
	for monomial, pc := range p.terms {
		qc, ok := q.terms[monomial]
		if !ok {
			continue
		}
		piece := saturatingProduct(
			rationalFuncCoefficientWeight(pc),
			rationalFuncCoefficientWeight(qc),
			maxCzichowskiWork,
		)
		if piece > maxCzichowskiWork-work {
			return maxCzichowskiWork + 1
		}
		work += piece
	}
	if work < 1 {
		return 1
	}
	return work
}

func bivarCoefficientWeight(p *bivarPoly, limit int) int {
	if p == nil {
		return 0
	}
	weight := 0
	for _, coefficient := range p.terms {
		piece := rationalFuncCoefficientWeight(coefficient)
		if limit > 0 && piece > limit-weight {
			return limit + 1
		}
		weight += piece
	}
	return weight
}

func saturatingProduct(a, b, limit int) int {
	if a <= 0 || b <= 0 {
		return 1
	}
	if limit > 0 && a > limit/b {
		return limit + 1
	}
	return a * b
}

func polyMVToUnivariateCoeffMapInVar(p *PolyMV, varName string) (map[int]*RationalFunc, bool) {
	out := make(map[int]*RationalFunc)
	if p == nil || p.IsZero() {
		return out, true
	}
	dp := polyMVToDense(p)
	if dp == nil {
		return nil, false
	}
	byExp := make(map[int]densePoly)
	for monKey, coeff := range dp {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(monKey)
		zExp := exp[varName]
		delete(exp, varName)
		coeffKey := encodeMonomial(exp)
		bucket := byExp[zExp]
		if bucket == nil {
			bucket = make(densePoly)
			byExp[zExp] = bucket
		}
		if cur, ok := bucket[coeffKey]; ok && cur != nil {
			sum := new(big.Rat).Add(cur, coeff)
			if sum.Sign() == 0 {
				delete(bucket, coeffKey)
			} else {
				bucket[coeffKey] = sum
			}
		} else {
			bucket[coeffKey] = new(big.Rat).Set(coeff)
		}
	}
	for zExp, coeffPoly := range byExp {
		out[zExp] = NewRationalFunc(densePolyToPolyMV(coeffPoly), polyOne).Simplify()
	}
	return out, true
}

func rationalFuncToUnivariateCoeffMapInVar(r *RationalFunc, varName string) (map[int]*RationalFunc, bool) {
	if r == nil {
		return map[int]*RationalFunc{}, true
	}
	if r.Den == nil || r.Den.IsZero() || polyMVDegreeInVar(r.Den, varName) > 0 {
		return nil, false
	}
	numMap, ok := polyMVToUnivariateCoeffMapInVar(r.Num, varName)
	if !ok {
		return nil, false
	}
	denConst := NewRationalFunc(r.Den, polyOne).Simplify()
	out := make(map[int]*RationalFunc, len(numMap))
	for exp, coeff := range numMap {
		out[exp] = coeff.Div(denConst).Simplify()
	}
	return out, true
}

func polyOverFieldToBivar(p *PolyOverField, xVar, zVar string) (*bivarPoly, error) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return newBivarPoly(), nil
	}
	if p.Var != xVar && p.Var != "" {
		return nil, fmt.Errorf("polynomial variable mismatch: expected %s, got %s", xVar, p.Var)
	}

	out := newBivarPoly()
	appendCoeff := func(xExp int, coeff *RationalFunc) error {
		coeffMap, ok := rationalFuncToUnivariateCoeffMapInVar(coeff, zVar)
		if !ok {
			return fmt.Errorf("unsupported coefficient for Czichowski backend (must be polynomial in %s)", zVar)
		}
		for zExp, c := range coeffMap {
			if c == nil || c.IsZero() {
				continue
			}
			m := bivarMonomial{X: xExp, Z: zExp}
			if cur, exists := out.terms[m]; exists {
				sum := cur.Add(c).Simplify()
				if sum.IsZero() {
					delete(out.terms, m)
				} else {
					out.terms[m] = sum
				}
			} else {
				out.terms[m] = c.Simplify()
			}
		}
		return nil
	}

	if p.Const != nil {
		if err := appendCoeff(0, p.Const); err != nil {
			return nil, err
		}
	}
	for t := p.Head; t != nil; t = t.Next {
		if err := appendCoeff(t.Exp, t.Coeff); err != nil {
			return nil, err
		}
	}

	return out, nil
}

func bivarToUnivariatePOFInZ(p *bivarPoly, zVar string) (*PolyOverField, error) {
	if p == nil || p.isZero() {
		return NewPolyOverFieldZero(), nil
	}
	out := NewPolyOverFieldZero()
	for m, c := range p.terms {
		if m.X != 0 {
			return nil, fmt.Errorf("non-elimination polynomial still depends on x")
		}
		term := NewPolyOverFieldMonomial(zVar, c.Simplify(), m.Z)
		out = out.Add(term)
	}
	out, _, err := PolyMonic(out)
	if err != nil {
		return nil, err
	}
	return out, nil
}

// CzichowskiEliminant computes an eliminant in z for the ideal <den(x), poly(x,z)>
// using a Buchberger Grobner basis with pure lex order x > z.
func CzichowskiEliminant(den, poly *PolyOverField, xVar, zVar string) (*PolyOverField, error) {
	f, err := polyOverFieldToBivar(den, xVar, zVar)
	if err != nil {
		return nil, fmt.Errorf("CzichowskiEliminant: denominator conversion failed: %w", err)
	}
	g, err := polyOverFieldToBivar(poly, xVar, zVar)
	if err != nil {
		return nil, fmt.Errorf("CzichowskiEliminant: second polynomial conversion failed: %w", err)
	}

	gb, err := buchbergerLexXThenZ([]*bivarPoly{f, g})
	if err != nil {
		return nil, err
	}
	var best *bivarPoly
	for _, p := range gb {
		if p == nil || p.isZero() {
			continue
		}
		isElim := true
		for m := range p.terms {
			if m.X != 0 {
				isElim = false
				break
			}
		}
		if !isElim {
			continue
		}
		if best == nil {
			best = p
			continue
		}
		lmBest, _, _ := best.leadingTerm()
		lmP, _, _ := p.leadingTerm()
		if compareLexXThenZ(lmP, lmBest) < 0 {
			best = p
		}
	}
	if best == nil {
		return nil, fmt.Errorf("CzichowskiEliminant: no elimination polynomial in Grobner basis")
	}
	return bivarToUnivariatePOFInZ(best, zVar)
}
