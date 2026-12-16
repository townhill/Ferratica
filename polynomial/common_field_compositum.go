package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"time"
)

// Phase B′ wiring (steps 2–3): build the splitting field of f as a SINGLE simple extension by
// merging the per-orbit splitting fields with Compositum, and carry every root of f into that
// common field as an exact coordinate vector. This replaces the tower-factoring BuildSplitField
// on the hard inputs (the mixed 2x3 corpus, ℚ-dim ~144), where the iterated tower norm does not
// finish: each merge is one primitive-element resultant + one ℚ-factorization instead.

// compositumResultantDegreeBudget caps the degree of the primitive-element resultant factored at
// any single Compositum merge (= running-field dim · orbit dim). It bounds the per-merge cost
// structurally before entering one exact factorization. Tuned to allow
// a clean degree-6 ⋅ degree-24 → 144 merge while declining the mixed 2x3 corpus's naive
// degree-288 merge until subfield-skip + reduction land it under budget.
var compositumResultantDegreeBudget = 160

// SimpleField is the splitting field of a polynomial presented as ℚ[t]/(MinPoly), with every
// root carried as an exact coordinate vector in the power basis 1, t, …, t^{Dim-1}.
type SimpleField struct {
	MinPoly *PolyOverField // absolute minimal polynomial of the generator, in var "t"
	Dim     int            // [K:ℚ] = deg(MinPoly)
	Roots   [][]*big.Rat   // each root of the input polynomial as a coordinate vector (length Dim)
}

type orbitSimpleField struct {
	Factor  *PolyOverField
	MinPoly *PolyOverField
	Roots   []*PolyOverField
	Dim     int
}

// evalPoly evaluates a rational-coefficient polynomial sigma (in t) at x ∈ L via Horner.
func (L *lField) evalPoly(sigma, x *PolyOverField) (*PolyOverField, bool) {
	coef, _, ok := rationalCoeffsByDegree(sigma)
	if !ok {
		return nil, false
	}
	return L.evalRat(coef, x), true
}

// BuildSplittingFieldViaCompositum builds the splitting field of f via per-orbit fields merged
// by Compositum. dimBudget caps both each per-orbit tower and the running compositum;
// resultant degree, tower degree, LLL candidate count, and coefficient height bound each
// exact stage structurally. Returns ok=false on any budget/scope overrun. Soundness: every
// root is exactly verified to satisfy f in K. deadline is retained for source
// compatibility and is deliberately ignored: scheduler time cannot select a field.
func BuildSplittingFieldViaCompositum(f *PolyOverField, mainVar string, dimBudget int, deadline time.Time) (*SimpleField, bool, error) {
	_ = deadline
	if f == nil || f.Degree() < 1 {
		return nil, false, fmt.Errorf("BuildSplittingFieldViaCompositum: need degree ≥ 1")
	}
	if mainVar == "" {
		mainVar = f.Var
	}
	factors, err := FactorUnivariateQ(f)
	if err != nil {
		return nil, false, fmt.Errorf("BuildSplittingFieldViaCompositum: factor: %w", err)
	}
	var orbits []*PolyOverField
	for _, fa := range factors {
		if fa != nil && fa.Degree() >= 1 {
			orbits = append(orbits, fa)
		}
	}
	if len(orbits) == 0 {
		return nil, false, fmt.Errorf("BuildSplittingFieldViaCompositum: no nonconstant factors")
	}

	orbitsSF := make([]*orbitSimpleField, 0, len(orbits))
	for _, fi := range orbits {
		oi, ok, ferr := buildOrbitSimpleField(fi, dimBudget)
		if ferr != nil {
			return nil, false, ferr
		}
		if !ok || oi == nil {
			return nil, false, nil
		}
		orbitsSF = append(orbitsSF, oi)
	}
	sort.Slice(orbitsSF, func(i, j int) bool {
		if orbitsSF[i].Dim != orbitsSF[j].Dim {
			return orbitsSF[i].Dim > orbitsSF[j].Dim
		}
		return orbitsSF[i].Factor.Degree() > orbitsSF[j].Factor.Degree()
	})

	g := orbitsSF[0].MinPoly // current absolute minimal polynomial (var "t")
	L0 := &lField{g: g, tvar: "t"}
	roots := make([]*PolyOverField, 0, f.Degree()) // each root carried as an element of ℚ[t]/(g)
	for _, rp := range orbitsSF[0].Roots {
		roots = append(roots, L0.reduce(rp))
	}
	remaining := append([]*orbitSimpleField(nil), orbitsSF[1:]...)

	for len(remaining) > 0 {
		absorbed := false
		for i := 0; i < len(remaining); i++ {
			if containedRoots, ok := rootsOfOrbitInSimpleField(g, remaining[i].Factor); ok {
				Lcur := &lField{g: g, tvar: "t"}
				for _, rp := range containedRoots {
					roots = append(roots, Lcur.reduce(rp))
				}
				remaining = append(remaining[:i], remaining[i+1:]...)
				absorbed = true
				break
			}
			if remaining[i].Dim <= 2 && g.Degree()*remaining[i].Dim <= compositumResultantDegreeBudget {
				ng, nroots, ok, err := tryAbsorbOrbitByCompositum(g, roots, remaining[i], dimBudget)
				if err != nil {
					return nil, false, err
				}
				if ok {
					g = ng
					roots = nroots
					remaining = append(remaining[:i], remaining[i+1:]...)
					absorbed = true
					break
				}
			}
		}
		if absorbed {
			continue
		}

		nextIdx := -1
		for i := range remaining {
			if g.Degree()*remaining[i].Dim <= compositumResultantDegreeBudget {
				nextIdx = i
				break
			}
		}
		if nextIdx < 0 {
			return nil, false, nil
		}
		next := remaining[nextIdx]
		remaining = append(remaining[:nextIdx], remaining[nextIdx+1:]...)

		// Bound the per-merge cost: the primitive-element resultant has degree
		// (running dim)·(orbit dim), factored over ℚ. Beyond the budget a single merge can run
		// for minutes — decline UP FRONT from the exact resultant degree. This is the hard
		// never-hang bound; declining is always sound. (Closing the mixed 2x3 corpus, whose
		// naive merge order produces a degree-288 resultant, needs subfield-containment skipping
		// and polredbest coefficient reduction — see plan/bead w8o5.)
		if g.Degree()*next.Dim > compositumResultantDegreeBudget {
			return nil, false, nil
		}
		// Merge ℚ(γ_i) into the running field by a primitive-element compositum.
		comp, ok, cerr := Compositum(g, next.MinPoly, dimBudget)
		if cerr != nil {
			return nil, false, cerr
		}
		if !ok || comp == nil {
			return nil, false, nil
		}
		Lnew := &lField{g: comp.MinPoly, tvar: "t"}
		// Re-map every root already collected through the image of the old generator (AlphaRep).
		for k := range roots {
			mapped, mok := Lnew.evalPoly(roots[k], comp.AlphaRep)
			if !mok {
				return nil, false, nil
			}
			roots[k] = mapped
		}
		// Add this orbit's roots through the image of γ_i (BetaRep).
		for _, rp := range next.Roots {
			mapped, mok := Lnew.evalPoly(rp, comp.BetaRep)
			if !mok {
				return nil, false, nil
			}
			roots = append(roots, mapped)
		}
		g = comp.MinPoly
		if red, rok := reduceSimpleFieldPresentation(g, roots); !rok {
			return nil, false, nil
		} else if red != nil && red.Improved {
			g = red.MinPoly
			roots = red.Elements
		}
	}

	D := g.Degree()
	sf := &SimpleField{MinPoly: g, Dim: D}
	// Convert each root to a coordinate vector and verify it satisfies f in K.
	fCoef, _, okF := rationalCoeffsByDegree(f)
	if !okF {
		return nil, false, nil
	}
	L := &lField{g: g, tvar: "t"}
	for _, rp := range roots {
		val := L.evalRat(fCoef, rp)
		if !val.IsZero() {
			return nil, false, fmt.Errorf("BuildSplittingFieldViaCompositum: a root fails f in K (construction bug)")
		}
		sf.Roots = append(sf.Roots, polyOverFieldToCoordVec(rp, D))
	}
	return sf, true, nil
}

func buildOrbitSimpleField(fi *PolyOverField, dimBudget int) (*orbitSimpleField, bool, error) {
	sfi, ok, ferr := BuildSplitField(fi, fi.Var, dimBudget)
	if ferr != nil {
		return nil, false, ferr
	}
	if !ok || sfi == nil {
		return nil, false, nil
	}
	tpi, pok := TowerAbsolutePrimitive(sfi)
	if !pok {
		return nil, false, nil
	}
	roots := make([]*PolyOverField, 0, len(sfi.Roots))
	for _, r := range sfi.Roots {
		roots = append(roots, ratCoeffsToPolyOverField(tpi.ExpressInGamma(r), "t"))
	}
	if red, rok := reduceSimpleFieldPresentation(tpi.MinPoly, roots); !rok {
		return nil, false, nil
	} else if red != nil && red.Improved {
		tpi.MinPoly = red.MinPoly
		roots = red.Elements
	}
	return &orbitSimpleField{
		Factor:  fi,
		MinPoly: tpi.MinPoly,
		Roots:   roots,
		Dim:     tpi.MinPoly.Degree(),
	}, true, nil
}

func rootsOfOrbitInSimpleField(minPoly, factor *PolyOverField) ([]*PolyOverField, bool) {
	if factor == nil || factor.Degree() < 1 || minPoly == nil {
		return nil, false
	}
	L := &lField{g: minPoly, tvar: "t"}
	if factor.Degree() == 1 {
		root, ok := linearFactorRootInSimpleField(factor, L)
		if !ok {
			return nil, false
		}
		return []*PolyOverField{root}, true
	}
	return nil, false
}

func tryAbsorbOrbitByCompositum(g *PolyOverField, roots []*PolyOverField, next *orbitSimpleField, dimBudget int) (*PolyOverField, []*PolyOverField, bool, error) {
	comp, ok, err := Compositum(g, next.MinPoly, dimBudget)
	if err != nil || !ok || comp == nil {
		return nil, nil, false, err
	}
	if comp.Degree != g.Degree() {
		return nil, nil, false, nil
	}
	Lnew := &lField{g: comp.MinPoly, tvar: "t"}
	mappedRoots := make([]*PolyOverField, 0, len(roots)+len(next.Roots))
	for _, rp := range roots {
		mapped, mok := Lnew.evalPoly(rp, comp.AlphaRep)
		if !mok {
			return nil, nil, false, nil
		}
		mappedRoots = append(mappedRoots, mapped)
	}
	for _, rp := range next.Roots {
		mapped, mok := Lnew.evalPoly(rp, comp.BetaRep)
		if !mok {
			return nil, nil, false, nil
		}
		mappedRoots = append(mappedRoots, mapped)
	}
	if red, rok := reduceSimpleFieldPresentation(comp.MinPoly, mappedRoots); !rok {
		return nil, nil, false, nil
	} else if red != nil && red.Improved {
		return red.MinPoly, red.Elements, true, nil
	}
	return comp.MinPoly, mappedRoots, true, nil
}

func linearFactorRootInSimpleField(lin *PolyOverField, L *lField) (*PolyOverField, bool) {
	lead, ok := rationalFuncToSimpleFieldElement(lin.LeadingCoeff(), L)
	if !ok || lead.IsZero() {
		return nil, false
	}
	c0, ok := rationalFuncToSimpleFieldElement(getConstantTerm(lin), L)
	if !ok {
		return nil, false
	}
	leadInv, ok := L.inv(lead)
	if !ok {
		return nil, false
	}
	return L.reduce(L.mul(c0.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))), leadInv)), true
}

func rationalFuncToSimpleFieldElement(rf *RationalFunc, L *lField) (*PolyOverField, bool) {
	if rf == nil {
		return L.zero(), true
	}
	num := NewPolyOverFieldZero()
	if rf.Num != nil {
		p, err := PolyMVToPolyOverFieldByVar(rf.Num, L.tvar)
		if err != nil || p == nil {
			return nil, false
		}
		num = p
	}
	den := L.one()
	if rf.Den != nil {
		p, err := PolyMVToPolyOverFieldByVar(rf.Den, L.tvar)
		if err != nil || p == nil {
			return nil, false
		}
		den = p
	}
	denInv, ok := L.inv(den)
	if !ok {
		return nil, false
	}
	return L.mul(num, denInv), true
}

// SplitFieldFromSimple converts a simple field presentation into the SplitField coordinate API.
// The tower has one level t with minimal polynomial MinPoly, so existing SplitField arithmetic
// and relation tests remain available to algebraic/ without duplicating code paths.
func SplitFieldFromSimple(sf *SimpleField) *SplitField {
	if sf == nil || sf.MinPoly == nil || sf.Dim < 1 {
		return nil
	}
	ext := NewNestedAlgebraicExtension()
	if sf.Dim > 1 {
		ext.Levels = append(ext.Levels, &AlgebraicExtensionLevel{
			Var:     "t",
			MinPoly: sf.MinPoly,
			Degree:  sf.Dim,
		})
	}
	degs := []int{sf.Dim}
	vars := []string{"t"}
	if sf.Dim == 1 {
		degs = nil
		vars = nil
	}
	roots := make([][]*big.Rat, len(sf.Roots))
	for i := range sf.Roots {
		roots[i] = cloneRatVec(sf.Roots[i])
	}
	return &SplitField{
		Vars:  vars,
		Degs:  degs,
		Dim:   sf.Dim,
		Monos: enumerateTowerMonomials(degs),
		Roots: roots,
		ext:   ext,
	}
}

// polyOverFieldToCoordVec converts a reduced element of ℚ[t]/(g) (degree < dim) into a length-dim
// coordinate vector in the power basis 1, t, …, t^{dim-1}.
func polyOverFieldToCoordVec(p *PolyOverField, dim int) []*big.Rat {
	v := make([]*big.Rat, dim)
	for i := range v {
		v[i] = new(big.Rat)
	}
	coef, _, ok := rationalCoeffsByDegree(p)
	if !ok {
		return v
	}
	for i := 0; i < len(coef) && i < dim; i++ {
		if coef[i] != nil {
			v[i].Set(coef[i])
		}
	}
	return v
}

func cloneRatVec(v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(v))
	for i, x := range v {
		if x == nil {
			out[i] = new(big.Rat)
		} else {
			out[i] = new(big.Rat).Set(x)
		}
	}
	return out
}
