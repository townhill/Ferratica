package polynomial

import (
	"fmt"
	"math/big"
	"time"
)

// Phase B′ closure: build the splitting field of f as a TOWER (never flattened to an absolute
// simple field) by splitting the largest orbit once and then adjoining each remaining orbit's
// roots RELATIVELY over the growing tower. Flattening to one absolute generator is what makes the
// minimal-polynomial coefficients explode (the deg-6 orbit's absolute min poly has coefficients
// > 10^308); the tower keeps every level's defining polynomial small, so each relative
// factorization is cheap (a degree-3 orbit splits over the dim-24 K_6 in 0.3s; the norm-216 step
// over the dim-72 tower is 0.5s). This is the relative-compositum strategy of
// "More Efficient Algorithms for the Mixed Common Field.md".
//
// Soundness: construction is exact (factorization over the nested extension + triangular
// reduction). Every returned root is verified to satisfy f in the common field.

const splitFieldTowerMaxLevels = 24

// compositumTowerNormDegreeBudget caps the degree of the ℚ-norm factored at any single relative
// adjunction (= orbit-factor degree · current tower dim). Generous enough for the mixed 2x3
// corpus (P_3 over dim-144 ⇒ 432; P_2 over dim-288 ⇒ 576) while still a hard never-hang bound.
var compositumTowerNormDegreeBudget = 800

// BuildSplittingFieldViaTower builds the splitting field of f over ℚ as a tower of simple
// extensions, with every root of f returned as an exact coordinate vector in the tower monomial
// basis. dimBudget, tower-level count, and per-adjunction norm degree are deterministic
// never-hang guards. Returns ok=false (typed decline) on structural overrun.
// deadline is retained for source compatibility and is deliberately ignored.
func BuildSplittingFieldViaTower(f *PolyOverField, mainVar string, dimBudget int, deadline time.Time) (*SplitField, bool, error) {
	_ = deadline
	return buildSplittingFieldViaTowerOpt(f, mainVar, dimBudget, false)
}

// buildSplittingFieldViaTowerOpt is BuildSplittingFieldViaTower with the choice of factorization:
// complete=false is the unshifted route, complete=true Trager's shifted factorization for the
// first orbit's field and for every relative adjunction. The unshifted route is tried first and
// the shifted one only when the field certificate REFUTES its tower (see the end of the
// function), so the corpus pays the shift only where the plain norm built a product of fields.
func buildSplittingFieldViaTowerOpt(f *PolyOverField, mainVar string, dimBudget int, complete bool) (*SplitField, bool, error) {
	if f == nil || f.Degree() < 1 {
		return nil, false, fmt.Errorf("BuildSplittingFieldViaTower: need degree ≥ 1")
	}
	if mainVar == "" {
		mainVar = f.Var
	}
	factors, err := FactorUnivariateQ(f)
	if err != nil {
		return nil, false, fmt.Errorf("BuildSplittingFieldViaTower: factor: %w", err)
	}
	var orbits []*PolyOverField
	for _, fa := range factors {
		if fa != nil && fa.Degree() >= 1 {
			orbits = append(orbits, fa)
		}
	}
	if len(orbits) == 0 {
		return nil, false, fmt.Errorf("BuildSplittingFieldViaTower: no nonconstant factors")
	}
	// Largest orbit first: build its full splitting field, then adjoin the rest relatively.
	sortPolysDescDegree(orbits)

	var sf *SplitField
	var ok bool
	var ferr error
	if complete {
		sf, ok, ferr = BuildSplitFieldComplete(orbits[0], orbits[0].Var, dimBudget)
	} else {
		sf, ok, ferr = BuildSplitField(orbits[0], orbits[0].Var, dimBudget)
	}
	if ferr != nil {
		return nil, false, ferr
	}
	if !ok || sf == nil {
		return nil, false, nil
	}
	allRoots := make([][]*big.Rat, 0, f.Degree())
	allRoots = append(allRoots, sf.Roots...)

	for _, P := range orbits[1:] {
		nsf, proots, ok2, perr := splitPolyOverTower(P, mainVar, sf, dimBudget, &allRoots, complete)
		if perr != nil {
			return nil, false, perr
		}
		if !ok2 {
			return nil, false, nil
		}
		sf = nsf
		allRoots = append(allRoots, proots...)
	}

	// Soundness: the relative adjunctions above use the unshifted factorization, which adjoins a
	// factor again when its root is in the tower but is not a generator or a pairwise product of
	// generators ((343z^6+49z^3+2)(z^2+3): ω supplies √−3, yet z^2+3 was adjoined as a fourth
	// level, "dim 72" for a field of degree 36). The finished tower must be a FIELD
	// (tower_field_certificate.go); a tower that is not certified one declines. The first orbit's
	// field was certified by BuildSplitField and its verdict is cached, so a single orbit pays
	// nothing here.
	if !sf.ext.certifiedField() {
		if !complete && sf.ext.fieldRefuted() {
			// A product of fields, not a budget decline: the shifted factorization sees the
			// roots the plain norm missed, so the whole tower is rebuilt with it once.
			return buildSplittingFieldViaTowerOpt(f, mainVar, dimBudget, true)
		}
		return nil, false, nil
	}
	sf.Roots = allRoots
	// Soundness: every collected root must satisfy f in the common field.
	for _, r := range allRoots {
		val, vok := sf.EvalRationalPolyAtRoot(f, r)
		if !vok || !sf.IsZeroVec(val) {
			return nil, false, fmt.Errorf("BuildSplittingFieldViaTower: a root fails f in K (construction bug)")
		}
	}
	return sf, true, nil
}

// splitPolyOverTower extends sf's tower until P splits completely, returning the extended field
// and P's roots as coordinate vectors in the (final) tower basis. Roots collected earlier
// (passed via allRoots) are re-mapped into each extended basis so they stay consistent.
func splitPolyOverTower(P *PolyOverField, mainVar string, sf *SplitField, dimBudget int, allRoots *[][]*big.Rat, forceShift bool) (*SplitField, [][]*big.Rat, bool, error) {
	letters := "abcdefghijklmnopqrstuvwxyz"
	for {
		if P.Degree()*sf.Dim > compositumTowerNormDegreeBudget {
			return nil, nil, false, nil
		}
		var facs []*PolyOverField
		var err error
		if len(sf.ext.Levels) >= 2 && P.Degree()*sf.Dim > shiftedNormDegreeCeiling {
			// Past the ceiling the norm of P over the whole tower gets no shift and cannot see a
			// split; the prefixes and a radical top level can (tower_prefix_factorization.go).
			facs, err = factorOverTowerThroughPrefixes(P, sf, forceShift)
		} else {
			facs, err = factorOverNestedExtensionOpt(P, sf.ext, P.Var, forceShift)
		}
		if err != nil {
			return nil, nil, false, err
		}
		var nonlinear *PolyOverField
		for _, fa := range facs {
			if fa != nil && fa.Degree() >= 2 {
				nonlinear = fa
				break
			}
		}
		if nonlinear == nil {
			// P splits over the current tower: collect its roots.
			var proots [][]*big.Rat
			seen := map[string]bool{}
			for _, fa := range facs {
				if fa == nil || fa.Degree() != 1 {
					continue
				}
				// The shifted factorization's linear factors carry tower-valued leading
				// coefficients; linearFactorRootCoords inverts them in the field (k6eu).
				coords, ok := sf.linearFactorRootCoords(fa)
				if !ok {
					return nil, nil, false, nil
				}
				key := coordKey(coords)
				if seen[key] {
					continue
				}
				seen[key] = true
				proots = append(proots, coords)
			}
			return sf, proots, true, nil
		}
		// Adjoin a root of the nonlinear factor: a new tower level.
		if len(sf.ext.Levels) >= splitFieldTowerMaxLevels {
			return nil, nil, false, nil
		}
		newDim := sf.Dim * nonlinear.Degree()
		if newDim > dimBudget {
			return nil, nil, false, nil
		}
		nv := string(letters[len(sf.ext.Levels)])
		newExt := &NestedAlgebraicExtension{Levels: append([]*AlgebraicExtensionLevel{}, sf.ext.Levels...)}
		newExt.Levels = append(newExt.Levels, &AlgebraicExtensionLevel{
			Var:     nv,
			MinPoly: RenameMainVarPolyOverField(nonlinear, nv),
			Degree:  nonlinear.Degree(),
		})
		newSF := splitFieldShellFromExt(newExt)
		// Re-map all previously collected roots into the extended basis.
		for k := range *allRoots {
			rm, ok := remapTowerCoords((*allRoots)[k], sf, newSF)
			if !ok {
				return nil, nil, false, nil
			}
			(*allRoots)[k] = rm
		}
		sf = newSF
	}
}

// splitFieldShellFromExt builds a SplitField (vars/degs/monomials, no roots) for a tower.
func splitFieldShellFromExt(ext *NestedAlgebraicExtension) *SplitField {
	vars := make([]string, len(ext.Levels))
	degs := make([]int, len(ext.Levels))
	for i, lv := range ext.Levels {
		vars[i] = lv.Var
		degs[i] = lv.Degree
	}
	monos := enumerateTowerMonomials(degs)
	return &SplitField{Vars: vars, Degs: degs, Dim: len(monos), Monos: monos, ext: ext}
}

// remapTowerCoords re-expresses a tower element (coordinate vector in oldSF's monomial basis) in
// newSF's basis, where newSF extends oldSF by additional variables. The element is reconstructed
// as a PolyMV over the old variables (which the new variables do not appear in) and re-reduced.
func remapTowerCoords(old []*big.Rat, oldSF, newSF *SplitField) ([]*big.Rat, bool) {
	mv := oldSF.coordsToPolyMV(old)
	return polyMVToTowerCoords(mv, newSF)
}

func sortPolysDescDegree(ps []*PolyOverField) {
	for i := 1; i < len(ps); i++ {
		for j := i; j > 0 && ps[j-1].Degree() < ps[j].Degree(); j-- {
			ps[j-1], ps[j] = ps[j], ps[j-1]
		}
	}
}
