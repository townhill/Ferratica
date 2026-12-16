package polynomial

import (
	"math/big"
)

// AdjoinRootOfPolynomial extends the field sf by ONE root of P and returns that root
// (Ferratica-y7kl).
//
// P is a polynomial over Q in its own main variable, which must not be a tower variable of sf. If P
// already has a root in sf, sf is returned unchanged together with it. Otherwise one root of a
// least-degree irreducible factor of P over the current tower is adjoined as a NEW top level, exactly
// as splitPolyOverTower adjoins a level, but WITHOUT going on to split P: the resulting field is
// sf(r) and not the splitting field, which is what a caller that needs a single root of P (a
// Weierstrass model of y^3 = M(x), say) wants. Adjoining the remaining roots would multiply the
// dimension by up to deg P − 1 for nothing.
//
// carry holds elements of sf (coordinate vectors in sf's basis) that the caller must keep using, for
// instance the residues; they are returned re-expressed in the extended basis, in the same order.
// sf.Roots are re-expressed the same way and stored on the returned field.
//
// ok=false is a decline: a budget overrun (dimBudget, the tower-level bound or the norm-degree bound,
// all deterministic) or a factorization failure. Nothing is guessed.
func AdjoinRootOfPolynomial(
	P *PolyOverField,
	sf *SplitField,
	carry [][]*big.Rat,
	dimBudget int,
) (newSF *SplitField, carried [][]*big.Rat, root []*big.Rat, ok bool, err error) {
	if P == nil || P.Degree() < 1 || sf == nil || sf.ext == nil {
		return nil, nil, nil, false, nil
	}
	if P.Degree()*sf.Dim > compositumTowerNormDegreeBudget {
		return nil, nil, nil, false, nil
	}
	// Forced shift, as in RootsOfPolynomialInField (Ferratica-qb3t): the unshifted norm
	// method cannot split P in Q[x] over a tower of degree > 1 (N(P) = P^[L:Q] is never
	// squarefree), so it would miss a root already in sf and adjoin a REDUCIBLE factor as a new
	// level, which is then not a field.
	facs, ferr := factorOverNestedExtensionOpt(P, sf.ext, P.Var, true)
	if ferr != nil {
		return nil, nil, nil, false, ferr
	}
	for _, fa := range facs {
		if fa == nil || fa.Degree() != 1 {
			continue
		}
		coords, okC := sf.linearFactorRootCoords(fa)
		if !okC {
			continue
		}
		return sf, carry, coords, true, nil
	}
	var best *PolyOverField
	for _, fa := range facs {
		if fa != nil && fa.Degree() >= 2 && (best == nil || fa.Degree() < best.Degree()) {
			best = fa
		}
	}
	if best == nil {
		return nil, nil, nil, false, nil
	}
	if len(sf.ext.Levels) >= splitFieldTowerMaxLevels {
		return nil, nil, nil, false, nil
	}
	if sf.Dim*best.Degree() > dimBudget {
		return nil, nil, nil, false, nil
	}
	letters := "abcdefghijklmnopqrstuvwxyz"
	nv := string(letters[len(sf.ext.Levels)])
	ext := &NestedAlgebraicExtension{Levels: append([]*AlgebraicExtensionLevel{}, sf.ext.Levels...)}
	ext.Levels = append(ext.Levels, &AlgebraicExtensionLevel{
		Var:     nv,
		MinPoly: RenameMainVarPolyOverField(best, nv),
		Degree:  best.Degree(),
	})
	// The forced shift above is complete only while its shifted norm becomes squarefree within the
	// shift loop's bounds; past them factorOverTower falls back to the unshifted norm, whose
	// "irreducible" verdict is not one. The extended tower must be a FIELD
	// (tower_field_certificate.go), so it is certified before any element is re-expressed in it.
	if !ext.certifiedField() {
		return nil, nil, nil, false, nil
	}
	out := splitFieldShellFromExt(ext)
	carried = make([][]*big.Rat, len(carry))
	for i, v := range carry {
		rm, okR := remapTowerCoords(v, sf, out)
		if !okR {
			return nil, nil, nil, false, nil
		}
		carried[i] = rm
	}
	out.Roots = make([][]*big.Rat, len(sf.Roots))
	for i, v := range sf.Roots {
		rm, okR := remapTowerCoords(v, sf, out)
		if !okR {
			return nil, nil, nil, false, nil
		}
		out.Roots[i] = rm
	}
	rootCoords, okC := polyMVToTowerCoords(NewPolyVar(nv), out)
	if !okC {
		return nil, nil, nil, false, nil
	}
	return out, carried, rootCoords, true, nil
}
