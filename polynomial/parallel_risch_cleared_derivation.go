package polynomial

import "math/big"

// clearedDerivation evaluates the cleared derivation D̄ = clearDen * D of Bronstein Ch.10 on
// polynomials WITHOUT rational-function arithmetic (Ferratica-jcaur).
//
// derivClearedPolyMV computes D(p) as a rational function, multiplies by clearDen and cancels: one
// multivariate gcd per term of p. On the polynomial ring D̄ is a derivation, so it is determined
// by its values on the generators:
//
//	D̄(p) = sum over v of (dp/dv) * D̄(v),
//
// and each D̄(v) is a polynomial exactly when derivClearedPolyMV accepts the generator v. The
// generator images are taken from derivClearedPolyMV itself, so both functions agree wherever
// every generator of p with a nonzero derivative has a polynomial image; the rest is ring
// arithmetic. Where some generator image is not a polynomial (clearDen does not clear that
// derivative), apply defers to derivClearedPolyMV, which may still succeed through cancellation
// between terms.
//
// The extactic Darboux search applies D̄ thirty times per variable pair to entries that grow
// with every application; this is what made it the cost centre of the rows in the bead (11-19 s
// of 15-30 s).
type clearedDerivation struct {
	field    *DifferentialField
	clearDen *PolyMV
	// images caches D̄(v); a nil entry records that D̄(v) is not a polynomial.
	images map[string]*PolyMV
	// meter is charged with every product before it is formed (Ferratica-vwik0); nil means
	// unmetered. Once it has tripped apply reports false, which then means "abandoned".
	meter *fieldWorkMeter
}

func newClearedDerivation(field *DifferentialField, clearDen *PolyMV, meter *fieldWorkMeter) *clearedDerivation {
	return &clearedDerivation{field: field, clearDen: clearDen, images: map[string]*PolyMV{}, meter: meter}
}

// generatorImage returns D̄(v) for a generator with a nonzero derivative, and false when it is
// not a polynomial.
func (d *clearedDerivation) generatorImage(v string) (*PolyMV, bool) {
	if img, cached := d.images[v]; cached {
		return img, img != nil
	}
	img, ok := derivClearedPolyMV(d.field, d.clearDen, NewPolyVar(v))
	if !ok || img == nil {
		d.images[v] = nil
		return nil, false
	}
	d.images[v] = img
	return img, true
}

// apply returns D̄(p), with the contract of derivClearedPolyMV: false when the result is not a
// polynomial, and false as well when the meter has tripped (d.meter.err() tells the two apart).
func (d *clearedDerivation) apply(p *PolyMV) (*PolyMV, bool) {
	if d == nil || d.field == nil || d.field.DerivOp == nil || d.clearDen == nil || d.clearDen.IsZero() {
		return nil, false
	}
	if out, ok := d.applyPolynomial(p); ok {
		return out, true
	}
	if d.meter.err() != nil {
		return nil, false
	}
	return derivClearedPolyMV(d.field, d.clearDen, p)
}

// applyPolynomial is the generator-wise evaluation. It follows the recursion of
// DiffOperator.DerivPolyMV: for p = sum c_e v^e,
//
//	D̄(p) = sum D̄(c_e) v^e + (sum e c_e v^(e-1)) * D̄(v).
//
// It reports false when it needs a generator image that is not a polynomial.
func (d *clearedDerivation) applyPolynomial(p *PolyMV) (*PolyMV, bool) {
	if p == nil || p.IsZero() || p.Var == "" {
		return polyZero, true
	}
	if d.meter.chargePolyMVs(p) != nil {
		return nil, false
	}
	varDeriv := d.field.DerivOp.VarDeriv[p.Var]
	differentiates := varDeriv != nil && !varDeriv.IsZero()

	coefficientPart := polyZero
	partial := polyZero
	for t := p.Head; t != nil; t = t.Next {
		dCoeff, ok := d.applyPolynomial(t.Coeff)
		if !ok {
			return nil, false
		}
		if !dCoeff.IsZero() {
			coefficientPart = coefficientPart.Add(dCoeff.Mul(newPolyVarExp(p.Var, t.Exp)))
		}
		if differentiates && t.Exp > 0 {
			term := t.Coeff.Mul(newPolyVarExp(p.Var, t.Exp-1))
			partial = partial.Add(term.Mul(NewPolyConst(big.NewRat(int64(t.Exp), 1))))
		}
	}
	if partial.IsZero() {
		return coefficientPart, true
	}
	image, ok := d.generatorImage(p.Var)
	if !ok || d.meter.chargePolyMVProduct(partial, image) != nil {
		return nil, false
	}
	return coefficientPart.Add(partial.Mul(image)), true
}

// polyMVMatrixDeterminantMaxMemoSize bounds the matrices the memoized expansion handles: the
// column sets are bit masks of one machine word. Larger matrices use the plain expansion.
const polyMVMatrixDeterminantMaxMemoSize = 62

// polyMVMatrixDeterminantMemoized is the Laplace expansion of polyMVMatrixDeterminant with every
// minor computed once (Ferratica-jcaur). minor(r, S) is the determinant of rows 0..r
// restricted to the column set S (|S| = r+1), expanded along its last row:
//
//	minor(r, S) = sum over c in S of (-1)^(r + pos_S(c)) * M[r][c] * minor(r-1, S \ {c}).
//
// A matrix of size n has 2^n - 1 such minors, against the n! products of the plain expansion.
// The minors that are reused most are those of the first rows; the extactic matrix has its
// smallest entries there (row k holds k-th derivatives). The value is the same determinant: the
// expansion is exact ring arithmetic. Every product is charged to meter before it is formed
// (Ferratica-vwik0); once the meter has tripped the result is nil, never a partial sum.
func polyMVMatrixDeterminantMemoized(matrix [][]*PolyMV, meter *fieldWorkMeter) *PolyMV {
	n := len(matrix)
	memo := map[uint64]*PolyMV{}
	var minor func(row int, cols uint64) *PolyMV
	minor = func(row int, cols uint64) *PolyMV {
		if cached, ok := memo[cols]; ok {
			return cached
		}
		out := polyZero
		position := 0
		for c := 0; c < n; c++ {
			bit := uint64(1) << uint(c)
			if cols&bit == 0 {
				continue
			}
			entry := matrix[row][c]
			negative := (row+position)%2 == 1
			position++
			if entry == nil || entry.IsZero() {
				continue
			}
			term := entry
			if row > 0 {
				sub := minor(row-1, cols&^bit)
				if sub == nil || meter.chargePolyMVProduct(entry, sub) != nil {
					return nil
				}
				if sub.IsZero() {
					continue
				}
				term = entry.Mul(sub)
			}
			if negative {
				term = term.Neg()
			}
			out = out.Add(term)
		}
		memo[cols] = out
		return out
	}
	return minor(n-1, (uint64(1)<<uint(n))-1)
}
