package polynomial

import (
	"fmt"
	"math/big"
	"math/bits"
	"strings"
)

// The determinant of a matrix with symbols. Expansion by minors along the rows visits every set of k columns once: the
// minor of the first k rows on those columns is the sum over the last row of entries times minors of order k-1. That is
// 2^n minors at most in place of n! products, no division, and only the sets that the zeros of a sparse matrix leave.
// A matrix of numbers goes to ratDet, and one too large for the minors to fraction-free elimination over the
// polynomials (Bareiss), where every division is exact.

const (
	// symbolicDetPlain is the largest order for which symbolicDet expands on strings, whose form is kept.
	symbolicDetPlain = 3
	// detMinorLimit is the number of minors after which polynomials go to elimination.
	detMinorLimit = 20000
	// detTermLimit stops a determinant whose expansion has more terms than anyone can read.
	detTermLimit = 2_000_000
	// detDenominatorLimit bounds the number of terms of the common denominator of a determinant.
	detDenominatorLimit = 500
	// minorDetPlain is the largest order for which minorDet simplifies every minor on its own.
	minorDetPlain = 5
	// detSimplifyTerms is the length up to which kernelDet gives its value to the simplifier.
	detSimplifyTerms = 60
)

// exactDet is the determinant of a matrix of rational functions with rational coefficients, in the form of
// simplifyMultivariateExpr; ok is false for entries of another kind.
func exactDet(A [][]string) (text string, ok bool, err error) {
	g := newSpGens()
	n := len(A)
	rows := make([][]*spPoly, n)
	denominators := spConst(big.NewRat(1, 1))
	size := 1
	for i, row := range A {
		fractions := make([]*spFraction, n)
		common := spConst(big.NewRat(1, 1))
		for j, entry := range row {
			e, err := parseStandaloneExpr(entry)
			if err != nil {
				return "", false, err
			}
			f, err := spFractionFromAST(e, spPolynomialLeaf(g))
			if err != nil || f.den.isZero() {
				return "", false, nil
			}
			if _, constant := spRationalConstant(f.den); !constant {
				if n <= symbolicDetPlain+1 {
					return "", false, nil // the form of a sum of fractions is kept there
				}
				if known, err := common.mul(f.den); err == nil && !spEqual(common, f.den) {
					common = known
				}
			}
			fractions[j] = f
		}
		if size *= max(1, len(common.terms)); size > detDenominatorLimit {
			text, err := kernelDet(A, 0) // over one denominator it is unreadable, and slow
			return text, err == nil, err
		}
		rows[i] = make([]*spPoly, n)
		for j, f := range fractions {
			product, err := f.num.mul(common)
			if err != nil {
				return "", false, nil
			}
			quotient, exact := spDivideExact(product, f.den, g)
			if !exact {
				return "", false, nil
			}
			rows[i][j] = quotient
		}
		if denominators, err = denominators.mul(common); err != nil {
			return "", false, nil
		}
	}
	if gi, holds := g.index["i"]; holds {
		for _, row := range rows {
			for j := range row {
				row[j] = row[j].reduceImaginaryUnit(gi)
			}
		}
	}
	det, err := spDet(rows, g)
	if err != nil {
		return "", false, err
	}
	if _, constant := spRationalConstant(denominators); constant {
		text, _ := det.format(g)
		return text, true, nil
	}
	quotient := NewRationalFunc(spToPolyMV(det, g), spToPolyMV(denominators, g))
	c := newExCtx()
	c.g = g
	return c.format(quotient), true, nil
}

// spDivideExact is a/b for polynomials, when b divides a.
func spDivideExact(a, b *spPoly, g *spGens) (*spPoly, bool) {
	if q, constant := spRationalConstant(b); constant {
		out := a.clone()
		out.scaleBy(new(big.Rat).Inv(q))
		return out, true
	}
	if a.isZero() {
		return a, true
	}
	quotient, err := PolyMVExactDiv(spToPolyMV(a, g), spToPolyMV(b, g))
	if err != nil {
		return nil, false
	}
	out, err := spFromPolyMV(quotient, g)
	return out, err == nil
}

// spDet is the determinant of a square matrix of polynomials.
func spDet(rows [][]*spPoly, g *spGens) (*spPoly, error) {
	n := len(rows)
	imaginary, hasImaginary := g.index["i"]
	if n > 63 {
		return spBareiss(rows, g)
	}
	minors := map[uint64]*spPoly{0: spConst(big.NewRat(1, 1))}
	visited, terms := 0, 0
	for _, row := range rows {
		next := map[uint64]*spPoly{}
		for set, minor := range minors {
			for j, entry := range row {
				bit := uint64(1) << j
				if set&bit != 0 || entry.isZero() {
					continue
				}
				product, err := minor.mul(entry)
				if err != nil {
					return nil, err
				}
				if hasImaginary {
					product = product.reduceImaginaryUnit(imaginary)
				}
				sign := 1
				if bits.OnesCount64(set>>(j+1))%2 == 1 { // columns to the right of j that are taken already
					sign = -1
				}
				if old := next[set|bit]; old != nil {
					product = old.add(product, sign)
				} else if sign < 0 {
					product = product.neg()
				}
				next[set|bit] = product
			}
		}
		terms = 0
		for set, minor := range next {
			if minor.isZero() {
				delete(next, set)
			}
			terms += len(minor.terms)
		}
		if terms > detTermLimit {
			return nil, fmt.Errorf("the determinant has too many terms to be written out")
		}
		if visited += len(next); visited > detMinorLimit {
			return spBareiss(rows, g)
		}
		minors = next
	}
	if det := minors[uint64(1)<<n-1]; det != nil {
		return det, nil
	}
	return spZero(), nil
}

// spBareiss is the determinant by fraction-free elimination.
func spBareiss(rows [][]*spPoly, g *spGens) (*spPoly, error) {
	if _, imaginary := g.index["i"]; imaginary {
		return nil, fmt.Errorf("the determinant of a matrix of this size with i in it is not supported")
	}
	n := len(rows)
	M := make([][]*spPoly, n)
	for i := range rows {
		M[i] = append([]*spPoly(nil), rows[i]...)
	}
	sign, previous := 1, spConst(big.NewRat(1, 1))
	for k := 0; k < n-1; k++ {
		best := -1
		for i := k; i < n; i++ {
			if !M[i][k].isZero() && (best < 0 || len(M[i][k].terms) < len(M[best][k].terms)) {
				best = i
			}
		}
		if best < 0 {
			return spZero(), nil
		}
		if best != k {
			M[k], M[best] = M[best], M[k]
			sign = -sign
		}
		for i := k + 1; i < n; i++ {
			for j := k + 1; j < n; j++ {
				a, err := M[k][k].mul(M[i][j])
				if err != nil {
					return nil, err
				}
				b, err := M[i][k].mul(M[k][j])
				if err != nil {
					return nil, err
				}
				d := a.add(b, -1)
				if len(d.terms) > detTermLimit {
					return nil, fmt.Errorf("the determinant has too many terms to be written out")
				}
				quotient, exact := spDivideExact(d, previous, g)
				if !exact {
					return nil, fmt.Errorf("an elimination step of the determinant was not exact")
				}
				M[i][j] = quotient
			}
		}
		previous = M[k][k]
	}
	det := M[n-1][n-1]
	if sign < 0 {
		det = det.neg()
	}
	return det, nil
}

// kernelDet is the determinant with every function and every reciprocal of a sum as a symbol of its own. The
// identities between those, such as sin(x)^2 + cos(x)^2 = 1, are left to the simplifier at the end, which gets a value of
// up to simplify terms.
func kernelDet(A [][]string, simplify int) (string, error) {
	g := newSpGens()
	g.reduceRoots = true
	rows := make([][]*spPoly, len(A))
	for i, row := range A {
		rows[i] = make([]*spPoly, len(row))
		for j, entry := range row {
			e, err := parseStandaloneExpr(entry)
			if err != nil {
				return "", err
			}
			if rows[i][j], err = spFromAST(e, g, true); err != nil {
				return "", err
			}
			rows[i][j] = cancelInverses(rows[i][j], g)
		}
	}
	det, err := spDet(rows, g)
	if err != nil {
		return "", err
	}
	det = cancelInverses(reduceNumberRoots(det, g), g)
	text, terms := det.format(g)
	if terms <= simplify {
		return simplifyMultivariateExpr(text)
	}
	return text, nil
}

// numericDet is the determinant of a matrix of rational numbers.
func numericDet(A [][]string) (string, bool) {
	Q := make([][]*big.Rat, len(A))
	for i, row := range A {
		Q[i] = make([]*big.Rat, len(row))
		for j, entry := range row {
			q, ok := evalNumericRatMust(strings.TrimSpace(entry))
			if !ok {
				return "", false
			}
			Q[i][j] = q
		}
	}
	return formatRat(ratDet(Q)), true
}

// minorDet is symbolicDet by minors that are kept, for entries that are no rational functions.
func minorDet(A [][]string) (string, error) {
	n := len(A)
	if n > minorDetPlain {
		return kernelDet(A, detSimplifyTerms)
	}
	kept := map[uint64]string{}
	var minor func(row int, free uint64) (string, error)
	minor = func(row int, free uint64) (string, error) {
		if text, known := kept[free]; known {
			return text, nil
		}
		var rest [][]string
		if n-row <= symbolicDetPlain {
			for i := row; i < n; i++ {
				var r []string
				for j := range n {
					if free&(1<<j) != 0 {
						r = append(r, A[i][j])
					}
				}
				rest = append(rest, r)
			}
			text, err := symbolicDet(rest)
			kept[free] = text
			return text, err
		}
		terms, position := []string{}, 0
		for j := range n {
			if free&(1<<j) == 0 {
				continue
			}
			position++
			if symbolicIsZero(A[row][j]) {
				continue
			}
			value, err := minor(row+1, free&^(1<<j))
			if err != nil {
				return "", err
			}
			if position%2 == 0 {
				if value, err = symbolicNeg(value); err != nil {
					return "", err
				}
			}
			term, err := symbolicMul(A[row][j], value)
			if err != nil {
				return "", err
			}
			terms = append(terms, term)
		}
		text, err := symbolicSum(terms)
		kept[free] = text
		return text, err
	}
	return minor(0, uint64(1)<<n-1)
}
