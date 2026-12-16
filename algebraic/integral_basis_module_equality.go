package algebraic

// Exact equality test for two integral bases, as K[x]-modules.
//
// WHY THIS EXISTS. An integral basis is not unique: any unimodular change of basis over K[x]
// gives another integral basis of the same module. So two correct implementations -- here,
// Trager's radical/idealizer route in ComputeIntegralBasis and van Hoeij's Puiseux route -- will
// in general return DIFFERENT element lists that are equally correct. Comparing element by
// element, or by printed form, would reject correct answers. The only sound comparison is of the
// modules they generate.
//
// This is the primary correctness gate for Ferratica-wtk7 (see
// docs/van_hoeij_integral_basis.md section 10.2). It is an exact algebraic test: no numeric
// sampling, no tolerance.
//
// THE TEST. Write each basis as a coordinate matrix against the power basis 1, y, ..., y^(n-1),
// with entries in K(x). For bases A and B,
//
//	module(A) subset module(B)  <=>  A = T*B for some T with entries in K[x]
//
// and equality is containment in both directions. T is obtained by solving, per row of A, the
// square system B^T * t = a_i over K(x), then checking every entry of t is a polynomial. No
// appeal is made to canonicity of any normal form, so the result does not depend on how
// computeHNF happens to normalize.

import (
	"fmt"

	"ferratica/polynomial"
)

// sameIntegralBasisModule reports whether the two bases generate the same K[x]-module.
//
// The second return value is a human-readable reason when the answer is false, for test failure
// messages; it is empty when the answer is true. An error means the question could not be
// decided (singular coordinate matrix, wrong length), which is never reported as "equal".
func sameIntegralBasisModule(a, b []*AlgebraicFunction, n int) (bool, string, error) {
	if len(a) != n || len(b) != n {
		return false, "", fmt.Errorf("basis length mismatch: len(a)=%d len(b)=%d n=%d", len(a), len(b), n)
	}
	aRows, err := basisCoordinateRows(a, n)
	if err != nil {
		return false, "", fmt.Errorf("first basis: %w", err)
	}
	bRows, err := basisCoordinateRows(b, n)
	if err != nil {
		return false, "", fmt.Errorf("second basis: %w", err)
	}
	okAB, witness, err := moduleContains(bRows, aRows, n)
	if err != nil {
		return false, "", fmt.Errorf("deciding module(a) subset module(b): %w", err)
	}
	if !okAB {
		return false, "first basis is not contained in the second: " + witness, nil
	}
	okBA, witness, err := moduleContains(aRows, bRows, n)
	if err != nil {
		return false, "", fmt.Errorf("deciding module(b) subset module(a): %w", err)
	}
	if !okBA {
		return false, "second basis is not contained in the first: " + witness, nil
	}
	return true, "", nil
}

// basisCoordinateRows extracts coordinates against 1, y, ..., y^(n-1).
func basisCoordinateRows(basis []*AlgebraicFunction, n int) ([][]*polynomial.RationalFunc, error) {
	rows := make([][]*polynomial.RationalFunc, n)
	for i, e := range basis {
		if e == nil || e.Rep == nil {
			return nil, fmt.Errorf("basis element %d is nil", i)
		}
		rows[i] = getCoeffVector(e, n)
	}
	return rows, nil
}

// moduleContains reports whether every row of inner lies in the K[x]-module spanned by the rows
// of outer, i.e. whether inner = T*outer with T over K[x].
//
// witness names the first offending row and coefficient when the answer is false.
func moduleContains(outer, inner [][]*polynomial.RationalFunc, n int) (bool, string, error) {
	// Solve outer^T * t = inner_i for each row, so that inner_i = sum_j t_j * outer_j.
	m := NewMatrix(n, n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			m.Set(i, j, outer[j][i]) // transpose
		}
	}
	for i := 0; i < n; i++ {
		t, err := m.Solve(inner[i])
		if err != nil {
			return false, "", fmt.Errorf("row %d: %w", i, err)
		}
		for j, c := range t {
			if !rationalFuncIsPolynomial(c) {
				return false, fmt.Sprintf(
					"row %d needs coefficient %s on generator %d, which is not in K[x]",
					i, c.String(), j), nil
			}
		}
	}
	return true, "", nil
}

// rationalFuncIsPolynomial reports whether r lies in K[x], i.e. its reduced denominator is a
// nonzero constant.
func rationalFuncIsPolynomial(r *polynomial.RationalFunc) bool {
	if r == nil {
		return true // an absent coordinate is zero, which is a polynomial
	}
	if r.IsZero() {
		return true
	}
	if r.Den == nil || r.Den.IsOne() {
		return true
	}
	return r.Den.IsConstant()
}
