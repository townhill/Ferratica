package polynomial

// curve_presentation_lattice.go (Ferratica-kxyhr): integer lattices of exponent vectors, for
// the second presentation of a curve over exponentials (curve_presentation_plan.go).
//
// A subgroup of Z^n is free of rank at most n (Lang, Algebra, III §7, Theorem 7.1, p.146: a
// submodule of a free module over a principal entire ring is free). integerLatticeBasis computes a
// basis by integer row operations, in row echelon form, so it works for a lattice of any rank;
// rationalLatticeBasis (exp_lattice_generators.go) accepts full rank only.

// curvePresentationMaxEntry bounds the entries of an exponent matrix. The entries are degrees of
// polynomials, so the bound is never met on a real input; it keeps the integer arithmetic exact
// without big.Int: a product of two entries, and a sum of two such products, stay below 2^31, which
// is exact for a 32-bit int as well. Past it the caller declines.
const curvePresentationMaxEntry = 1 << 14

// latticeFloorDiv is floor(a/b) for b > 0.
func latticeFloorDiv(a, b int) int {
	q := a / b
	if a%b != 0 && a < 0 {
		q--
	}
	return q
}

// latticeCeilDiv is ceil(a/b) for b > 0.
func latticeCeilDiv(a, b int) int {
	return -latticeFloorDiv(-a, b)
}

// integerLatticeBasis returns a basis of the lattice spanned by gens in Z^width, in Hermite normal
// form: the pivot columns increase strictly, each pivot is positive, the entries below a pivot are 0
// and those above it lie in [0, pivot). The form depends on the lattice only, not on gens. ok is
// false when a row has the wrong width or an entry leaves the exact range.
func integerLatticeBasis(gens [][]int, width int) (basis [][]int, ok bool) {
	rows := make([][]int, 0, len(gens))
	for _, g := range gens {
		if len(g) != width {
			return nil, false
		}
		zero := true
		for _, c := range g {
			if absInt(c) > curvePresentationMaxEntry {
				return nil, false
			}
			zero = zero && c == 0
		}
		if !zero {
			rows = append(rows, append([]int(nil), g...))
		}
	}
	// subtract replaces rows[i] by rows[i] - q*rows[from].
	subtract := func(i, from, q int) bool {
		for j := range rows[i] {
			rows[i][j] -= q * rows[from][j]
			if absInt(rows[i][j]) > curvePresentationMaxEntry {
				return false
			}
		}
		return true
	}
	rank := 0
	for col := 0; col < width && rank < len(rows); col++ {
		for {
			pivot := -1
			for i := rank; i < len(rows); i++ {
				if rows[i][col] != 0 && (pivot < 0 || absInt(rows[i][col]) < absInt(rows[pivot][col])) {
					pivot = i
				}
			}
			if pivot < 0 {
				break // no row has an entry in this column
			}
			rows[rank], rows[pivot] = rows[pivot], rows[rank]
			cleared := true
			for i := rank + 1; i < len(rows); i++ {
				if rows[i][col] == 0 {
					continue
				}
				if !subtract(i, rank, rows[i][col]/rows[rank][col]) {
					return nil, false
				}
				cleared = cleared && rows[i][col] == 0
			}
			if !cleared {
				continue // Euclid's algorithm on the column: a smaller remainder is the next pivot
			}
			if rows[rank][col] < 0 {
				for j := range rows[rank] {
					rows[rank][j] = -rows[rank][j]
				}
			}
			for i := 0; i < rank; i++ {
				if q := latticeFloorDiv(rows[i][col], rows[rank][col]); q != 0 && !subtract(i, rank, q) {
					return nil, false
				}
			}
			rank++
			break
		}
	}
	return rows[:rank], true
}

// latticeCoordinates solves c*basis = v over Z. basis must be in row echelon form with nonzero
// pivots of either sign (integerLatticeBasis, or that with rows negated). ok is false when v is not
// in the lattice.
func latticeCoordinates(basis [][]int, v []int) (c []int, ok bool) {
	rest := append([]int(nil), v...)
	c = make([]int, len(basis))
	for j, row := range basis {
		if len(row) != len(v) {
			return nil, false
		}
		pivot := -1
		for col, e := range row {
			if e != 0 {
				pivot = col
				break
			}
		}
		if pivot < 0 || rest[pivot]%row[pivot] != 0 {
			return nil, false
		}
		c[j] = rest[pivot] / row[pivot]
		for col, e := range row {
			rest[col] -= c[j] * e
		}
	}
	for _, e := range rest {
		if e != 0 {
			return nil, false
		}
	}
	return c, true
}
