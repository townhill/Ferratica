package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// Matrix Lie group / Lie algebra utilities over Q.
//
// Source: Hall, "Lie Groups, Lie Algebras, and Representations", Chapters 1-3
// (CAS New Math Sources/Lie theory/). Chapter 1 defines the classical matrix groups, Chapter 3
// their Lie algebras as the tangent space at the identity:
//
//	X is in Lie(G)  <=>  e^{tX} is in G for all real t.
//
// Everything here is exact over Q. Groups whose defining condition needs complex conjugation
// (U(n), SU(n)) are declined explicitly rather than silently approximated.

// lieClassicalGroup is a classical matrix group specified by its defining condition.
type lieClassicalGroup struct {
	name    string
	size    func(n int) int // matrix size from the parameter n
	inGroup func(a [][]*big.Rat) (bool, string)
	// inAlgebra reports whether X satisfies the Lie algebra condition, with the reason when not.
	inAlgebra func(x [][]*big.Rat) (bool, string)
	// algebraConstraints returns the linear conditions on the entries of X, one row per equation
	// over the n^2 unknowns in row-major order. The Lie algebra is their nullspace.
	algebraConstraints func(m int) [][]*big.Rat
	dimension          func(m int) int
}

// lieSymplecticForm is Omega = [[0, I], [-I, 0]] on 2n x 2n matrices.
func lieSymplecticForm(m int) [][]*big.Rat {
	half := m / 2
	out := lieZeroMatrix(m, m)
	for i := 0; i < half; i++ {
		out[i][half+i] = big.NewRat(1, 1)
		out[half+i][i] = big.NewRat(-1, 1)
	}
	return out
}

func lieClassicalGroups() map[string]lieClassicalGroup {
	groups := map[string]lieClassicalGroup{}

	groups["gl"] = lieClassicalGroup{
		name: "GL",
		size: func(n int) int { return n },
		inGroup: func(a [][]*big.Rat) (bool, string) {
			d := lieMatrixDet(a)
			if d.Sign() == 0 {
				return false, "det = 0, so the matrix is not invertible"
			}
			return true, ""
		},
		inAlgebra:          func(x [][]*big.Rat) (bool, string) { return true, "" },
		algebraConstraints: func(m int) [][]*big.Rat { return nil },
		dimension:          func(m int) int { return m * m },
	}

	groups["sl"] = lieClassicalGroup{
		name: "SL",
		size: func(n int) int { return n },
		inGroup: func(a [][]*big.Rat) (bool, string) {
			d := lieMatrixDet(a)
			if d.Cmp(big.NewRat(1, 1)) != 0 {
				return false, fmt.Sprintf("det = %s, want 1", d.RatString())
			}
			return true, ""
		},
		inAlgebra: func(x [][]*big.Rat) (bool, string) {
			tr := lieMatrixTrace(x)
			if tr.Sign() != 0 {
				return false, fmt.Sprintf("trace = %s, want 0", tr.RatString())
			}
			return true, ""
		},
		// tr X = 0 is a single linear equation.
		algebraConstraints: func(m int) [][]*big.Rat {
			row := make([]*big.Rat, m*m)
			for i := range row {
				row[i] = new(big.Rat)
			}
			for i := 0; i < m; i++ {
				row[i*m+i] = big.NewRat(1, 1)
			}
			return [][]*big.Rat{row}
		},
		dimension: func(m int) int { return m*m - 1 },
	}

	orthogonalAlgebra := func(m int) [][]*big.Rat {
		// X^T + X = 0: one equation per (i,j) with i <= j.
		var rows [][]*big.Rat
		for i := 0; i < m; i++ {
			for j := i; j < m; j++ {
				row := make([]*big.Rat, m*m)
				for k := range row {
					row[k] = new(big.Rat)
				}
				row[j*m+i].Add(row[j*m+i], big.NewRat(1, 1)) // X_{ji}
				row[i*m+j].Add(row[i*m+j], big.NewRat(1, 1)) // X_{ij}
				rows = append(rows, row)
			}
		}
		return rows
	}

	orthoGroupCheck := func(a [][]*big.Rat) (bool, string) {
		m := len(a)
		prod := lieMatrixMul(lieMatrixTranspose(a), a)
		if !lieMatrixEqual(prod, lieIdentityMatrix(m)) {
			return false, "A^T*A != I"
		}
		return true, ""
	}

	groups["o"] = lieClassicalGroup{
		name:               "O",
		size:               func(n int) int { return n },
		inGroup:            orthoGroupCheck,
		inAlgebra:          func(x [][]*big.Rat) (bool, string) { return lieCheckAntisymmetric(x) },
		algebraConstraints: orthogonalAlgebra,
		dimension:          func(m int) int { return m * (m - 1) / 2 },
	}

	groups["so"] = lieClassicalGroup{
		name: "SO",
		size: func(n int) int { return n },
		inGroup: func(a [][]*big.Rat) (bool, string) {
			if ok, why := orthoGroupCheck(a); !ok {
				return false, why
			}
			if d := lieMatrixDet(a); d.Cmp(big.NewRat(1, 1)) != 0 {
				return false, fmt.Sprintf("A^T*A = I holds but det = %s, want 1", d.RatString())
			}
			return true, ""
		},
		// so(n) = o(n): the determinant condition is discrete and does not change the tangent space.
		inAlgebra:          func(x [][]*big.Rat) (bool, string) { return lieCheckAntisymmetric(x) },
		algebraConstraints: orthogonalAlgebra,
		dimension:          func(m int) int { return m * (m - 1) / 2 },
	}

	groups["sp"] = lieClassicalGroup{
		name: "Sp",
		size: func(n int) int { return 2 * n },
		inGroup: func(a [][]*big.Rat) (bool, string) {
			m := len(a)
			if m%2 != 0 {
				return false, "symplectic groups need an even matrix size"
			}
			omega := lieSymplecticForm(m)
			lhs := lieMatrixMul(lieMatrixMul(lieMatrixTranspose(a), omega), a)
			if !lieMatrixEqual(lhs, omega) {
				return false, "A^T*Omega*A != Omega"
			}
			return true, ""
		},
		inAlgebra: func(x [][]*big.Rat) (bool, string) {
			m := len(x)
			if m%2 != 0 {
				return false, "symplectic algebras need an even matrix size"
			}
			omega := lieSymplecticForm(m)
			lhs := lieMatrixAdd(lieMatrixMul(lieMatrixTranspose(x), omega), lieMatrixMul(omega, x))
			if !lieMatrixIsZero(lhs) {
				return false, "X^T*Omega + Omega*X != 0"
			}
			return true, ""
		},
		algebraConstraints: func(m int) [][]*big.Rat {
			omega := lieSymplecticForm(m)
			var rows [][]*big.Rat
			// (X^T Omega + Omega X)_{ij} = sum_k X_{ki} Omega_{kj} + Omega_{ik} X_{kj} = 0.
			for i := 0; i < m; i++ {
				for j := 0; j < m; j++ {
					row := make([]*big.Rat, m*m)
					for k := range row {
						row[k] = new(big.Rat)
					}
					for k := 0; k < m; k++ {
						if omega[k][j].Sign() != 0 {
							row[k*m+i].Add(row[k*m+i], omega[k][j])
						}
						if omega[i][k].Sign() != 0 {
							row[k*m+j].Add(row[k*m+j], omega[i][k])
						}
					}
					rows = append(rows, row)
				}
			}
			return rows
		},
		dimension: func(m int) int { half := m / 2; return half * (2*half + 1) },
	}

	return groups
}

func lieCheckAntisymmetric(x [][]*big.Rat) (bool, string) {
	if !lieMatrixIsZero(lieMatrixAdd(lieMatrixTranspose(x), x)) {
		return false, "X^T + X != 0 (X is not antisymmetric)"
	}
	return true, ""
}

// ---------- exact rational matrix helpers ----------

func lieZeroMatrix(rows, cols int) [][]*big.Rat {
	out := make([][]*big.Rat, rows)
	for i := range out {
		out[i] = make([]*big.Rat, cols)
		for j := range out[i] {
			out[i][j] = new(big.Rat)
		}
	}
	return out
}

func lieIdentityMatrix(n int) [][]*big.Rat {
	out := lieZeroMatrix(n, n)
	for i := 0; i < n; i++ {
		out[i][i] = big.NewRat(1, 1)
	}
	return out
}

func lieMatrixMul(a, b [][]*big.Rat) [][]*big.Rat {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	n, k, m := len(a), len(b), len(b[0])
	out := lieZeroMatrix(n, m)
	for i := 0; i < n; i++ {
		for j := 0; j < m; j++ {
			acc := new(big.Rat)
			for t := 0; t < k; t++ {
				if a[i][t].Sign() == 0 || b[t][j].Sign() == 0 {
					continue
				}
				acc.Add(acc, new(big.Rat).Mul(a[i][t], b[t][j]))
			}
			out[i][j] = acc
		}
	}
	return out
}

func lieMatrixAdd(a, b [][]*big.Rat) [][]*big.Rat {
	out := lieZeroMatrix(len(a), len(a[0]))
	for i := range a {
		for j := range a[i] {
			out[i][j] = new(big.Rat).Add(a[i][j], b[i][j])
		}
	}
	return out
}

func lieMatrixSub(a, b [][]*big.Rat) [][]*big.Rat {
	out := lieZeroMatrix(len(a), len(a[0]))
	for i := range a {
		for j := range a[i] {
			out[i][j] = new(big.Rat).Sub(a[i][j], b[i][j])
		}
	}
	return out
}

func lieMatrixScale(a [][]*big.Rat, c *big.Rat) [][]*big.Rat {
	out := lieZeroMatrix(len(a), len(a[0]))
	for i := range a {
		for j := range a[i] {
			out[i][j] = new(big.Rat).Mul(a[i][j], c)
		}
	}
	return out
}

func lieMatrixTranspose(a [][]*big.Rat) [][]*big.Rat {
	if len(a) == 0 {
		return nil
	}
	out := lieZeroMatrix(len(a[0]), len(a))
	for i := range a {
		for j := range a[i] {
			out[j][i] = new(big.Rat).Set(a[i][j])
		}
	}
	return out
}

func lieMatrixTrace(a [][]*big.Rat) *big.Rat {
	acc := new(big.Rat)
	for i := range a {
		acc.Add(acc, a[i][i])
	}
	return acc
}

func lieMatrixEqual(a, b [][]*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if len(a[i]) != len(b[i]) {
			return false
		}
		for j := range a[i] {
			if a[i][j].Cmp(b[i][j]) != 0 {
				return false
			}
		}
	}
	return true
}

func lieMatrixIsZero(a [][]*big.Rat) bool {
	for i := range a {
		for j := range a[i] {
			if a[i][j].Sign() != 0 {
				return false
			}
		}
	}
	return true
}

// lieMatrixDet is exact fraction-free Gaussian elimination over Q.
func lieMatrixDet(a [][]*big.Rat) *big.Rat {
	n := len(a)
	if n == 0 {
		return big.NewRat(1, 1)
	}
	m := make([][]*big.Rat, n)
	for i := range a {
		m[i] = make([]*big.Rat, n)
		for j := range a[i] {
			m[i][j] = new(big.Rat).Set(a[i][j])
		}
	}
	det := big.NewRat(1, 1)
	for col := 0; col < n; col++ {
		pivot := -1
		for r := col; r < n; r++ {
			if m[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			return new(big.Rat)
		}
		if pivot != col {
			m[pivot], m[col] = m[col], m[pivot]
			det.Neg(det)
		}
		det.Mul(det, m[col][col])
		inv := new(big.Rat).Inv(m[col][col])
		for r := col + 1; r < n; r++ {
			if m[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Mul(m[r][col], inv)
			for c := col; c < n; c++ {
				m[r][c].Sub(m[r][c], new(big.Rat).Mul(factor, m[col][c]))
			}
		}
	}
	return det
}

// lieMatrixInverse returns A^{-1} exactly, or ok=false when A is singular.
func lieMatrixInverse(a [][]*big.Rat) ([][]*big.Rat, bool) {
	n := len(a)
	aug := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		aug[i] = make([]*big.Rat, 2*n)
		for j := 0; j < n; j++ {
			aug[i][j] = new(big.Rat).Set(a[i][j])
			aug[i][n+j] = new(big.Rat)
		}
		aug[i][n+i] = big.NewRat(1, 1)
	}
	for col := 0; col < n; col++ {
		pivot := -1
		for r := col; r < n; r++ {
			if aug[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			return nil, false
		}
		aug[pivot], aug[col] = aug[col], aug[pivot]
		inv := new(big.Rat).Inv(aug[col][col])
		for c := 0; c < 2*n; c++ {
			aug[col][c].Mul(aug[col][c], inv)
		}
		for r := 0; r < n; r++ {
			if r == col || aug[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(aug[r][col])
			for c := 0; c < 2*n; c++ {
				aug[r][c].Sub(aug[r][c], new(big.Rat).Mul(factor, aug[col][c]))
			}
		}
	}
	out := lieZeroMatrix(n, n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			out[i][j] = aug[i][n+j]
		}
	}
	return out, true
}

// lieMatrixBracket is the commutator [X,Y] = XY - YX.
func lieMatrixBracket(x, y [][]*big.Rat) [][]*big.Rat {
	return lieMatrixSub(lieMatrixMul(x, y), lieMatrixMul(y, x))
}

// lieMatrixNilpotencyIndex returns the smallest k with X^k = 0, or 0 when X is not nilpotent.
func lieMatrixNilpotencyIndex(x [][]*big.Rat) int {
	n := len(x)
	power := lieIdentityMatrix(n)
	for k := 1; k <= n; k++ {
		power = lieMatrixMul(power, x)
		if lieMatrixIsZero(power) {
			return k
		}
	}
	return 0
}

// lieMatrixExpNilpotent returns e^X exactly for nilpotent X, where the series terminates.
func lieMatrixExpNilpotent(x [][]*big.Rat) ([][]*big.Rat, bool) {
	k := lieMatrixNilpotencyIndex(x)
	if k == 0 {
		return nil, false
	}
	n := len(x)
	out := lieIdentityMatrix(n)
	term := lieIdentityMatrix(n)
	fact := big.NewInt(1)
	for i := 1; i < k; i++ {
		term = lieMatrixMul(term, x)
		fact.Mul(fact, big.NewInt(int64(i)))
		out = lieMatrixAdd(out, lieMatrixScale(term, new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Set(fact))))
	}
	return out, true
}

// ---------- command layer ----------

// lieParseRationalMatrix parses "[[1,0],[0,1]]" into an exact rational matrix.
func lieParseRationalMatrix(raw string) ([][]*big.Rat, error) {
	s := strings.TrimSpace(raw)
	s = strings.TrimPrefix(s, "[")
	s = strings.TrimSuffix(s, "]")
	rowsRaw := strings.Split(s, "],")
	var out [][]*big.Rat
	width := -1
	for _, rowRaw := range rowsRaw {
		rowRaw = strings.TrimSpace(rowRaw)
		rowRaw = strings.TrimPrefix(rowRaw, "[")
		rowRaw = strings.TrimSuffix(rowRaw, "]")
		if strings.TrimSpace(rowRaw) == "" {
			continue
		}
		var row []*big.Rat
		for _, cell := range strings.Split(rowRaw, ",") {
			cell = strings.TrimSpace(cell)
			if cell == "" {
				return nil, fmt.Errorf("empty matrix entry in %q", raw)
			}
			v, ok := new(big.Rat).SetString(cell)
			if !ok {
				return nil, fmt.Errorf("entry %q is not a rational number", cell)
			}
			row = append(row, v)
		}
		if width < 0 {
			width = len(row)
		} else if len(row) != width {
			return nil, fmt.Errorf("ragged matrix: row of length %d among rows of length %d", len(row), width)
		}
		out = append(out, row)
	}
	if len(out) == 0 {
		return nil, fmt.Errorf("no rows parsed from %q", raw)
	}
	return out, nil
}

func lieFormatMatrix(a [][]*big.Rat) string {
	rows := make([]string, 0, len(a))
	for _, r := range a {
		cells := make([]string, 0, len(r))
		for _, v := range r {
			cells = append(cells, v.RatString())
		}
		rows = append(rows, "["+strings.Join(cells, ", ")+"]")
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func lieLookupGroup(nameRaw string) (lieClassicalGroup, error) {
	key := strings.ToLower(strings.TrimSpace(nameRaw))
	switch key {
	case "u", "su", "unitary", "special_unitary":
		return lieClassicalGroup{}, fmt.Errorf(
			"group %q is defined by a condition involving complex conjugation (A*A = I) and is not "+
				"representable over Q here; supported groups are gl, sl, o, so, sp", nameRaw)
	}
	groups := lieClassicalGroups()
	g, ok := groups[key]
	if !ok {
		return lieClassicalGroup{}, fmt.Errorf("unknown group %q; supported: gl, sl, o, so, sp", nameRaw)
	}
	return g, nil
}

// LieMatrixGroupMembershipString reports whether a matrix lies in a classical group.
func LieMatrixGroupMembershipString(groupRaw, matrixRaw string) (string, error) {
	g, err := lieLookupGroup(groupRaw)
	if err != nil {
		return "", err
	}
	a, err := lieParseRationalMatrix(matrixRaw)
	if err != nil {
		return "", fmt.Errorf("lie_group_membership: %w", err)
	}
	if len(a) != len(a[0]) {
		return "", fmt.Errorf("lie_group_membership: matrix must be square, got %dx%d", len(a), len(a[0]))
	}
	ok, why := g.inGroup(a)
	if ok {
		return fmt.Sprintf("yes: the matrix lies in %s(%d)", g.name, len(a)), nil
	}
	return fmt.Sprintf("no: %s", why), nil
}

// LieMatrixAlgebraMembershipString reports whether a matrix lies in the Lie algebra of a
// classical group, i.e. whether e^{tX} stays in the group for all t (Hall Ch.3).
func LieMatrixAlgebraMembershipString(groupRaw, matrixRaw string) (string, error) {
	g, err := lieLookupGroup(groupRaw)
	if err != nil {
		return "", err
	}
	x, err := lieParseRationalMatrix(matrixRaw)
	if err != nil {
		return "", fmt.Errorf("lie_algebra_membership: %w", err)
	}
	if len(x) != len(x[0]) {
		return "", fmt.Errorf("lie_algebra_membership: matrix must be square, got %dx%d", len(x), len(x[0]))
	}
	ok, why := g.inAlgebra(x)
	if ok {
		return fmt.Sprintf("yes: the matrix lies in the Lie algebra of %s(%d)", g.name, len(x)), nil
	}
	return fmt.Sprintf("no: %s", why), nil
}

// LieTangentAlgebraString returns a basis of the Lie algebra of a classical group, computed as
// the NULLSPACE of the group's defining linear conditions rather than tabulated. This is the
// tangent space at the identity (Hall Ch.3).
func LieTangentAlgebraString(groupRaw, sizeRaw string) (string, error) {
	g, err := lieLookupGroup(groupRaw)
	if err != nil {
		return "", err
	}
	n, err := lieParsePositiveInt(sizeRaw)
	if err != nil {
		return "", fmt.Errorf("lie_tangent_algebra: %w", err)
	}
	m := g.size(n)
	if m > 8 {
		return "", fmt.Errorf("lie_tangent_algebra: matrix size %d is too large (limit 8)", m)
	}

	constraints := g.algebraConstraints(m)
	var basis [][]*big.Rat
	if len(constraints) == 0 {
		basis = lieWholeBasis(m * m)
	} else {
		basis = lieRationalNullspaceBasis(constraints)
	}

	want := g.dimension(m)
	if len(basis) != want {
		return "", fmt.Errorf(
			"lie_tangent_algebra: computed dimension %d for %s(%d) but the defining conditions "+
				"require %d; the constraint system is wrong", len(basis), g.name, m, want)
	}

	mats := make([]string, 0, len(basis))
	for _, vec := range basis {
		mat := lieZeroMatrix(m, m)
		for idx, v := range vec {
			mat[idx/m][idx%m] = new(big.Rat).Set(v)
		}
		mats = append(mats, lieFormatMatrix(mat))
	}
	return fmt.Sprintf("dim %s(%d) = %d; basis: %s", g.name, m, len(basis), strings.Join(mats, "; ")), nil
}

// LieMatrixAdjointString computes the adjoint action Ad_g(X) = g X g^{-1} (Hall Ch.3).
func LieMatrixAdjointString(gRaw, xRaw string) (string, error) {
	gm, err := lieParseRationalMatrix(gRaw)
	if err != nil {
		return "", fmt.Errorf("lie_matrix_adjoint: %w", err)
	}
	x, err := lieParseRationalMatrix(xRaw)
	if err != nil {
		return "", fmt.Errorf("lie_matrix_adjoint: %w", err)
	}
	if len(gm) != len(x) || len(gm) != len(gm[0]) {
		return "", fmt.Errorf("lie_matrix_adjoint: both matrices must be square and the same size")
	}
	inv, ok := lieMatrixInverse(gm)
	if !ok {
		return "", fmt.Errorf("lie_matrix_adjoint: g is singular, so Ad_g is undefined")
	}
	return lieFormatMatrix(lieMatrixMul(lieMatrixMul(gm, x), inv)), nil
}

// LieMatrixBracketString computes ad_X(Y) = [X,Y] = XY - YX.
func LieMatrixBracketString(xRaw, yRaw string) (string, error) {
	x, err := lieParseRationalMatrix(xRaw)
	if err != nil {
		return "", fmt.Errorf("lie_matrix_bracket: %w", err)
	}
	y, err := lieParseRationalMatrix(yRaw)
	if err != nil {
		return "", fmt.Errorf("lie_matrix_bracket: %w", err)
	}
	if len(x) != len(y) || len(x) != len(x[0]) {
		return "", fmt.Errorf("lie_matrix_bracket: both matrices must be square and the same size")
	}
	return lieFormatMatrix(lieMatrixBracket(x, y)), nil
}

// LieMatrixExponentialMetadataString reports what is exactly known about e^X over Q.
//
// The series terminates exactly when X is nilpotent, and then e^X is rational. Otherwise the
// entries are generally transcendental, so this reports the structural facts that hold anyway --
// notably det(e^X) = e^{tr X} (Hall Ch.2), which pins det(e^X) = 1 exactly when tr X = 0.
func LieMatrixExponentialMetadataString(matrixRaw string) (string, error) {
	x, err := lieParseRationalMatrix(matrixRaw)
	if err != nil {
		return "", fmt.Errorf("lie_matrix_exp_metadata: %w", err)
	}
	if len(x) != len(x[0]) {
		return "", fmt.Errorf("lie_matrix_exp_metadata: matrix must be square")
	}
	var parts []string
	tr := lieMatrixTrace(x)
	parts = append(parts, fmt.Sprintf("trace = %s", tr.RatString()))
	if tr.Sign() == 0 {
		parts = append(parts, "det(e^X) = e^(tr X) = 1, so e^X lies in SL")
	} else {
		parts = append(parts, fmt.Sprintf("det(e^X) = e^(%s)", tr.RatString()))
	}
	if k := lieMatrixNilpotencyIndex(x); k > 0 {
		exp, _ := lieMatrixExpNilpotent(x)
		parts = append(parts,
			fmt.Sprintf("X is nilpotent of index %d, so the exponential series terminates and "+
				"e^X = %s is exact over Q", k, lieFormatMatrix(exp)))
	} else {
		parts = append(parts, "X is not nilpotent, so the exponential series does not terminate "+
			"and e^X is not rational in general")
	}
	return strings.Join(parts, "; "), nil
}

// LieOneParameterSubgroupString reports the structural diagnostics of t -> e^{tX}: which
// classical groups the one-parameter subgroup lies in, by testing X against their Lie algebra
// conditions (Hall Ch.2: e^{tX} in G for all t iff X in Lie(G)).
func LieOneParameterSubgroupString(matrixRaw string) (string, error) {
	x, err := lieParseRationalMatrix(matrixRaw)
	if err != nil {
		return "", fmt.Errorf("lie_one_parameter_subgroup: %w", err)
	}
	if len(x) != len(x[0]) {
		return "", fmt.Errorf("lie_one_parameter_subgroup: matrix must be square")
	}
	groups := lieClassicalGroups()
	var inside, outside []string
	for _, key := range []string{"gl", "sl", "o", "so", "sp"} {
		g := groups[key]
		if key == "sp" && len(x)%2 != 0 {
			continue
		}
		if ok, _ := g.inAlgebra(x); ok {
			inside = append(inside, fmt.Sprintf("%s(%d)", g.name, len(x)))
		} else {
			outside = append(outside, fmt.Sprintf("%s(%d)", g.name, len(x)))
		}
	}
	out := fmt.Sprintf("t -> e^(tX) lies in: %s", strings.Join(inside, ", "))
	if len(outside) > 0 {
		out += fmt.Sprintf("; not in: %s", strings.Join(outside, ", "))
	}
	return out, nil
}

// LieHomomorphismCheckString verifies that a linear map given by images of a matrix Lie algebra
// basis is a Lie algebra homomorphism, i.e. phi([X_i,X_j]) = [phi(X_i),phi(X_j)] on every pair.
//
// The basis and image lists are given as semicolon-separated matrices. A basis element's bracket
// must be expressible in the given basis for the check to be meaningful, so the bracket is solved
// in the span and the identity is then checked on the images.
func LieHomomorphismCheckString(basisRaw, imagesRaw string) (string, error) {
	basis, err := lieParseMatrixList(basisRaw)
	if err != nil {
		return "", fmt.Errorf("lie_homomorphism_check: basis: %w", err)
	}
	images, err := lieParseMatrixList(imagesRaw)
	if err != nil {
		return "", fmt.Errorf("lie_homomorphism_check: images: %w", err)
	}
	if len(basis) != len(images) {
		return "", fmt.Errorf("lie_homomorphism_check: %d basis elements but %d images",
			len(basis), len(images))
	}
	if len(basis) == 0 {
		return "", fmt.Errorf("lie_homomorphism_check: empty basis")
	}

	n := len(basis[0])
	flat := make([][]*big.Rat, 0, len(basis))
	for _, b := range basis {
		if len(b) != n || len(b[0]) != n {
			return "", fmt.Errorf("lie_homomorphism_check: basis matrices must all be %dx%d", n, n)
		}
		flat = append(flat, lieFlattenMatrix(b))
	}

	for i := range basis {
		for j := i + 1; j < len(basis); j++ {
			br := lieMatrixBracket(basis[i], basis[j])
			coeffs, ok := lieSolveInSpan(flat, lieFlattenMatrix(br))
			if !ok {
				return fmt.Sprintf(
					"undetermined: [B%d,B%d] is not in the span of the given basis, so the map is "+
						"not determined on it", i+1, j+1), nil
			}
			// phi([B_i,B_j]) from linearity, against [phi(B_i),phi(B_j)].
			lhs := lieZeroMatrix(len(images[0]), len(images[0][0]))
			for k, c := range coeffs {
				if c.Sign() == 0 {
					continue
				}
				lhs = lieMatrixAdd(lhs, lieMatrixScale(images[k], c))
			}
			rhs := lieMatrixBracket(images[i], images[j])
			if !lieMatrixEqual(lhs, rhs) {
				return fmt.Sprintf(
					"no: phi([B%d,B%d]) = %s but [phi(B%d),phi(B%d)] = %s",
					i+1, j+1, lieFormatMatrix(lhs), i+1, j+1, lieFormatMatrix(rhs)), nil
			}
		}
	}
	return fmt.Sprintf("yes: the map is a Lie algebra homomorphism on all %d basis pairs",
		len(basis)*(len(basis)-1)/2), nil
}

func lieParseMatrixList(raw string) ([][][]*big.Rat, error) {
	var out [][][]*big.Rat
	for _, part := range strings.Split(raw, ";") {
		part = strings.TrimSpace(part)
		if part == "" {
			continue
		}
		m, err := lieParseRationalMatrix(part)
		if err != nil {
			return nil, err
		}
		out = append(out, m)
	}
	if len(out) == 0 {
		return nil, fmt.Errorf("no matrices parsed from %q", raw)
	}
	return out, nil
}

func lieFlattenMatrix(a [][]*big.Rat) []*big.Rat {
	out := make([]*big.Rat, 0, len(a)*len(a[0]))
	for i := range a {
		for j := range a[i] {
			out = append(out, new(big.Rat).Set(a[i][j]))
		}
	}
	return out
}

// lieSolveInSpan solves sum_k c_k * basis[k] = target exactly, returning ok=false when the target
// is outside the span.
func lieSolveInSpan(basis [][]*big.Rat, target []*big.Rat) ([]*big.Rat, bool) {
	rows := len(target)
	cols := len(basis)
	aug := make([][]*big.Rat, rows)
	for i := 0; i < rows; i++ {
		aug[i] = make([]*big.Rat, cols+1)
		for j := 0; j < cols; j++ {
			aug[i][j] = new(big.Rat).Set(basis[j][i])
		}
		aug[i][cols] = new(big.Rat).Set(target[i])
	}
	reduced, pivots := lieRREF(aug)
	for _, p := range pivots {
		if p == cols {
			return nil, false // inconsistent: a pivot in the augmented column
		}
	}
	out := make([]*big.Rat, cols)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for r, p := range pivots {
		if p < cols && r < len(reduced) {
			out[p] = new(big.Rat).Set(reduced[r][cols])
		}
	}
	// Verify: the solution must reproduce the target exactly.
	for i := 0; i < rows; i++ {
		acc := new(big.Rat)
		for j := 0; j < cols; j++ {
			if out[j].Sign() == 0 {
				continue
			}
			acc.Add(acc, new(big.Rat).Mul(out[j], basis[j][i]))
		}
		if acc.Cmp(target[i]) != 0 {
			return nil, false
		}
	}
	return out, true
}
