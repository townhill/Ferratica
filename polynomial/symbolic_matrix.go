package polynomial

import (
	"fmt"
	"strings"
)

func MatrixDetString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	if err := requireSquareMatrix(A, "det"); err != nil {
		return "", err
	}
	return symbolicDet(A)
}

func MatrixTraceString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	if err := requireSquareMatrix(A, "trace"); err != nil {
		return "", err
	}
	terms := make([]string, len(A))
	for i := range A {
		terms[i] = A[i][i]
	}
	return symbolicSum(terms)
}

func MatrixTransposeString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	if len(A) == 0 {
		return "[]", nil
	}
	out := make([][]string, len(A[0]))
	for j := range A[0] {
		out[j] = make([]string, len(A))
		for i := range A {
			out[j][i] = A[i][j]
		}
	}
	return formatStringMatrix(out), nil
}

func MatrixInverseString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	if err := requireSquareMatrix(A, "inverse"); err != nil {
		return "", err
	}
	n := len(A)
	det, err := symbolicDet(A)
	if err != nil {
		return "", err
	}
	if symbolicIsZero(det) {
		return "", fmt.Errorf("matrix is singular")
	}
	out := make([][]string, n)
	for i := 0; i < n; i++ {
		out[i] = make([]string, n)
		for j := 0; j < n; j++ {
			cofactor, err := symbolicCofactor(A, j, i)
			if err != nil {
				return "", err
			}
			out[i][j], err = symbolicDiv(cofactor, det)
			if err != nil {
				return "", err
			}
		}
	}
	return formatStringMatrix(out), nil
}

func MatrixRREFString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	rref, _, err := symbolicRREF(A)
	if err != nil {
		return "", err
	}
	return formatStringMatrix(rref), nil
}

func MatrixRankString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	rref, _, err := symbolicRREF(A)
	if err != nil {
		return "", err
	}
	rank := 0
	for _, row := range rref {
		if !symbolicRowIsZero(row) {
			rank++
		}
	}
	return fmt.Sprintf("%d", rank), nil
}

func MatrixNullspaceString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	if len(A) == 0 {
		return "[]", nil
	}
	rref, pivots, err := symbolicRREF(A)
	if err != nil {
		return "", err
	}
	cols := len(A[0])
	pivotSet := make(map[int]int, len(pivots))
	for row, col := range pivots {
		pivotSet[col] = row
	}
	basis := make([][]string, 0)
	for free := 0; free < cols; free++ {
		if _, ok := pivotSet[free]; ok {
			continue
		}
		vec := make([]string, cols)
		for i := range vec {
			vec[i] = "0"
		}
		vec[free] = "1"
		for col, row := range pivotSet {
			val, err := symbolicNeg(rref[row][free])
			if err != nil {
				return "", err
			}
			vec[col] = val
		}
		basis = append(basis, vec)
	}
	return formatStringMatrix(basis), nil
}

func MatrixRowspaceString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	rref, _, err := symbolicRREF(A)
	if err != nil {
		return "", err
	}
	rows := make([][]string, 0, len(rref))
	for _, row := range rref {
		if !symbolicRowIsZero(row) {
			rows = append(rows, row)
		}
	}
	return formatStringMatrix(rows), nil
}

func MatrixColspaceString(matrixRaw string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	if len(A) == 0 {
		return "[]", nil
	}
	_, pivots, err := symbolicRREF(A)
	if err != nil {
		return "", err
	}
	cols := make([][]string, 0, len(pivots))
	for _, col := range pivots {
		vec := make([]string, len(A))
		for i := range A {
			vec[i] = A[i][col]
		}
		cols = append(cols, vec)
	}
	return formatStringMatrix(cols), nil
}

// MatrixCharpolyString returns the characteristic polynomial det(variable*I - A).
//
// The variable must be a symbol the matrix does not contain: with an entry lambda on the
// diagonal, lambda - lambda cancels and the polynomial of [[lambda,2],[3,4]] would come out as
// the constant -6. With no variable named it is lambda, or the first of lambda1, lambda2, ...
// that the matrix does not write. A variable that is named and occurs in the matrix is an error.
func MatrixCharpolyString(matrixRaw string, variableOpt ...string) (string, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return "", err
	}
	if err := requireSquareMatrix(A, "charpoly"); err != nil {
		return "", err
	}
	used := identifiersIn(matrixRaw)
	lambda := ""
	if len(variableOpt) > 0 && strings.TrimSpace(variableOpt[0]) != "" {
		lambda = strings.TrimSpace(variableOpt[0])
		if !isStandaloneIdentifier(lambda) {
			return "", fmt.Errorf("invalid characteristic-polynomial variable %q", lambda)
		}
		if used[lambda] {
			return "", fmt.Errorf("the matrix already contains the symbol %s: choose another name for the variable of the characteristic polynomial", lambda)
		}
	} else {
		lambda = unusedSymbol("lambda", used)
	}
	n := len(A)
	M := make([][]string, n)
	for i := 0; i < n; i++ {
		M[i] = make([]string, n)
		for j := 0; j < n; j++ {
			if i == j {
				M[i][j], err = symbolicSub(lambda, A[i][j])
			} else {
				M[i][j], err = symbolicNeg(A[i][j])
			}
			if err != nil {
				return "", err
			}
		}
	}
	return symbolicDet(M)
}

func MatrixDiagonalizationString(matrixRaw string, variableOpt ...string) (string, error) {
	charpoly, err := MatrixCharpolyString(matrixRaw, variableOpt...)
	if err != nil {
		return "", err
	}
	return "charpoly = " + charpoly + "; diagonalization = unsupported: exact eigenbasis certification is not implemented for this command", nil
}

func MatrixJordanDiagnosticsString(matrixRaw string, variableOpt ...string) (string, error) {
	charpoly, err := MatrixCharpolyString(matrixRaw, variableOpt...)
	if err != nil {
		return "", err
	}
	return "charpoly = " + charpoly + "; jordan_form = unsupported: exact elementary-divisor certification is not implemented for this command", nil
}

func parseSymbolicMatrix(raw string) ([][]string, error) {
	rowsRaw, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("matrix: %w", err)
	}
	if len(rowsRaw) == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	rows := make([][]string, len(rowsRaw))
	width := -1
	for i, rowRaw := range rowsRaw {
		row, err := parseBracketCSVList(rowRaw)
		if err != nil {
			return nil, fmt.Errorf("matrix row %d: %w", i, err)
		}
		if len(row) == 0 {
			return nil, fmt.Errorf("matrix row %d must not be empty", i)
		}
		if width < 0 {
			width = len(row)
		} else if len(row) != width {
			return nil, fmt.Errorf("matrix rows must have equal length")
		}
		rows[i] = make([]string, len(row))
		for j, entry := range row {
			entry = strings.TrimSpace(entry)
			if entry == "" {
				return nil, fmt.Errorf("matrix entry (%d,%d) is empty", i, j)
			}
			if _, err := parseStandaloneExpr(entry); err != nil {
				return nil, fmt.Errorf("matrix entry (%d,%d) is invalid: %w", i, j, err)
			}
			rows[i][j] = entry
		}
	}
	return rows, nil
}

func requireSquareMatrix(A [][]string, name string) error {
	if len(A) == 0 || len(A[0]) == 0 {
		return fmt.Errorf("%s requires a non-empty square matrix", name)
	}
	if len(A) != len(A[0]) {
		return fmt.Errorf("%s requires a square matrix", name)
	}
	return nil
}

func symbolicDet(A [][]string) (string, error) {
	n := len(A)
	if n == 0 {
		return "1", nil
	}
	if n == 1 {
		return simplifyMultivariateExpr(A[0][0])
	}
	if text, ok := numericDet(A); ok {
		return text, nil
	}
	if n > symbolicDetPlain {
		if text, ok, err := exactDet(A); ok || err != nil {
			return text, err
		}
		return minorDet(A)
	}
	if n == 2 {
		ad, err := symbolicMul(A[0][0], A[1][1])
		if err != nil {
			return "", err
		}
		bc, err := symbolicMul(A[0][1], A[1][0])
		if err != nil {
			return "", err
		}
		return symbolicSub(ad, bc)
	}
	terms := make([]string, 0, n)
	for j := 0; j < n; j++ {
		if symbolicIsZero(A[0][j]) {
			continue
		}
		cofactor, err := symbolicCofactor(A, 0, j)
		if err != nil {
			return "", err
		}
		term, err := symbolicMul(A[0][j], cofactor)
		if err != nil {
			return "", err
		}
		terms = append(terms, term)
	}
	return symbolicSum(terms)
}

func symbolicCofactor(A [][]string, row, col int) (string, error) {
	minor := symbolicMinor(A, row, col)
	det, err := symbolicDet(minor)
	if err != nil {
		return "", err
	}
	if (row+col)%2 == 1 {
		return symbolicNeg(det)
	}
	return det, nil
}

func symbolicMinor(A [][]string, row, col int) [][]string {
	out := make([][]string, 0, len(A)-1)
	for i := range A {
		if i == row {
			continue
		}
		outRow := make([]string, 0, len(A[i])-1)
		for j := range A[i] {
			if j == col {
				continue
			}
			outRow = append(outRow, A[i][j])
		}
		out = append(out, outRow)
	}
	return out
}

func symbolicRREF(A [][]string) ([][]string, []int, error) {
	M := cloneSymbolicMatrix(A)
	rows := len(M)
	cols := 0
	if rows > 0 {
		cols = len(M[0])
	}
	pivots := make([]int, 0)
	lead := 0
	for r := 0; r < rows && lead < cols; {
		i := r
		for i < rows && symbolicIsZero(M[i][lead]) {
			i++
		}
		if i == rows {
			lead++
			continue
		}
		M[r], M[i] = M[i], M[r]
		pivot := M[r][lead]
		for j := 0; j < cols; j++ {
			var err error
			M[r][j], err = symbolicDiv(M[r][j], pivot)
			if err != nil {
				return nil, nil, err
			}
		}
		for i = 0; i < rows; i++ {
			if i == r || symbolicIsZero(M[i][lead]) {
				continue
			}
			factor := M[i][lead]
			for j := 0; j < cols; j++ {
				product, err := symbolicMul(factor, M[r][j])
				if err != nil {
					return nil, nil, err
				}
				M[i][j], err = symbolicSub(M[i][j], product)
				if err != nil {
					return nil, nil, err
				}
			}
		}
		pivots = append(pivots, lead)
		r++
		lead++
	}
	return M, pivots, nil
}

func cloneSymbolicMatrix(A [][]string) [][]string {
	out := make([][]string, len(A))
	for i := range A {
		out[i] = append([]string(nil), A[i]...)
	}
	return out
}

func symbolicRowIsZero(row []string) bool {
	for _, entry := range row {
		if !symbolicIsZero(entry) {
			return false
		}
	}
	return true
}

func symbolicSum(terms []string) (string, error) {
	return simplifySumMultivariate(terms, "x")
}

func symbolicAdd(a, b string) (string, error) {
	return simplifyMultivariateExpr("(" + a + ")+(" + b + ")")
}

func symbolicSub(a, b string) (string, error) {
	return simplifyMultivariateExpr("(" + a + ")-(" + b + ")")
}

func symbolicMul(a, b string) (string, error) {
	return simplifyMultivariateExpr("(" + a + ")*(" + b + ")")
}

func symbolicDiv(a, b string) (string, error) {
	if symbolicIsZero(b) {
		return "", fmt.Errorf("division by zero pivot")
	}
	return simplifyMultivariateExpr("(" + a + ")/(" + b + ")")
}

func symbolicNeg(a string) (string, error) {
	return simplifyMultivariateExpr("-(" + a + ")")
}

func symbolicIsZero(expr string) bool {
	simplified, err := simplifyMultivariateExpr(expr)
	if err != nil {
		return strings.TrimSpace(expr) == "0"
	}
	return strings.TrimSpace(simplified) == "0"
}

func symbolicIsOne(expr string) bool {
	simplified, err := simplifyMultivariateExpr(expr)
	if err != nil {
		return strings.TrimSpace(expr) == "1"
	}
	return strings.TrimSpace(simplified) == "1"
}
