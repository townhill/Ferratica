package polynomial

import (
	"errors"
	"slices"
)

// Conditions on solutions whose exponents have nested roots.
//
// The constants of x''=3*x-2*y, y''=4*x-y are numbers in Q(sqrt(5), sqrt((sqrt(5) + 1)/2)). Eliminated as texts
// (dsolveSolveConditionRows) the roots pile up and the simplifier does not come to an end. Here the elimination
// is done in the field of real_surds.go, where the zero test is exact, and the solution is multiplied out and its
// coefficients are written in that field. Numbers without nested roots stay with the other method.

// dsolveSurdConditionRows is dsolveSolveConditionRows for entries with nested real square roots. done is false when the
// entries are not of that kind; they are then unchanged.
func dsolveSurdConditionRows(rows [][]dsEntry, constants []string) (bind map[string]string, done bool, err error) {
	field := &surdField{}
	matrix := make([][]surd, len(rows))
	for i, row := range rows {
		matrix[i] = make([]surd, len(row))
		for j, entry := range row {
			if entry.rat != nil {
				matrix[i][j] = surdRat(entry.rat)
				continue
			}
			parsed, err := parseStandaloneExpr(entry.text)
			if err != nil {
				return nil, false, nil
			}
			if matrix[i][j], err = field.read(parsed); err != nil {
				return nil, false, nil
			}
		}
	}
	if !field.nested() {
		return nil, false, nil
	}
	n := len(constants)
	pivots := []int{} // the column of the pivot of each row
	for col := 0; col < n && len(pivots) < len(matrix); col++ {
		next := len(pivots)
		found := slices.IndexFunc(matrix[next:], func(row []surd) bool { return !row[col].isZero() })
		if found < 0 {
			continue
		}
		matrix[next], matrix[next+found] = matrix[next+found], matrix[next]
		inverse, _ := field.inv(matrix[next][col])
		for k := range matrix[next] {
			matrix[next][k] = field.mul(matrix[next][k], inverse)
		}
		for r := range matrix {
			if factor := matrix[r][col]; r != next && !factor.isZero() {
				for k := range matrix[r] {
					matrix[r][k] = surdSub(matrix[r][k], field.mul(factor, matrix[next][k]))
				}
			}
		}
		pivots = append(pivots, col)
	}
	for _, row := range matrix[len(pivots):] {
		if !row[n].isZero() {
			return nil, true, errors.New("the conditions are inconsistent: no solution of the equation satisfies all of them")
		}
	}
	bind = map[string]string{}
	for r, col := range pivots {
		terms := []surdTerm{{coefficient: matrix[r][n]}}
		for free, name := range constants {
			if !slices.Contains(pivots, free) {
				terms = append(terms, surdTerm{surdNeg(matrix[r][free]), []string{name}})
			}
		}
		bind[constants[col]] = "(" + field.sumText(field.collect(terms)) + ")"
	}
	return bind, true, nil
}

// dsolveSurdSum multiplies a solution out and writes its coefficients in the field of their roots. ok is false when they
// have no nested roots, or something else in them.
func dsolveSurdSum(text string) (string, bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return "", false
	}
	field := &surdField{}
	terms, ok := field.surdSum(parsed)
	if !ok || !field.nested() {
		return "", false
	}
	out := field.sumText(terms)
	if _, err := parseStandaloneExpr(out); err != nil {
		return "", false
	}
	return out, true
}
