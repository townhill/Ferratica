package algebraic

import (
	"ferratica/polynomial"
)

// towerLogBound applies the logarithmic recursion of Bronstein 1990,
// pp.168–170, to a scalar coordinate consequence of order d. For a
// proposed degree m > bound+d the first d+1 equations are homogeneous.
// Leave m symbolic. At depth i the new unknown enters by top(D). Its
// forcing lies in the Q-span of the coefficients in m of the preceding
// columns. Solve that parametric problem one level down, keeping the
// homogeneous part. Finally impose ALL the original leading equations.
//
// Why d+1 terms suffice: there is no generic solution with first term
// nonzero. Otherwise specialize at d+1 sufficiently separated integer
// degrees, obtaining y_i with deg L(y_i) < s+deg y_i-d. Divide by the
// first y and write L(y f)=L(y) f + M(Df), where M has order d-1 and
// coefficient degree s+deg y (the top derivative in the leading
// operator survives). For nonzero degree h, Df loses at most one
// degree: cancellation would make h Dt a derivative in k. Thus the
// remaining D(y_i/y) still have separated degrees and satisfy the
// same strict inequality for M with d-1. Induction ends at a nonzero
// multiplication operator, a contradiction. For d=1 this is the
// exceptional leading-coefficient test of Proposition 3.5.
func (cv *mrCurve) towerLogBound(L mrOperator, s int, top mxPoly, bound int) (int, bool) {
	d := len(L.a) - 1
	var columns [][]mxPoly
	first := 0
	for i := 0; i <= d; i++ {
		var forcing mxPoly
		for _, col := range columns {
			forcing = append(forcing, col[i]...)
		}
		family, ok := cv.solveLower(top, mrIndependentScalars(forcing))
		if !ok {
			return 0, false
		}
		var values mxPoly
		for _, v := range family {
			values = append(values, mxAt(v.y, 0))
		}
		for _, v := range mrIndependentScalars(values) {
			columns = append(columns, cv.logColumn(L, s, i, v))
		}
		if i == 0 {
			first = len(columns)
			if first == 0 {
				return bound, true
			}
		}
		// Once every leading column pivots after the later columns,
		// the same minor bounds all longer lifts.
		var matrix [][]hzPoly
		for j := 0; j <= i; j++ {
			var flat mxPoly
			for _, col := range columns {
				for k := 0; k <= j; k++ {
					flat = append(flat, mxAt(col[j], k))
				}
			}
			for _, r := range mixedExpRows(flat) {
				row := make([]hzPoly, len(columns))
				for k := range row {
					row[k] = hzTrim(r[k*(j+1) : (k+1)*(j+1)])
				}
				matrix = append(matrix, row)
			}
		}
		if pivots, ok := mrLeadingPivots(matrix, len(columns), first); ok {
			hi := bound + i
			for _, p := range pivots {
				_, h, ok := mrIntegerRangeFromQ(p)
				if !ok {
					return 0, false
				}
				hi = max(hi, h)
			}
			return hi, true
		}
	}
	return 0, false
}

// Coefficients of t^(m+s-i) in L(v t^(m-k)), as polynomials in m.
func (cv *mrCurve) logColumn(L mrOperator, s, k int, v *polynomial.RationalFunc) []mxPoly {
	out := make([]mxPoly, len(L.a))
	deriv := make([]mxPoly, len(out))
	deriv[k] = mxConst(v)
	for j, a := range L.a {
		for i := k; i < len(out); i++ {
			for r := k; r <= i; r++ {
				out[i] = mxAdd(out[i], mxScale(deriv[r], mxAt(a, s-i+r)))
			}
		}
		if j+1 == len(L.a) {
			break
		}
		for i := len(out) - 1; i >= k; i-- {
			var next mxPoly
			for r, c := range deriv[i] {
				next = mxAdd(next, mxMonomial(cv.baseField.DerivOp.DerivRationalFunc(c), r))
			}
			if i > k {
				factor := mxPoly{mxRatConst(int64(1 - i)), polynomial.NewRationalOne()}
				next = mxAdd(next, mxScale(mxMul(deriv[i-1], factor), cv.etaPrime))
			}
			deriv[i] = next
		}
	}
	return out
}

// rationalNullspaceBasis uses one vector per free column. Selecting
// independent columns incrementally avoids large common denominators.
func mrIndependentScalars(values mxPoly) mxPoly {
	var basis mxPoly
	for _, v := range values {
		if mxRFZero(v) {
			continue
		}
		trial := append(basis, v)
		if len(rationalNullspaceBasis(mixedExpRows(trial), len(trial))) == 0 {
			basis = trial
		}
	}
	return basis
}

// Fraction-free column rank test over Q(m). Off the zeros of the
// recorded pivots, all row operations preserve the kernel.
func mrLeadingPivots(rows [][]hzPoly, n, first int) ([]hzPoly, bool) {
	var pivots []hzPoly
	for j := n - 1; j >= 0; j-- {
		p := -1
		for i, r := range rows {
			if !hzIsZero(r[j]) {
				p = i
				break
			}
		}
		if p < 0 {
			if j < first {
				return nil, false
			}
			continue
		}
		lead := rows[p]
		rows[p] = rows[0]
		rows = rows[1:]
		pivots = append(pivots, lead[j])
		for _, r := range rows {
			if hzIsZero(r[j]) {
				continue
			}
			for k := 0; k < j; k++ {
				r[k] = hzSub(hzMul(lead[j], r[k]), hzMul(r[j], lead[k]))
			}
		}
	}
	return pivots, true
}

func mrIntegerRangeFromQ(f hzPoly) (int, int, bool) {
	p := make(hwPoly, len(f))
	for i, c := range f {
		p[i] = hzConst(c)
	}
	return mrIntegerRange(p)
}
