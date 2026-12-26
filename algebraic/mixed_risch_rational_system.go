package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Parametric Risch equations in a residue field (Bronstein 1990, pp.167-170).
// Restrict scalars to Q(x) in the residue power basis. The result is
//
//	DY + A Y = sum_k c_k B_k,    c_k in Q.
//
// A includes differentiation of the basis. A number field of constants
// needs no separate oracle: every constant in it also has coordinates
// over Q. The c_k multiply WHOLE right sides, never separate coordinates.
type mrSystemSolution struct {
	y mxPoly // vector, in increasing basis order
	c []*big.Rat
}

// mrClearRow clears denominators in Q(x) without changing the kernel.
func mrClearRow(row mxPoly, x string) ([]hzPoly, bool) {
	num, den := make([]hzPoly, len(row)), make([]hzPoly, len(row))
	common := hzInt(1)
	for i, v := range row {
		var ok bool
		num[i], den[i], ok = hessRFToDense(v, x)
		if !ok {
			return nil, false
		}
		common = hzLCM(common, den[i])
	}
	for i := range row {
		q, rem, ok := hzDivMod(common, den[i])
		if !ok || !hzIsZero(rem) {
			return nil, false
		}
		num[i] = hzMul(num[i], q)
	}
	return num, true
}

// mrConstantKernel implements Lemma 3.8 by equating coefficients in x.
func mrConstantKernel(rows []mxPoly, cols int, x string) ([][]*big.Rat, bool) {
	var matrix [][]*big.Rat
	for _, row := range rows {
		polys, ok := mrClearRow(row, x)
		if !ok || len(polys) != cols {
			return nil, false
		}
		start := len(matrix)
		for j, p := range polys {
			for i, v := range p {
				if v.Sign() != 0 {
					for len(matrix) <= start+i {
						matrix = append(matrix, make([]*big.Rat, cols))
					}
					matrix[start+i][j] = v
				}
			}
		}
	}
	return rationalNullspaceBasis(matrix, cols), true
}

// Differentiate Y_i repeatedly, recording D^j Y_i = u_j Y + v_j c.
// The first dependence among the u_j (at latest j = dim Y) gives a
// nonzero scalar operator sum a_j D^j with known right sides. No cyclic
// vector assumption or reconstruction from one coordinate is needed.
// These scalar equations are used ONLY for necessary bounds.
func (cv *mrCurve) scalarEquation(A, B []mxPoly, i int) (a, rhs []hzPoly, ok bool) {
	row, order, ok := mrScalarRelation(A, B, i, cv.baseField.DerivOp)
	if !ok {
		return nil, nil, false
	}
	polys, ok := mrClearRow(row, cv.x)
	if !ok || hzIsZero(polys[order]) {
		return nil, nil, false
	}
	return polys[:order+1], polys[order+1:], true
}

// mrScalarRelation also works before restriction from Q(x)(θ) to Q(x).
func mrScalarRelation(A, B []mxPoly, i int, dx *polynomial.DiffOperator) (mxPoly, int, bool) {
	n := len(A)
	u := mxMonomial(polynomial.NewRationalOne(), i)
	v := make(mxPoly, len(B))
	rows := make([][]*polynomial.RationalFunc, n)
	var vs []mxPoly
	for j := 0; j <= n; j++ {
		for k := range rows {
			rows[k] = append(rows[k], mxAt(u, k))
		}
		vs = append(vs, append(mxPoly{}, v...))
		if rel := mxNullspace(rows, j+1); len(rel) != 0 {
			r := rel[0]
			if mxRFZero(r[j]) {
				return nil, 0, false
			}
			var sum mxPoly
			for l, c := range r {
				sum = mxAdd(sum, mxScale(vs[l], c))
			}
			line := append(mxPoly{}, r...)
			for k := range B {
				line = append(line, mxAt(sum, k))
			}
			return line, j, true
		}
		next := make(mxPoly, n)
		for k := range next {
			next[k] = dx.DerivRationalFunc(mxAt(u, k))
		}
		for k := range A {
			next = mxSub(next, mxScale(A[k], mxAt(u, k)))
		}
		for k := range B {
			t := dx.DerivRationalFunc(mxAt(v, k))
			for l := range A {
				t = t.Add(mxAt(u, l).Mul(mxAt(B[k], l)))
			}
			v[k] = t.Simplify()
		}
		u = next
	}
	return nil, 0, false
}

func mrPolynomialDerivative(p hzPoly) hzPoly {
	var dp hzPoly
	for j := 1; j < len(p); j++ {
		dp = append(dp, new(big.Rat).Mul(p[j], big.NewRat(int64(j), 1)))
	}
	return dp
}

// mrIndicialBound bounds a pole order m at an irreducible P, or the
// degree m at infinity (P=nil). At P put s=min_j(ord_P a_j - j).
// If s-m is below every RHS order, the coefficient of P^(s-m) must
// vanish. After removing the nonzero leading coefficient of Y_i this is
//
//	sum_{ord a_j-j=s} (a_j/P^(s+j)) (P')^j (-m)(-m-1)...(-m-j+1) mod P.
//
// At infinity use s=max_j(deg a_j-j), leading coefficients and m
// instead of -m. Falling factorials of distinct degrees are independent.
// Every exceptional integer must be a root in EVERY rational coordinate.
func mrIndicialBound(a, rhs []hzPoly, P hzPoly) (int, bool) {
	finite := !hzIsZero(P)
	dp := mrPolynomialDerivative(P)
	order := func(v hzPoly) int {
		if finite {
			return -hzVal(v, P)
		}
		return hzDeg(v)
	}
	step := -1
	if finite {
		step = 1
	}
	s := order(a[len(a)-1]) + step*(len(a)-1)
	for j, v := range a {
		if !hzIsZero(v) {
			s = max(s, order(v)+step*j)
		}
	}
	bound := 0
	for _, v := range rhs {
		if !hzIsZero(v) {
			bound = max(bound, order(v)-s)
		}
	}
	// Project to a nonzero coordinate of the highest contributing
	// derivative. Its leading power in m cannot cancel.
	leads := make([]hzPoly, len(a))
	coord := 0
	for j, v := range a {
		if hzIsZero(v) || order(v)+step*j != s {
			continue
		}
		leads[j] = hzConst(hzLead(v))
		if finite {
			q, rem, ok := hzDivMod(v, hzPow(P, hzVal(v, P)))
			if !ok || !hzIsZero(rem) {
				return 0, false
			}
			leads[j] = hzMod(hzMul(q, hzPow(dp, j)), P)
		}
		coord = hzDeg(leads[j])
	}
	if coord < 0 {
		return 0, false
	}
	var ind hzPoly
	falling := hzInt(1)
	for j, v := range leads {
		ind = hzAdd(ind, hzScale(falling, hzCoef(v, coord)))
		falling = hzMul(falling, hzPoly{big.NewRat(-int64(j), 1), big.NewRat(-int64(step), 1)})
	}
	if hzDeg(ind) < 1 {
		return bound, !hzIsZero(ind)
	}
	roots, complete := rationalRootsCertified(hzToPOF(ind, "m"), "m", false)
	if !complete {
		return 0, false
	}
	for _, root := range roots {
		if root.Sign() <= 0 || !root.IsInt() {
			continue
		}
		if !root.Num().IsInt64() || root.Num().Int64() > mrMaxExceptionalOrder {
			return 0, false
		}
		bound = max(bound, int(root.Num().Int64()))
	}
	return bound, true
}

// A pole away from the leading coefficient of the cleared operator is
// impossible: the highest derivative would have a strictly larger pole.
func mrRationalBounds(a, rhs []hzPoly, x string) (hzPoly, int, bool) {
	deg, ok := mrIndicialBound(a, rhs, nil)
	if !ok {
		return nil, 0, false
	}
	den := hzInt(1)
	lead := a[len(a)-1]
	if hzDeg(lead) > 0 {
		factors, certified, err := factorUnivariateQCertifiedFn(hzToPOF(lead, x))
		if err != nil || !certified {
			return nil, 0, false
		}
		rest := lead
		for _, f := range factors {
			if f.Degree() < 1 {
				continue
			}
			P, ok := hessPOFToDense(f)
			if !ok || hzDeg(P) < 1 {
				return nil, 0, false
			}
			if hzVal(rest, P) == 0 {
				continue // repeated factor
			}
			rest, _, _ = hzDivMod(rest, hzPow(P, hzVal(rest, P)))
			m, ok := mrIndicialBound(a, rhs, P)
			if !ok {
				return nil, 0, false
			}
			den = hzMul(den, hzPow(P, m))
		}
		if hzDeg(rest) != 0 {
			return nil, 0, false
		}
	}
	return den, deg + hzDeg(den), true
}

// Substitute the bounded numerators into the ORIGINAL first-order
// system. This retains both the homogeneous space and all compatibility
// conditions between parameters. Failure of any bound is inconclusive.
func (cv *mrCurve) rationalSystem(A, B []mxPoly) ([]mrSystemSolution, bool) {
	n := len(A)
	rows := make([]mxPoly, n)
	for i := range rows {
		for _, b := range B {
			rows[i] = append(rows[i], mxAt(b, i).Neg())
		}
	}
	start := make([]int, n+1)
	start[0] = len(B)
	dens := make([]hzPoly, n)
	for i := range A {
		a, rhs, ok := cv.scalarEquation(A, B, i)
		if !ok {
			return nil, false
		}
		den, deg, ok := mrRationalBounds(a, rhs, cv.x)
		if !ok {
			return nil, false
		}
		dens[i] = den
		start[i+1] = start[i] + deg + 1
		if cv.maxUnknowns > 0 && start[i+1] > cv.maxUnknowns {
			return nil, false
		}
		for j := 0; j <= deg; j++ {
			basis := hzToRF(hzShiftUp(hzInt(1), j), den, cv.x)
			for l := range rows {
				v := mxAt(A[l], i).Mul(basis)
				if l == i {
					v = v.Add(cv.baseField.DerivOp.DerivRationalFunc(basis))
				}
				rows[l] = append(rows[l], v.Simplify())
			}
		}
	}
	kernel, ok := mrConstantKernel(rows, start[n], cv.x)
	if !ok {
		return nil, false
	}
	var out []mrSystemSolution
	for _, sol := range kernel {
		y := make(mxPoly, n)
		for i := range y {
			y[i] = hzToRF(sol[start[i]:start[i+1]], dens[i], cv.x)
		}
		out = append(out, mrSystemSolution{y, sol[:len(B)]})
	}
	return out, true
}
