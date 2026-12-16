// The even-part ansatz and its exact linear solve over Q(parameters).

package polynomial

import ()

// ---- the reduction of c0 (1 - m w)/Delta ----

type ellipticPiTerm struct {
	nu, coeff *RationalFunc
}

// ellipticQuadTerm is the simple-pole part (A + B w)/F(w) at an irreducible-or-unsplit quadratic F of
// the denominator; it becomes two Pi terms with conjugate nu over K(sqrt(disc F)).
type ellipticQuadTerm struct {
	F    ekPoly
	A, B *RationalFunc
}

type ellipticReduction struct {
	N, H   ekPoly
	cF, cE *RationalFunc
	pis    []ellipticPiTerm
	quads  []ellipticQuadTerm
}

// ellipticSqfreeParts writes a monic P over K as prod F_k^k with F_k monic squarefree and pairwise
// coprime: s_1 = P/gcd(P, P'), P_2 = P/s_1, s_2 = P_2/gcd(P_2, P_2'), ...; F_k = s_k/s_{k+1}.
func ellipticSqfreeParts(cx *ekCtx, P ekPoly) (parts []ekPoly, mult []int, err error) {
	var ss []ekPoly
	for P.deg() > 0 {
		g, err := ekpGCD(cx, P, ekpDeriv(cx, P))
		if err != nil {
			return nil, nil, err
		}
		sq, _, err := ekpDivMod(cx, P, g)
		if err != nil {
			return nil, nil, err
		}
		ss = append(ss, sq)
		if P, _, err = ekpDivMod(cx, P, sq); err != nil {
			return nil, nil, err
		}
		if len(ss) > ellipticMaxDegree {
			return nil, nil, errEllipticDecline
		}
	}
	ss = append(ss, ekPoly{ekConst(1)})
	for k := 0; k+1 < len(ss); k++ {
		f, _, err := ekpDivMod(cx, ss[k], ss[k+1])
		if err != nil {
			return nil, nil, err
		}
		if f.deg() > 0 {
			parts, mult = append(parts, f), append(mult, k+1)
		}
	}
	return parts, mult, nil
}

// ellipticReduce solves g = Phi[h] + cF + cE (1 - m w) + sum c_nu/(1 - nu w) + sum (A + B w)/F with
// h = N/H. Degenerate poles are w = 0, 1, 1/m (h has the same pole order, no Pi); every other pole of g
// is a K-rational root w0 (nu = 1/w0, h has order one less and a Pi(nu) absorbs the simple part) or an
// unsplit quadratic factor F of the denominator (Pi at the two conjugate nu). A factor of degree three
// or more is declined.
func ellipticReduce(cx *ekCtx, g ekw, m *RationalFunc) (*ellipticReduction, error) {
	invM, err := ekInv(cx, m)
	if err != nil {
		return nil, err
	}
	zero, one := ekConst(0), ekConst(1)
	type pole struct {
		w0         *RationalFunc // linear pole
		F          ekPoly        // quadratic pole
		e, eh      int
		degenerate bool
	}
	factor := func(p pole) ekPoly {
		if p.F != nil {
			return p.F
		}
		return ekPoly{ekNeg(p.w0), one}
	}
	var poles []pole
	q := g.den
	var roots []*RationalFunc
	for _, c := range []*RationalFunc{zero, one, invM} {
		dup := false
		for _, r := range roots {
			if ekEq(cx, r, c) {
				dup = true
			}
		}
		if !dup {
			roots = append(roots, c)
		}
	}
	for _, w0 := range roots {
		e := 0
		for len(q) > 0 && ekpEval(cx, q, w0).IsZero() {
			quo, _, err := ekpDivMod(cx, q, ekPoly{ekNeg(w0), one})
			if err != nil {
				return nil, err
			}
			q = quo
			e++
		}
		if e > 0 {
			poles = append(poles, pole{w0: w0, e: e, eh: e, degenerate: true})
		}
	}
	parts, mult, err := ellipticSqfreeParts(cx, q)
	if err != nil {
		return nil, err
	}
	for i, f := range parts {
		switch f.deg() {
		case 1:
			w0 := ekNeg(f[0]) // f is monic
			poles = append(poles, pole{w0: w0, e: mult[i], eh: mult[i] - 1})
		case 2:
			disc := ekSub(cx, ekMul(cx, f[1], f[1]), ekMul(cx, ekConst(4), f[0]))
			if root, ok := ellipticSqrtInK(disc); ok {
				// F = (w - w1)(w - w2) with w1,2 = (-f1 -+ root)/2, both K-rational.
				half := ekMustInv(cx, ekConst(2))
				w1 := ekMul(cx, ekSub(cx, ekNeg(f[1]), root), half)
				w2 := ekMul(cx, ekAdd(cx, ekNeg(f[1]), root), half)
				poles = append(poles, pole{w0: w1, e: mult[i], eh: mult[i] - 1}, pole{w0: w2, e: mult[i], eh: mult[i] - 1})
				break
			}
			poles = append(poles, pole{F: f, e: mult[i], eh: mult[i] - 1})
		default:
			return nil, errEllipticDecline // an irreducible-or-unsplit factor of degree >= 3
		}
	}
	H := ekPoly{one}
	for _, p := range poles {
		for i := 0; i < p.eh; i++ {
			H = ekpMul(cx, H, factor(p))
		}
	}
	Q := g.den
	ng := g.num.deg() - g.den.deg()
	dN := H.deg()
	if ng-2 > 0 {
		dN += ng - 2
	}
	if dN > ellipticMaxDegree {
		return nil, errEllipticDecline
	}
	wp := ekpW()
	oneMinusW := ekPoly{one, ekConst(-1)}
	oneMinusMw := ekPoly{one, ekNeg(m)}
	oneMinus2w := ekPoly{one, ekConst(-2)}
	Pp := ekpSub(cx, ekpMul(cx, oneMinus2w, oneMinusMw), ekpScale(cx, ekpMul(cx, wp, oneMinusW), m))
	Z := ekpScale(cx, ekpMul(cx, ekpMul(cx, wp, oneMinusW), oneMinusMw), ekConst(2))
	H2 := ekpMul(cx, H, H)
	H2Q := ekpMul(cx, H2, Q)
	Hd := ekpDeriv(cx, H)

	var cols []ekPoly
	for k := 0; k <= dN; k++ {
		wk := make(ekPoly, k+1)
		for i := range wk {
			wk[i] = ekConst(0)
		}
		wk[k] = one
		wkd := ekpDeriv(cx, wk)
		term1 := ekpMul(cx, ekpMul(cx, Pp, wk), H)
		term2 := ekpMul(cx, Z, ekpSub(cx, ekpMul(cx, wkd, H), ekpMul(cx, wk, Hd)))
		cols = append(cols, ekpMul(cx, Q, ekpAdd(cx, term1, term2)))
	}
	cols = append(cols, H2Q, ekpMul(cx, oneMinusMw, H2Q))
	var linPoles, quadPoles []pole
	for _, p := range poles {
		if p.degenerate {
			continue
		}
		quo, rem, err := ekpDivMod(cx, Q, factor(p))
		if err != nil || len(rem) != 0 {
			return nil, errEllipticDecline
		}
		base := ekpMul(cx, H2, quo)
		if p.F != nil {
			cols = append(cols, base, ekpMul(cx, wp, base))
			quadPoles = append(quadPoles, p)
			continue
		}
		cols = append(cols, ekpScale(cx, base, ekNeg(p.w0)))
		linPoles = append(linPoles, p)
	}
	rhs := ekpMul(cx, g.num, H2)
	maxLen := len(rhs)
	for _, c := range cols {
		if len(c) > maxLen {
			maxLen = len(c)
		}
	}
	x, ok, err := ekSolveReduction(cx, cols, rhs, maxLen, dN)
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, errEllipticDecline
	}
	red := &ellipticReduction{H: H, cF: x[dN+1], cE: x[dN+2]}
	red.N = ekPoly(x[:dN+1]).trim()
	at := dN + 3
	// The unknowns follow the order of the columns, which is the order of poles (a quadratic factor can precede a
	// linear one; assigning all linear poles first, as before, mispaired the coefficients in that case).
	for _, p := range poles {
		if p.degenerate {
			continue
		}
		if p.F != nil {
			red.quads = append(red.quads, ellipticQuadTerm{p.F, x[at], x[at+1]})
			at += 2
			continue
		}
		nu, err := ekInv(cx, p.w0)
		if err != nil {
			return nil, err
		}
		red.pis = append(red.pis, ellipticPiTerm{nu, x[at]})
		at++
	}
	return red, nil
}

// ellipticSqrtInK returns r in K with r^2 = d when d is a perfect square of Q(parameters).

// ekSolveReduction solves sum_j x_j cols[j] = rhs coefficientwise in w (rows are the powers of w up to
// maxLen-1). The first dN+1 columns are Phi[w^k] H, and Phi raises the degree by two (the leading
// coefficient of Phi[w^k] for H = 1 is m (2k + 3), nonzero), so the system is banded and triangular from
// the TOP power of w. The rows are therefore taken from the top power down and the N coefficients are
// eliminated from the highest k down (ekSolveFullRank: row-incremental, stopping at full rank, the unread
// rows verified exactly), which creates no fill and divides only by the leading coefficients. The
// elimination left to right (low powers first, every row reduced against every pivot) divides by the
// intermediate rational functions of the whole band and swells over Q(parameters): the 5/2 two-radical
// rows exhausted the work limit there (measured: 3.5M against 0.5M monomial operations, 40 s against 9 s).
// The ORDER of elimination is the only change: a full-rank system has a unique solution, so the vector
// is the same. A rank deficient system (a free unknown, which ekSolve sets to 0 in its own column
// order) is re-solved by ekSolve in the original order, so the answer equals the original in every case.
func ekSolveReduction(cx *ekCtx, cols []ekPoly, rhs ekPoly, maxLen, dN int) ([]*RationalFunc, bool, error) {
	zero := ekConst(0)
	entry := func(l, j int) *RationalFunc {
		if l < len(cols[j]) {
			return cols[j][l]
		}
		return zero
	}
	rhsAt := func(l int) *RationalFunc {
		if l < len(rhs) {
			return rhs[l]
		}
		return zero
	}
	perm := make([]int, 0, len(cols))
	for k := dN; k >= 0; k-- {
		perm = append(perm, k)
	}
	for j := dN + 1; j < len(cols); j++ {
		perm = append(perm, j)
	}
	A := make([][]*RationalFunc, maxLen)
	b := make([]*RationalFunc, maxLen)
	for r := 0; r < maxLen; r++ {
		l := maxLen - 1 - r
		A[r] = make([]*RationalFunc, len(cols))
		for p, j := range perm {
			A[r][p] = entry(l, j)
		}
		b[r] = rhsAt(l)
	}
	xp, status, err := ekSolveFullRank(cx, A, b)
	if err != nil {
		return nil, false, err
	}
	switch status {
	case ekInconsistent:
		return nil, false, nil
	case ekSolved:
		x := make([]*RationalFunc, len(cols))
		for p, j := range perm {
			x[j] = xp[p]
		}
		return x, true, nil
	}
	for r := 0; r < maxLen; r++ {
		for j := range cols {
			A[r][j] = entry(r, j)
		}
		b[r] = rhsAt(r)
	}
	return ekSolve(cx, A, b)
}
