package polynomial

// Closed-form integration of the rational function G(zeta) of integrate_trig_elliptic_oddquad.go whose
// denominator is zeta^k * prod (zeta^2 - x_i)^(e_i) * P^e with x_i in K (the degenerate poles of the
// components) and P an even quartic (the unsplit quadratic pole in w). The ordinary pipeline is NOT used:
// it writes the log part of such a function as a RootSum when the residues are not rational.
//
//  1. G = Q + sum_F N_F/F^(e_F) (partial fractions over the pairwise coprime factors F, exact over K);
//  2. Hermite reduction of each N_F/F^e = d/dzeta (U/F^(e-1)) + L/F, deg L < deg F (linear solve over K);
//  3. the simple parts: F = zeta: l0 log zeta;  F = zeta^2 - x: with r^2 = x,
//        int (l0 + l1 zeta)/(zeta^2 - x) = -l0 atanh(zeta/r)/r + (l1/2) log(zeta^2 - x);
//     F = P: biquadraticPartAST (the same two integrals at the two roots eta_pm of the quadratic).
// Both integrals are identities of derivatives for every complex x != 0 and either root r, so no branch
// is chosen: the certificate decides. A denominator of any other shape is a DECLINE.

import (
	"math/big"

	"ferratica/ast"
)

type oddPole struct {
	F ekPoly
	e int
	x *RationalFunc // F = zeta^2 - x (degree 2 only)
}

// oddPoles factors den = zeta^k * prod (zeta^2 - x_i)^e_i * P^e over the known candidates and the even quartic.
func oddPoles(cx *ekCtx, den ekPoly, m *RationalFunc) ([]oddPole, error) {
	var poles []oddPole
	strip := func(f ekPoly) int {
		e := 0
		for len(den) > len(f) {
			quo, rem, err := ekpDivMod(cx, den, f)
			if err != nil || len(rem.trim()) != 0 {
				break
			}
			den = quo
			e++
		}
		return e
	}
	if e := strip(ekPoly{ekConst(0), ekConst(1)}); e > 0 {
		poles = append(poles, oddPole{F: ekPoly{ekConst(0), ekConst(1)}, e: e})
	}
	var seen []*RationalFunc
	for _, x0 := range []*RationalFunc{ekConst(1), m, ekSub(cx, ekConst(1), m), ekNeg(m)} {
		dup := x0.IsZero()
		for _, s := range seen {
			if ekEq(cx, s, x0) {
				dup = true
			}
		}
		if dup {
			continue
		}
		seen = append(seen, x0)
		f := ekPoly{ekNeg(x0), ekConst(0), ekConst(1)}
		if e := strip(f); e > 0 {
			poles = append(poles, oddPole{F: f, e: e, x: x0})
		}
	}
	if den.deg() > 0 {
		P, e, err := oddQuadFactor(cx, den)
		if err != nil {
			return nil, err
		}
		if quo, rem, err := ekpDivMod(cx, den, ekpPow(cx, P, e)); err != nil || len(rem.trim()) != 0 || quo.deg() > 0 {
			return nil, errEllipticDecline
		}
		poles = append(poles, oddPole{F: P, e: e})
	}
	return poles, nil
}

// oddSplit solves R = N1 D2 + N2 D1 with deg N1 < deg D1, deg N2 < deg D2 (D1, D2 coprime).
func oddSplit(cx *ekCtx, R, D1, D2 ekPoly) (N1, N2 ekPoly, err error) {
	n1, n2 := D1.deg(), D2.deg()
	n := n1 + n2
	rows := make([][]*RationalFunc, n)
	rhs := make([]*RationalFunc, n)
	for i := range rows {
		rows[i] = make([]*RationalFunc, n)
		for j := range rows[i] {
			rows[i][j] = ekConst(0)
		}
		rhs[i] = ekConst(0)
		if i < len(R) {
			rhs[i] = R[i]
		}
	}
	for j := 0; j < n1; j++ {
		for k, c := range D2 {
			if j+k < n {
				rows[j+k][j] = ekAdd(cx, rows[j+k][j], c)
			}
		}
	}
	for j := 0; j < n2; j++ {
		for k, c := range D1 {
			if j+k < n {
				rows[j+k][n1+j] = ekAdd(cx, rows[j+k][n1+j], c)
			}
		}
	}
	x, ok, err := ekSolve(cx, rows, rhs)
	if err != nil || !ok {
		return nil, nil, errEllipticDecline
	}
	return ekPoly(x[:n1]).trim(), ekPoly(x[n1:]).trim(), nil
}

// oddHermite solves B = U' F - (e-1) U F' + L F^(e-1), deg U < d (e-1), deg L < d, d = deg F.
func oddHermite(cx *ekCtx, B, F ekPoly, e int) (U, L ekPoly, err error) {
	d := F.deg()
	nU, nL := d*(e-1), d
	n := nU + nL
	Pm := ekpPow(cx, F, e-1)
	dF := ekpDeriv(cx, F)
	rows := make([][]*RationalFunc, n)
	rhs := make([]*RationalFunc, n)
	for i := range rows {
		rows[i] = make([]*RationalFunc, n)
		for j := range rows[i] {
			rows[i][j] = ekConst(0)
		}
		rhs[i] = ekConst(0)
		if i < len(B) {
			rhs[i] = B[i]
		}
	}
	put := func(col int, poly ekPoly) {
		for k, c := range poly {
			if k < n {
				rows[k][col] = ekAdd(cx, rows[k][col], c)
			}
		}
	}
	mono := func(j int) ekPoly {
		m := make(ekPoly, j+1)
		for i := range m {
			m[i] = ekConst(0)
		}
		m[j] = ekConst(1)
		return m
	}
	for j := 0; j < nU; j++ {
		mj := mono(j)
		term := ekpMul(cx, ekpDeriv(cx, mj), F)
		term = ekpSub(cx, term, ekpScale(cx, ekpMul(cx, mj, dF), ekConst(int64(e-1))))
		put(j, term)
	}
	for j := 0; j < nL; j++ {
		put(nU+j, ekpMul(cx, mono(j), Pm))
	}
	x, ok, err := ekSolve(cx, rows, rhs)
	if err != nil || !ok {
		return nil, nil, errEllipticDecline
	}
	return ekPoly(x[:nU]).trim(), ekPoly(x[nU:]).trim(), nil
}

// oddRationalIntegrate returns an antiderivative of g(zeta) with zeta substituted by the expression zeta.
func oddRationalIntegrate(cx *ekCtx, g ekw, m *RationalFunc, zeta ast.Expr) (ast.Expr, error) {
	poles, err := oddPoles(cx, g.den, m)
	if err != nil {
		return nil, err
	}
	Q, R, err := ekpDivMod(cx, g.num, g.den)
	if err != nil {
		return nil, err
	}
	var out ast.Expr = sfbpZero()
	if len(Q.trim()) > 0 {
		anti := make(ekPoly, len(Q)+1)
		anti[0] = ekConst(0)
		for i, c := range Q {
			anti[i+1] = ekMul(cx, c, ekMustInv(cx, ekConst(int64(i+1))))
		}
		qa, err := ekpToAST(anti, zeta)
		if err != nil {
			return nil, err
		}
		out = ast.NewAdd(out, qa)
	}
	rest := R
	for i, pl := range poles {
		Fe := ekpPow(cx, pl.F, pl.e)
		var N ekPoly
		if i == len(poles)-1 {
			N = rest
		} else {
			others := ekPoly{ekConst(1)}
			for _, o := range poles[i+1:] {
				others = ekpMul(cx, others, ekpPow(cx, o.F, o.e))
			}
			var next ekPoly
			if N, next, err = oddSplit(cx, rest, Fe, others); err != nil {
				return nil, err
			}
			rest = next
		}
		part, err := oddPoleIntegral(cx, N, pl, zeta)
		if err != nil {
			return nil, err
		}
		out = ast.NewAdd(out, part)
	}
	return out, nil
}

func oddPoleIntegral(cx *ekCtx, N ekPoly, pl oddPole, zeta ast.Expr) (ast.Expr, error) {
	U, L, err := oddHermite(cx, N, pl.F, pl.e)
	if err != nil {
		return nil, err
	}
	if pl.F.deg() == 4 {
		return biquadraticPartAST(cx, U, L, pl.F, pl.e, zeta)
	}
	var out ast.Expr = sfbpZero()
	if len(U) > 0 {
		uA, err := ekpToAST(U, zeta)
		if err != nil {
			return nil, err
		}
		fA, err := ekpToAST(pl.F, zeta)
		if err != nil {
			return nil, err
		}
		out = ast.NewDiv(uA, ast.NewPower(fA, ast.NewInteger(big.NewInt(int64(pl.e-1)))))
	}
	if len(L.trim()) == 0 {
		return out, nil
	}
	coef := func(i int) (ast.Expr, error) {
		if i >= len(L) || L[i].IsZero() {
			return sfbpZero(), nil
		}
		return ekToAST(L[i])
	}
	l0, err := coef(0)
	if err != nil {
		return nil, err
	}
	l1, err := coef(1)
	if err != nil {
		return nil, err
	}
	two := ast.NewInteger(big.NewInt(2))
	if pl.F.deg() == 1 { // zeta
		return ast.NewAdd(out, ast.NewMul(l0, ast.NewCall("log", cloneExprAST(zeta)))), nil
	}
	xA, err := ekToAST(pl.x)
	if err != nil {
		return nil, err
	}
	r := ast.NewCall("sqrt", xA)
	atanh := ast.NewCall("atanh", ast.NewDiv(cloneExprAST(zeta), cloneExprAST(r)))
	lg := ast.NewCall("log", ast.NewSub(ast.NewPower(cloneExprAST(zeta), cloneExprAST(two)), cloneExprAST(xA)))
	t0 := ast.NewMul(oddNeg(ast.NewDiv(l0, cloneExprAST(r))), atanh)
	t1 := ast.NewMul(ast.NewDiv(l1, two), lg)
	return ast.NewAdd(out, ast.NewAdd(t0, t1)), nil
}
