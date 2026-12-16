package polynomial

// The component odd in S C of the half-angle reduction (integrate_trig_elliptic*.go) when the integrand
// also has an unsplit quadratic pole in w, e.g. sin(u) sqrt(g cos u)/(a + b sin u) (RUBI 4.1.x, class G1).
//
// MATHEMATICS. The odd component integrates to  int S C c3(w) Delta dphi = (1/2) int c3(w) sqrt(1 - m w) dw
// (S C dphi = dw/2). With z = sqrt(1 - m w), w = (1 - z^2)/m, dw = -(2 z/m) dz this is
//     int G(z) dz,   G(z) = -(1/m) z^2 c3((1 - z^2)/m)            a rational function of z over K.
// A pole of c3 at an unsplit quadratic of w (for 1/(a + b sin u): a^2 - b^2 sin^2 u = a^2 - b^2 (1 - z^4)
// when m = 2, w = sin^2(u/2)) becomes a factor P = z^4 - kappa of the denominator, kappa in K. The ordinary
// pipeline writes its log part as a RootSum, unusable here, so the factor is integrated explicitly:
//  1. partial fractions G = Q + A/Dgood + B/P^e (Dgood coprime to P);
//  2. Hermite reduction B/P^e = d/dz (U/P^(e-1)) + L/P by an exact linear solve over K;
//  3. with rho = kappa^(1/4), L = l0 + l1 z + l2 z^2 + l3 z^3 and the elementary integrals
//        int dz/(z^4 - rho^4)   = -(atanh(z/rho) + atan(z/rho))/(2 rho^3)
//        int z^2 dz/(z^4 - rho^4) = (atan(z/rho) - atanh(z/rho))/(2 rho)
//        int z dz/(z^4 - rho^4)   = -atanh(z^2/rho^2)/(2 rho^2)
//        int z^3 dz/(z^4 - rho^4) = log(z^4 - kappa)/4,
//     each derived from 1/(z^4 - rho^4) = (1/(2 rho^2))(1/(z^2 - rho^2) - 1/(z^2 + rho^2)) and
//     int dz/(z^2 - rho^2) = -atanh(z/rho)/rho, int dz/(z^2 + rho^2) = atan(z/rho)/rho. They hold for every
//     complex rho != 0, so no branch of the fourth root needs to be chosen: the certificate decides.
// Dgood/Q/A are integrated by the ordinary pipeline as a nested request. The answer is accepted only by
// verifyHypergeometricAnswerByComplexAD against the original integrand; any unrecognised pole shape is a
// DECLINE ("not handled"), never a verdict.

import (
	"math/big"

	"ferratica/ast"
)

// ekpCompose returns p(x(z)) for polynomials p, x in K[.].
func ekpCompose(cx *ekCtx, p, x ekPoly) ekPoly {
	acc := ekPoly{}
	for i := len(p) - 1; i >= 0; i-- {
		acc = ekpAdd(cx, ekpMul(cx, acc, x), ekpConst(p[i]))
	}
	return acc.trim()
}

func ekpPow(cx *ekCtx, p ekPoly, n int) ekPoly {
	out := ekPoly{ekConst(1)}
	for i := 0; i < n; i++ {
		out = ekpMul(cx, out, p)
	}
	return out
}

// quartic4Kappa recognises z^4 - kappa (monic) and returns kappa.
func quartic4Kappa(f ekPoly) (*RationalFunc, bool) {
	f = f.trim()
	if len(f) != 5 || !f[1].IsZero() || !f[2].IsZero() || !f[3].IsZero() || f[0].IsZero() {
		return nil, false
	}
	return ekNeg(f[0]), true
}

// quadOddElementary integrates the component F[3] (odd in S C) when the reduction of c0 has an unsplit
// quadratic pole, returning the antiderivative in the original variable.
func (p *ellipticParts) quadOddElementary(params []string, inherit func(*IntegrateOptions)) (ast.Expr, error) {
	cx := p.cx
	mInv, err := ekInv(cx, p.m)
	if err != nil {
		return nil, err
	}
	// w = (1 - z^2)/m
	wz := ekPoly{mInv, ekConst(0), ekNeg(mInv)}
	c3 := p.F[3]
	num := ekpMul(cx, ekPoly{ekConst(0), ekConst(0), ekNeg(mInv)}, ekpCompose(cx, c3.num, wz))
	den := ekpCompose(cx, c3.den, wz)
	g, err := ekwNew(cx, num, den)
	if err != nil {
		return nil, err
	}
	if len(g.den) > ellipticMaxDegree {
		return nil, errEllipticDecline
	}
	// The poles w = 0, 1, 1/m of c3 (z^2 = 1, z^2 = 1 - m, z = 0) are rational in z: strip them before the
	// squarefree decomposition, which would otherwise glue them to the quartic of the quadratic pole.
	q := g.den
	for _, known := range []ekPoly{{ekConst(0), ekConst(1)}, {ekConst(-1), ekConst(0), ekConst(1)},
		{ekSub(cx, ekConst(-1), ekNeg(p.m)), ekConst(0), ekConst(1)}} {
		for len(q) > 0 {
			quo, rem, err := ekpDivMod(cx, q, known)
			if err != nil || len(rem) != 0 {
				break
			}
			q = quo
		}
	}
	parts, mult, err := ellipticSqfreeParts(cx, q)
	if err != nil {
		return nil, err
	}
	badIdx := -1
	var kappa *RationalFunc
	for i, f := range parts {
		// z^4 - 1 splits over Q (the poles w = 0, 1 of csc): the ordinary pipeline integrates it.
		if k, ok := quartic4Kappa(f); ok && !k.IsOne() {
			if badIdx >= 0 {
				return nil, errEllipticDecline
			}
			badIdx, kappa = i, k
		}
	}
	if badIdx < 0 {
		return nil, errEllipticDecline
	}
	P, e := parts[badIdx], mult[badIdx]
	Pe := ekpPow(cx, P, e)
	dgood, rem, err := ekpDivMod(cx, g.den, Pe)
	if err != nil || len(rem) != 0 {
		return nil, errEllipticDecline
	}
	if len(dgood) == 0 {
		dgood = ekPoly{ekConst(1)}
	}
	Q, R, err := ekpDivMod(cx, g.num, g.den)
	if err != nil {
		return nil, err
	}
	A, B, err := ekPartialFractions(cx, R, dgood, Pe, e)
	if err != nil {
		return nil, err
	}
	U, L, err := ekHermiteQuartic(cx, B, P, e)
	if err != nil {
		return nil, err
	}
	zName := "zphi"
	zVar := ast.NewVar(zName)
	delta := ast.NewCall("sqrt", ast.NewDiv(cloneExprAST(p.TAST), mustEkAST(p.t0)))
	var out ast.Expr = sfbpZero()
	// ordinary part by the pipeline
	if len(Q.trim()) > 0 || len(A.trim()) > 0 {
		goodAST, err := ekpToAST(Q, zVar)
		if err != nil {
			return nil, err
		}
		if len(A.trim()) > 0 {
			aA, err := ekpToAST(A, zVar)
			if err != nil {
				return nil, err
			}
			dA, err := ekpToAST(dgood, zVar)
			if err != nil {
				return nil, err
			}
			goodAST = ast.NewAdd(goodAST, ast.NewDiv(aA, dA))
		}
		elem, ok := postFailureFormula(integrateInnerOutcomeWith(sfbpKey(goodAST), zName, params, inherit))
		if !ok {
			return nil, errEllipticDecline
		}
		parsed, okP := sfbpParse(elem)
		if !okP {
			return nil, errEllipticDecline
		}
		out = ast.NewAdd(out, substituteSymbolAST(parsed, zName, cloneExprAST(delta)))
	}
	hz, err := p.hermiteLogAST(cx, U, L, P, e, kappa, delta)
	if err != nil {
		return nil, err
	}
	return ast.NewAdd(out, hz), nil
}

func mustEkAST(c *RationalFunc) ast.Expr {
	a, err := ekToAST(c)
	if err != nil {
		panic(errEllipticDecline)
	}
	return a
}

// ekPartialFractions solves R = B*dgood + A*Pe with deg B < 4e, deg A < deg dgood.
func ekPartialFractions(cx *ekCtx, R, dgood, Pe ekPoly, e int) (A, B ekPoly, err error) {
	nB, nA := 4*e, dgood.deg()
	if nA < 0 {
		nA = 0
	}
	n := nB + nA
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
	for j := 0; j < nB; j++ {
		for k, c := range dgood {
			if j+k < n {
				rows[j+k][j] = ekAdd(cx, rows[j+k][j], c)
			}
		}
	}
	for j := 0; j < nA; j++ {
		for k, c := range Pe {
			if j+k < n {
				rows[j+k][nB+j] = ekAdd(cx, rows[j+k][nB+j], c)
			}
		}
	}
	x, ok, err := ekSolve(cx, rows, rhs)
	if err != nil || !ok {
		return nil, nil, errEllipticDecline
	}
	return ekPoly(x[nB:]).trim(), ekPoly(x[:nB]).trim(), nil
}

// ekHermiteQuartic solves B = U' P - (e-1) U P' + L P^(e-1), deg U < 4(e-1), deg L < 4.
func ekHermiteQuartic(cx *ekCtx, B, P ekPoly, e int) (U, L ekPoly, err error) {
	nU, nL := 4*(e-1), 4
	n := nU + nL
	Pm := ekpPow(cx, P, e-1)
	dP := ekpDeriv(cx, P)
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
	for j := 0; j < nU; j++ {
		mono := make(ekPoly, j+1)
		for i := range mono {
			mono[i] = ekConst(0)
		}
		mono[j] = ekConst(1)
		term := ekpMul(cx, ekpDeriv(cx, mono), P)
		term = ekpSub(cx, term, ekpScale(cx, ekpMul(cx, mono, dP), ekConst(int64(e-1))))
		put(j, term)
	}
	for j := 0; j < nL; j++ {
		mono := make(ekPoly, j+1)
		for i := range mono {
			mono[i] = ekConst(0)
		}
		mono[j] = ekConst(1)
		put(nU+j, ekpMul(cx, mono, Pm))
	}
	x, ok, err := ekSolve(cx, rows, rhs)
	if err != nil || !ok {
		return nil, nil, errEllipticDecline
	}
	return ekPoly(x[:nU]).trim(), ekPoly(x[nU:]).trim(), nil
}

// hermiteLogAST writes U/P^(e-1) + int L/P in the variable z = delta.
func (p *ellipticParts) hermiteLogAST(cx *ekCtx, U, L, P ekPoly, e int, kappa *RationalFunc, delta ast.Expr) (ast.Expr, error) {
	one, two := sfbpOne(), ast.NewInteger(big.NewInt(2))
	z := cloneExprAST(delta)
	var out ast.Expr = sfbpZero()
	if len(U) > 0 {
		uA, err := ekpToAST(U, z)
		if err != nil {
			return nil, err
		}
		pA, err := ekpToAST(P, z)
		if err != nil {
			return nil, err
		}
		out = ast.NewDiv(uA, ast.NewPower(pA, ast.NewInteger(big.NewInt(int64(e-1)))))
	}
	kA, err := ekToAST(kappa)
	if err != nil {
		return nil, err
	}
	rho := ast.NewPower(cloneExprAST(kA), ast.NewDiv(cloneExprAST(one), ast.NewInteger(big.NewInt(4))))
	pw := func(n int64) ast.Expr { return ast.NewPower(cloneExprAST(rho), ast.NewInteger(big.NewInt(n))) }
	atanZ := ast.NewCall("atan", ast.NewDiv(cloneExprAST(z), cloneExprAST(rho)))
	atanhZ := ast.NewCall("atanh", ast.NewDiv(cloneExprAST(z), cloneExprAST(rho)))
	atanhZ2 := ast.NewCall("atanh", ast.NewDiv(ast.NewPower(cloneExprAST(z), two), pw(2)))
	logP := ast.NewCall("log", ast.NewSub(ast.NewPower(cloneExprAST(z), ast.NewInteger(big.NewInt(4))), cloneExprAST(kA)))
	neg1 := ast.NewInteger(big.NewInt(-1))
	coef := func(i int) (ast.Expr, bool, error) {
		if i >= len(L) || L[i].IsZero() {
			return nil, false, nil
		}
		c, err := ekToAST(L[i])
		return c, true, err
	}
	add := func(i int, f ast.Expr) error {
		c, ok, err := coef(i)
		if err != nil || !ok {
			return err
		}
		out = ast.NewAdd(out, ast.NewMul(c, f))
		return nil
	}
	// l0: -(atanh + atan)/(2 rho^3); l1: -atanh(z^2/rho^2)/(2 rho^2); l2: (atan - atanh)/(2 rho); l3: log/4
	if err := add(0, ast.NewMul(ast.NewDiv(neg1, ast.NewMul(cloneExprAST(two), pw(3))), ast.NewAdd(cloneExprAST(atanhZ), cloneExprAST(atanZ)))); err != nil {
		return nil, err
	}
	if err := add(1, ast.NewMul(ast.NewDiv(cloneExprAST(neg1), ast.NewMul(cloneExprAST(two), pw(2))), atanhZ2)); err != nil {
		return nil, err
	}
	if err := add(2, ast.NewMul(ast.NewDiv(cloneExprAST(one), ast.NewMul(cloneExprAST(two), pw(1))), ast.NewSub(cloneExprAST(atanZ), cloneExprAST(atanhZ)))); err != nil {
		return nil, err
	}
	if err := add(3, ast.NewMul(ast.NewDiv(cloneExprAST(one), ast.NewInteger(big.NewInt(4))), logP)); err != nil {
		return nil, err
	}
	return out, nil
}
