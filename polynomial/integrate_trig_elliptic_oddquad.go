package polynomial

// The components odd in S, C or S C of the half-angle reduction (integrate_trig_elliptic*.go) when the
// integrand also has an unsplit quadratic pole F(w) (round 3, class I1: sqrt(sin u) sqrt(cos u) times a
// rational function of sin u, e.g. 1/((a + b sin u) sqrt(d sin u) sqrt(g cos u))).
//
// MATHEMATICS. With w = S^2, C^2 = 1 - w, Delta = sqrt(1 - m w) and dw = 2 S C dphi, each odd component
// is the integral of a rational function of one parameter zeta over K = Q(parameters), the conic
// parametrisation of the algebraic function it contains:
//   S C c3(w) Delta dphi = (1/2) c3 Delta dw,  zeta = Delta,        w = (1 - zeta^2)/m,   G3 = -(1/m) zeta^2 c3
//   S   c1(w) Delta dphi = (1/2) c1 zeta dw,   zeta = Delta/C,      w = (1 - zeta^2)/(m - zeta^2),
//                                                                       G1 = (1 - m) zeta^2 c1/(m - zeta^2)^2
//   C   c2(w) Delta dphi = (1/2) c2 zeta dw,   zeta = Delta/S,      w = 1/(m + zeta^2),
//                                                                       G2 = -zeta^2 c2/(m + zeta^2)^2
// (S dphi = dw/(2C), C dphi = dw/(2S); zeta is DEFINED as the quotient, so no sign of a root is chosen).
// w is a rational function of zeta^2, so an unsplit quadratic F(w) becomes an EVEN quartic
// P = zeta^4 + alpha zeta^2 + beta. The ordinary pipeline writes the log part of such a pole as a RootSum
// (unusable here), so the factor is integrated explicitly:
//  1. partial fractions G = Q + A/Dgood + B/P^e (Dgood coprime to P);
//  2. Hermite reduction B/P^e = d/dzeta (U/P^(e-1)) + L/P by an exact linear solve over K (ekHermiteQuartic);
//  3. with D = alpha^2 - 4 beta, eta_pm = (-alpha +- sqrt(D))/2 (the roots of x^2 + alpha x + beta),
//        1/P         = (1/sqrt D)(1/(zeta^2 - eta_+) - 1/(zeta^2 - eta_-)),
//        zeta^2/P    = (1/sqrt D)(eta_+/(zeta^2 - eta_+) - eta_-/(zeta^2 - eta_-)),
//     and the elementary integrals int dzeta/(zeta^2 - eta) = -atanh(zeta/r)/r (r^2 = eta) and
//     int zeta dzeta/(zeta^2 - eta) = (1/2) log(zeta^2 - eta). Each is an identity of derivatives that holds
//     for every complex eta != 0 and either root r, so no branch of a root is chosen: the certificate
//     decides.
// For P = zeta^4 - kappa this is the formula of integrate_trig_elliptic_cosroot.go with rho^2 = sqrt(kappa).
// Dgood/Q/A are integrated by the ordinary pipeline as a nested request. A pole shape not of this form
// (an odd quartic, two different quartics, a degree other than four) is a DECLINE ("not handled").

import (
	"math/big"

	"ferratica/ast"
)

// oddPieceChart returns, for the component comp (1, 2 or 3), w = a/b and the prefactor pre/preDen with
// G(zeta) = pre/preDen * c(w(zeta)).
func (p *ellipticParts) oddPieceChart(cx *ekCtx, comp int) (a, b, pre, preDen ekPoly, err error) {
	one := ekPoly{ekConst(1)}
	switch comp {
	case 3:
		mInv, e := ekInv(cx, p.m)
		if e != nil {
			return nil, nil, nil, nil, e
		}
		return ekPoly{mInv, ekConst(0), ekNeg(mInv)}, one,
			ekPoly{ekConst(0), ekConst(0), ekNeg(mInv)}, one, nil
	case 1:
		b = ekPoly{p.m, ekConst(0), ekConst(-1)}
		return ekPoly{ekConst(1), ekConst(0), ekConst(-1)}, b,
			ekPoly{ekConst(0), ekConst(0), ekSub(cx, ekConst(1), p.m)}, ekpMul(cx, b, b), nil
	case 2:
		b = ekPoly{p.m, ekConst(0), ekConst(1)}
		return one, b, ekPoly{ekConst(0), ekConst(0), ekConst(-1)}, ekpMul(cx, b, b), nil
	}
	return nil, nil, nil, nil, errEllipticDecline
}

// ekwSubstRational returns c(a/b) as an element of K(zeta).
func ekwSubstRational(cx *ekCtx, c ekw, a, b ekPoly) (ekw, error) {
	k := c.num.deg()
	if d := c.den.deg(); d > k {
		k = d
	}
	if k < 0 {
		k = 0
	}
	homog := func(p ekPoly) ekPoly {
		acc := ekPoly{}
		for i, ci := range p {
			if ci.IsZero() {
				continue
			}
			term := ekpMul(cx, ekpPow(cx, a, i), ekpPow(cx, b, k-i))
			acc = ekpAdd(cx, acc, ekpScale(cx, term, ci))
		}
		return acc.trim()
	}
	return ekwNew(cx, homog(c.num), homog(c.den))
}

// oddQuadFactor finds the unique even quartic factor P of den that is not split by its discriminant
// (D = alpha^2 - 4 beta not a square of K), together with its multiplicity.
func oddQuadFactor(cx *ekCtx, den ekPoly) (P ekPoly, e int, err error) {
	parts, mult, err := ellipticSqfreeParts(cx, den)
	if err != nil {
		return nil, 0, err
	}
	found := -1
	for i, f := range parts {
		if f.deg() != 4 || !f[1].IsZero() || !f[3].IsZero() || f[0].IsZero() {
			continue
		}
		disc := ekSub(cx, ekMul(cx, f[2], f[2]), ekMul(cx, ekConst(4), f[0]))
		if disc.IsZero() {
			return nil, 0, errEllipticDecline
		}
		if found >= 0 {
			return nil, 0, errEllipticDecline
		}
		found = i
	}
	if found < 0 {
		return nil, 0, errEllipticDecline
	}
	return parts[found], mult[found], nil
}

// quadOddComponent integrates the component comp of the odd part against the pole of F(w), returning the
// antiderivative in phi (the factor jac, lc and the radical ratio are applied by the caller).
func (p *ellipticParts) quadOddComponent(comp int, params []string, inherit func(*IntegrateOptions)) (ast.Expr, error) {
	cx := p.cx
	a, b, pre, preDen, err := p.oddPieceChart(cx, comp)
	if err != nil {
		return nil, err
	}
	cz, err := ekwSubstRational(cx, p.F[comp], a, b)
	if err != nil {
		return nil, err
	}
	g, err := ekwNew(cx, ekpMul(cx, pre, cz.num), ekpMul(cx, preDen, cz.den))
	if err != nil {
		return nil, err
	}
	if len(g.den) > ellipticMaxDegree {
		return nil, errEllipticDecline
	}
	zeta, err := p.oddPieceZeta(comp)
	if err != nil {
		return nil, err
	}
	return oddRationalIntegrate(cx, g, p.m, zeta)
}

// oddPieceZeta writes zeta in the original variable: Delta, Delta/cos(phi) or Delta/sin(phi).
func (p *ellipticParts) oddPieceZeta(comp int) (ast.Expr, error) {
	t0, err := ekToAST(p.t0)
	if err != nil {
		return nil, err
	}
	delta := ast.NewCall("sqrt", ast.NewDiv(cloneExprAST(p.TAST), t0))
	switch comp {
	case 3:
		return delta, nil
	case 1:
		return ast.NewDiv(delta, ast.NewCall("cos", cloneExprAST(p.phi))), nil
	}
	return ast.NewDiv(delta, ast.NewCall("sin", cloneExprAST(p.phi))), nil
}

// biquadraticPartAST writes U/P^(e-1) + int L/P in the variable zeta (see the file comment, item 3).
func biquadraticPartAST(cx *ekCtx, U, L, P ekPoly, e int, zeta ast.Expr) (ast.Expr, error) {
	one, two := sfbpOne(), ast.NewInteger(big.NewInt(2))
	var out ast.Expr = sfbpZero()
	if len(U) > 0 {
		uA, err := ekpToAST(U, zeta)
		if err != nil {
			return nil, err
		}
		pA, err := ekpToAST(P, zeta)
		if err != nil {
			return nil, err
		}
		out = ast.NewDiv(uA, ast.NewPower(pA, ast.NewInteger(big.NewInt(int64(e-1)))))
	}
	if len(L.trim()) == 0 {
		return out, nil
	}
	alpha, beta := P[2], P[0]
	disc := ekSub(cx, ekMul(cx, alpha, alpha), ekMul(cx, ekConst(4), beta))
	alphaA, err := ekToAST(alpha)
	if err != nil {
		return nil, err
	}
	discA, err := ekToAST(disc)
	if err != nil {
		return nil, err
	}
	sD := ast.NewCall("sqrt", discA)
	lcoef := func(i int) ast.Expr {
		if i >= len(L) || L[i].IsZero() {
			return sfbpZero()
		}
		c, cerr := ekToAST(L[i])
		if cerr != nil {
			panic(errEllipticDecline)
		}
		return c
	}
	for _, sg := range []int64{1, -1} {
		sgn := ast.NewInteger(big.NewInt(sg))
		// eta = (-alpha + sg sqrt D)/2
		eta := ast.NewDiv(ast.NewAdd(oddNeg(cloneExprAST(alphaA)), ast.NewMul(cloneExprAST(sgn), cloneExprAST(sD))), cloneExprAST(two))
		r := ast.NewCall("sqrt", cloneExprAST(eta))
		even := ast.NewAdd(lcoef(0), ast.NewMul(lcoef(2), cloneExprAST(eta)))
		odd := ast.NewAdd(lcoef(1), ast.NewMul(lcoef(3), cloneExprAST(eta)))
		atanh := ast.NewCall("atanh", ast.NewDiv(cloneExprAST(zeta), cloneExprAST(r)))
		lg := ast.NewCall("log", ast.NewSub(ast.NewPower(cloneExprAST(zeta), cloneExprAST(two)), cloneExprAST(eta)))
		evenTerm := ast.NewMul(oddNeg(ast.NewDiv(even, cloneExprAST(r))), atanh)
		oddTerm := ast.NewMul(ast.NewDiv(odd, cloneExprAST(two)), lg)
		term := ast.NewMul(cloneExprAST(sgn), ast.NewAdd(evenTerm, oddTerm))
		out = ast.NewAdd(out, ast.NewDiv(term, cloneExprAST(sD)))
	}
	_ = one
	return out, nil
}

func oddNeg(e ast.Expr) ast.Expr { return ast.NewMul(ast.NewInteger(big.NewInt(-1)), e) }
