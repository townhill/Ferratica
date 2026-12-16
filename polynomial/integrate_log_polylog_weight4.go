package polynomial

// Weight 4 over two letters: int u1*u2^2/(x-beta) dx, where D u1 = n1/(x-beta) and D u2 = n2/(x-alpha),
// alpha != beta (RUBI 3.3 rows log(x)*log(a+b*x)^2/x and log(f*x^m)*(a+b*log(c*(d+e*x)^n))^2/x;
// Ferratica-1y6g9 item 1).
//
// Rule (c) of simplePole cannot do this one: it turns I[1,2] at beta into u1^2*u2^2/(2*n1) - (1/n1)*I[2,1] at
// alpha, and I[2,1] at alpha back into I[1,2] at beta. The two equations are the same identity.
//
// Derivation. Put z = (x-beta)/(alpha-beta) and
//
//	A = log(z),  B = log(1-z),  C = log(1/(1-z)),  w = -z/(1-z) = (x-beta)/(x-alpha),
//	a0 = dz/z = dx/(x-beta),  a1 = dz/(1-z) = -dx/(x-alpha).
//
// Then dA = a0, dB = -a1, dC = a1, dw/w = a0 + a1, and by NIST Handbook 25.12.1-25.12.2 (d Li_k(t) =
// Li_(k-1)(t) dt/t, d Li_2(t) = -log(1-t) dt/t):
//
//	d Li_2(z) = -B a0,   d Li_2(1-z) = A a1,   d Li_2(w) = -C (a0 + a1),
//	d Li_k(z) = Li_(k-1)(z) a0,   d Li_k(1-z) = -Li_(k-1)(1-z) a1,   d Li_k(w) = Li_(k-1)(w) (a0 + a1).
//
// lambda = B + C and kappa_1 = u1 - n1*A, kappa_2 = u2 - n2*B have derivative 0 (they are locally constant: 0 or
// a multiple of 2*pi*i for lambda, Corless-Jeffrey 1996 eq. 5). With those rules alone,
//
//	H   = Li_4(w) - (A-B)*Li_3(w) + (A-B)^2/2*Li_2(w),         dH = -(lambda - B)*(A-B)^2/2*(a0 + a1),
//	T22 = -2*H - lambda*(A-B)^3/3 - A^2*Li_2(z) + 2*A*Li_3(z) - 2*Li_4(z)
//	      + B^2*Li_2(1-z) - 2*B*Li_3(1-z) + 2*Li_4(1-z) - A^2*B^2/2 + A*B^3 - B^4/4,      dT22 = A*B^2 a0,
//	T11 = -A*Li_2(z) + Li_3(z),                                 dT11 = A*B a0,
//	T02 = A*B^2 + 2*B*Li_2(1-z) - 2*Li_3(1-z),                  dT02 = B^2 a0,
//	T10 = A^2/2,   T01 = -Li_2(z),   T00 = A.
//
// Since u1 = n1*A + kappa_1 and u2 = n2*B + kappa_2,
//
//	int u1*u2^2 a0 = n1*n2^2*T22 + 2*n1*n2*kappa_2*T11 + n1*kappa_2^2*T10
//	               + kappa_1*n2^2*T02 + 2*kappa_1*kappa_2*n2*T01 + kappa_1*kappa_2^2*T00.
//
// No functional equation between polylogarithms of different arguments is used (Landen's Li_3 identity and
// Euler's reflection give a shorter T22 with pi^2 and zeta(3), but they hold only between the branch points
// 0 < z < 1 once every function is read on its own principal branch). Every step above is the derivative of one
// function at one argument, so the result differentiates to the integrand wherever its terms are defined,
// including the real axis beyond the branch points. C is kept apart from -B for that reason: Li_2(w) has
// derivative -log(1-w)*(dw/w) and log(1-w) is log(1/(1-z)), which is -B + 2*pi*i for real z > 1.
//
// Scope: exactly the exponents (1, 2). (1, q) with q >= 3 and (2, 2) have weight >= 5, where classical
// polylogarithms do not suffice in general (the hyperlogarithm words of Panzer 2015 Sec. 2.2 are not
// implemented); they keep declining, which is "not handled", never a verdict.

import "ferratica/ast"

// weightFourPole returns int u1*u2^2/(x-beta) dx for the shape above, or false for any other shape.
func (e *lpEngine) weightFourPole(pole *lpPole, exps []int, ks []int) (ast.Expr, bool) {
	if len(ks) != 2 {
		return nil, false
	}
	i, j := ks[0], ks[1]
	if exps[i] == 2 && exps[j] == 1 {
		i, j = j, i
	}
	if exps[i] != 1 || exps[j] != 2 {
		return nil, false
	}
	s1, s2 := e.syms[i], e.syms[j]
	if len(s1.letters) != 1 || len(s2.letters) != 1 {
		return nil, false
	}
	beta, alpha := s1.letters[0].beta, s2.letters[0].beta
	if !e.same(beta, pole.beta) || e.same(alpha, beta) {
		return nil, false
	}
	n1, n2 := s1.letters[0].n, s2.letters[0].n
	x := e.x()
	c := cloneExprAST
	add := func(terms ...ast.Expr) ast.Expr {
		out := terms[0]
		for _, t := range terms[1:] {
			out = ast.NewAdd(out, t)
		}
		return out
	}
	mul := func(fs ...ast.Expr) ast.Expr {
		out := fs[0]
		for _, f := range fs[1:] {
			out = ast.NewMul(out, f)
		}
		return out
	}
	pw := func(a ast.Expr, k int64) ast.Expr { return ast.NewPower(c(a), lpInt(k)) }
	over := func(a ast.Expr, k int64) ast.Expr { return ast.NewDiv(a, lpInt(k)) }
	lg := func(a ast.Expr) ast.Expr { return ast.NewCall("log", c(a)) }
	li := func(k int64, a ast.Expr) ast.Expr { return ast.NewCall("polylog", lpInt(k), c(a)) }
	neg := sfbpNegate

	span := ast.NewSub(c(alpha), c(beta))
	z := e.tidy(ast.NewDiv(ast.NewSub(c(x), c(beta)), c(span)))
	omz := e.tidy(ast.NewDiv(ast.NewSub(c(alpha), c(x)), c(span))) // 1 - z
	w := e.tidy(ast.NewDiv(ast.NewSub(c(x), c(beta)), ast.NewSub(c(x), c(alpha))))
	A, B := lg(z), lg(omz)
	C := lg(ast.NewDiv(sfbpOne(), c(omz)))
	lambda := add(c(B), C)
	amb := ast.NewSub(c(A), c(B))

	h := add(li(4, w), neg(mul(c(amb), li(3, w))), over(mul(pw(amb, 2), li(2, w)), 2))
	t22 := add(
		mul(lpInt(-2), h),
		neg(over(mul(lambda, pw(amb, 3)), 3)),
		neg(mul(pw(A, 2), li(2, z))), mul(lpInt(2), c(A), li(3, z)), mul(lpInt(-2), li(4, z)),
		mul(pw(B, 2), li(2, omz)), mul(lpInt(-2), c(B), li(3, omz)), mul(lpInt(2), li(4, omz)),
		neg(over(mul(pw(A, 2), pw(B, 2)), 2)), mul(c(A), pw(B, 3)), neg(over(pw(B, 4), 4)),
	)
	t11 := add(neg(mul(c(A), li(2, z))), li(3, z))
	t02 := add(mul(c(A), pw(B, 2)), mul(lpInt(2), c(B), li(2, omz)), mul(lpInt(-2), li(3, omz)))
	t10 := over(pw(A, 2), 2)
	t01 := neg(li(2, z))
	t00 := c(A)

	k1 := ast.NewSub(c(s1.call), mul(c(n1), c(A)))
	k2 := ast.NewSub(c(s2.call), mul(c(n2), c(B)))
	return add(
		mul(c(n1), pw(n2, 2), t22),
		mul(lpInt(2), c(n1), c(n2), c(k2), t11),
		mul(c(n1), pw(k2, 2), t10),
		mul(c(k1), pw(n2, 2), t02),
		mul(lpInt(2), c(k1), c(k2), c(n2), t01),
		mul(c(k1), pw(k2, 2), t00),
	), true
}
