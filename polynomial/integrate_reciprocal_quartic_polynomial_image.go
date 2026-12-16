package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// integrateReciprocalPolynomialImage integrates S(t)/s dt on the conic s^2 = Q(t) = a*t^2+b*t+c
// when the reciprocal image S is a POLYNOMIAL in t over the coefficient field K (Q or
// Q(parameters)). It is the quadratic-image dispatch for the reciprocal-quartic route
// (Ferratica-sfql).
//
// WHY A DEDICATED HANDLER. The route substitutes t = x + delta/x and then transports the conic
// generator s = sqrt(Q(t)) to the SIGNED radical sqrt(g)/x. That transport is exact only for an
// answer written in s itself: x*sqrt(Q(x+delta/x)) = |x|*... is sqrt(g) only up to sign(x). The
// established sqrt-quadratic handlers decline a constant or polynomial image (the Euler chart
// handles only hard poles and leaves the "ordinary" bounded conic to the arcsin presentation), and
// that presentation, arcsin((t-1)/3) for 1/sqrt(9-(t-1)^2), hides s entirely. Back-substituted it
// differentiates to sign(x) times the integrand, so the image could not be transported at all and
// the integral -- elementary on a genus-1 curve -- was left undecided.
//
// THE PRIMITIVE, written in s so that it is an identity for EITHER branch of s:
//
//  1. Polynomial part (Hermite reduction at the places over t = infinity; Trager Thm 4.5, printed
//     p.270): D(t^(n-1)*s) = (n*a*t^n + (n-1/2)*b*t^(n-1) + (n-1)*c*t^(n-2))/s lowers deg S one
//     step at a time (reduceQuadraticPolynomialOverRoot), leaving S = D(U*s)*s + lambda.
//  2. Log part of lambda*dt/s. Its only residues are +-1/sqrt(a) at the two places over t = infinity,
//     so by Trager eq. (2), printed p.273, it is (lambda/sqrt(a))*log(2*a*t + b + 2*sqrt(a)*s), with
//     sqrt(a) in the constant extension K'. With u = t + b/(2a) and Q = a*u^2 + C:
//     - a > 0: log(u*sqrt(a) + s)/sqrt(a).
//     - a < 0, k = -a: sqrt(a) = sqrt(-1)*sqrt(k) is not real, and Bronstein Lemma 2.8.1
//     (Symbolic Integration I, printed p.60) rewrites the conjugate log pair as the real
//     arctan(u*sqrt(k)/s)/sqrt(k).
//     quadraticRootInverseSqrtPrimitive emits exactly these two forms. Each differentiates to 1/s
//     using only s^2 = a*u^2 + C and sqrt(k)^2 = k, never the sign of s.
//
// C = 0 means Q = a*(t-r)^2 is not a conic (s/(t-r) is the constant sqrt(a)); the route then
// declines rather than emitting a primitive whose arctan argument is constant.
func integrateReciprocalPolynomialImage(S, Q *RationalFunc, tVar string) (ast.Expr, bool) {
	if S == nil || Q == nil || S.IsZero() || polyMVDependsOnVar(S.Den, tVar) || polyMVDependsOnVar(Q.Den, tVar) {
		return nil, false
	}
	qp := convertPolyMVToPolyOverField(Q.Num, tVar)
	if qp == nil || qp.Degree() != 2 {
		return nil, false
	}
	qd := NewRationalFunc(Q.Den, polyOne)
	a := coeffAtPolyOverField(qp, 2).Div(qd).Simplify()
	b := coeffAtPolyOverField(qp, 1).Div(qd).Simplify()
	c := coeffAtPolyOverField(qp, 0).Div(qd).Simplify()
	if a.IsZero() {
		return nil, false
	}
	two, four := NewRationalFuncFromInt(2), NewRationalFuncFromInt(4)
	shift := b.Div(a.Mul(two)).Simplify()
	centered := c.Sub(b.Mul(b).Div(a.Mul(four))).Simplify()
	if centered.IsZero() {
		return nil, false
	}
	sp := convertPolyMVToPolyOverField(S.Num, tVar)
	if sp == nil || sp.IsZero() {
		return nil, false
	}
	// S.Den is free of t, so dividing by it as a degree-0 polynomial is exact.
	image, rem := quadraticHermiteDivRem(sp, NewPolyOverFieldMonomial(tVar, NewRationalFunc(S.Den, polyOne), 0))
	if !rem.IsZero() || image.IsZero() {
		return nil, false
	}
	display := func(r *RationalFunc) string { return r.Simplify().String() }
	// The generator is written as sqrt(Q) itself, so backSubstituteReciprocalOverField maps it to
	// sqrt(g)/x with ratio exactly 1.
	y := "sqrt(" + Q.String() + ")"
	parts, lambda := reduceQuadraticPolynomialOverRoot(image, a, b, c, tVar, y, display)
	if lambda != nil && !lambda.Simplify().IsZero() {
		u := "(" + tVar + "+(" + display(shift) + "))"
		parts = append(parts, fmt.Sprintf("(%s)*(%s)", display(lambda), quadraticRootInverseSqrtPrimitive(a, u, y, display)))
	}
	if len(parts) == 0 {
		return nil, false
	}
	parsed, errs := parser.Parse(strings.Join(parts, "+"))
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	return parsed, true
}
