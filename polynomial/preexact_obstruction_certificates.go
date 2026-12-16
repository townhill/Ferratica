package polynomial

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
)

// Decided certificates for the pre-exact non-elementary obstructions (Ferratica-roy1b).
//
// Before roy1b the service declined five literal shapes before exact-core construction and
// reported them as PROVED non-elementary with a reason that only named the special function of
// the answer ("involves the logarithmic integral", "erf/erfi-family", "dilogarithmic", ...). A
// special-function closed form is not a proof that no elementary one exists ("Declining is not a
// proof", CLAUDE.md). Each verdict below now exists only for an exactly recognised class, for
// which the Risch decision is carried out in the comment above its decider, and the certificate
// reason names the decided step. Anything outside the classes returns ok=false, claims nothing,
// and continues down the pipeline (the exact core decides or ends Undecided).
//
// All page numbers are the printed pages of Bronstein, Symbolic Integration I (2nd ed.):
// Chapter 5 images are Bronstein/Images/Chapter 5/page_N.png with printed page N-16, Chapter 6
// likewise; Chapter 4 is Bronstein/PDFs/4 The Order Function.pdf (PDF page = printed - 106).
//
// Facts used by several proofs (every field has characteristic 0; Q̄ is the algebraic closure).
//
// (F) Thm 4.4.2 (i) (p.120): if p ∈ k[t] is NORMAL irreducible and f ∈ k(t)*, then
//     ν_p(Df) = ν_p(f) - 1 when ν_p(f) ≠ 0 and ν_p(Df) ≥ 0 when ν_p(f) = 0. Hence a derivative Dg
//     never has ν_p(Dg) = -1 at a normal p, and Dg ∈ k[t] forces g to have no normal pole.
//     Over Q̄(x) with D = d/dx every x - α is normal, so a derivative has no simple pole ("zero
//     residues"); for a primitive monomial every irreducible of positive degree is normal
//     (Thm 5.1.1, p.130: S = k).
// (L) Lemma 5.1.2 (p.131, and the remark on p.133): for a Liouvillian monomial t and p ∈ k[t]
//     with Dp ≠ 0, deg(Dp) = deg(p) if Dt/t ∈ k or D(lc p) ≠ 0, and deg(p) - 1 if Dt ∈ k and
//     D(lc p) = 0.
// (R) Rescaling (derived from Def 5.1.3 / 5.1.4, p.133; not stated in the book). Let (K, D) be
//     a differential field and h ∈ K*. Each defining condition of an elementary generator,
//     "algebraic", Dθ = Db/b, Dθ/θ = Db, is unchanged when D is replaced by hD (both sides
//     scale by h), and Const is unchanged; so E ⊇ K is an elementary extension of (K, D) iff of
//     (K, hD). Since Dg = f ⟺ (hD)g = hf, f has an elementary integral over (K, D) iff hf has
//     one over (K, hD). An isomorphism of differential fields transports elementary integrals.
//     This is the change of variable x = x(u) made exact.
//
// Each class consists of fields of elementary functions of x, so "elementary integral over the
// field" (Def 5.1.4) and "elementary antiderivative" coincide (p.133). Branches of log, sqrt and
// arctan only shift generators by constants or change the root of the same polynomial; the
// arguments are algebraic and hold for every branch.

const (
	preExactNestedLogMethod     = "nested-log-primitive-residue-criterion"
	preExactSqrtLogMethod       = "sqrt-log-hyperexponential-rde"
	preExactExpSqrtLogMethod    = "exp-sqrt-log-hyperexponential-rde"
	preExactLogOverArcoshMethod = "log-over-sqrt-x2-minus-1-primitive-limited-integration"
	preExactLogArctanMethod     = "log-arctan-primitive-limited-integration"
)

// preExactObstructionVerdict is a decided non-elementarity certificate: Method names the decided
// argument and Reason states the proof.
type preExactObstructionVerdict struct {
	Method string
	Reason string
}

// decidePreExactObstruction returns (verdict, true) only when expr lies in one of the decided
// classes below; ∫expr dx is then PROVED non-elementary. ok=false claims nothing.
func decidePreExactObstruction(expr ast.Expr, variable string) (preExactObstructionVerdict, bool) {
	if expr == nil || variable == "" {
		return preExactObstructionVerdict{}, false
	}
	for _, decide := range []func(ast.Expr, string) (preExactObstructionVerdict, bool){
		decideNestedLogNonElementary,
		decideExpSqrtLogNonElementary,
		decideSqrtLogNonElementary,
		decideLogOverSqrtX2MinusOneNonElementary,
		decideLogArctanKernelNonElementary,
	} {
		if verdict, ok := decide(expr, variable); ok {
			return verdict, true
		}
	}
	return preExactObstructionVerdict{}, false
}

// decideNestedLogNonElementary: the class is exactly t_n = log(log(...log(x))) (log or ln,
// n ≥ 2 nested logarithms of the bare variable, no other factor, constant or shift).
//
// Proof. Let k_0 = Q(x), t_0 = x, t_i = log(t_{i-1}), k_i = k_{i-1}(t_i), so
// Dt_i = w_i := 1/(x t_1 ⋯ t_{i-1}).
//  1. Each t_i is a primitive monomial over k_{i-1} with Const(k_i) = Q (Thm 5.1.1, p.130):
//     w_i ∈ k_{i-1} = k_{i-2}(t_{i-1}) has ν_{t_{i-1}}(w_i) = -1 (t_{i-1} does not divide
//     x t_1 ⋯ t_{i-2}), t_{i-1} is normal (S = k_{i-2} by Thm 5.1.1 for i ≥ 2; x is normal over
//     Q for i = 1), so by (F) w_i is not a derivative in k_{i-1}.
//  2. D(x t_n) = t_n + x w_n = t_n + g with g = 1/(t_1 ⋯ t_{n-1}) ∈ k_{n-1}. So ∫t_n is
//     elementary over k_n iff ∫g is. Since k_n = k_{n-1}(log t_{n-1}) is an elementary extension
//     of k_{n-1} (Def 5.1.4, p.133), ∫g is elementary over k_n iff it is over k_{n-1}.
//  3. In k_{n-1} = k_{n-2}(t), t = t_{n-1}, g = a/d is simple with d = t, a = 1/(t_1 ⋯ t_{n-2})
//     (a = 1 for n = 2) and Dd = w_{n-1} = a/x. The Rothstein-Trager resultant of Thm 5.6.1
//     (p.149) is r = resultant_t(a - z Dd, d) = a - z a/x = -(a/x)(z - x). Its monic part z - x
//     has κ_D(z - x) = -Dx = -1, so gcd(z - x, κ_D(z - x)) = 1: r is normal, r_n = r ∉ k_{n-2}
//     (the residue x is not a constant). By Thm 5.6.1 (ii) with h = 0, g has no elementary
//     integral over k_{n-1}, hence ∫t_n dx is not elementary.
//
// Classical form: ∫log(log x) dx = x log(log x) - li(x). Scaled or shifted variants
// (2*log(log(x)), log(log(2*x)), log(log(x)+1)) are not in the class and are not decided here.
func decideNestedLogNonElementary(expr ast.Expr, variable string) (preExactObstructionVerdict, bool) {
	depth := nestedLogDepthOfVariable(expr, variable)
	if depth < 2 {
		return preExactObstructionVerdict{}, false
	}
	n := strconv.Itoa(depth)
	m := strconv.Itoa(depth - 1)
	return preExactObstructionVerdict{
		Method: preExactNestedLogMethod,
		Reason: "nested logarithm of depth " + n + ": t_i=log(t_(i-1)), t_0=x, are primitive monomials over Q(x,t_1..t_(i-1)) " +
			"(Dt_i=1/(x*t_1*..*t_(i-1)) has a simple pole at the normal t_(i-1), so it is not a derivative: Thm 4.4.2 p.120, Thm 5.1.1 p.130); " +
			"D(x*t_" + n + ")=t_" + n + "+1/(t_1*..*t_" + m + "), so ∫t_" + n + " is elementary iff ∫1/(t_1*..*t_" + m + ") is elementary over Q(x,t_1..t_" + m + ") " +
			"(t_" + n + " is a logarithm over it, Def 5.1.4 p.133); decided by the residue criterion Thm 5.6.1(ii) p.149 in t_" + m +
			": resultant_t(a-z*Dd,d) is proportional to z-x, normal w.r.t. kappa_D, so the residue x is not constant and the integral is not elementary",
	}, true
}

// decideSqrtLogNonElementary: the class is exactly sqrt(log(x)) or log(x)^(1/2) (log or ln,
// bare variable, no factor).
//
// Proof. Let y = sqrt(log x) and K = Q(x, y) with D = d/dx (x, y algebraically independent:
// log x is transcendental over Q(x) by Thm 5.1.1, so is y), Dy = 1/(2xy). Let u be an
// indeterminate and θ = exp(u²) over Q(u), D_u = d/du: Dθ/θ = 2u is not a logarithmic derivative
// of a Q̄(u)-radical (n·2u = Dv/v forces n = 0, since Dv/v vanishes at infinity), so θ is a
// monomial and Const(Q(u, θ)) = Q (Thm 5.1.2, p.130). The field map φ: x ↦ θ, y ↦ u is an
// isomorphism K → Q(u, θ) carrying D to D_u/(2uθ) (check on the generators: D_u θ/(2uθ) = 1 =
// φ(Dx) and D_u u/(2uθ) = 1/(2θu) = φ(Dy)). By (R) with h = 2uθ, ∫y dx is elementary iff
// ∫2u²θ du is elementary over (Q(u, θ), D_u). By Thm 5.9.1 and eq. (5.16) (pp.160-161, M = 1,
// a_1 = 2u²) that holds iff Dv + 2u v = 2u² has a solution v in Q̄(u) (the K of that proof).
// The coefficient 2u has no finite pole, so by Lemma 6.1.1 (p.182) a pole of v at u - α would
// give Dv + 2uv a pole: v ∈ Q̄[u]. For v ≠ 0, deg(Dv + 2uv) = deg(v) + 1, so v = αu + β and
// α + 2αu² + 2βu = 2u² forces α = 1, β = 0 and α = 0: no solution. Hence ∫sqrt(log x) dx is not
// elementary (classically x sqrt(log x) - (sqrt(π)/2) erfi(sqrt(log x))).
func decideSqrtLogNonElementary(expr ast.Expr, variable string) (preExactObstructionVerdict, bool) {
	if !isSqrtOfLogOfVariable(expr, variable) {
		return preExactObstructionVerdict{}, false
	}
	return preExactObstructionVerdict{
		Method: preExactSqrtLogMethod,
		Reason: "with u=sqrt(log(x)), x=theta=exp(u^2) (a hyperexponential monomial over Q(u), Thm 5.1.2 p.130), the field map x->theta, sqrt(log(x))->u " +
			"is a differential isomorphism Q(x,sqrt(log x)) -> Q(u,theta) up to the factor dx/du=2u*theta, which preserves elementary integrals (Def 5.1.3-5.1.4 p.133); " +
			"∫2u^2*theta du is elementary iff Dv+2u*v=2u^2 has v in Q̄(u) (Thm 5.9.1, eq. 5.16, pp.160-161); decided: no solution, " +
			"v has no finite pole (Lemma 6.1.1 p.182) and deg(Dv+2u*v)=deg(v)+1 forces v=alpha*u+beta, giving alpha=1 and alpha=0",
	}, true
}

// decideExpSqrtLogNonElementary: the class is exactly exp(sqrt(log(x))) or exp(log(x)^(1/2)).
//
// Proof. With K = Q(x, y), y = sqrt(log x), and φ: K → Q(u, θ), θ = exp(u²), as in
// decideSqrtLogNonElementary, the integrand w = exp(y) satisfies Dw/w = Dy = 1/(2xy). By (R) with
// h = 2xy = φ^{-1}(2uθ), ∫w dx is elementary iff ∫2uθψ du is elementary over (Q(u, θ, ψ), D_u),
// where ψ = φ(w) has D_u ψ/ψ = 2uθ·φ(Dy) = 1, i.e. ψ = exp(u).
//  1. ψ is a hyperexponential monomial over k = Q(u, θ) with Const = Q (Thm 5.1.2, p.130): for
//     v = v_0 θ^m ∏ p_j^{e_j} ∈ k* (p_j normal irreducible in Q̄(u)[θ], so p_j ∤ Dp_j),
//     Dv/v = Dv_0/v_0 + 2mu + Σ e_j Dp_j/p_j, and n·1 = Dv/v forces every e_j = 0, then
//     2mu = n - Dv_0/v_0 with Dv_0/v_0 vanishing at infinity, so m = 0 and n = 0.
//  2. By Thm 5.9.1 and eq. (5.16) (pp.160-161, M = 1, a_1 = 2uθ), ∫2uθψ is elementary iff
//     Dv + v = 2uθ has a solution v ∈ Q̄(u)(θ).
//  3. No solution. The coefficient 1 has no pole, so by Lemma 6.1.1 (p.182) v has no pole at a
//     normal p (every irreducible but θ, S^irr = {θ} by Thm 5.1.2): v ∈ Q̄(u)[θ, 1/θ]. Since
//     D(v_i θ^i) = (Dv_i + 2iu v_i)θ^i, the θ^1 coefficient gives Dv_1 + (2u + 1)v_1 = 2u in
//     Q̄(u). Again by Lemma 6.1.1 v_1 ∈ Q̄[u], and deg(Dv_1 + (2u+1)v_1) = deg(v_1) + 1 forces
//     v_1 = c constant with (2u + 1)c = 2u: impossible.
//
// Hence ∫exp(sqrt(log x)) dx is not elementary (classically an erfi of sqrt(log x) + 1/2).
func decideExpSqrtLogNonElementary(expr ast.Expr, variable string) (preExactObstructionVerdict, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 ||
		strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" || !isSqrtOfLogOfVariable(call.Args[0], variable) {
		return preExactObstructionVerdict{}, false
	}
	return preExactObstructionVerdict{
		Method: preExactExpSqrtLogMethod,
		Reason: "with u=sqrt(log(x)), x=theta=exp(u^2), exp(sqrt(log(x)))=psi=exp(u): the field map is a differential isomorphism up to the factor dx/du=2u*theta, " +
			"which preserves elementary integrals (Def 5.1.3-5.1.4 p.133), so the integral is ∫2u*theta*psi du with theta, psi hyperexponential monomials (Thm 5.1.2 p.130); " +
			"elementary iff Dv+v=2u*theta has v in Q̄(u)(theta) (Thm 5.9.1, eq. 5.16, pp.160-161); decided: no solution, v has no normal pole (Lemma 6.1.1 p.182), " +
			"the theta^1 coefficient needs Dv_1+(2u+1)v_1=2u with v_1 a polynomial of degree deg(v_1)+1=1, i.e. v_1=c and (2u+1)c=2u, impossible",
	}, true
}

// decideLogOverSqrtX2MinusOneNonElementary: the class is exactly log(x)/sqrt(x^2-1) (also
// (x^2-1)^(1/2) and x^2+(-1); log or ln of the bare variable, no factor).
//
// Proof. Let y = sqrt(x² - 1), K = Q(x, y). The conic is rational: with s = x + y one has
// x - y = 1/s, x = (s² + 1)/(2s), y = (s² - 1)/(2s), so K = Q(s), and D = d/dx equals
// h^{-1} D_s with h = dx/ds = (s² - 1)/(2s²) (check: h^{-1} D_s x = 1, h^{-1} D_s y =
// (s² + 1)/(s² - 1) = x/y = Dy). t = log x has D_s t = h·(1/x) = (s² - 1)/(s(s² + 1))
// = -1/s + 2s/(s² + 1), which has a simple pole at the normal s, so by (F) and Thm 5.1.1 (p.130)
// t is a primitive monomial over Q(s), Const(Q(s, t)) = Q. By (R), ∫(t/y) dx is elementary iff
// ∫h t/y ds = ∫(t/s) ds is elementary over (Q(s, t), D_s). By Thm 5.8.1 and its proof
// (pp.157-158, eq. 5.13, m = 1, a = 1/s) that requires 1/s = Db + 2c D_s t with b ∈ Q̄(s),
// c ∈ Q̄, i.e. Db = (1 + 2c)/s - 4cs/(s² + 1). By (F) a derivative has no simple pole, so
// 1 + 2c = 0 (pole at s = 0) and then Db = 2s/(s² + 1) = 1/(s - i) + 1/(s + i) still has one:
// no solution, so ∫log(x)/sqrt(x² - 1) dx is not elementary.
func decideLogOverSqrtX2MinusOneNonElementary(expr ast.Expr, variable string) (preExactObstructionVerdict, bool) {
	if !isLogOverSqrtX2MinusOneShape(expr, variable) {
		return preExactObstructionVerdict{}, false
	}
	return preExactObstructionVerdict{
		Method: preExactLogOverArcoshMethod,
		Reason: "the conic y^2=x^2-1 is rational, s=x+y, x=(s^2+1)/(2s), y=(s^2-1)/(2s); rescaling the derivation by dx/ds preserves elementary integrals " +
			"(Def 5.1.3-5.1.4 p.133), so the integral is ∫t/s ds with t=log(x) a primitive monomial over Q(s), Dt=-1/s+2s/(s^2+1) (Thm 5.1.1 p.130); " +
			"by Thm 5.8.1 (eq. 5.13, pp.157-158) it is elementary only if 1/s=Db+2c*Dt for b in Q̄(s), c constant; decided: no solution, " +
			"since a derivative has no simple pole (Thm 4.4.2 p.120) the residue at s=0 forces c=-1/2 and then Db=2s/(s^2+1) has simple poles at s=±i",
	}, true
}

// decideLogArctanKernelNonElementary: the class is exactly c * log(x)^k * arctan(x)^j / (1+x^2)
// written as a flat product of factors log(x) (or ln) and arctan(x) (or atan), each possibly
// raised to a positive integer literal power, with total multiplicities k ≥ 1 and j ≥ 1, and
// numeric constants with NONZERO product c ∈ Q (unary signs included), over the single
// denominator 1+x^2 or x^2+1.
//
// Proof. Let k_1 = Q(x, t_1), t_1 = log x (primitive monomial over Q(x), Thm 5.1.1), and
// t_2 = arctan x, Dt_2 = 1/(1 + x²).
//  1. t_2 is a primitive monomial over k_1 (Thm 5.1.1, p.130). If Db = 1/(1 + x²) with
//     b ∈ Q̄(x)(t_1), then b ∈ Q̄(x)[t_1] by (F), deg b ≤ 1 by (L), b = βt_1 + γ with β ∈ Q̄,
//     and Dγ = 1/(1 + x²) - β/x has a simple pole at x = i, contradicting (F).
//  2. The integrand is p = a t_2^j + (lower) ∈ k_1[t_2] with a = c t_1^k/(1 + x²). By Thm 5.8.1
//     and its proof (pp.157-158, eq. 5.13, m = j) an elementary integral needs
//     a = Db + (j + 1)e Dt_2 with b ∈ Q̄(x)(t_1), e ∈ Q̄, i.e.
//     Db = (c t_1^k - (j + 1)e)/(1 + x²) ∈ Q̄(x)[t_1] of degree k ≥ 1.
//  3. No solution. By (F) b ∈ Q̄(x)[t_1], and by (L) deg b ≤ k + 1. Write
//     b = β t_1^{k+1} + γ t_1^k + (lower). The t_1^{k+1} coefficient gives Dβ = 0, β ∈ Q̄; the t_1^k
//     coefficient gives Dγ + (k + 1)β/x = c/(1 + x²), so Dγ has a simple pole at x = i (c ≠ 0),
//     contradicting (F).
//
// Hence the integral is not elementary. c = 0 (for instance (1-1)*log(x)*arctan(x)/(1+x^2), whose
// integral is 0) is NOT in the class.
func decideLogArctanKernelNonElementary(expr ast.Expr, variable string) (preExactObstructionVerdict, bool) {
	c, k, j, ok := matchLogArctanKernel(expr, variable)
	if !ok {
		return preExactObstructionVerdict{}, false
	}
	return preExactObstructionVerdict{
		Method: preExactLogArctanMethod,
		Reason: "integrand " + c.RatString() + "*t1^" + strconv.Itoa(k) + "*t2^" + strconv.Itoa(j) + "/(1+x^2) with t1=log(x), t2=arctan(x) primitive monomials " +
			"over Q(x) and Q(x,t1) (Thm 5.1.1 p.130); by Thm 5.8.1 (eq. 5.13, pp.157-158) it is elementary only if c*t1^k/(1+x^2)=Db+(j+1)e*Dt2 " +
			"for b in Q̄(x)(t1), e constant; decided: no solution, b is a polynomial in t1 of degree <= k+1 (Thm 4.4.2 p.120, Lemma 5.1.2 p.131) " +
			"and its t1^k coefficient would need D(gamma)=c/(1+x^2)-(k+1)beta/x, which has a simple pole at x=i since c!=0 (Thm 4.4.2)",
	}, true
}

// isSqrtOfLogOfVariable reports expr == sqrt(log(x)) or log(x)^(1/2).
func isSqrtOfLogOfVariable(expr ast.Expr, variable string) bool {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		return name == "sqrt" && isLogOfVariableForPreExact(call.Args[0], variable)
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow && isLogOfVariableForPreExact(pow.Left, variable) {
		if exp, ok := extractSimpleRationalLiteral(pow.Right); ok && exp != nil {
			return exp.Cmp(big.NewRat(1, 2)) == 0
		}
	}
	return false
}

// isLogOverSqrtX2MinusOneShape reports expr == log(x)/sqrt(x^2-1) or log(x)/(x^2-1)^(1/2).
func isLogOverSqrtX2MinusOneShape(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv || !isLogOfVariableForPreExact(bin.Left, variable) {
		return false
	}
	if call, ok := bin.Right.(*ast.CallExpr); ok && call != nil && call.Callee != nil && strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "sqrt" && len(call.Args) == 1 {
		return isX2MinusOne(call.Args[0], variable)
	}
	if pow, ok := bin.Right.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow && isX2MinusOne(pow.Left, variable) {
		if exp, ok := extractSimpleRationalLiteral(pow.Right); ok && exp != nil {
			return exp.Cmp(big.NewRat(1, 2)) == 0
		}
	}
	return false
}

// logArctanKernelMaxPower bounds a literal exponent on a log(x) or arctan(x) factor. The proof
// holds for every k, j ≥ 1; the cap only keeps the multiplicities machine integers.
const logArctanKernelMaxPower = 1 << 20

// matchLogArctanKernel recognises c * log(x)^k * arctan(x)^j / (1+x^2) as a flat product of
// log(x) and arctan(x) factors (each possibly to a positive integer literal power) and numeric
// constants (unary signs allowed) over the single denominator 1+x^2, and returns the constant c
// and the multiplicities k, j ≥ 1. A zero constant is rejected: the integrand is then 0.
func matchLogArctanKernel(expr ast.Expr, variable string) (*big.Rat, int, int, bool) {
	if expr == nil || variable == "" {
		return nil, 0, 0, false
	}
	c := big.NewRat(1, 1)
	expr, sign, ok := stripUnarySignsForPreExact(expr)
	if !ok {
		return nil, 0, 0, false
	}
	if sign < 0 {
		c.Neg(c)
	}
	nums, dens := collectProductQuotientFactors(expr)
	if len(dens) != 1 || !isMatchingOnePlusXSquared(dens[0], variable) {
		return nil, 0, 0, false
	}
	k, j := 0, 0
	for _, f := range nums {
		f, sign, ok := stripUnarySignsForPreExact(f)
		if !ok {
			return nil, 0, 0, false
		}
		if sign < 0 {
			c.Neg(c)
		}
		base, mult := f, 1
		if pow, ok := f.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
			if e, ok := extractSimpleRationalLiteral(pow.Right); ok && e != nil && e.IsInt() && e.Sign() > 0 &&
				e.Num().Cmp(big.NewInt(logArctanKernelMaxPower)) <= 0 {
				base, mult = pow.Left, int(e.Num().Int64())
			}
		}
		if isLogOfVariableForPreExact(base, variable) {
			k += mult
			continue
		}
		if isArctanOfVariableForPreExact(base, variable) {
			j += mult
			continue
		}
		if r, ok := extractNumericConstant(f); ok && r != nil {
			c.Mul(c, r)
			continue
		}
		return nil, 0, 0, false
	}
	if k == 0 || j == 0 || c.Sign() == 0 {
		return nil, 0, 0, false
	}
	return c, k, j, true
}

// stripUnarySignsForPreExact removes leading unary +/- signs and returns the remaining expression
// with the accumulated sign (+1 or -1). Any other unary operator is rejected.
func stripUnarySignsForPreExact(expr ast.Expr) (ast.Expr, int, bool) {
	sign := 1
	for {
		u, ok := expr.(*ast.UnaryExpr)
		if !ok || u == nil {
			return expr, sign, true
		}
		switch u.Op {
		case ast.UnaryMinus:
			sign = -sign
		case ast.UnaryPlus:
		default:
			return nil, 0, false
		}
		expr = u.Expr
	}
}
