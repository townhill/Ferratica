package polynomial

// Certified decision for integer-free-residue hyperelliptic differentials (Ferratica-f8t8).
//
// Setting: L = K(x)(y), y^2 = Q with Q squarefree in K[x], K = Q(params), D = d/dx, D|K = 0, and
// an ANTI-INVARIANT integrand omega = C(x)*y*dx (no y^0 part). This is the shape every single-term
// Trager App. A.1 descent of a square-root compositum produces, e.g. the RUBI 1.1.2.5 genus-2
// integrands 1/((a+b*x^2)^(3/2)*sqrt(c+d*x^2)*sqrt(e+f*x^2)) -> w/(R1^2*R2*R3).
//
// 1. RESIDUES. Places and residues are those of Schultz, "Trager's algorithm for integration of
//    algebraic functions revisited" (pdf/done/IntegrationOnCurves.md, Sec 2): a place is a Puiseux
//    cycle, t = (x-x0)^(1/r) or (1/x)^(1/r), and res_P(omega) is the coefficient of dt/t.
//    - At a RAMIFIED place (r = 2: over a root x0 of Q, or over infinity when deg Q is odd),
//      x = x0 + t^2 (resp. 1/x = t^2): C(x) is a Laurent series in t^2, y is odd in t (y^2 = Q has
//      a simple zero, resp. an odd-order pole), and dx = 2t*dt (resp. -2t^-3*dt) is odd. So
//      omega = (even series)*dt and res_P(omega) = 0.
//    - At an UNRAMIFIED finite place over a pole of C, the residue is generally nonzero, so the
//      check below requires every pole of C to be a root of Q (SUFFICIENT, not necessary).
//    - Over infinity when deg Q = m is even there are two unramified places,
//      y = +-sqrt(lc Q)*x^(m/2)*S(1/x), and their residues are -+sqrt(lc Q) times the x^-1
//      coefficient of C*x^(m/2)*S(1/x). That coefficient is computed exactly below.
//
// 2. ZERO RESIDUES => ELEMENTARY IFF EXACT. By Liouville (Trager App. A.1 eq (1), printed p.289),
//    omega elementary means omega = dv + sum c_i dw_i/w_i with v in L. We may take the c_i linearly
//    independent over Q. Then res_P(omega) = sum c_i ord_P(w_i) = 0 at every place forces every
//    ord_P(w_i) = 0, so each w_i is constant and omega = dv. With sigma: y -> -y (a K(x)-automorphism
//    commuting with D), omega = d((v - sigma v)/2), and (v - sigma v)/2 = B*y with B in K(x). So
//    omega is elementary iff B' + (Q'/(2Q))*B = C has a solution B in K(x), and then the
//    integral is B*y.
//
// 3. THE RDE is decided completely by Bronstein, Symbolic Integration I, Ch.6:
//    - f = Q'/(2Q) has simple poles with residue 1/2, so it is weakly normalized (p.183).
//    - For t = x every polynomial is normal, so k<t> = k[t] and RdeNormalDenominator (Thm 6.1.2,
//      Cor 6.1.1, p.185; Bronstein/Images/Chapter 6/page_201.png) gives h with q = y*h in K[x]
//      and d_n*h*q' + (d_n*h*f - d_n*h')*q = d_n*h^2*g, or "no solution" when e_n does not
//      divide d_n*h^2.
//    - RdeBoundDegreeBase (p.199) bounds deg q exactly, and the K-linear coefficient system
//      (solveConstantBaseRDEByCoefficients, with its specialization inconsistency certificate)
//      decides it.

import (
	"fmt"
	"math/big"
)

// zeroResidueReasonInfinity is the undecided reason when every finite residue vanishes but the
// residue over infinity does not. Then the log part is supported at the places over infinity, and
// the question is whether that divisor is torsion.
const zeroResidueReasonInfinity = "nonzero residue at the places over infinity"

// antiInvariantQuadraticIntegral decides the integral of C*y*dx, y^2 = Q, when step 1 certifies
// zero residues. Returns (B, elementary, decided, reason):
//   - decided=false: the zero-residue check does not apply or a step could not be carried out;
//     the caller keeps its previous path;
//   - decided=true, elementary=true: the integral is B*y;
//   - decided=true, elementary=false: certified non-elementary, reason says why.
func antiInvariantQuadraticIntegral(C *RationalFunc, Q *PolyOverField, baseVar string) (B *RationalFunc, elementary, decided bool, reason string) {
	if C == nil || C.IsZero() || Q == nil || baseVar == "" {
		return nil, false, false, "empty input"
	}
	Q = normalizePolyOverFieldInput(Q)
	m := Q.Degree()
	if m < 1 || Q.Var != baseVar {
		return nil, false, false, "radicand is not a polynomial in the base variable"
	}
	N, err := PolyMVToPolyOverFieldSafe(C.Num, baseVar)
	if err != nil {
		return nil, false, false, "numerator is not a polynomial in the base variable"
	}
	E, err := PolyMVToPolyOverFieldSafe(C.Den, baseVar)
	if err != nil || E.IsZero() {
		return nil, false, false, "denominator is not a polynomial in the base variable"
	}
	N = normalizePolyOverFieldInput(N)
	E = normalizePolyOverFieldInput(E)
	for _, p := range []*PolyOverField{N, E, Q} {
		if polyOverFieldCoefficientsMention(p, baseVar) {
			return nil, false, false, "coefficients depend on the base variable"
		}
	}

	// Step 1a: every pole of C is a root of Q. Strip gcd(E, Q) until coprime; the rest must be
	// constant.
	rest := E
	for i := 0; i <= E.Degree() && rest.Degree() > 0; i++ {
		g, gerr := PolyGCD(rest, Q)
		if gerr != nil {
			return nil, false, false, fmt.Sprintf("gcd(den C, Q) failed: %v", gerr)
		}
		g = normalizePolyOverFieldInput(g)
		if g.Degree() <= 0 {
			break
		}
		q, r, derr := PolyDivide(rest, g)
		if derr != nil || !normalizePolyOverFieldInput(r).IsZero() {
			return nil, false, false, "exact division by gcd(den C, Q) failed"
		}
		rest = normalizePolyOverFieldInput(q)
	}
	if rest.Degree() > 0 {
		return nil, false, false, "C has a pole outside the roots of Q (residue not certified zero)"
	}

	// Step 1b: residue over infinity for even deg Q.
	if m%2 == 0 {
		zero, ok := quadraticInfinityResidueVanishes(N, E, Q)
		if !ok {
			return nil, false, false, "could not expand at infinity"
		}
		if !zero {
			return nil, false, false, zeroResidueReasonInfinity
		}
	}

	// Step 3: Dy + f*y = g with f = Q'/(2Q), g = C. RdeNormalDenominator with d_n = Q (a unit
	// multiple of den(f) = 2Q; a, b, c scale together).
	Qp, err := Q.Differentiate()
	if err != nil {
		return nil, false, false, "derivative of Q failed"
	}
	gcdOrFail := func(a, b *PolyOverField) (*PolyOverField, bool) {
		g, e := PolyGCD(a, b)
		if e != nil || g == nil || g.IsZero() {
			return nil, false
		}
		return normalizePolyOverFieldInput(g), true
	}
	exactDiv := func(a, b *PolyOverField) (*PolyOverField, bool) {
		q, r, e := PolyDivide(a, b)
		if e != nil || !normalizePolyOverFieldInput(r).IsZero() {
			return nil, false
		}
		return normalizePolyOverFieldInput(q), true
	}
	p, ok := gcdOrFail(Q, E)
	if !ok {
		return nil, false, false, "gcd(d_n, e_n) failed"
	}
	Ep, err := E.Differentiate()
	if err != nil {
		return nil, false, false, "derivative of e_n failed"
	}
	pp, err := p.Differentiate()
	if err != nil {
		return nil, false, false, "derivative of p failed"
	}
	g1 := E
	if Ep != nil && !normalizePolyOverFieldInput(Ep).IsZero() {
		if g1, ok = gcdOrFail(E, Ep); !ok {
			return nil, false, false, "gcd(e_n, e_n') failed"
		}
	}
	g2 := p
	if pp != nil && !normalizePolyOverFieldInput(pp).IsZero() {
		if g2, ok = gcdOrFail(p, pp); !ok {
			return nil, false, false, "gcd(p, p') failed"
		}
	}
	h, ok := exactDiv(g1, g2)
	if !ok {
		return nil, false, false, "h = gcd(e_n, e_n')/gcd(p, p') is not exact"
	}
	h2 := h.Mul(h)
	if _, divides := exactDiv(Q.Mul(h2), E); !divides {
		return nil, false, true, "Trager App. A.1 descent + Bronstein Cor 6.1.1(ii): e_n does not divide d_n*h^2, " +
			"so B' + (Q'/(2Q))*B = C has no solution in K(x); all residues vanish, so the integral is not elementary"
	}
	hp, err := h.Differentiate()
	if err != nil {
		return nil, false, false, "derivative of h failed"
	}
	half := NewPolyOverFieldConst(NewRationalConst(ratHalf()))
	a := Q.Mul(h)
	b := normalizePolyOverFieldInput(h.Mul(Qp).Mul(half).Sub(Q.Mul(hp)))
	cNum, ok := exactDiv(Q.Mul(h2).Mul(N), E)
	if !ok {
		return nil, false, false, "c = d_n*h^2*C is not a polynomial"
	}
	nBound := RdeBoundDegreeBase(a, b, cNum).Bound
	q, hasSol, dec := solveConstantBaseRDEByCoefficients(a, b, cNum, baseVar, nBound)
	if !dec {
		return nil, false, false, "the coefficient system was not decided"
	}
	if !hasSol {
		return nil, false, true, fmt.Sprintf("every residue of C*y*dx vanishes (poles only at roots of the radicand; "+
			"Schultz Sec 2 parity at ramified places%s), so by Liouville the integral is elementary only if exact; "+
			"B' + (Q'/(2Q))*B = C has no solution in K(x) (Bronstein Thm 6.1.2, RdeBoundDegreeBase bound %d)",
			map[bool]string{true: ", zero residue at infinity", false: ""}[m%2 == 0], nBound)
	}
	qRF, err := polyOverFieldToRationalFuncMultivariate(q)
	if err != nil {
		return nil, false, false, "solution conversion failed"
	}
	hRF, err := polyOverFieldToRationalFuncMultivariate(h)
	if err != nil || hRF.IsZero() {
		return nil, false, false, "h conversion failed"
	}
	return qRF.Div(hRF).Simplify(), true, true, ""
}

func ratHalf() *big.Rat { return big.NewRat(1, 2) }

// polyOverFieldCoefficientsMention reports whether some coefficient of p mentions v.
func polyOverFieldCoefficientsMention(p *PolyOverField, v string) bool {
	check := func(c *RationalFunc) bool {
		return c != nil && (polyHasVariable(c.Num, v) || polyHasVariable(c.Den, v))
	}
	if check(p.Const) {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if check(t.Coeff) {
			return true
		}
	}
	return false
}

// quadraticInfinityResidueVanishes decides, for even m = deg Q, whether the x^-1 coefficient of
// (N/E)*x^(m/2)*S(1/x) vanishes, S(u) = (u^m*Q(1/u)/lc(Q))^(1/2) with S(0) = 1. The residues of
// (N/E)*y*dx at the two places over infinity are -+sqrt(lc Q) times that coefficient.
func quadraticInfinityResidueVanishes(N, E, Q *PolyOverField) (bool, bool) {
	T, ok := quadraticInfinityResidueCoefficient(N, E, Q)
	if !ok {
		return false, false
	}
	return T == nil || T.IsZero(), true
}

// quadraticInfinityResidueCoefficient returns the x^-1 coefficient T of (N/E)*x^(m/2)*S(1/x),
// S(u) = (u^m*Q(1/u)/lc(Q))^(1/2) with S(0) = 1, for even m = deg Q. It is K-linear in N/E: the
// residue of (N/E)*y*dx at the two places over infinity is -+sqrt(lc Q)*T. Zero is returned (with
// ok) when no x^-1 term can occur.
//
// With u = 1/x: N = x^dN*Nt(u), E = x^dE*Et(u), so (N/E)*x^(m/2)*S = x^e*T(u), e = dN - dE + m/2,
// T = Nt*S/Et. The x^-1 term is T_(e+1) (none when e+1 < 0). The power series in u have
// coefficients in K and are exact.
func quadraticInfinityResidueCoefficient(N, E, Q *PolyOverField) (*RationalFunc, bool) {
	m := Q.Degree()
	dN, dE := N.Degree(), E.Degree()
	e := dN - dE + m/2
	J := e + 1
	if J < 0 {
		return rationalZero, true
	}
	rev := func(p *PolyOverField, deg int) []*RationalFunc {
		out := make([]*RationalFunc, J+1)
		for i := 0; i <= J; i++ {
			if deg-i >= 0 {
				out[i] = getCoeffAtDegree(p, deg-i)
			} else {
				out[i] = rationalZero
			}
			if out[i] == nil {
				out[i] = rationalZero
			}
		}
		return out
	}
	Nt := rev(N, dN)
	Et := rev(E, dE)
	Qt := rev(Q, m)
	lcQ := Qt[0]
	if lcQ == nil || lcQ.IsZero() || Et[0] == nil || Et[0].IsZero() {
		return nil, false
	}
	for i := range Qt {
		Qt[i] = Qt[i].Div(lcQ).Simplify()
	}
	// S^2 = Qt with S_0 = 1: S_n = (Qt_n - sum_{i=1}^{n-1} S_i*S_{n-i})/2.
	S := make([]*RationalFunc, J+1)
	S[0] = rationalOne
	half := NewRationalConst(ratHalf())
	for n := 1; n <= J; n++ {
		acc := Qt[n]
		for i := 1; i < n; i++ {
			acc = acc.Sub(S[i].Mul(S[n-i]))
		}
		S[n] = acc.Mul(half).Simplify()
	}
	// P = Nt*S truncated; T = P/Et.
	P := make([]*RationalFunc, J+1)
	for n := 0; n <= J; n++ {
		acc := rationalZero
		for i := 0; i <= n; i++ {
			acc = acc.Add(Nt[i].Mul(S[n-i]))
		}
		P[n] = acc.Simplify()
	}
	T := make([]*RationalFunc, J+1)
	for n := 0; n <= J; n++ {
		acc := P[n]
		for i := 1; i <= n; i++ {
			acc = acc.Sub(Et[i].Mul(T[n-i]))
		}
		T[n] = acc.Div(Et[0]).Simplify()
	}
	if T[J] == nil {
		return rationalZero, true
	}
	return T[J], true
}

// compositumTermNeedsParametricTorsion reports the case the Trager App. A.1 compositum routes
// hand to the parametric torsion decision (Ferratica-kj3a / cqd6 / 5fzl). Every finite
// residue of the descended term vanishes, the residue over infinity does not, and the
// coefficients carry symbolic parameters. Deciding it needs the residue polynomial over
// Q(params) and then the torsion of the divisor at infinity on the descended curve. The residue
// step alone builds 40,000-bit parametric remainders (seconds per attempt, one attempt per
// route) before its guardrail declines, and before Brown's gcd these terms never got this far
// either.
//
// The torsion question is decided completely by decideParametricInfinityTorsion
// (parametric_infinity_nontorsion.go; Trager Ch.6 Sec 6.1-6.3, printed pp.281-284): a good integer
// specialization of the parameters, the candidate order N from two good primes (Thm 6.4 /
// Cor 6.5), then the Pell equation over K = Q(params). Each call site hands the term to
// parametricInfinityTermResult: non-torsion is a certified non-elementary verdict; torsion is
// finished by integrateTorsionInfinityTerm (subtract the residue-matched logarithmic derivative,
// decide the remainder); only a resource decline, or a step not constructed (sqrt(lc Q) outside
// K), falls back to the typed decline.
func compositumTermNeedsParametricTorsion(reason string, C *RationalFunc, Q *PolyOverField) bool {
	if reason != zeroResidueReasonInfinity {
		return false
	}
	return PolyOverFieldHasParametricCoefficients(Q) || rationalFuncHasSymbolsBesides(C, Q.Var)
}

// rationalFuncHasSymbolsBesides reports whether r mentions a symbol other than v.
func rationalFuncHasSymbolsBesides(r *RationalFunc, v string) bool {
	for _, p := range []*PolyMV{r.Num, r.Den} {
		for _, name := range collectPolyVariables(p) {
			if name != v {
				return true
			}
		}
	}
	return false
}
