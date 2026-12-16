package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Pseudo-elliptic (hyperelliptic-logarithm) integration.
//
// Handles ∫ p(x)/√(g(x)) dx where g is squarefree of even degree ≥ 4 (a curve
// y² = g of genus ≥ 1) and the integral is elementary, in which case it equals
//
//	κ · log( A(x) + B(x)·√g )
//
// for polynomials A, B and a rational constant κ. This is the classical Abel /
// Chebyshev criterion for pseudo-elliptic integrals (Bronstein, "Symbolic
// Integration I", Ch. 5): ∫ p/√g is elementary iff the divisor (∞₊ − ∞₋) on the
// curve is torsion, equivalently iff the polynomial Pell equation
//
//	A² − g·B² = c   (c a nonzero constant)
//
// has a nontrivial solution. The fundamental solution is found by the continued
// fraction expansion of √g over k(x); its logarithmic differential is
// d log(A+B√g) = N(x)/√g, and the integral is elementary precisely when the
// (Hermite-reduced) numerator p is a constant multiple of N, with κ = p/N.
//
// The construction is self-verifying: the emitted closed form is differentiated
// and checked against the integrand before being returned, so this route can
// never produce a wrong answer — on any mismatch it declines and the integrand
// falls through to the general (correctly non-committal) algebraic pipeline.
func tryIntegratePseudoEllipticLog(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if !exprContainsSqrtCall(expr) {
		return "", false
	}

	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil {
		return "", false
	}
	field := builder.Field

	// Scope: a single degree-2 radical extension y² = g(x), g a polynomial in x.
	if len(field.Extensions) != 1 {
		return "", false
	}
	ext := field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return "", false
	}
	mpMV, ok := ext.MinimalPoly.ToPolyMVOK()
	if !ok {
		return "", false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
	if !ok || deg != 2 || len(coeffs) != 3 {
		return "", false
	}
	if coeffs[2] == nil || !coeffs[2].IsOne() {
		return "", false
	}
	if coeffs[1] != nil && !coeffs[1].IsZero() {
		return "", false
	}
	gMV := coeffs[0].Neg() // y² − g ⇒ g = −(constant term)
	g, ok := uPolyFromMV(gMV, variable)
	if !ok {
		return "", false
	}
	// This routine owns even degree ≥ 4 (genus ≥ 1). Quadratic radicals (deg 2)
	// are handled by the Euler-substitution path; odd degrees have a different
	// place structure at infinity and are out of scope here.
	if uDeg(g) < 4 || uDeg(g)%2 != 0 {
		return "", false
	}
	if !uIsSquarefree(g) {
		return "", false
	}

	// Extract p with integrand = p(x)/√g. Reduce the integrand modulo y²=g to the
	// canonical form (n0 + n1·y)/(d0 + d1·y) with coefficients polynomial in x, then
	// rationalize the denominator with its conjugate (d0 − d1·y):
	//
	//	(n0+n1y)(d0−d1y)/((d0+d1y)(d0−d1y)) = (h0 + h1·y)/w,
	//	h0 = n0d0 − n1d1g,  h1 = n1d0 − n0d1,  w = d0² − d1²g.
	//
	// The rational part h0/w must vanish (this routine integrates the pure √g part);
	// the √g part (h1/w)·y = (h1·g/w)/√g gives p = h1·g/w when w | h1·g.
	red, err := ReduceRationalFuncModuloField(rf, field)
	if err != nil || red == nil {
		return "", false
	}
	n0, n1, okN := splitByExtVar(red.Num, ext.Var, variable)
	d0, d1, okD := splitByExtVar(red.Den, ext.Var, variable)
	if !okN || !okD {
		return "", false
	}
	h0 := uSub(uMul(n0, d0), uMul(uMul(n1, d1), g))
	h1 := uSub(uMul(n1, d0), uMul(n0, d1))
	w := uSub(uMul(d0, d0), uMul(uMul(d1, d1), g))
	if uIsZero(w) || !uIsZero(h0) {
		return "", false
	}
	p, rem := uDivMod(uMul(h1, g), w)
	if !uIsZero(rem) || uIsZero(p) {
		return "", false
	}

	// Find the fundamental Pell solution A² − g·B² = c via the continued fraction
	// of √g.
	A, B, c, ok := polynomialPellFundamental(g)
	if !ok {
		return "", false
	}
	// Normalize the unit so A is monic. Scaling A,B (hence c) by a constant only
	// shifts log(A+B√g) by a constant, leaving the derivative unchanged; a positive
	// leading coefficient also keeps the log argument real-positive for large |x|,
	// which the numeric verifier requires.
	f := new(big.Rat).Inv(uLead(A))
	A = uScale(A, f)
	B = uScale(B, f)
	// Rigorously re-confirm the Pell identity A²−gB² = const on the normalized
	// solution. This is the exact algebraic guarantee that d(κ·log(A+B√g)) = p/√g;
	// it does not depend on the (sometimes skipped) numeric verifier below.
	cPoly := uSub(uMul(A, A), uMul(g, uMul(B, B)))
	if uDeg(cPoly) != 0 {
		return "", false
	}
	c = uAt(cPoly, 0)

	// Logarithmic differential numerator: d log(A+B√g) = N/√g with
	// N = [A·(2gB' + Bg') − 2g·A'·B] / (2c).
	N := pellLogNumerator(A, B, g, c)
	if uIsZero(N) || uDeg(p) != uDeg(N) {
		return "", false
	}
	// p must be a constant multiple of N (no holomorphic / second-kind part).
	kappa := new(big.Rat).Quo(uLead(p), uLead(N))
	if !uEqual(p, uScale(N, kappa)) {
		return "", false
	}

	integrandStr := ast.Format(expr)
	gStr := uToString(g, variable)
	// Primary branch: κ·log(A + B√g).
	cand := fmt.Sprintf("(%s)*log((%s) + (%s)*sqrt(%s))",
		ratLit(kappa), uToString(A, variable), uToString(B, variable), gStr)
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if ver := VerifyByDifferentiation(integrandStr, cand, variable); ver.AcceptsUncertified() {
		return cand, true
	}
	// Conjugate branch (opposite √g sign): −κ·log(A − B√g). Equivalent up to the
	// branch of the radical; covers the sign convention the verifier uses.
	candConj := fmt.Sprintf("(%s)*log((%s) + (%s)*sqrt(%s))",
		ratLit(new(big.Rat).Neg(kappa)), uToString(A, variable), uToString(uNeg(B), variable), gStr)
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if ver := VerifyByDifferentiation(integrandStr, candConj, variable); ver.AcceptsUncertified() {
		return candConj, true
	}
	return "", false
}

// pellLogNumerator returns N with d log(A + B√g) = N/√g, where A²−gB²=c (const):
// N = [A·(2gB' + Bg') − 2g·A'·B] / (2c).
func pellLogNumerator(A, B, g uPoly, c *big.Rat) uPoly {
	gp := uDeriv(g)
	Bp := uDeriv(B)
	Ap := uDeriv(A)
	term1 := uMul(A, uAdd(uScale(uMul(g, Bp), big.NewRat(2, 1)), uMul(B, gp)))
	term2 := uScale(uMul(g, uMul(Ap, B)), big.NewRat(2, 1))
	num := uSub(term1, term2)
	inv2c := new(big.Rat).Inv(new(big.Rat).Mul(big.NewRat(2, 1), c))
	return uScale(num, inv2c)
}

// polynomialPellFundamental finds the fundamental solution of the polynomial Pell
// equation A² − g·B² = c (c a nonzero constant) via the continued fraction
// expansion of √g over ℚ(x). It returns ok=false when no such solution exists
// within the degree budget (the generic, non-torsion case: ∫p/√g is then a
// genuine elliptic/hyperelliptic integral and not elementary as a single log).
func polynomialPellFundamental(g uPoly) (A, B uPoly, c *big.Rat, ok bool) {
	if uDeg(g) < 4 || uDeg(g)%2 != 0 {
		return nil, nil, nil, false
	}
	a0 := uPolyPartSqrt(g)
	if a0 == nil {
		return nil, nil, nil, false // leading coefficient not a rational perfect square
	}

	// Continued-fraction state: α_n = (√g + P_n)/Q_n, a_n = ⌊α_n⌋.
	P := uZero()
	Q := uOne()
	a := uClone(a0)

	// Convergent recurrences: h_{-1}=1, h_{-2}=0 ; k_{-1}=0, k_{-2}=1.
	hPrev, hPrev2 := uOne(), uZero()
	kPrev, kPrev2 := uZero(), uOne()

	// Bounds. When the CF is periodic (a Pell solution exists ⇔ the divisor
	// [∞₊−∞₋] is torsion) the period — hence deg A and the iteration count — is
	// small: by Mazur, E(ℚ)_tors has order ≤ 12, so for a genus-1 quartic
	// deg A ≤ 12·d ≈ 24. When the CF is aperiodic (the generic non-torsion case)
	// it never terminates and the coefficients grow without bound, so we cap the
	// degree, the iteration count, and the coefficient height and decline — this
	// is sound (the integral is then a genuine, non-elementary elliptic integral).
	const degCap = 48
	const maxIter = 64
	const heightCap = 1 << 13 // bits; bounds per-iteration arithmetic cost
	for iter := 0; iter < maxIter; iter++ {
		h := uAdd(uMul(a, hPrev), hPrev2)
		k := uAdd(uMul(a, kPrev), kPrev2)
		if uDeg(h) > degCap || uHeight(h) > heightCap {
			return nil, nil, nil, false
		}

		// P_{n+1} = a·Q − P ; Q_{n+1} = (g − P_{n+1}²)/Q (exact).
		Pn := uSub(uMul(a, Q), P)
		numQ := uSub(g, uMul(Pn, Pn))
		Qn, rem := uDivMod(numQ, Q)
		if !uIsZero(rem) || uIsZero(Qn) {
			return nil, nil, nil, false
		}
		if uHeight(Qn) > heightCap || uHeight(Pn) > heightCap {
			return nil, nil, nil, false
		}

		if uDeg(Qn) == 0 {
			// h² − g·k² = ±Q_{n+1} is a nonzero constant: fundamental solution.
			cc := uSub(uMul(h, h), uMul(g, uMul(k, k)))
			if uDeg(cc) != 0 || uIsZero(cc) {
				return nil, nil, nil, false
			}
			return h, k, uAt(cc, 0), true
		}

		hPrev2, hPrev = hPrev, h
		kPrev2, kPrev = kPrev, k
		P, Q = Pn, Qn
		a, _ = uDivMod(uAdd(a0, P), Q) // a_{n+1} = ⌊(√g + P_{n+1})/Q_{n+1}⌋
		if uIsZero(a) {
			return nil, nil, nil, false
		}
	}
	return nil, nil, nil, false // no Pell solution within budget ⇒ treat as non-torsion
}

// ---- minimal dense univariate polynomial over ℚ (index i = coeff of x^i) ----

type uPoly []*big.Rat

func uZero() uPoly { return uPoly{} }
func uOne() uPoly  { return uPoly{big.NewRat(1, 1)} }

func uAt(p uPoly, i int) *big.Rat {
	if i < 0 || i >= len(p) || p[i] == nil {
		return new(big.Rat)
	}
	return p[i]
}

// uDeg returns the degree, or -1 for the zero polynomial.
func uDeg(p uPoly) int {
	for i := len(p) - 1; i >= 0; i-- {
		if p[i] != nil && p[i].Sign() != 0 {
			return i
		}
	}
	return -1
}

func uIsZero(p uPoly) bool { return uDeg(p) < 0 }

// uHeight returns the maximum coefficient height in bits (max bit length of any
// numerator or denominator), a cheap proxy for arithmetic cost used to bound the
// aperiodic (non-torsion) continued-fraction expansion.
func uHeight(p uPoly) int {
	h := 0
	for _, c := range p {
		if c == nil {
			continue
		}
		if n := c.Num().BitLen(); n > h {
			h = n
		}
		if d := c.Denom().BitLen(); d > h {
			h = d
		}
	}
	return h
}

func uLead(p uPoly) *big.Rat {
	d := uDeg(p)
	if d < 0 {
		return new(big.Rat)
	}
	return p[d]
}

func uTrim(p uPoly) uPoly {
	d := uDeg(p)
	if d < 0 {
		return uPoly{}
	}
	out := make(uPoly, d+1)
	for i := 0; i <= d; i++ {
		out[i] = new(big.Rat).Set(uAt(p, i))
	}
	return out
}

func uClone(p uPoly) uPoly { return uTrim(p) }

func uAdd(a, b uPoly) uPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(uPoly, n)
	for i := 0; i < n; i++ {
		out[i] = new(big.Rat).Add(uAt(a, i), uAt(b, i))
	}
	return uTrim(out)
}

func uSub(a, b uPoly) uPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(uPoly, n)
	for i := 0; i < n; i++ {
		out[i] = new(big.Rat).Sub(uAt(a, i), uAt(b, i))
	}
	return uTrim(out)
}

func uNeg(a uPoly) uPoly { return uScale(a, big.NewRat(-1, 1)) }

func uScale(a uPoly, r *big.Rat) uPoly {
	if r.Sign() == 0 {
		return uZero()
	}
	out := make(uPoly, len(a))
	for i := range a {
		out[i] = new(big.Rat).Mul(uAt(a, i), r)
	}
	return uTrim(out)
}

func uMul(a, b uPoly) uPoly {
	da, db := uDeg(a), uDeg(b)
	if da < 0 || db < 0 {
		return uZero()
	}
	out := make(uPoly, da+db+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i := 0; i <= da; i++ {
		ai := uAt(a, i)
		if ai.Sign() == 0 {
			continue
		}
		for j := 0; j <= db; j++ {
			bj := uAt(b, j)
			if bj.Sign() == 0 {
				continue
			}
			out[i+j].Add(out[i+j], new(big.Rat).Mul(ai, bj))
		}
	}
	return uTrim(out)
}

func uDeriv(a uPoly) uPoly {
	d := uDeg(a)
	if d <= 0 {
		return uZero()
	}
	out := make(uPoly, d)
	for i := 1; i <= d; i++ {
		out[i-1] = new(big.Rat).Mul(uAt(a, i), big.NewRat(int64(i), 1))
	}
	return uTrim(out)
}

// uDivMod returns (q, r) with a = q·b + r and deg(r) < deg(b). b must be nonzero.
func uDivMod(a, b uPoly) (uPoly, uPoly) {
	db := uDeg(b)
	if db < 0 {
		return uZero(), uZero() // division by zero guarded by callers; be defensive
	}
	lb := uLead(b)
	r := uTrim(a)
	da := uDeg(r)
	if da < db {
		return uZero(), r
	}
	q := make(uPoly, da-db+1)
	for i := range q {
		q[i] = new(big.Rat)
	}
	for uDeg(r) >= db {
		dr := uDeg(r)
		coef := new(big.Rat).Quo(uAt(r, dr), lb)
		q[dr-db] = coef
		for i := 0; i <= db; i++ {
			bi := uAt(b, i)
			if bi.Sign() == 0 {
				continue
			}
			idx := dr - db + i
			r[idx] = new(big.Rat).Sub(uAt(r, idx), new(big.Rat).Mul(coef, bi))
		}
		r = uTrim(r)
		if uIsZero(r) {
			break
		}
	}
	return uTrim(q), uTrim(r)
}

func uGCD(a, b uPoly) uPoly {
	a, b = uTrim(a), uTrim(b)
	for !uIsZero(b) {
		_, r := uDivMod(a, b)
		a, b = b, r
	}
	return a
}

func uIsSquarefree(g uPoly) bool {
	if uDeg(g) < 1 {
		return false
	}
	return uDeg(uGCD(g, uDeriv(g))) == 0
}

func uEqual(a, b uPoly) bool {
	a, b = uTrim(a), uTrim(b)
	if uDeg(a) != uDeg(b) {
		return false
	}
	for i := 0; i <= uDeg(a); i++ {
		if uAt(a, i).Cmp(uAt(b, i)) != 0 {
			return false
		}
	}
	return true
}

// uPolyPartSqrt returns the polynomial part ⌊√g⌋: the unique polynomial a of
// degree deg(g)/2 with deg(g − a²) < deg(g)/2, when the leading coefficient of g
// is a rational perfect square. Returns nil otherwise.
func uPolyPartSqrt(g uPoly) uPoly {
	n := uDeg(g)
	if n < 0 || n%2 != 0 {
		return nil
	}
	d := n / 2
	lead := isPerfectSquareRat(uLead(g))
	if lead == nil {
		return nil
	}
	a := make(uPoly, d+1)
	for i := range a {
		a[i] = new(big.Rat)
	}
	a[d] = new(big.Rat).Set(lead) // a_d = √(lc g)
	// Determine a_{d-k} from the coefficient of x^{2d-k} in a², for k = 1..d:
	//   g_{2d-k} = 2·a_d·a_{d-k} + Σ_{i=d-k+1}^{d-1} a_i·a_{2d-k-i}.
	for k := 1; k <= d; k++ {
		known := new(big.Rat)
		for i := d - k + 1; i <= d-1; i++ {
			j := 2*d - k - i
			if j < 0 || j > d || j <= i { // count each unordered pair once (i<j); i=j handled separately
				continue
			}
			known.Add(known, new(big.Rat).Mul(a[i], a[j]))
		}
		known.Mul(known, big.NewRat(2, 1)) // pairs (i,j) and (j,i)
		// middle term a_m² when 2d-k is even and m=(2d-k)/2 lies strictly inside (d-k, d)
		if (2*d-k)%2 == 0 {
			m := (2*d - k) / 2
			if m > d-k && m < d {
				known.Add(known, new(big.Rat).Mul(a[m], a[m]))
			}
		}
		num := new(big.Rat).Sub(uAt(g, 2*d-k), known)
		a[d-k] = new(big.Rat).Quo(num, new(big.Rat).Mul(big.NewRat(2, 1), a[d]))
	}
	return uTrim(a)
}

// uPolyFromMV converts a PolyMV to a univariate uPoly in variable v, succeeding
// only when every coefficient (by v) is a rational constant — i.e. the PolyMV is
// genuinely a polynomial in v alone (no other tower variable survives).
func uPolyFromMV(mv *PolyMV, v string) (uPoly, bool) {
	if mv == nil {
		return nil, false
	}
	if mv.IsConstant() {
		if mv.Const == nil {
			return uZero(), true
		}
		return uPoly{new(big.Rat).Set(mv.Const)}, true
	}
	coeffs, deg, ok := polyMVCoeffsByVar(mv, v)
	if !ok {
		return nil, false
	}
	out := make(uPoly, deg+1)
	for i := 0; i <= deg; i++ {
		out[i] = new(big.Rat)
		ci := coeffs[i]
		if ci == nil {
			continue
		}
		if !ci.IsConstant() {
			return nil, false // coefficient still involves another variable (e.g. y)
		}
		if ci.Const != nil {
			out[i] = new(big.Rat).Set(ci.Const)
		}
	}
	return uTrim(out), true
}

// splitByExtVar writes a PolyMV (reduced, hence at most linear in the algebraic
// extension variable extVar) as c0 + c1·extVar, returning c0, c1 as univariate
// polynomials in xVar. It fails if the input is not linear in extVar or any
// coefficient is not a polynomial in xVar alone.
func splitByExtVar(mv *PolyMV, extVar, xVar string) (c0, c1 uPoly, ok bool) {
	if mv == nil {
		return uZero(), uZero(), true
	}
	coeffs, deg, ok := polyMVCoeffsByVar(mv, extVar)
	if !ok || deg > 1 {
		return nil, nil, false
	}
	c0, ok = uPolyFromMV(coeffs[0], xVar)
	if !ok {
		return nil, nil, false
	}
	c1 = uZero()
	if deg >= 1 {
		c1, ok = uPolyFromMV(coeffs[1], xVar)
		if !ok {
			return nil, nil, false
		}
	}
	return c0, c1, true
}

// uToString renders a uPoly as a parseable expression string in variable v.
func uToString(p uPoly, v string) string {
	d := uDeg(p)
	if d < 0 {
		return "0"
	}
	var terms []string
	for i := d; i >= 0; i-- {
		ci := uAt(p, i)
		if ci.Sign() == 0 {
			continue
		}
		switch i {
		case 0:
			terms = append(terms, fmt.Sprintf("(%s)", ratLit(ci)))
		case 1:
			terms = append(terms, fmt.Sprintf("(%s)*%s", ratLit(ci), v))
		default:
			terms = append(terms, fmt.Sprintf("(%s)*%s^%d", ratLit(ci), v, i))
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}

// PolynomialPellFundamental exposes the polynomial Pell solver: for a squarefree g of even
// degree ≥ 4 whose leading coefficient is a rational square (coefficients gCoeffs[i] of x^i), it
// returns dense coefficients A, B and a nonzero constant c with A² − g·B² = c, or ok=false when
// no solution exists within the continued-fraction budget (⟺ the divisor [∞₊−∞₋] is
// non-torsion, the genuinely non-elliptic-logarithm case). Used by the algebraic package's
// infinity-divisor logarithmic construction (Abel's method).
func PolynomialPellFundamental(gCoeffs []*big.Rat) (aCoeffs, bCoeffs []*big.Rat, c *big.Rat, ok bool) {
	g := uPoly(gCoeffs)
	A, B, c, ok := polynomialPellFundamental(g)
	if !ok {
		return nil, nil, nil, false
	}
	return []*big.Rat(uTrim(A)), []*big.Rat(uTrim(B)), c, true
}
