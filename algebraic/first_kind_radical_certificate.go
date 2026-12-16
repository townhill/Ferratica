package algebraic

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/polynomial"
)

// Direct first-kind certificate on a pure radical curve y^n = c*f(x)^k (Ferratica-orelk).
//
// THEOREM. Let y^n = u with u = c*f^k, c in Q nonzero, f in Q[x] SQUAREFREE of degree m >= 1,
// n >= 2, k >= 1 and gcd(n, k) = 1, and let omega = h dx with h = sum_{j<n} c_j(x) y^j, c_j in Q(x).
// If omega is holomorphic at every place of the curve (finite and infinite) and omega != 0, then
// the integral of h dx is NOT elementary.
//
// (k = 1 is the plain model y^n = f. The builder writes f^(2/3) as y^3 = f^2, which is the reason
// k > 1 is admitted: it is the same function field as w^n = c^a*f with w = y^a/f^b, ak = 1 + bn,
// y = w^k, and Prop 3.7.3 below reads its places directly. A radicand whose squarefree factors
// carry DIFFERENT multiplicities, such as x^2*(x+1), is out of scope and declines.)
//
// PROOF. Everything is over Qbar; a constant field extension is unramified and keeps every order
// (Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., Thm 3.6.3, printed p.114), and
// Liouville's theorem is over the algebraic closure of the constants anyway. The curve is
// geometrically irreducible: at a root a of f, v_a(u) = k, and gcd(n, k) = 1 means u is not a d-th
// power for any d | n, d > 1 (Stichtenoth Prop 3.7.3 hypothesis (3.93), printed p.122); by
// Prop 3.7.3(a) Y^n - u is irreducible over Qbar(x). Suppose the integral is elementary. By
// Liouville (Trager, Integration of Algebraic Functions, Ch.4, printed p.263) omega = dv +
// sum_i c_i dlog(u_i) with v an algebraic function and constants c_i. Trager Ch.5 §1, eq. (2)-(3)
// (printed p.273): regroup the c_i over a Q-basis whose first part spans the residues; every dlog
// in the remaining part has residue zero everywhere, so its argument has order zero everywhere, is
// a constant, and that part vanishes. omega has no poles, so EVERY residue is zero, the residue
// span is {0}, and the whole log part vanishes: omega = dv. A non-constant function has a nonzero
// pole divisor (Stichtenoth Thm 1.4.11, printed p.19), and at a pole P of v, Trager Lemma 4.4
// (printed p.269) gives v_P(dv) = v_P(v) - 1 <= -2, a pole of omega: impossible. So v is a
// constant, omega = dv = 0, contradicting omega != 0. QED.
//
// THE PLACES (Stichtenoth Prop 3.7.3(b), printed p.122: e(P'|P) = n/r_P with
// r_P = gcd(n, v_P(u)); then n v(y) = e v_P(u); the order of dx follows from Trager Lemma 4.4:
// v(dx) = v(x - a) - 1, and v(dx) = v(x) - 1 over x = infinity):
//
//	(i)   over x = a with f(a) != 0: v_a(u) = 0, r = n, e = 1, x - a a uniformizer, y a unit,
//	      v(dx) = 0;
//	(ii)  over a root a of f: v_a(u) = k, r = gcd(n, k) = 1, e = n (one totally ramified
//	      place), v(x - a) = n, v(y) = k, v(dx) = n - 1;
//	(iii) over x = infinity: v_inf(u) = -M with M = k m, r = R := gcd(n, M), e = n/R, so there
//	      are R places, each with v(x) = -n/R, v(y) = -M/R, v(dx) = -n/R - 1.
//
// THE CHECKS (each nonzero term c_j y^j dx separately; if every term is holomorphic at a place so
// is the sum, by the ultrametric inequality, so the test is SUFFICIENT and can only decline).
// Write c_j = A_j/B_j and k_j = floor((j k + n - 1)/n):
//
//	(1) B_j | f^{k_j} exactly. Then B_j has no root off the roots of f, so the term is regular at
//	    every place (i); and v_a(c_j) >= -k_j at a root a of f gives, at the place (ii), order
//	    n v_a(c_j) + j k + n - 1 >= j k + n - 1 - n k_j >= 0.
//	(2) n (deg c_j + 1) + j M + R <= 0, deg c_j = deg A_j - deg B_j. At each place (iii) the order
//	    of c_j y^j dx is EXACTLY (-n deg c_j - j M - n - R)/R, an integer since R | n and R | M.
//	(3) omega != 0: some c_j is a nonzero element of Q(x).
//
// Neither check depends on A_j/B_j being in lowest terms: deg c_j does not, and a common factor
// only makes (1) harder to pass. The reduction below is for completeness, not soundness.
//
// SCOPE (declines, never verdicts). The minimal polynomial must be a*Y^n + b with a a nonzero
// rational constant and u = -b/a in Q[x] of the form c*f^k above; f must have rational
// coefficients (the hyperelliptic branch's convention, hyperellipticRadicandSquarefree). The c_j
// must lie in Q(x): declared parameters, algebraic constants, residue-field generators and other
// tower generators decline. The derivation must be plain d/dx.
//
// TRANSFER TO THE INTEGRAND. The certificate is about the differential it is given. On the
// residue-free path that is the reduced remainder h, and firstKindRadicalOutcome accepts it as a
// verdict on the integrand only after re-checking integrand = D(g) + h exactly (decomposesExactly):
// several steps between Hermite reduction and that point rewrite h. When the integral-basis guard
// refuses the model, firstKindRadicalIntegrandOutcome applies it to the integrand itself (g = 0),
// and the polynomial bridge (integrateFromPolynomial, which computes the basis before the core
// runs) does the same through firstKindRadicalBridgeOutcome after re-checking its own conversion
// of fNum/fDen exactly.
type FirstKindRadicalCertificate struct {
	// N, Radicand and RadicandPower describe the model y^N = c*Radicand^RadicandPower, Radicand
	// squarefree in Q[x] of degree RadicandDegree.
	N              int
	Radicand       *polynomial.PolyOverField
	RadicandPower  int
	RadicandDegree int
	// InfinitePlaces is R = gcd(N, RadicandPower*RadicandDegree), the number of places over
	// x = infinity over Qbar; InfinityRamification is their common ramification index N/R.
	InfinitePlaces       int
	InfinityRamification int
	// Terms holds one entry per nonzero coefficient c_j of the differential.
	Terms []FirstKindRadicalTerm
	// Remainder is the coefficient h of omega = h dx, exactly as certified.
	Remainder       *AlgebraicFunction
	Description     string
	SourceCitations []string
}

// FirstKindRadicalTerm records the checks of one term c_j y^j dx.
type FirstKindRadicalTerm struct {
	Power int // j
	// Numerator and Denominator are A_j and B_j in Q[x], c_j = A_j/B_j.
	Numerator   *polynomial.PolyOverField
	Denominator *polynomial.PolyOverField
	// RadicandPower is k_j: check (1) proved B_j | f^{k_j}.
	RadicandPower int
	// Degree is deg c_j = deg A_j - deg B_j.
	Degree int
	// MinOrderOverRadicandRoots is the lower bound j k + n - 1 - n k_j for the order of the term at
	// the totally ramified places over the roots of f.
	MinOrderOverRadicandRoots int
	// OrderAtInfinity is the exact order of the term at each place over x = infinity.
	OrderAtInfinity int
}

// pureRadicalCurve is the model y^n = c*f^k with f in Q[x] squarefree of degree m, gcd(n, k) = 1,
// and r = gcd(n, k*m) places over x = infinity.
type pureRadicalCurve struct {
	n, k, m, r int
	f          *polynomial.PolyOverField
}

// CertifyFirstKindRadical attempts the direct first-kind proof for omega = h dx on a pure radical
// curve. ok=false is a typed decline (unsupported model or coefficient field, a failed check, or
// omega = 0), never a verdict; ok=true PROVES that the integral of h dx is not elementary (see the
// type comment).
func CertifyFirstKindRadical(
	omega *AlgebraicFunction,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*FirstKindRadicalCertificate, bool) {
	cert, _ := certifyFirstKindRadicalWithReason(omega, D, field)
	return cert, cert != nil
}

// certifyFirstKindRadicalWithReason is CertifyFirstKindRadical plus the reason for a decline (empty
// on success), so that tests can pin WHICH check refused.
func certifyFirstKindRadicalWithReason(
	omega *AlgebraicFunction,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*FirstKindRadicalCertificate, string) {
	if omega == nil || omega.Rep == nil || omega.Extension == nil || D == nil {
		return nil, "scope: missing input"
	}
	ext := omega.Extension
	curve, why := pureRadicalModel(ext)
	if why != "" {
		return nil, why
	}
	if why := firstKindRadicalFieldScope(field, ext.ExtVar); why != "" {
		return nil, why
	}
	if !holomorphicPlainBaseDerivation(D, ext.BaseVar, ext.ExtVar) {
		return nil, "scope: the derivation is not plain d/dx"
	}
	coords, ok := holomorphicYCoefficients(omega.Rep, ext.ExtVar, curve.n)
	if !ok {
		return nil, "scope: the differential is not a polynomial in y of degree < n"
	}
	onlyX := map[string]bool{ext.BaseVar: true}
	var terms []FirstKindRadicalTerm
	for j, c := range coords {
		if c == nil || c.IsZero() {
			continue
		}
		c = c.Simplify()
		if !holomorphicRationalFuncUsesOnly(c, onlyX) {
			return nil, fmt.Sprintf("scope: c_%d involves a variable other than %s (parameters, constants and residue-field generators decline)", j, ext.BaseVar)
		}
		switch polynomial.CertifyZeroInField(c, nil).Status {
		case polynomial.ZeroInFieldZero:
			continue
		case polynomial.ZeroInFieldNonZero:
		default:
			return nil, fmt.Sprintf("check 3: zero test of c_%d undecided", j)
		}
		term, why := firstKindRadicalTermCheck(c, j, curve, ext.BaseVar)
		if why != "" {
			return nil, why
		}
		terms = append(terms, term)
	}
	if len(terms) == 0 {
		return nil, "check 3: omega = 0"
	}
	cert := &FirstKindRadicalCertificate{
		N:                    curve.n,
		Radicand:             curve.f,
		RadicandPower:        curve.k,
		RadicandDegree:       curve.m,
		InfinitePlaces:       curve.r,
		InfinityRamification: curve.n / curve.r,
		Terms:                terms,
		Remainder:            omega,
		SourceCitations: []string{
			"Trager, Integration of Algebraic Functions, Ch.4 Liouville (printed p.263) and Lemma 4.4 (printed p.269)",
			"Trager Ch.5 §1 eq. (2)-(3): a log part whose residues all vanish is zero (printed p.273)",
			"Stichtenoth, Algebraic Function Fields and Codes (2nd ed.), Prop 3.7.3 (printed p.122): e(P'|P) = n/gcd(n, v_P(u))",
			"Stichtenoth Thm 1.4.11 (printed p.19): a non-constant function has a pole; Thm 3.6.3 (printed p.114): constant field extensions are unramified",
		},
	}
	cert.Description = describeFirstKindRadical(cert, ext)
	return cert, ""
}

// firstKindRadicalTermCheck runs checks (1) and (2) on the nonzero term c y^j dx.
func firstKindRadicalTermCheck(c *polynomial.RationalFunc, j int, curve *pureRadicalCurve, baseVar string) (FirstKindRadicalTerm, string) {
	A, B, why := rationalFuncOverQx(c, baseVar)
	if why != "" {
		return FirstKindRadicalTerm{}, fmt.Sprintf("scope: c_%d: %s", j, why)
	}
	A, B = reduceToLowestTermsIfPossible(A, B)
	n, k, r := curve.n, curve.k, curve.r
	M := k * curve.m
	kj := (j*k + n - 1) / n
	term := FirstKindRadicalTerm{
		Power:                     j,
		Numerator:                 A,
		Denominator:               B,
		RadicandPower:             kj,
		Degree:                    A.Degree() - B.Degree(),
		MinOrderOverRadicandRoots: j*k + n - 1 - n*kj,
	}
	// (1) B_j | f^{k_j}.
	if B.Degree() > 0 {
		if kj == 0 {
			return FirstKindRadicalTerm{}, fmt.Sprintf("check 1: c_%d has a finite pole (its denominator must be constant): omega may have a pole at a finite place", j)
		}
		fk := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1)))
		for i := 0; i < kj; i++ {
			fk = fk.Mul(curve.f)
		}
		_, rem, err := polynomial.PolyDivide(fk, B)
		if err != nil || rem == nil {
			return FirstKindRadicalTerm{}, fmt.Sprintf("check 1: division of f^%d by the denominator of c_%d failed", kj, j)
		}
		if !rem.IsZero() {
			return FirstKindRadicalTerm{}, fmt.Sprintf("check 1: the denominator of c_%d does not divide f^%d: omega may have a pole at a finite place", j, kj)
		}
	}
	// (2) The order at infinity, (-n deg c_j - j M - n - R)/R, must be >= 0 (R divides it exactly).
	numer := -n*term.Degree - j*M - n - r
	term.OrderAtInfinity = numer / r
	if numer < 0 {
		return FirstKindRadicalTerm{}, fmt.Sprintf("check 2: c_%d y^%d dx has order %d at each of the %d place(s) over x = infinity (deg c_%d = %d): omega has a pole there",
			j, j, term.OrderAtInfinity, r, j, term.Degree)
	}
	return term, ""
}

// pureRadicalModel reads y^n = u off the extension's minimal polynomial a*Y^n + b, requiring a a
// nonzero rational constant and u = -b/a = c*f^k in Q[x] with f squarefree of degree >= 1, k >= 1
// and gcd(n, k) = 1. The reason is empty on success.
func pureRadicalModel(ext *AlgebraicExtension) (*pureRadicalCurve, string) {
	if ext == nil || ext.MinimalPoly == nil || ext.BaseVar == "" || ext.ExtVar == "" {
		return nil, "scope: missing extension"
	}
	mp := ext.MinimalPoly
	n := mp.Degree()
	if n < 2 || mp.Var != ext.ExtVar {
		return nil, "model: not an algebraic extension of degree >= 2 in y"
	}
	if mp.Head == nil || mp.Head.Next != nil || mp.Head.Exp != n {
		return nil, "model: the minimal polynomial is not a pure radical a*Y^n + b"
	}
	lead, ok := ratFromConstRationalFunc(mp.Head.Coeff)
	if !ok || lead.Sign() == 0 {
		return nil, "model: the leading coefficient is not a nonzero rational constant"
	}
	if mp.Const == nil || mp.Const.IsZero() {
		return nil, "model: the radicand is zero"
	}
	uRF := mp.Const.Neg().Mul(polynomial.NewRationalConst(new(big.Rat).Inv(lead))).Simplify()
	u, why := polynomialOverQ(uRF, ext.BaseVar)
	if why != "" {
		return nil, "model: radicand " + why
	}
	M := u.Degree()
	if M < 1 {
		return nil, "model: the radicand is constant"
	}
	f, k, why := radicandSquarefreePower(u)
	if why != "" {
		return nil, "model: " + why
	}
	if gcdInt(n, k) != 1 {
		return nil, fmt.Sprintf("model: gcd(n, k) = gcd(%d, %d) > 1, so the curve may be reducible over Qbar", n, k)
	}
	return &pureRadicalCurve{n: n, k: k, m: f.Degree(), r: gcdInt(n, M), f: f}, ""
}

// radicandSquarefreePower writes u = c*f^k with f = u/gcd(u, u') squarefree, and reports k; the
// reason is non-empty when u is not of that form (its squarefree factors carry different
// multiplicities).
func radicandSquarefreePower(u *polynomial.PolyOverField) (*polynomial.PolyOverField, int, string) {
	du, err := u.Differentiate()
	if err != nil || du == nil || du.IsZero() {
		return nil, 0, "derivative of the radicand unavailable"
	}
	G, err := polynomial.PolyGCD(u, du)
	if err != nil || G == nil || G.IsZero() {
		return nil, 0, "gcd(u, u') unavailable"
	}
	f := u
	if G.Degree() > 0 {
		f, err = polynomial.PolyDivideExact(u, G)
		if err != nil || f == nil || f.Degree() < 1 {
			return nil, 0, "squarefree part of the radicand unavailable"
		}
	}
	m := f.Degree()
	if u.Degree()%m != 0 {
		return nil, 0, "the radicand is not a constant times a power of a squarefree polynomial"
	}
	k := u.Degree() / m
	fk := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1)))
	for i := 0; i < k; i++ {
		fk = fk.Mul(f)
	}
	q, rem, err := polynomial.PolyDivide(u, fk)
	if err != nil || rem == nil || !rem.IsZero() || q == nil || q.IsZero() || q.Degree() != 0 {
		return nil, 0, "the radicand is not a constant times a power of a squarefree polynomial"
	}
	if !superellipticRadicandIsSquarefree(f) {
		return nil, 0, "the squarefree part of the radicand is not squarefree"
	}
	return f, k, ""
}

// firstKindRadicalFieldScope mirrors the scope check of certifyHolomorphicRemainderWithReason: no
// algebraic constants, and no tower generator besides the curve's own y (whose relation involves
// only y, never the Q(x) coefficients checked here).
func firstKindRadicalFieldScope(field *polynomial.DifferentialField, extVar string) string {
	if field == nil {
		return ""
	}
	if field.HasAlgebraicConstants() {
		return "scope: the coefficient field carries algebraic constants"
	}
	for _, e := range field.Extensions {
		if e == nil || e.Type != polynomial.ExtensionAlgebraic || e.Var != extVar {
			return "scope: the field carries a tower generator other than the curve's y"
		}
	}
	return ""
}

// polynomialOverQ converts r to a polynomial in baseVar with rational coefficients; the reason is
// empty on success.
func polynomialOverQ(r *polynomial.RationalFunc, baseVar string) (*polynomial.PolyOverField, string) {
	if r == nil || r.Num == nil || r.Den == nil || r.Den.IsZero() {
		return nil, "is malformed"
	}
	if !holomorphicRationalFuncUsesOnly(r, map[string]bool{baseVar: true}) {
		return nil, "involves a variable other than " + baseVar
	}
	if len(collectPolyMVVars(r.Den)) != 0 {
		return nil, "is not a polynomial in " + baseVar
	}
	num, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, baseVar)
	if err != nil || num == nil {
		return nil, "could not be converted to a polynomial in " + baseVar
	}
	inv := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), r.Den)
	p := num.Mul(polynomial.NewPolyOverFieldConst(inv))
	if !superellipticCoeffsAreConstant(p) || (p.Degree() > 0 && p.Var != baseVar) {
		return nil, "does not have rational coefficients"
	}
	return p, ""
}

// rationalFuncOverQx splits c into numerator and denominator polynomials in baseVar over Q.
func rationalFuncOverQx(c *polynomial.RationalFunc, baseVar string) (*polynomial.PolyOverField, *polynomial.PolyOverField, string) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	A, why := polynomialOverQ(polynomial.NewRationalFunc(c.Num, one), baseVar)
	if why != "" {
		return nil, nil, "numerator " + why
	}
	B, why := polynomialOverQ(polynomial.NewRationalFunc(c.Den, one), baseVar)
	if why != "" {
		return nil, nil, "denominator " + why
	}
	if B.IsZero() {
		return nil, nil, "zero denominator"
	}
	return A, B, ""
}

// reduceToLowestTermsIfPossible cancels gcd(A, B). On any arithmetic failure the inputs are kept:
// the checks stay sound on an unreduced fraction (see the type comment).
func reduceToLowestTermsIfPossible(A, B *polynomial.PolyOverField) (*polynomial.PolyOverField, *polynomial.PolyOverField) {
	if A.Degree() < 1 || B.Degree() < 1 {
		return A, B
	}
	G, err := polynomial.PolyGCD(A, B)
	if err != nil || G == nil || G.Degree() < 1 {
		return A, B
	}
	qa, errA := polynomial.PolyDivideExact(A, G)
	qb, errB := polynomial.PolyDivideExact(B, G)
	if errA != nil || errB != nil || qa == nil || qb == nil || qb.IsZero() {
		return A, B
	}
	return qa, qb
}

func describeFirstKindRadical(c *FirstKindRadicalCertificate, ext *AlgebraicExtension) string {
	var b strings.Builder
	radicand := "(" + holomorphicShort(c.Radicand.String()) + ")"
	if c.RadicandPower > 1 {
		radicand = fmt.Sprintf("c*%s^%d", radicand, c.RadicandPower)
	} else {
		radicand = "c*" + radicand
	}
	fmt.Fprintf(&b, "omega = h dx on %s^%d = %s (squarefree part of degree %d; %d place(s) over x = infinity, ramification %d) is holomorphic at every place and nonzero, so its integral is not elementary (Liouville, Trager p.263; zero residues force a zero log part, Trager Ch.5 p.273; dv = omega forces v constant, Trager Lemma 4.4 p.269; places from Stichtenoth Prop 3.7.3)",
		ext.ExtVar, c.N, radicand, c.RadicandDegree, c.InfinitePlaces, c.InfinityRamification)
	for _, t := range c.Terms {
		fmt.Fprintf(&b, "; c_%d = (%s)/(%s): denominator divides f^%d, order >= %d over the roots of f, order %d over x = infinity",
			t.Power, holomorphicShort(t.Numerator.String()), holomorphicShort(t.Denominator.String()),
			t.RadicandPower, t.MinOrderOverRadicandRoots, t.OrderAtInfinity)
	}
	return b.String()
}

// firstKindRadicalOutcome is the tryResidueFreeVerifiedOutcomes step for this certificate. The
// verdict is about the reduced remainder h, and it transfers to the integrand f only once
// f = D(g) + h is re-checked exactly here: the steps between Hermite reduction and the log part
// rewrite h, and none of them records that check for a non-elementary outcome. ok=false leaves the
// caller's previous behavior.
func firstKindRadicalOutcome(
	f, g, h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, bool) {
	cert, ok := CertifyFirstKindRadical(h, D, field)
	if !ok || cert == nil {
		return nil, false
	}
	if !decomposesExactly(f, g, h, D, field) {
		return nil, false
	}
	if g == nil {
		g = NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	}
	res := buildNonElementaryResultWithReason(g, h, nil, basis, D,
		"certified non-elementary (first-kind differential): "+cert.Description)
	if res == nil || res.Certificate == nil {
		return nil, false
	}
	res.Certificate.FirstKindRadical = cert
	return res, true
}

// firstKindRadicalIntegrandOutcome applies the certificate to the integrand itself (h = f, g = 0).
// It is tried where the integral-basis guard refuses the model, which would otherwise end in a
// decline: the certificate reads the places off the model and needs no basis.
func firstKindRadicalIntegrandOutcome(
	f *AlgebraicFunction,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, bool) {
	if f == nil || f.Extension == nil {
		return nil, false
	}
	return firstKindRadicalOutcome(f, nil, f, nil, D, field)
}

// firstKindRadicalBridgeOutcome is firstKindRadicalIntegrandOutcome for the polynomial bridge
// (integrateFromPolynomial), which computes the integral basis itself and, when the guard refuses
// the model, used to return only an undecided remainder. The integrand fNum/fDen is converted as the
// bridge converts it, and the conversion is re-checked exactly (f * fDen = fNum in the function
// field) before the certificate's verdict is taken as one about fNum/fDen.
func firstKindRadicalBridgeOutcome(
	fNum, fDen *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, bool) {
	if fNum == nil || fDen == nil || ext == nil {
		return nil, false
	}
	if _, why := pureRadicalModel(ext); why != "" {
		return nil, false
	}
	// The bridge's own presentation fix-up (integrateFromPolynomial step 3).
	if fNum.Var == "" && fNum.Const != nil && polyMVContainsVar(fNum.Const.Num, ext.ExtVar) {
		fNum = reformulateMixedPolynomial(fNum.Const.Num, ext.ExtVar)
	}
	if fDen.Var == "" && fDen.Const != nil && polyMVContainsVar(fDen.Const.Num, ext.ExtVar) {
		fDen = reformulateMixedPolynomial(fDen.Const.Num, ext.ExtVar)
	}
	f, err := rationalToAlgebraicFunction(fNum, fDen, ext)
	if err != nil || f == nil || f.Rep == nil {
		return nil, false
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	check := f.Mul(NewAlgebraicFunction(fDen, ext)).Add(NewAlgebraicFunction(fNum, ext).Scale(minusOne))
	if !algebraicFunctionIsZeroInField(check, field) {
		return nil, false
	}
	return firstKindRadicalIntegrandOutcome(f, D, field)
}
