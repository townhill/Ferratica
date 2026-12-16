package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// General integration of R(x, √Q), Q = a x² + b x + c, via quadratic-field
// specialization of Trager Ch.4–5 (algebraic reduction and logarithmic terms):
// reduce R to R₀(x) + R₁(x)·y, integrate R₀ rationally, and integrate the √-part
// by polynomial reduction + partial fraction + the standard per-pole primitives
// below. This file implements the primitives (Step C2/C3) and assembler; each
// primitive is an exact closed form, unit-verified by differentiation.
//
// See implementation_plan_general_sqrt_quadratic_integration.md.

// tryIntegrateSqrtQuadraticLastResort detects ∫R(x,√(a x²+b x+c)) with a BOUNDED
// radicand (a<0) and integrates it by the general decomposition. It is retained as
// a safety net for call paths that do not run the structured pre-exact route before
// the generic algebraic core.
func tryIntegrateSqrtQuadraticLastResort(expr ast.Expr, variable string) (string, bool) {
	if out, ok := tryIntegrateSqrtQuadraticCertifiedPreempt(expr, variable); ok {
		return out, true
	}
	// Unbounded (a>0) radicands and pure P(x)/√Q shapes carry no off-curve
	// denominator factor, so the bounded preempt above never fires for them — and
	// x/sqrt(2x²−2x−1)-type integrands returned a WRONG non-elementary verdict
	// (Ferratica-uv3l, RUBI Hearn family). At the final give-up point run the
	// same Bronstein Ch. 5 decomposition without those routing gates: every emission
	// still passes the numeric derivative verification inside the decomposition.
	rf, ext, a, b, c, ok := sqrtQuadraticGeneralDataAnySign(expr, variable)
	if !ok {
		// Odd half-integer powers are the same function field spelled differently
		// (g^((2k+1)/2) = g^k*sqrt(g)), and sqrtQuadraticGeneralDataAnySign only sees an explicit
		// sqrt call. Retry on the normalized spelling, as tryIntegrateSqrtQuadraticRealPolePreempt
		// does (Ferratica-yhg4): (3+2*x^2)^(3/2)/(5+7*x)^2 ended undecided while its twin
		// (3+2*x^2)*sqrt(3+2*x^2)/(5+7*x)^2 was answered here, after the algebraic core had handed
		// the request back to this cascade for exactly this route (Ferratica-w6zws).
		normalized, changed := normalizeOddHalfIntegerPowers(expr, variable)
		if !changed || normalized == nil {
			return "", false
		}
		rf, ext, a, b, c, ok = sqrtQuadraticGeneralDataAnySign(normalized, variable)
		if !ok {
			return "", false
		}
		expr = normalized
	}
	return integrateSqrtQuadraticGeneralDecomposition(rf, ext, a, b, c, variable, expr)
}

// tryIntegrateSqrtQuadraticCertifiedPreempt is the preferred exact route for the
// currently supported bounded single-radical quadratic family. It applies the
// Bronstein Ch. 5 decomposition
//
//	R(x,y), y²=Q₂(x)  ->  R₀(x) + R₁(x)y,
//
// then integrates the rational part and the y-part by polynomial reduction plus
// simple-pole primitives on the genus-zero curve. Simpler first-kind cases are
// tried before this wrapper by the caller, so their canonical arcsin/log display is
// preserved; this function only returns when the decomposition succeeds exactly.
func tryIntegrateSqrtQuadraticCertifiedPreempt(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}
	rf, ext, a, b, c, ok := sqrtQuadraticGeneralData(expr, variable)
	if !ok {
		return "", false
	}
	mpMV, ok := ext.MinimalPoly.ToPolyMVOK()
	if !ok {
		return "", false
	}
	coeffs, _, ok := polyMVCoeffsByVar(mpMV, ext.Var)
	if !ok || len(coeffs) == 0 {
		return "", false
	}
	gPoly := coeffs[0].Neg()
	if !rationalizedDenominatorHasExplicitOffCurveFactor(rf, ext.Var, gPoly, variable) {
		return "", false
	}
	return integrateSqrtQuadraticGeneralDecomposition(rf, ext, a, b, c, variable, expr)
}

// tryIntegrateSqrtQuadraticRealPolePreempt is the early, guarded version of the
// same Bronstein Ch. 5 decomposition. It only preempts when the bounded quadratic
// has an explicit denominator pole away from the curve. That is the family where
// the generic algebraic path can hang or emit a non-verifying log part; branch-only
// denominators still flow to the cleaner existing arcsin/log handlers.
//
// Odd half-integer powers are the same function field spelled differently
// (g^((2k+1)/2) = g^k*sqrt(g)), but the scope test exprContainsSqrtCall does not see them. Like
// tryIntegrateRationalOfSqrtQuadraticWithWork, this route retries on the normalized spelling AFTER
// the unnormalized attempt: the Euler route it now precedes already does so, and without the retry
// 1/((1-x^2)^(3/2)*(1+x^2)) would reach the Euler chart while its explicit-sqrt sibling reaches this
// decomposition, breaking TestHalfIntegerRadicalPowerMatchesExplicitSqrtSpelling's invariant that the
// two spellings of one integrand get the same answer (Ferratica-yhg4).
func tryIntegrateSqrtQuadraticRealPolePreempt(expr ast.Expr, variable string) (string, bool) {
	if out, ok := tryIntegrateSqrtQuadraticRealPolePreemptOnce(expr, variable); ok {
		return out, true
	}
	if normalized, changed := normalizeOddHalfIntegerPowers(expr, variable); changed && normalized != nil {
		return tryIntegrateSqrtQuadraticRealPolePreemptOnce(normalized, variable)
	}
	return "", false
}

func tryIntegrateSqrtQuadraticRealPolePreemptOnce(expr ast.Expr, variable string) (string, bool) {
	rf, ext, a, b, c, ok := sqrtQuadraticGeneralData(expr, variable)
	if !ok {
		return "", false
	}
	mpMV, ok := ext.MinimalPoly.ToPolyMVOK()
	if !ok {
		return "", false
	}
	coeffs, _, ok := polyMVCoeffsByVar(mpMV, ext.Var)
	if !ok || len(coeffs) == 0 {
		return "", false
	}
	gPoly := coeffs[0].Neg()
	if !rationalizedDenominatorHasExplicitOffCurvePole(rf, ext.Var, gPoly, variable) {
		return "", false
	}
	return integrateSqrtQuadraticGeneralDecomposition(rf, ext, a, b, c, variable, expr)
}

func sqrtQuadraticGeneralData(expr ast.Expr, variable string) (*RationalFunc, *Extension, *big.Rat, *big.Rat, *big.Rat, bool) {
	rf, ext, a, b, c, ok := sqrtQuadraticGeneralDataAnySign(expr, variable)
	if !ok || a.Sign() >= 0 { // preempt scope: bounded radicand a<0
		return nil, nil, nil, nil, nil, false
	}
	return rf, ext, a, b, c, true
}

// sqrtQuadraticGeneralDataAnySign extracts the single-quadratic-radical field data for
// ANY nondegenerate leading sign. The early preempt routes keep the bounded a<0 scope
// via sqrtQuadraticGeneralData; the last-resort direct decomposition accepts both signs
// (the C2/C3 primitives carry log/arctanh forms for the unbounded case).
func sqrtQuadraticGeneralDataAnySign(expr ast.Expr, variable string) (*RationalFunc, *Extension, *big.Rat, *big.Rat, *big.Rat, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return nil, nil, nil, nil, nil, false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 1 {
		return nil, nil, nil, nil, nil, false
	}
	ext := builder.Field.Extensions[0]
	a, b, c, ok := sqrtQuadraticExtensionCoeffs(ext, variable)
	if !ok {
		return nil, nil, nil, nil, nil, false
	}
	return rf, ext, a, b, c, true
}

// SqrtQuadraticDecompositionHandles reports whether integrateSqrtQuadraticGeneralDecomposition
// integrates (fNum/fDen) dx on the curve minimalPoly(y) = y^2 - Q(x) = 0, with fNum and fDen
// polynomials in extVar over K(baseVar). The algebraic core's bridge asks this before handing
// back a genus-0 pullback (Ferratica-34ns/0p7r): when the decomposition answers, the core
// returns its prior outcome so this package's cascade still produces the decomposition's
// explicit real forms, exactly as it did before the core could integrate the curve.
func SqrtQuadraticDecompositionHandles(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string) bool {
	if fNum == nil || fDen == nil || minimalPoly == nil || baseVar == "" || extVar == "" {
		return false
	}
	num, err := PolyOverFieldToRationalFuncMultivariate(fNum)
	if err != nil || num == nil {
		return false
	}
	den, err := PolyOverFieldToRationalFuncMultivariate(fDen)
	if err != nil || den == nil || den.IsZero() {
		return false
	}
	ext := &Extension{Var: extVar, Type: ExtensionAlgebraic, MinimalPoly: minimalPoly}
	a, b, c, ok := sqrtQuadraticExtensionCoeffs(ext, baseVar)
	if !ok {
		return false
	}
	_, ok = integrateSqrtQuadraticGeneralDecomposition(num.Div(den).Simplify(), ext, a, b, c, baseVar, nil)
	return ok
}

// sqrtQuadraticExtensionCoeffs reads y^2 = a x^2 + b x + c (a != 0) off a single algebraic
// extension's minimal polynomial.
func sqrtQuadraticExtensionCoeffs(ext *Extension, variable string) (*big.Rat, *big.Rat, *big.Rat, bool) {
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return nil, nil, nil, false
	}
	mpMV, ok := ext.MinimalPoly.ToPolyMVOK()
	if !ok {
		return nil, nil, nil, false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
	if !ok || deg != 2 || len(coeffs) != 3 || coeffs[2] == nil || !coeffs[2].IsOne() {
		return nil, nil, nil, false
	}
	if coeffs[1] != nil && !coeffs[1].IsZero() {
		return nil, nil, nil, false
	}
	a, b, c, okq := quadraticRationalCoeffs(coeffs[0].Neg(), variable)
	if !okq || a == nil || a.Sign() == 0 { // degenerate (linear) radicand: handled elsewhere
		return nil, nil, nil, false
	}
	return a, b, c, true
}

// quadString renders a x² + b x + c in variable v.
func quadString(a, b, c *big.Rat, v string) string {
	return fmt.Sprintf("((%s)*%s^2 + (%s)*%s + (%s))", ratLit(a), v, ratLit(b), v, ratLit(c))
}

// sqrtQuadInverseSqrtIntegral returns ∫ 1/√(a x²+b x+c) dx (Step C2).
//
//	a>0: (1/√a)·log(2a x + b + 2√a·√Q)              [arcsinh/log form]
//	a<0, Δ>0: (1/√(−a))·arcsin((−2a x − b)/√Δ)
//	a<0, Δ<0: −(1/√(−a))·atan((2a x+b)/(2√(−a)√Q))
//
// The last identity is the formal negative-definite branch. It is an identity in
// the algebraic closure even though Q has no real points: differentiating its atan
// argument gives exactly 1/√Q. Absence of a real branch therefore does not imply
// non-elementarity.
func sqrtQuadInverseSqrtIntegral(a, b, c *big.Rat, v string) (string, bool) {
	if a.Sign() == 0 {
		return "", false // linear radicand: handled elsewhere
	}
	Q := quadString(a, b, c, v)
	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	if a.Sign() > 0 {
		// (1/√a) log(2a x + b + 2√a √Q)  (arcsinh form; standard antiderivative
		// convention — the log argument is positive on the radicand's domain for a>0)
		return fmt.Sprintf("(1/sqrt(%s))*log((%s)*%s + (%s) + 2*sqrt(%s)*sqrt(%s))",
			ratLit(a), ratLit(twoA), v, ratLit(b), ratLit(a), Q), true
	}
	// a < 0: use the real arcsin form when the conic has a real branch.
	disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)))
	negA := new(big.Rat).Neg(a)
	if disc.Sign() < 0 {
		// Put z=(2*a*x+b)/(2*sqrt(-a)*sqrt(Q)). Then
		// D(atan(z))=-sqrt(-a)/sqrt(Q), an exact identity in K(x,sqrt(Q)).
		return fmt.Sprintf("(-1/sqrt(%s))*atan(((%s)*%s + (%s))/(2*sqrt(%s)*sqrt(%s)))",
			ratLit(negA), ratLit(twoA), v, ratLit(b), ratLit(negA), Q), true
	}
	if disc.Sign() == 0 {
		return "", false // Q is a perfect square over the algebraic closure.
	}
	negTwoA := new(big.Rat).Neg(twoA)
	negB := new(big.Rat).Neg(b)
	// (1/√(−a)) arcsin((−2a x − b)/√disc)
	return fmt.Sprintf("(1/sqrt(%s))*arcsin(((%s)*%s + (%s))/sqrt(%s))",
		ratLit(negA), ratLit(negTwoA), v, ratLit(negB), ratLit(disc)), true
}

// sqrtQuadSimplePoleIntegral returns ∫ 1/((x−p)·√(a x²+b x+c)) dx (Step C3, simple
// pole, Q(p) ≠ 0). With Qp = Q(p), β = 2a·p + b:
//
//	Qp>0: −(1/√Qp)·log[ (2Qp + β(x−p) + 2√Qp·√Q)/(x−p) ]          [arctanh form]
//	Qp<0: (1/√(−Qp))·atan[ (β(x−p) + 2Qp)/(2√(−Qp)√Q) ]
func sqrtQuadSimplePoleIntegral(a, b, c, p *big.Rat, v string) (string, bool) {
	Q := quadString(a, b, c, v)
	// Qp = a p² + b p + c
	Qp := new(big.Rat).Add(
		new(big.Rat).Add(new(big.Rat).Mul(a, new(big.Rat).Mul(p, p)), new(big.Rat).Mul(b, p)), c)
	if Qp.Sign() == 0 {
		return "", false // on-curve pole (branch point): different (algebraic) primitive
	}
	beta := new(big.Rat).Add(new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(a, p)), b)
	twoQp := new(big.Rat).Mul(big.NewRat(2, 1), Qp)
	// (x − p) as a string
	xm := fmt.Sprintf("(%s - (%s))", v, ratLit(p))
	if Qp.Sign() > 0 {
		// −(1/√Qp) log( (2Qp + β(x−p) + 2√Qp √Q)/(x−p) )  (arctanh form; standard
		// antiderivative convention, matching the repo's log-of-signed-argument outputs)
		return fmt.Sprintf("(-1/sqrt(%s))*log(((%s) + (%s)*%s + 2*sqrt(%s)*sqrt(%s))/%s)",
			ratLit(Qp), ratLit(twoQp), ratLit(beta), xm, ratLit(Qp), Q, xm), true
	}
	// Qp < 0: use the real atan form when Δ>0. For Δ<0 the same
	// logarithmic differential is valid over the exact constant extension K(sqrt(Qp)).
	disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)))
	if disc.Sign() < 0 {
		return sqrtQuadAlgebraicSimplePoleIntegral(a, b, c, ratLit(p), v), true
	}
	if disc.Sign() == 0 {
		return "", false
	}
	negQp := new(big.Rat).Neg(Qp)
	// Let s=x-p, k²=-Qp, N=β*s+2Qp. In K(x,y), y²=Q,
	// N²+4k²Q=Δ*s² and βQ-NQ'/2=Δ*s/2. Consequently
	// D(atan(N/(2*k*y))/k)=1/(s*y), on either side of p.
	// The former principal-arcsin expression introduced sqrt(s²)=|s|
	// and reversed the derivative for s>0 (p left of the real interval).
	// This is the conjugate logarithmic differential of Trager Ch.5 §5.1
	// (Trager/images/Chapter 5/page_270.png, printed p.271), in real atan form.
	return fmt.Sprintf("(1/sqrt(%s))*atan(((%s)*%s + (%s))/(2*sqrt(%s)*sqrt(%s)))",
		ratLit(negQp), ratLit(beta), xm, ratLit(twoQp), ratLit(negQp), Q), true
}

// uMonomial returns x^d as a uPoly.
func uMonomial(d int) uPoly {
	if d < 0 {
		return uZero()
	}
	p := make(uPoly, d+1)
	for i := range p {
		p[i] = new(big.Rat)
	}
	p[d] = big.NewRat(1, 1)
	return p
}

// polyOverSqrtQuadIntegral computes ∫ E(x)/√Q dx = P(x)·√Q + κ·∫1/√Q, where
// Q = a x² + b x + c (a ≠ 0), via the reduction recurrence obtained from
// d/dx(xⁿ⁻¹√Q) = [2an·xⁿ + b(2n−1)·xⁿ⁻¹ + 2c(n−1)·xⁿ⁻²]/(2√Q):
//
//	∫xⁿ/√Q = (2xⁿ⁻¹√Q − b(2n−1)∫xⁿ⁻¹/√Q − 2c(n−1)∫xⁿ⁻²/√Q)/(2an).
//
// It returns P (a polynomial) and κ (rational); the caller adds P·√Q + κ·(∫1/√Q).
func polyOverSqrtQuadIntegral(E uPoly, a, b, c *big.Rat) (uPoly, *big.Rat) {
	if uIsZero(E) {
		return uZero(), new(big.Rat)
	}
	maxN := uDeg(E)
	Pk := make([]uPoly, maxN+1)
	Kk := make([]*big.Rat, maxN+1)
	Pk[0], Kk[0] = uZero(), big.NewRat(1, 1) // ∫1/√Q
	if maxN >= 1 {
		// ∫x/√Q = (1/a)√Q − (b/2a)∫1/√Q
		Pk[1] = uPoly{new(big.Rat).Inv(a)}
		Kk[1] = new(big.Rat).Neg(new(big.Rat).Quo(b, new(big.Rat).Mul(big.NewRat(2, 1), a)))
	}
	for k := 2; k <= maxN; k++ {
		twoank := new(big.Rat).Mul(big.NewRat(int64(2*k), 1), a)   // 2 a k
		b2n1 := new(big.Rat).Mul(b, big.NewRat(int64(2*k-1), 1))   // b(2k−1)
		c2n1 := new(big.Rat).Mul(big.NewRat(int64(2*(k-1)), 1), c) // 2c(k−1)
		// P_k = (2 x^{k-1} − b(2k−1) P_{k-1} − 2c(k−1) P_{k-2})/(2ak)
		num := uSub(uSub(uScale(uMonomial(k-1), big.NewRat(2, 1)), uScale(Pk[k-1], b2n1)), uScale(Pk[k-2], c2n1))
		Pk[k] = uScale(num, new(big.Rat).Inv(twoank))
		// K_k = (−b(2k−1) K_{k-1} − 2c(k−1) K_{k-2})/(2ak)
		knum := new(big.Rat).Sub(new(big.Rat).Neg(new(big.Rat).Mul(b2n1, Kk[k-1])), new(big.Rat).Mul(c2n1, Kk[k-2]))
		Kk[k] = new(big.Rat).Quo(knum, twoank)
	}
	P := uZero()
	kappa := new(big.Rat)
	for k := 0; k <= maxN; k++ {
		e := uAt(E, k)
		if e.Sign() == 0 {
			continue
		}
		P = uAdd(P, uScale(Pk[k], e))
		kappa.Add(kappa, new(big.Rat).Mul(e, Kk[k]))
	}
	return P, kappa
}

// uEval evaluates a uPoly at a rational point (Horner).
func uEval(p uPoly, x *big.Rat) *big.Rat {
	res := new(big.Rat)
	for i := uDeg(p); i >= 0; i-- {
		res.Mul(res, x)
		res.Add(res, uAt(p, i))
	}
	return res
}

func containsRat(s []*big.Rat, r *big.Rat) bool {
	for _, x := range s {
		if x.Cmp(r) == 0 {
			return true
		}
	}
	return false
}

// divisorMagnitudeCap bounds rational-root divisor enumeration. A denominator
// w = d0²−d1²·Q can carry a large constant/leading coefficient; the rational-root
// search is only sensible (and bounded) for modest magnitudes. Above this the caller
// declines — legitimate sqrt-quadratic poles are small rationals, so large
// coefficients mean no usable rational pole anyway.
var divisorMagnitudeCap = new(big.Int).Lsh(big.NewInt(1), 40) // 2^40 ≈ 1.1e12

// intDivisors returns the positive divisors of |n| via O(√n) trial division (and
// {1} for n=0). Returns ok=false when |n| exceeds divisorMagnitudeCap.
func intDivisors(n *big.Int) ([]*big.Int, bool) {
	a := new(big.Int).Abs(n)
	if a.Sign() == 0 {
		return []*big.Int{big.NewInt(1)}, true
	}
	if a.Cmp(divisorMagnitudeCap) > 0 {
		return nil, false
	}
	var out []*big.Int
	one := big.NewInt(1)
	i := big.NewInt(1)
	for new(big.Int).Mul(i, i).Cmp(a) <= 0 { // i*i <= a
		if new(big.Int).Mod(a, i).Sign() == 0 {
			out = append(out, new(big.Int).Set(i))
			if comp := new(big.Int).Quo(a, i); comp.Cmp(i) != 0 {
				out = append(out, comp)
			}
		}
		i.Add(i, one)
	}
	return out, true
}

// integrateSqrtQuadraticGeneralDecomposition integrates R(x,√Q), Q=ax²+bx+c, by the
// general Bronstein Ch. 5 decomposition (Steps A–D). For rational a,b,c it performs
// polynomial reduction, ramified Hermite reduction at powers of the branch polynomial
// Q, and partial fractions at rational or one irreducible-quadratic off-curve factor.
// More general repeated off-curve poles still decline cleanly. The result is verified
// numerically before being returned.
func integrateSqrtQuadraticGeneralDecomposition(rf *RationalFunc, ext *Extension, a, b, c *big.Rat, variable string, expr ast.Expr) (string, bool) {
	Q := uPoly{new(big.Rat).Set(c), new(big.Rat).Set(b), new(big.Rat).Set(a)} // c + b x + a x²
	qText := quadString(a, b, c, variable)

	// Step A: integrand = (h0 + h1·y)/w with y=√Q.
	n0, n1, ok1 := splitByExtVar(rf.Num, ext.Var, variable)
	d0, d1, ok2 := splitByExtVar(rf.Den, ext.Var, variable)
	if !ok1 || !ok2 {
		return "", false
	}
	h0 := uSub(uMul(n0, d0), uMul(uMul(n1, d1), Q))
	h1 := uSub(uMul(n1, d0), uMul(n0, d1))
	w := uSub(uMul(d0, d0), uMul(uMul(d1, d1), Q))
	if uIsZero(w) {
		return "", false
	}

	var terms []string

	// Step B: ∫R₀ dx = ∫(h0/w) dx is ordinary rational-function integration. It is
	// delegated to the in-package rational partial-fraction integrator (whose only
	// recursion is on a PURE RATIONAL proper remainder — it cannot re-enter the radical
	// machinery, so the last-resort path stays bounded). This lifts the former h0 = 0
	// restriction that declined R(x,√Q) with additive-constant denominators, e.g. the
	// RUBI Timofeev case ∫(4x−√(1−x²))/(5+√(1−x²)) dx, whose conjugate rationalization
	// leaves the rational part (20x+1−x²)/(24+x²) (Ferratica).
	if !uIsZero(h0) {
		toMap := func(p uPoly) map[int64]*big.Rat {
			m := make(map[int64]*big.Rat, len(p))
			for i, c := range p {
				if c != nil && c.Sign() != 0 {
					m[int64(i)] = new(big.Rat).Set(c)
				}
			}
			return m
		}
		var rendered string
		if ratAnti, okR := integrateRationalMapPreferLinearSplit(toMap(h0), toMap(w)); okR && strings.TrimSpace(ratAnti) != "" {
			if ratAST, rErrs := parser.Parse(ratAnti); len(rErrs) == 0 && ratAST != nil {
				rendered = strings.TrimSpace(formatExpr(substituteSymbolAST(ratAST, "v", ast.NewVariable(variable))))
			}
		}
		if rendered == "" {
			// Fallback (Ferratica-x8rb): integrateRationalMapPreferLinearSplit's
			// linear-split partial-fraction basis can fail and return an unparseable
			// "Σ_{z: P(z)=0} ..." root-sum (e.g. h0/w = x/(11x²+x−3), whose denominator is a
			// single irreducible quadratic). When every irreducible factor of w has degree
			// ≤ 2 the rational part still has an explicit radical closed form — try that
			// ONLY as a fallback, so every already-working output above is unchanged.
			if explicit, okE := explicitRationalIntegral(h0, w, variable); okE && strings.TrimSpace(explicit) != "" {
				rendered = strings.TrimSpace(explicit)
			}
		}
		if rendered == "" {
			return "", false
		}
		terms = append(terms, "("+rendered+")")
	}

	// Step C: ∫(h1/w)·y dx = ∫(h1·Q/w)/√Q dx. Reduce S=h1·Q/w to lowest terms first
	// (the conjugate rationalization in Step A squares the denominator).
	if !uIsZero(h1) {
		Snum := uMul(h1, Q)
		Sden := uClone(w)
		if g := uGCD(Snum, Sden); uDeg(g) >= 1 {
			Snum, _ = uDivMod(Snum, g)
			Sden, _ = uDivMod(Sden, g)
		}
		// reduceByGCD re-reduces Snum/Sden to lowest terms after a reduction step: the
		// numerator update can vanish at further places of the denominator.
		reduceByGCD := func() {
			if g := uGCD(Snum, Sden); uDeg(g) >= 1 {
				Snum, _ = uDivMod(Snum, g)
				Sden, _ = uDivMod(Sden, g)
			}
		}
		ramifiedTerms, reducedNum, reducedDen, ok := sqrtQuadRamifiedHermiteReduction(Snum, Sden, Q, variable)
		if !ok {
			// The whole-Q reduction needs D/Q^k coprime to Q. A reducible Q with a pole at ONE
			// branch factor ON TOP of a Q-power (D = L₁²·L₂ = Q·L₁) violates that, so strip the
			// branch factors one at a time first; afterwards D has no rational branch factor
			// left and the whole-Q reduction sees k = 0 (Ferratica-yhg4).
			preTerms, preNum, preDen, preOK := sqrtQuadBranchFactorHermiteReduction(Snum, Sden, Q, variable)
			if !preOK {
				return "", false
			}
			terms = append(terms, preTerms...)
			Snum, Sden = preNum, preDen
			reduceByGCD()
			ramifiedTerms, reducedNum, reducedDen, ok = sqrtQuadRamifiedHermiteReduction(Snum, Sden, Q, variable)
			if !ok {
				return "", false
			}
		}
		terms = append(terms, ramifiedTerms...)
		Snum, Sden = reducedNum, reducedDen

		// Pole at ONE rational branch factor L of a reducible Q (Trager App. A.2.2 Case 2,
		// printed p.291, Trager/images/Appendix/page_288.png): the whole-Q reduction above
		// strips only powers of Q, hermiteReduceCoprimeRepeatedPoles below requires
		// gcd(D,Q)=1, and sqrtQuadSimplePoleIntegral declines at Q(p)=0, so without this
		// step such a denominator declined the whole decomposition (Ferratica-yhg4).
		// Afterwards the denominator is coprime to every rational linear factor of Q, so the
		// C1/C2/C3 code below is unchanged.
		branchTerms, branchNum, branchDen, branchOK := sqrtQuadBranchFactorHermiteReduction(Snum, Sden, Q, variable)
		if !branchOK {
			return "", false
		}
		terms = append(terms, branchTerms...)
		Snum, Sden = branchNum, branchDen
		reduceByGCD()

		// Repeated OFF-CURVE poles (Ferratica-525l): sqrtQuadPolePartialFractionTerms
		// below needs a SQUAREFREE denominator. sqrtQuadRamifiedHermiteReduction only strips
		// powers of Q; it says nothing about the multiplicity of the coprime remainder Sden. Run
		// the coprime Hermite reduction (Trager §4.2 pp. 266-268, the decoupled eq. (11) case)
		// first when Sden is not squarefree, so every already-squarefree case below is
		// byte-for-byte unchanged.
		if uDeg(Sden) >= 1 && uDeg(uGCD(Sden, uDeriv(Sden))) > 0 {
			repeatedTerms, redNum, redDen, repOK := hermiteReduceCoprimeRepeatedPoles(Snum, Sden, Q)
			if !repOK {
				return "", false
			}
			for _, rt := range repeatedTerms {
				terms = append(terms, renderHermiteRepeatedPoleTerm(rt, qText, variable, true))
			}
			Snum, Sden = redNum, redDen
		}

		E, Nrem := uDivMod(Snum, Sden) // S = E + Nrem/Sden

		// C1/C2: ∫E/√Q = P(x)·√Q + κ·∫1/√Q (polynomial reduction + base integral).
		if !uIsZero(E) {
			P, kappa := polyOverSqrtQuadIntegral(E, a, b, c)
			if !uIsZero(P) {
				terms = append(terms, fmt.Sprintf("(%s)*sqrt(%s)", uToString(P, variable), qText))
			}
			if kappa.Sign() != 0 {
				base, ok := sqrtQuadInverseSqrtIntegral(a, b, c, variable)
				if !ok {
					return "", false
				}
				terms = append(terms, fmt.Sprintf("(%s)*(%s)", ratLit(kappa), base))
			}
		}

		// C3: ∫(Nrem/Sden)/√Q via partial fractions. Supported squarefree
		// denominators are split into rational linear factors and at most one
		// irreducible quadratic factor; all residues are computed against the original
		// denominator derivative Sden'. This is Bronstein's algebraic log-part step
		// specialized to the quadratic-radical genus-zero field; no numerical root
		// finding is used.
		if !uIsZero(Nrem) {
			poleTerms, ok := sqrtQuadPolePartialFractionTerms(Nrem, Sden, a, b, c, variable)
			if !ok {
				return "", false
			}
			terms = append(terms, poleTerms...)
		}
	}

	if len(terms) == 0 {
		return "0", true
	}
	answer := strings.Join(terms, " + ")

	// Soundness: verify d/dx(answer) = integrand numerically (the symbolic verifier is
	// unreliable on arcsin/log-with-nested-radical forms). Reconstruct the integrand as
	// (h0 + h1·√Q)/w so it is parseable independent of the internal extension variable.
	integrandStr := fmt.Sprintf("((%s) + (%s)*sqrt(%s))/(%s)",
		uToString(h0, variable), uToString(h1, variable), qText, uToString(w, variable))
	if !verifySqrtQuadraticPrimitiveNumeric(integrandStr, answer, variable) {
		return "", false
	}
	return answer, true
}

// sqrtQuadRamifiedHermiteReduction removes every power of the branch polynomial Q
// from the denominator of N/D in the differential (N/D) dx/y, y²=Q. Write
// D=W*Q^k with gcd(W,Q)=1 and first split exactly
//
//	N/(W Q^k) = B/Q^k + C/W.
//
// For j=k,...,1 choose A modulo Q from
//
//	-(j-1/2) A Q' = B (mod Q).
//
// Since Q is squarefree, Q' is invertible modulo Q, and
//
//	D(A/(Q^(j-1)y)) = (A'Q-(j-1/2)AQ')/(Q^j y)
//
// lowers the branch-pole exponent by one. This is the quadratic-field specialization
// of algebraic Hermite reduction; all inversions and divisibility checks are exact over
// Q. Source: Trager Appendix A, pp. 287-289 (Hermite reduction and coprimality
// conditions), together with y' = Q'/(2y).
func sqrtQuadRamifiedHermiteReduction(N, D, Q uPoly, variable string) ([]string, uPoly, uPoly, bool) {
	if uIsZero(D) || uDeg(Q) < 1 || uDeg(uGCD(Q, uDeriv(Q))) != 0 {
		return nil, nil, nil, false
	}

	W := uClone(D)
	k := 0
	for {
		quotient, remainder := uDivMod(W, Q)
		if !uIsZero(remainder) {
			break
		}
		W = quotient
		k++
	}
	if k == 0 {
		return nil, uClone(N), uClone(D), true
	}
	if uIsZero(W) {
		return nil, nil, nil, false
	}

	qPower := uPowExact(Q, k)
	invW, ok := uInverseModulo(W, qPower)
	if !ok {
		return nil, nil, nil, false
	}
	_, B := uDivMod(uMul(N, invW), qPower)
	Cnum := uSub(N, uMul(B, W))
	C, remainder := uDivMod(Cnum, qPower)
	if !uIsZero(remainder) {
		return nil, nil, nil, false
	}

	qPrime := uDeriv(Q)
	invQPrime, ok := uInverseModulo(qPrime, Q)
	if !ok {
		return nil, nil, nil, false
	}
	qText := uToString(Q, variable)
	if uDeg(Q) == 2 {
		qText = quadString(uAt(Q, 2), uAt(Q, 1), uAt(Q, 0), variable)
	}
	terms := make([]string, 0, k)
	for j := k; j >= 1; j-- {
		_, bModQ := uDivMod(B, Q)
		_, aModQ := uDivMod(uMul(bModQ, invQPrime), Q)
		A := uScale(aModQ, big.NewRat(-2, int64(2*j-1)))
		coefficient := big.NewRat(int64(2*j-1), 2)
		H := uSub(uMul(uDeriv(A), Q), uScale(uMul(A, qPrime), coefficient))
		nextNumerator := uSub(B, H)
		B, remainder = uDivMod(nextNumerator, Q)
		if !uIsZero(remainder) {
			return nil, nil, nil, false
		}
		if uIsZero(A) {
			continue
		}
		denominator := "sqrt(" + qText + ")"
		if j > 1 {
			denominator = fmt.Sprintf("(%s)^%d*%s", qText, j-1, denominator)
		}
		terms = append(terms, fmt.Sprintf("(%s)/(%s)", uToString(A, variable), denominator))
	}

	return terms, uAdd(uMul(B, W), C), W, true
}

// sqrtQuadBranchFactorHermiteReduction removes every pole at a RATIONAL LINEAR BRANCH
// FACTOR of Q from the differential (N/D) dx/y, y²=Q, one branch point at a time
// (Ferratica-yhg4).
//
// sqrtQuadRamifiedHermiteReduction strips powers of the WHOLE radicand Q, which is the
// right unit only when Q is irreducible over Q. When Q = c·L₁·L₂ splits, the places over
// the two branch points are distinct and a denominator can carry L₁^j (or L₂^j) alone;
// Trager's Case 2 treats exactly that: W = P_j is ONE squarefree factor of the radical
// polynomial, handled factor by factor.
//
// Source: Trager, Integration of Algebraic Functions, Appendix A.2.2 "Case 2:
// C/(W^k y) where W = P_j" (Raab-Singer, Fundamental Sources, printed p.291,
// Trager/images/Appendix/page_288.png; the setup y^n=P, P=d∏P_i^e_i, f=∏P_i,
// (f/y)'=g/y is on printed p.290, page_287.png). With h = f/W the page gives
//
//	(B f/(W^k y))' = (B g − k W' h)/(W^k y) + B' h/(W^(k−1) y),   [as printed]
//
// and requires B g − k W' h ≡ C (mod W), where g ≡ (1 − e_j/n) W' h (mod W), so the
// condition is B (1 − k − e_j/n) W' h ≡ C (mod W), solvable for every k because W'h is
// prime to W and e_j < n. (The page prints the first numerator as "Bg − kW'h"; its own
// next line, B(1 − k − e_j/n)W'h, and a direct differentiation of B f/(W^k y) both give
// B(g − kW'h). The mathematics is followed here, not the typeset parenthesization.)
//
// Specialization: n=2, P=Q a squarefree polynomial over Q with a rational root p,
// W = L = x − p (so W'=1), e_j=1, f=Q (so (f/y)' = (y)' = Q'/(2y), i.e. g=Q'/2, and
// g(p) = Q'(p)/2 = h(p)/2 because Q = L·h gives Q'(p) = h(p)), h = Q/L with h(p) ≠ 0
// because Q is squarefree. Write D = L^j·V with gcd(V,L)=1 and j maximal, and take the
// ansatz T = β·√Q/L^j = β·Q/(L^j·y) with β a CONSTANT (B is taken modulo W=L, a
// constant). Then
//
//	T' = β(Q'/2 − j h)/(L^j y),
//	(N/D)/y − T' = [N − β V (Q'/2 − j h)]/(L^j V y),
//
// and the bracket vanishes at p exactly when
//
//	β = N(p) / ((1/2 − j) · h(p) · V(p)),
//
// which is the page's B(1 − k − e_j/n) W'h ≡ C with n=2, e_j=1, k=j. The numerator is
// then replaced by (N − β V (Q'/2 − j h))/L, exactly divisible, and D by L^(j−1)·V;
// this is repeated until L ∤ D, then for the next rational root. The emitted term is
// β·√Q/L^j, accumulated as the exact algebraic part of the antiderivative.
//
// Worked check: Q=1−x², p=1, L=x−1, h=−(1+x), j=1, V=1, N=1 gives β = 1/((−1/2)(−2)) = 1,
// term √(1−x²)/(x−1), new numerator (1 − (−x + (1+x)))/L = 0; indeed
// d/dx[√(1−x²)/(x−1)] = 1/((1−x)√(1−x²)).
//
// Every operation is exact over big.Rat. An inexact division is a decline (ok=false),
// never a guess. Q has degree at most 2 here (rationalRootsOfLowDegree declines otherwise).
// If Q has no rational root there is nothing to do and the input is returned unchanged with
// ok=true; declining here is never a proof of anything.
// sqrtQuadSimplePoleIntegral keeps its own on-curve decline as defence in depth: after
// this reduction its input is coprime to every rational linear factor of Q.
func sqrtQuadBranchFactorHermiteReduction(N, D, Q uPoly, variable string) ([]string, uPoly, uPoly, bool) {
	if uIsZero(D) || uDeg(Q) < 1 || uDeg(uGCD(Q, uDeriv(Q))) != 0 {
		return nil, nil, nil, false
	}
	N, D = uClone(N), uClone(D)

	// The rational linear factors L = x − p of Q (distinct, because Q is squarefree), decided
	// exactly and WITHOUT findRationalRoot's divisorMagnitudeCap (see rationalRootsOfLowDegree).
	roots, rootsOK := rationalRootsOfLowDegree(Q)
	if !rootsOK {
		return nil, nil, nil, false
	}
	if len(roots) == 0 {
		return nil, N, D, true
	}

	qText := uToString(Q, variable)
	if uDeg(Q) == 2 {
		qText = quadString(uAt(Q, 2), uAt(Q, 1), uAt(Q, 0), variable)
	}
	halfQPrime := uScale(uDeriv(Q), big.NewRat(1, 2))

	var terms []string
	for _, p := range roots {
		L := uPoly{new(big.Rat).Neg(p), big.NewRat(1, 1)}
		h, remainder := uDivMod(Q, L)
		if !uIsZero(remainder) {
			return nil, nil, nil, false
		}
		hAtP := uEval(h, p)
		if hAtP.Sign() == 0 {
			return nil, nil, nil, false // Q squarefree makes this impossible: decline, do not guess
		}

		// D = L^j · V with gcd(V, L) = 1 and j maximal.
		V, j := uClone(D), 0
		for {
			quotient, remainder := uDivMod(V, L)
			if !uIsZero(remainder) {
				break
			}
			V = quotient
			j++
		}
		if j == 0 {
			continue
		}
		vAtP := uEval(V, p)
		if vAtP.Sign() == 0 {
			return nil, nil, nil, false // maximality of j makes this impossible: decline
		}

		xMinusP := fmt.Sprintf("(%s - (%s))", variable, ratLit(p))
		for e := j; e >= 1; e-- {
			// β = N(p) / ((1/2 − e) · h(p) · V(p))
			coefficient := new(big.Rat).Sub(big.NewRat(1, 2), big.NewRat(int64(e), 1))
			coefficient.Mul(coefficient, hAtP)
			coefficient.Mul(coefficient, vAtP)
			beta := new(big.Rat).Quo(uEval(N, p), coefficient)

			// N ← (N − β V (Q'/2 − e h)) / L, exact: the bracket vanishes at p by the choice of β.
			bracket := uSub(halfQPrime, uScale(h, big.NewRat(int64(e), 1)))
			next := uSub(N, uScale(uMul(V, bracket), beta))
			quotient, remainder := uDivMod(next, L)
			if !uIsZero(remainder) {
				return nil, nil, nil, false
			}
			N = quotient

			if beta.Sign() == 0 {
				continue
			}
			denominator := xMinusP
			if e > 1 {
				denominator = fmt.Sprintf("%s^%d", xMinusP, e)
			}
			terms = append(terms, fmt.Sprintf("(%s)*sqrt(%s)/%s", ratLit(beta), qText, denominator))
		}
		D = V
	}
	return terms, N, D, true
}

// rationalRootsOfLowDegree returns the rational roots of Q, smaller first, for deg Q <= 2, with
// ok=true. They are decided exactly and cap-free:
//
//	deg 1: -c0/c1.
//	deg 2: Δ = b² − 4ac. Δ < 0: no roots. Δ = 0: Q is not squarefree, ok=false (the caller already
//	       requires squarefree). Otherwise s = √Δ when Δ is the square of a rational (exact test on
//	       the lowest-terms numerator and denominator), and the roots are (−b ± s)/(2a); when Δ is
//	       not a rational square Q is irreducible over Q, there is no rational root, and the whole-Q
//	       ramified Hermite step owns it.
//
// Degree > 2 and constants return ok=false.
//
// WHY NOT findRationalRoot. That search clears denominators and enumerates the divisors of the cleared
// constant and leading coefficients, capped at divisorMagnitudeCap = 2^40. The cap is a legitimate
// guardrail for the arbitrary-degree pole denominators elsewhere in this file, but here Q has degree
// at most 2, where rational roots are a closed form. For Q = 1 − x²/M² with M > 2^20 the cleared
// constant term M² exceeds 2^40, findRationalRoot reports "no rational root", and a denominator
// carrying (x − M) was left unreduced so the whole decomposition declined: an incompleteness of
// exact big.Rat input caused by coefficient SIZE alone (review finding on PR #145,
// Ferratica-yhg4).
func rationalRootsOfLowDegree(Q uPoly) ([]*big.Rat, bool) {
	switch uDeg(Q) {
	case 1:
		root := new(big.Rat).Quo(uAt(Q, 0), uAt(Q, 1))
		return []*big.Rat{root.Neg(root)}, true
	case 2:
		a, b, c := uAt(Q, 2), uAt(Q, 1), uAt(Q, 0)
		disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)))
		switch disc.Sign() {
		case -1:
			return nil, true
		case 0:
			return nil, false
		}
		s := isPerfectSquareRat(disc)
		if s == nil {
			return nil, true
		}
		twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
		negB := new(big.Rat).Neg(b)
		r1 := new(big.Rat).Quo(new(big.Rat).Sub(negB, s), twoA)
		r2 := new(big.Rat).Quo(new(big.Rat).Add(negB, s), twoA)
		if r1.Cmp(r2) > 0 {
			r1, r2 = r2, r1
		}
		return []*big.Rat{r1, r2}, true
	}
	return nil, false
}

func uPowExact(base uPoly, exponent int) uPoly {
	if exponent < 0 {
		return uZero()
	}
	result := uOne()
	for i := 0; i < exponent; i++ {
		result = uMul(result, base)
	}
	return result
}

// uInverseModulo returns a^-1 mod modulus over Q[x], when gcd(a,modulus) is a
// nonzero constant. The final multiplication check is part of the certificate: a
// malformed Euclidean result can never be consumed as a Hermite inverse.
func uInverseModulo(a, modulus uPoly) (uPoly, bool) {
	if uIsZero(a) || uDeg(modulus) < 1 {
		return nil, false
	}
	r0, r1 := uClone(modulus), uClone(a)
	t0, t1 := uZero(), uOne()
	for !uIsZero(r1) {
		quotient, remainder := uDivMod(r0, r1)
		r0, r1 = r1, remainder
		t0, t1 = t1, uSub(t0, uMul(quotient, t1))
	}
	if uDeg(r0) != 0 || uAt(r0, 0).Sign() == 0 {
		return nil, false
	}
	inverse := uScale(t0, new(big.Rat).Inv(uAt(r0, 0)))
	_, inverse = uDivMod(inverse, modulus)
	_, check := uDivMod(uMul(a, inverse), modulus)
	if !uEqual(check, uOne()) {
		return nil, false
	}
	return inverse, true
}

// uYunSquarefreeDecomposition returns the squarefree factors D_1, D_2, ... of D
// (D = lc·D_1·D_2²·D_3³·…) via Yun's algorithm, ported to uPoly from the
// PolyOverField version in squarefree.go (same recurrence, same index convention:
// factors[i] carries multiplicity i; factors[0] is an unused placeholder so the
// slice can be indexed directly by multiplicity). A returned factors[i] with
// degree ≤ 0 means no factor of that multiplicity is present.
func uYunSquarefreeDecomposition(D uPoly) ([]uPoly, bool) {
	D = uTrim(D)
	if uDeg(D) < 1 {
		return nil, false
	}
	Dprime := uDeriv(D)
	Sbar := uGCD(D, Dprime)
	if uDeg(Sbar) < 0 {
		return nil, false
	}
	Sstar, r1 := uDivMod(D, Sbar)
	if !uIsZero(r1) {
		return nil, false
	}
	Y, r2 := uDivMod(Dprime, Sbar)
	if !uIsZero(r2) {
		return nil, false
	}
	factors := []uPoly{uOne()} // factors[0]: unused placeholder (content)
	for {
		Z := uSub(Y, uDeriv(Sstar))
		if uIsZero(Z) {
			break
		}
		Ak := uGCD(Sstar, Z)
		if uDeg(Ak) < 0 {
			return nil, false
		}
		factors = append(factors, Ak)
		var rem uPoly
		Sstar, rem = uDivMod(Sstar, Ak)
		if !uIsZero(rem) {
			return nil, false
		}
		Y, rem = uDivMod(Z, Ak)
		if !uIsZero(rem) {
			return nil, false
		}
	}
	if uDeg(Sstar) >= 1 {
		factors = append(factors, Sstar)
	}
	return factors, true
}

// hermiteRepeatedPoleTerm is one emitted Hermite-reduction term G = B·y/V^K (or
// B/V^K when the caller passes Q=uOne(), see hermiteReduceCoprimeRepeatedPoles).
// Rendering (with or without the sqrt(Q) factor) is the caller's responsibility.
type hermiteRepeatedPoleTerm struct {
	B uPoly
	V uPoly
	K int
}

// hermiteReduceCoprimeRepeatedPoles removes every repeated (multiplicity ≥ 2)
// factor from D in the differential (N/D) dx/y, y²=Q, under the precondition
// gcd(D,Q)=1. It is called in Step C right after sqrtQuadRamifiedHermiteReduction,
// which guarantees that precondition by construction: that step strips every power
// of Q from the denominator, so what remains is coprime to Q by definition
// (Ferratica-525l).
//
// Source: Trager, Integration of Algebraic Functions, §4.2 pp. 266-268 (the
// decoupled case of eq. (11): once E=Q is removed from the denominator, the
// off-curve poles reduce by ordinary rational Hermite reduction carried through
// the y-differential), together with y' = Q'/(2y).
//
// For a squarefree-decomposition factor V=D_m of maximal multiplicity m≥2 with
// k=m-1 and W=D/V^m (so gcd(V,W)=gcd(V,V')=gcd(V,Q)=1), the ansatz G=B·y/V^k with
// deg B < deg V gives (quotient rule + y'=Q'/(2y), y²=Q):
//
//	D(G) = (B'·Q·V − k·B·V'·Q + B·Q'·V/2) / (V^(k+1)·y).
//
// Choosing B ≡ −N·(k·W·V'·Q)^(−1) (mod V) makes
//
//	R = N − W·(B'·Q·V − k·B·V'·Q + B·Q'·V/2)
//
// exactly divisible by V; the reduced pair is (N,D) := (R/V, V^k·W), which has one
// fewer power of V. Repeating (recomputing the squarefree decomposition each time,
// since another factor may now be the largest multiplicity) until D is squarefree
// gives the returned terms plus the final coprime, squarefree-denominator (N,D).
//
// Passing Q=uOne() makes Q'=0 and this is BYTE-FOR-BYTE the classical
// rational-function Hermite reduction (ansatz B/V^k, D(B/V^k)=(B'V−kBV')/V^(k+1));
// used directly by explicitRationalIntegral (Ferratica-x8rb).
func hermiteReduceCoprimeRepeatedPoles(N, D, Q uPoly) (terms []hermiteRepeatedPoleTerm, Nout, Dout uPoly, ok bool) {
	if uDeg(D) < 1 || uIsZero(Q) {
		return nil, nil, nil, false
	}
	if uDeg(Q) >= 1 && uDeg(uGCD(D, Q)) != 0 {
		return nil, nil, nil, false // precondition violated: D not coprime to Q
	}
	N, D = uClone(N), uClone(D)
	for {
		if uDeg(D) < 1 {
			break // D collapsed to a nonzero constant (e.g. N reduced to 0 and the gcd
			// step absorbed all of D): vacuously squarefree, nothing left to reduce.
		}
		factors, sfOK := uYunSquarefreeDecomposition(D)
		if !sfOK {
			return nil, nil, nil, false
		}
		m := -1
		for i := len(factors) - 1; i >= 2; i-- {
			if uDeg(factors[i]) >= 1 {
				m = i
				break
			}
		}
		if m < 0 {
			break // D is squarefree: done
		}
		V := factors[m]
		k := m - 1
		W, rem := uDivMod(D, uPowExact(V, m))
		if !uIsZero(rem) {
			return nil, nil, nil, false
		}
		Vprime := uDeriv(V)
		if uDeg(uGCD(V, W)) != 0 || uDeg(uGCD(V, Vprime)) != 0 {
			return nil, nil, nil, false
		}
		if uDeg(Q) >= 1 && uDeg(uGCD(V, Q)) != 0 {
			return nil, nil, nil, false
		}

		denomPoly := uScale(uMul(uMul(W, Vprime), Q), big.NewRat(int64(k), 1))
		invDenom, invOK := uInverseModulo(denomPoly, V)
		if !invOK {
			return nil, nil, nil, false
		}
		_, B := uDivMod(uMul(uScale(N, big.NewRat(-1, 1)), invDenom), V)

		Qprime := uDeriv(Q)
		bracket := uSub(
			uAdd(uMul(uMul(uDeriv(B), Q), V), uScale(uMul(uMul(B, Qprime), V), big.NewRat(1, 2))),
			uScale(uMul(uMul(B, Vprime), Q), big.NewRat(int64(k), 1)),
		)
		Rfull := uSub(N, uMul(W, bracket))
		R, remainder := uDivMod(Rfull, V)
		if !uIsZero(remainder) {
			return nil, nil, nil, false // B failed to make R divisible by V: decline rather than emit an unverified term
		}

		if !uIsZero(B) {
			terms = append(terms, hermiteRepeatedPoleTerm{B: B, V: uClone(V), K: k})
		}

		N, D = R, uMul(uPowExact(V, k), W)
		if g := uGCD(N, D); uDeg(g) >= 1 {
			var gr uPoly
			if N, gr = uDivMod(N, g); !uIsZero(gr) {
				return nil, nil, nil, false
			}
			if D, gr = uDivMod(D, g); !uIsZero(gr) {
				return nil, nil, nil, false
			}
		}
	}
	return terms, N, D, true
}

// renderHermiteRepeatedPoleTerm renders one hermiteRepeatedPoleTerm as "(B)/(V)^K"
// (includeSqrtQ=false, the classical rational-Hermite case) or "(B)*sqrt(qText)/(V)^K"
// (includeSqrtQ=true, the y-carrying conic case), omitting the "^1" when K=1.
func renderHermiteRepeatedPoleTerm(term hermiteRepeatedPoleTerm, qText, variable string, includeSqrtQ bool) string {
	vText := uToString(term.V, variable)
	denomText := "(" + vText + ")"
	if term.K != 1 {
		denomText = fmt.Sprintf("(%s)^%d", vText, term.K)
	}
	if includeSqrtQ {
		return fmt.Sprintf("(%s)*sqrt(%s)/%s", uToString(term.B, variable), qText, denomText)
	}
	return fmt.Sprintf("(%s)/%s", uToString(term.B, variable), denomText)
}

func sqrtQuadPolePartialFractionTerms(N, W uPoly, a, b, c *big.Rat, variable string) ([]string, bool) {
	if uIsZero(N) || uDeg(W) < 1 {
		return nil, false
	}
	if evenTerms, ok := sqrtQuadEvenQuadraticPoleTerms(N, W, a, b, c, variable); ok {
		return evenTerms, true
	}
	roots, quad, ok := factorSquarefreeIntoRationalLinearAndQuadratic(W)
	if !ok {
		return nil, false
	}
	wDeriv := uDeriv(W)
	out := make([]string, 0, len(roots)+2)
	for _, p := range roots {
		Wp := uEval(wDeriv, p)
		if Wp.Sign() == 0 {
			return nil, false
		}
		A := new(big.Rat).Quo(uEval(N, p), Wp) // residue N(p)/W'(p)
		if A.Sign() == 0 {
			continue
		}
		pole, ok := sqrtQuadSimplePoleIntegral(a, b, c, p, variable)
		if !ok {
			return nil, false
		}
		out = append(out, fmt.Sprintf("(%s)*(%s)", ratLit(A), pole))
	}
	if uDeg(quad) == 2 {
		algTerms, ok := sqrtQuadIrreducibleQuadraticPoleTerms(N, quad, wDeriv, a, b, c, variable)
		if !ok {
			return nil, false
		}
		out = append(out, algTerms...)
	}
	if len(out) == 0 {
		return []string{"0"}, true
	}
	return out, true
}

// sqrtQuadEvenQuadraticPoleTerms integrates
//
//	(n0+n1*x) dx / ((d+e*x^2)*sqrt(c+a*x^2))
//
// exactly. This is the even-quadratic specialization of the off-curve logarithmic
// part on the conic y^2=c+a*x^2. Put delta=a*d-e*c. For the constant numerator,
// s^2=-d*delta gives
//
//	D(atan(s*x/(d*y))/s) = 1/((d+e*x^2)*y).
//
// For the linear numerator, dy=a*x*dx/y and
// d+e*x^2=(e*y^2+delta)/a, so with t^2=-e*delta,
//
//	D(-atanh(e*y/t)/t) = x/((d+e*x^2)*y).
//
// These identities avoid splitting W over a quadratic constant extension. They are
// exact over the same algebraic closure as the conjugate-log representation, but
// retain a compact real form whenever the signs permit one.
func sqrtQuadEvenQuadraticPoleTerms(N, W uPoly, a, b, c *big.Rat, variable string) ([]string, bool) {
	if uDeg(N) > 1 || uDeg(W) != 2 || b.Sign() != 0 || uAt(W, 1).Sign() != 0 {
		return nil, false
	}
	d, e := uAt(W, 0), uAt(W, 2)
	if d.Sign() == 0 || e.Sign() == 0 {
		return nil, false
	}
	delta := new(big.Rat).Sub(new(big.Rat).Mul(a, d), new(big.Rat).Mul(e, c))
	if delta.Sign() == 0 {
		// W is proportional to Q and belongs to the ramified Hermite step instead.
		return nil, false
	}

	qText := quadString(a, b, c, variable)
	out := make([]string, 0, 2)
	if n0 := uAt(N, 0); n0.Sign() != 0 {
		sSquared := new(big.Rat).Neg(new(big.Rat).Mul(d, delta))
		if sSquared.Sign() > 0 {
			s := sqrtRatExprString(sSquared)
			out = append(out, fmt.Sprintf("((%s)/(%s))*atan(((%s)*%s)/((%s)*sqrt(%s)))",
				ratLit(n0), s, s, variable, ratLit(d), qText))
		} else {
			r := sqrtRatExprString(new(big.Rat).Neg(sSquared))
			out = append(out, fmt.Sprintf("((%s)/(%s))*atanh(((%s)*%s)/((%s)*sqrt(%s)))",
				ratLit(n0), r, r, variable, ratLit(d), qText))
		}
	}
	if n1 := uAt(N, 1); n1.Sign() != 0 {
		tSquared := new(big.Rat).Neg(new(big.Rat).Mul(e, delta))
		if tSquared.Sign() > 0 {
			t := sqrtRatExprString(tSquared)
			out = append(out, fmt.Sprintf("(-(%s)/(%s))*atanh(((%s)*sqrt(%s))/(%s))",
				ratLit(n1), t, ratLit(e), qText, t))
		} else {
			r := sqrtRatExprString(new(big.Rat).Neg(tSquared))
			out = append(out, fmt.Sprintf("((%s)/(%s))*atan(((%s)*sqrt(%s))/(%s))",
				ratLit(n1), r, ratLit(e), qText, r))
		}
	}
	if len(out) == 0 {
		return []string{"0"}, true
	}
	return out, true
}

func factorSquarefreeIntoRationalLinearAndQuadratic(W uPoly) ([]*big.Rat, uPoly, bool) {
	W = uTrim(W)
	if uDeg(W) < 1 {
		return nil, nil, false
	}
	if g := uGCD(W, uDeriv(W)); uDeg(g) > 0 {
		return nil, nil, false
	}
	cur := uClone(W)
	var roots []*big.Rat
	for uDeg(cur) >= 1 {
		root, ok := findRationalRoot(cur)
		if !ok {
			break
		}
		if containsRat(roots, root) {
			return nil, nil, false
		}
		roots = append(roots, root)
		q, rem := uDivMod(cur, uPoly{new(big.Rat).Neg(root), big.NewRat(1, 1)})
		if !uIsZero(rem) {
			return nil, nil, false
		}
		cur = uTrim(q)
	}
	switch uDeg(cur) {
	case 0:
		return roots, nil, true
	case 2:
		w0, w1, w2 := uAt(cur, 0), uAt(cur, 1), uAt(cur, 2)
		disc := new(big.Rat).Sub(new(big.Rat).Mul(w1, w1), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(w2, w0)))
		if disc.Sign() == 0 || isPerfectSquareRat(disc) != nil {
			return nil, nil, false
		}
		return roots, cur, true
	default:
		return nil, nil, false
	}
}

func findRationalRoot(w uPoly) (*big.Rat, bool) {
	d := uDeg(w)
	if d < 1 {
		return nil, false
	}
	if uAt(w, 0).Sign() == 0 {
		return new(big.Rat), true
	}
	// Clear denominators to integer coefficients.
	lcm := big.NewInt(1)
	for i := 0; i <= d; i++ {
		lcm = lcmBigInt(lcm, uAt(w, i).Denom())
	}
	W := make([]*big.Int, d+1)
	for i := 0; i <= d; i++ {
		ci := new(big.Rat).Mul(uAt(w, i), new(big.Rat).SetInt(lcm))
		W[i] = new(big.Int).Set(ci.Num())
	}
	c0 := new(big.Rat).SetInt(W[0])
	lead := new(big.Rat).SetInt(W[d])
	ps, okp := intDivisors(c0.Num())
	qs, okq := intDivisors(lead.Num())
	if !okp || !okq {
		return nil, false
	}
	for _, pp := range ps {
		for _, qq := range qs {
			for _, sign := range []int64{1, -1} {
				cand := new(big.Rat).SetFrac(new(big.Int).Mul(big.NewInt(sign), pp), qq)
				if uEval(w, cand).Sign() == 0 {
					return cand, true
				}
			}
		}
	}
	return nil, false
}

// sqrtQuadIrreducibleQuadraticPoleTerms handles the residual C3 term
//
//	N(x)/(W(x) sqrt(Q(x)))
//
// when W is a distinct irreducible quadratic factor over Q. It factors
// W = lc*(x-p1)*(x-p2) over Q(sqrt(discriminant(W))) and applies the same exact
// simple-pole primitive used for rational poles. The residue denominator is the
// supplied derivative of the original squarefree denominator, not necessarily W':
//
//	∫ dx/((x-p)sqrt(Q)) =
//	-1/sqrt(Q(p)) log((2Q(p)+(2ap+b)(x-p)+2sqrt(Q(p))sqrt(Q))/(x-p)).
//
// Summing residues N(p)/W'(p) over both conjugate roots is the exact partial
// fraction decomposition over the algebraic closure. The displayed form can be
// complex-log valued, but the conjugate sum differentiates back to the real
// integrand on the chosen branch.
func sqrtQuadIrreducibleQuadraticPoleTerms(N, W, Wderiv uPoly, a, b, c *big.Rat, variable string) ([]string, bool) {
	if uDeg(W) != 2 || uDeg(Wderiv) < 0 || uIsZero(N) {
		return nil, false
	}
	w0, w1, w2 := uAt(W, 0), uAt(W, 1), uAt(W, 2)
	if w2.Sign() == 0 {
		return nil, false
	}
	disc := new(big.Rat).Sub(new(big.Rat).Mul(w1, w1), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(w2, w0)))
	if disc.Sign() == 0 {
		return nil, false
	}
	// If the discriminant is a rational square, distinctRationalLinearRoots should
	// have handled the split case. Decline here rather than duplicating that path.
	if isPerfectSquareRat(disc) != nil {
		return nil, false
	}

	rootDisc := "sqrt(" + ratLit(disc) + ")"
	negW1 := ratLit(new(big.Rat).Neg(w1))
	den := "(2*(" + ratLit(w2) + "))"
	roots := []string{
		"((" + negW1 + " + " + rootDisc + ")/" + den + ")",
		"((" + negW1 + " - " + rootDisc + ")/" + den + ")",
	}

	out := make([]string, 0, 2)
	for _, p := range roots {
		wp := "(" + uEvalAtExprString(Wderiv, p) + ")"
		residue := "((" + uEvalAtExprString(N, p) + ")/(" + wp + "))"
		pole := sqrtQuadAlgebraicSimplePoleIntegral(a, b, c, p, variable)
		out = append(out, "("+residue+")*("+pole+")")
	}
	return out, true
}

func sqrtQuadAlgebraicSimplePoleIntegral(a, b, c *big.Rat, pExpr, variable string) string {
	Q := quadString(a, b, c, variable)
	Qp := quadEvalAtExprString(a, b, c, pExpr)
	beta := "(2*(" + ratLit(a) + ")*(" + pExpr + ") + (" + ratLit(b) + "))"
	xm := "(" + variable + " - (" + pExpr + "))"
	arg := "((2*(" + Qp + ") + (" + beta + ")*(" + xm + ") + 2*sqrt(" + Qp + ")*sqrt(" + Q + "))/(" + xm + "))"
	return "(-1/sqrt(" + Qp + "))*log(" + arg + ")"
}

func quadEvalAtExprString(a, b, c *big.Rat, xExpr string) string {
	return "((" + ratLit(a) + ")*(" + xExpr + ")^2 + (" + ratLit(b) + ")*(" + xExpr + ") + (" + ratLit(c) + "))"
}

// factorSquarefreeSmallDegreeIrreducibles factors a SQUAREFREE univariate w completely
// into irreducible factors over Q via the package's general factorer, FactorUnivariateQ
// (Ferratica-x8rb). It returns ok=false when any irreducible factor has degree
// ≥ 3 — the explicit rational integrator below only has closed forms (log/atan) for
// linear and quadratic irreducibles; a genuine cubic-or-higher irreducible factor needs
// a root sum, which is exactly the unparseable shape this code path exists to avoid, so
// it declines rather than approximate.
func factorSquarefreeSmallDegreeIrreducibles(w uPoly) ([]uPoly, bool) {
	w = uTrim(w)
	if uDeg(w) < 1 {
		return nil, false
	}
	pf := buildPolyOverFieldFromRatCoeffs([]*big.Rat(w), "z")
	irreducibles, err := FactorUnivariateQ(pf)
	if err != nil {
		return nil, false
	}
	out := make([]uPoly, 0, len(irreducibles))
	for _, f := range irreducibles {
		fc, cerr := polyOverFieldCoeffsAscendingRat(f)
		if cerr != nil {
			return nil, false
		}
		fp := uTrim(uPoly(fc))
		switch {
		case uDeg(fp) <= 0:
			continue // constant/content factor: contributes no pole
		case uDeg(fp) > 2:
			return nil, false
		default:
			out = append(out, fp)
		}
	}
	if len(out) == 0 {
		return nil, false
	}
	return out, true
}

// explicitRationalIntegral integrates N/D exactly, in radicals, when every
// irreducible factor of D over Q has degree ≤ 2 (Ferratica-x8rb). It is the
// Step-B fallback for when integrateRationalMapPreferLinearSplit's linear-split
// partial-fraction basis fails and falls back to an unparseable
// "Σ_{z: P(z)=0} ..." root-sum: whenever D's irreducible factors are all degree
// ≤ 2, the log part still has an explicit closed form and never needs a root sum.
//
// Method: polynomial division for the polynomial part; hermiteReduceCoprimeRepeatedPoles
// with Q=uOne() (the classical rational Hermite reduction — see that function's doc)
// removes repeated poles; the squarefree remainder is split into partial fractions over
// its irreducible factors F_i via N_i = N·(D/F_i)^(−1) mod F_i, certified by
// Σ N_i·(D/F_i) == N; each linear F_i contributes a log, each irreducible quadratic F_i
// contributes a log + atan/log pair (real quadratic formula, since disc(F_i) is never a
// rational square for an irreducible quadratic).
func explicitRationalIntegral(N, D uPoly, variable string) (string, bool) {
	N, D = uTrim(N), uTrim(D)
	if uDeg(D) < 1 {
		return "", false
	}

	var terms []string

	polyPart, properN := uDivMod(N, D)
	if !uIsZero(polyPart) {
		for i := uDeg(polyPart); i >= 0; i-- {
			ci := uAt(polyPart, i)
			if ci.Sign() == 0 {
				continue
			}
			coeff := new(big.Rat).Quo(ci, big.NewRat(int64(i+1), 1))
			if i == 0 {
				terms = append(terms, fmt.Sprintf("(%s)*%s", ratLit(coeff), variable))
			} else {
				terms = append(terms, fmt.Sprintf("(%s)*%s^%d", ratLit(coeff), variable, i+1))
			}
		}
	}
	if uIsZero(properN) {
		if len(terms) == 0 {
			return "0", true
		}
		return strings.Join(terms, " + "), true
	}

	repeatedTerms, N2, D2, hermOK := hermiteReduceCoprimeRepeatedPoles(properN, D, uOne())
	if !hermOK {
		return "", false
	}
	for _, rt := range repeatedTerms {
		terms = append(terms, renderHermiteRepeatedPoleTerm(rt, "", variable, false))
	}
	if uIsZero(N2) {
		if len(terms) == 0 {
			return "0", true
		}
		return strings.Join(terms, " + "), true
	}
	if uDeg(D2) < 1 {
		return "", false // nonzero remainder numerator with no denominator: should not happen
	}

	irreducibles, factOK := factorSquarefreeSmallDegreeIrreducibles(D2)
	if !factOK {
		return "", false
	}

	certificate := uZero()
	for _, F := range irreducibles {
		cofactor, rem := uDivMod(D2, F)
		if !uIsZero(rem) {
			return "", false
		}
		invCofactor, invOK := uInverseModulo(cofactor, F)
		if !invOK {
			return "", false
		}
		_, Ni := uDivMod(uMul(N2, invCofactor), F)
		certificate = uAdd(certificate, uMul(Ni, cofactor))

		switch uDeg(F) {
		case 1:
			p := uAt(F, 1)
			c := uAt(Ni, 0)
			if c.Sign() == 0 {
				continue
			}
			coeff := new(big.Rat).Quo(c, p)
			terms = append(terms, fmt.Sprintf("(%s)*log(%s)", ratLit(coeff), uToString(F, variable)))
		case 2:
			A, B, C := uAt(F, 2), uAt(F, 1), uAt(F, 0)
			alpha, beta := uAt(Ni, 1), uAt(Ni, 0)
			disc := new(big.Rat).Sub(new(big.Rat).Mul(B, B), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(A, C)))
			if disc.Sign() == 0 {
				return "", false // F irreducible over Q => disc != 0 (a rational double root contradicts irreducibility)
			}
			fText := uToString(F, variable)
			twoA := new(big.Rat).Mul(big.NewRat(2, 1), A)
			if logCoeff := new(big.Rat).Quo(alpha, twoA); logCoeff.Sign() != 0 {
				terms = append(terms, fmt.Sprintf("(%s)*log(%s)", ratLit(logCoeff), fText))
			}
			atanCoeff := new(big.Rat).Sub(beta, new(big.Rat).Quo(new(big.Rat).Mul(alpha, B), twoA))
			if atanCoeff.Sign() != 0 {
				linArg := fmt.Sprintf("((%s)*%s + (%s))", ratLit(twoA), variable, ratLit(B)) // 2Ax+B
				if disc.Sign() < 0 {
					s := sqrtRatExprString(new(big.Rat).Neg(disc)) // sqrt(-Δ)
					terms = append(terms, fmt.Sprintf("((%s)*2/(%s))*atan((%s)/(%s))",
						ratLit(atanCoeff), s, linArg, s))
				} else {
					s := sqrtRatExprString(disc) // sqrt(Δ)
					terms = append(terms, fmt.Sprintf("((%s)/(%s))*log(((%s) - (%s))/((%s) + (%s)))",
						ratLit(atanCoeff), s, linArg, s, linArg, s))
				}
			}
		default:
			return "", false // guarded by factorSquarefreeSmallDegreeIrreducibles; defensive
		}
	}
	if !uEqual(certificate, N2) {
		return "", false // partial-fraction certificate failed: decline rather than emit an unverified split
	}

	if len(terms) == 0 {
		return "0", true
	}
	return strings.Join(terms, " + "), true
}

func uEvalAtExprString(p uPoly, xExpr string) string {
	d := uDeg(p)
	if d < 0 {
		return "0"
	}
	terms := make([]string, 0, d+1)
	for i := d; i >= 0; i-- {
		ci := uAt(p, i)
		if ci.Sign() == 0 {
			continue
		}
		switch i {
		case 0:
			terms = append(terms, "("+ratLit(ci)+")")
		case 1:
			terms = append(terms, "("+ratLit(ci)+")*("+xExpr+")")
		default:
			terms = append(terms, "("+ratLit(ci)+")*("+xExpr+")^"+fmt.Sprintf("%d", i))
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}

func verifySqrtQuadraticPrimitiveNumeric(integrand, answer, variable string) bool {
	if verifyAntiderivativeNumeric(integrand, answer, variable, nil) {
		return true
	}
	integrandAST, e1 := parser.Parse(integrand)
	answerAST, e2 := parser.Parse(answer)
	if len(e1) > 0 || len(e2) > 0 || integrandAST == nil || answerAST == nil {
		return false
	}
	if variable != "x" {
		// The complex finite-difference evaluator uses x as its coordinate. This
		// quadratic-field route has rational coefficients only, so exact alpha-renaming
		// cannot capture a parameter or alter the differential identity.
		integrandAST = substituteSymbolAST(integrandAST, variable, ast.NewVariable("x"))
		answerAST = substituteSymbolAST(answerAST, variable, ast.NewVariable("x"))
	}
	return radicalSumComplexFDVerifies(answerAST, integrandAST)
}
