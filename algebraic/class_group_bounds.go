// algebraic/class_group_bounds.go
//
// Class group order bounds and good reduction checking for termination guarantees.
//
// The Jacobian J(C) of a curve C over ℚ has a finite torsion subgroup.
// For integration, we need bounds on the torsion order to guarantee
// termination of principal divisor tests.
//
// Key results used:
//   - Hasse-Weil interval: for C/F_q of genus g, #J(C)(F_q) satisfies
//     (√q - 1)^(2g) ≤ #J(C)(F_q) ≤ (√q + 1)^(2g). This is a two-sided bound on a single
//     prime's group order, NOT something that can be combined across primes by GCD: a GCD
//     of per-prime UPPER bounds is not a bound on anything (the removed `weilBoundEstimate`
//     did exactly this and returned 1 for y^2 = x^5-x, a genus-2 curve with rational
//     (Z/2)^3 torsion -- Ferratica-bgvg).
//   - Good reduction: if C has good reduction at p, the prime-to-p torsion injects into
//     J(F_p), so the prime-to-p part of a torsion order is exactly preserved by reduction
//     (Trager, Integration of Algebraic Functions, Ch.6 §6.2 Thm 6.4/Cor 6.5). Only that part:
//     two good primes of different characteristic are needed to recover the FULL order.
//   - Exact class numbers: h = #Pic^0(C/F_q) = L(1), the L-polynomial of C/F_q evaluated at
//     1 (Stichtenoth, Algebraic Function Fields and Codes, Thm 5.1.15/Cor 5.1.16-5.1.17).
//     hyperellipticJacobianOrderModP (jacobian_fp.go) computes this EXACTLY, not as an
//     estimate, by reconstructing the L-polynomial from point counts over F_p, ..., F_{p^g}.
//
// Torsion bounds for genus >= 2 (torsionOrderMultipleFromReductions) combine EXACT #J(F_p)
// values at >= 2 distinct good odd primes via Trager's two-prime rule -- never a gcd of
// Hasse-Weil upper bounds.
//
// Reference: Trager, Integration of Algebraic Functions, Ch.6 §6.2; Stichtenoth, Algebraic
// Function Fields and Codes, Ch.5 §5.1; Silverman, Arithmetic of Elliptic Curves (genus 1).

package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math"
	"math/big"
)

// ReducedDivisorOrder stores the order of a reduced divisor class modulo a good
// reduction prime p.
//
// Schultz §4.2: if D has finite order n over the original function field and p
// is a good reduction prime, then ord(D mod p) = l implies n = l * p^a for some
// a >= 0. Combining data from distinct good primes allows incompatibility proofs.
type ReducedDivisorOrder struct {
	Prime int64
	Order int64
}

// TorsionCompatibilityResult summarizes reconciliation of reduced orders.
type TorsionCompatibilityResult struct {
	Compatible     bool
	CandidateOrder *big.Int
	Reason         string
}

// ClassGroupBound computes a bound on the torsion order in Pic^0(C).
// This is used for termination guarantees in principal divisor tests.
//
// For genus-0 curves: bound is 1 (trivial class group).
// For genus-1 curves (elliptic): uses Mazur's theorem (bound of 12).
// For genus >= 2: the value is a PROVEN multiple of the order of every torsion class in
// Pic^0(C)(ℚ) -- not an estimate or a heuristic. It comes from combining the EXACT class
// number #J(F_p) = L(1) (Stichtenoth Thm 5.1.15/Cor 5.1.16-5.1.17) at >= 2 distinct good odd
// primes via Trager's two-prime reduction rule (Ch.6 §6.2 Thm 6.4/Cor 6.5): every prime r
// differs in characteristic from at least one of two distinct good primes, and the r-part of
// the torsion order injects into that prime's exact residue group order. There is no
// heuristic fallback: if the curve model is not quadratic (hyperelliptic), or fewer than 2
// good odd primes among {3,...,23} give a computable exact order, ClassGroupBound returns an
// error rather than a made-up bound (see torsionOrderMultipleFromReductions).
//
// Returns the bound and whether the computation succeeded.
func ClassGroupBound(basis *IntegralBasis) (int, error) {
	if basis == nil || basis.Extension == nil {
		return 0, fmt.Errorf("ClassGroupBound: nil basis or extension")
	}

	g := Genus(basis)

	// Genus 0: Pic^0(C) is trivial
	if g == 0 {
		return 1, nil
	}

	// Genus 1 (elliptic curve): Mazur's theorem gives explicit bounds
	// Torsion subgroup of E(ℚ) is one of:
	// Z/nZ for n ∈ {1,...,10,12}
	// Z/2Z × Z/2nZ for n ∈ {1,2,3,4}
	// Maximum order element is 12
	if g == 1 {
		return 12, nil
	}

	// Higher genus: a PROVEN multiple of every torsion order, via Trager's two-prime
	// reduction rule combined with exact class numbers. No heuristic fallback.
	return torsionOrderMultipleFromReductions(basis, g)
}

// torsionOrderMultipleFromReductions computes a proven multiple of the order of every
// torsion class in Pic^0(C)(ℚ) for a genus-g (g >= 2) hyperelliptic curve y^2 = f(x), by
// Trager's two-prime reduction rule (Integration of Algebraic Functions, Ch.6 §6.2 Thm
// 6.4/Cor 6.5):
//
// For r != p_i, the r-part of a torsion class's order injects into J(F_{p_i}) under
// reduction at the good prime p_i, so v_r(order) <= v_r(#J(F_{p_i})). Given >= 2 distinct
// good odd primes p_1, ..., p_m, every rational prime r differs from at least one p_i, so
//
//	N = prod_r r^(e_r),  e_r = min over i with p_i != r of v_r(#J(F_{p_i}))
//
// is a multiple of the order of every torsion class in Pic^0(C)(ℚ). #J(F_{p_i}) is computed
// EXACTLY (not estimated) by hyperellipticJacobianOrderModP, per Stichtenoth Thm
// 5.1.15/Cor 5.1.16-5.1.17.
//
// Returns an error (never a fabricated bound) if: the model is not quadratic (y^2 = f(x));
// f is unavailable or has non-rational-constant coefficients; the radicand degree is
// inconsistent with genus (i.e. not the smooth hyperelliptic model, e.g. f not squarefree
// over ℚ); fewer than 2 of the candidate primes {3,5,7,11,13,17,19,23} give a computable
// exact #J(F_p); or the combined multiple N does not fit in an int.
func torsionOrderMultipleFromReductions(basis *IntegralBasis, genus int) (int, error) {
	if basis == nil || basis.Extension == nil {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: nil basis or extension")
	}
	ext := basis.Extension
	minPoly := ext.MinimalPoly
	if minPoly == nil {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: extension has no minimal polynomial")
	}
	if minPoly.Degree() != 2 {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: only quadratic (hyperelliptic y^2 = f(x)) extensions are supported, got degree %d", minPoly.Degree())
	}

	// The class group is an invariant of the FUNCTION FIELD, so a model with a y-linear term is
	// read through its completed square Y^2 = b^2 - 4ac (quadraticRadicandPolynomial; the old
	// extractor read -c alone and computed the Jacobian of a different curve -- Ferratica-
	// atoj, blocker B2 of round 4). The candidate primes are odd, so Y = 2ay + b is an isomorphism
	// of the reductions as well.
	f, _ := quadraticRadicandPolynomial(minPoly, ext.BaseVar)
	if f == nil {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: could not extract a radicand f with Y^2 = f(x)")
	}
	fPolyMV, ok := f.ToPolyMVOK()
	if !ok || !polyMVIsRationalUnivariate(fPolyMV, ext.BaseVar) {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: radicand f has non-rational-constant coefficients")
	}

	degF := fPolyMV.Degree()
	if fPolyMV.IsZero() || degF <= 1 || (degF-1)/2 != genus {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: radicand degree %d is inconsistent with genus %d (not the smooth hyperelliptic model, e.g. f not squarefree)", degF, genus)
	}

	candidatePrimes := []int64{3, 5, 7, 11, 13, 17, 19, 23}
	type goodReduction struct {
		p int64
		h int64
	}
	var good []goodReduction
	for _, p := range candidatePrimes {
		h, hOk := hyperellipticJacobianOrderModP(fPolyMV, ext.BaseVar, genus, p)
		if !hOk || h == nil || !h.IsInt64() {
			continue
		}
		good = append(good, goodReduction{p: p, h: h.Int64()})
	}
	if len(good) < 2 {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: fewer than 2 good primes with a computable exact #J(F_p) among %v (found %d)", candidatePrimes, len(good))
	}

	// Trager's two-prime rule: N = prod_r r^(e_r), e_r = min over i with p_i != r of
	// v_r(#J(F_{p_i})).
	factorsByReduction := make([]map[int64]int64, len(good))
	allPrimes := map[int64]struct{}{}
	for i, red := range good {
		factorsByReduction[i] = factorInt64(red.h)
		for q := range factorsByReduction[i] {
			allPrimes[q] = struct{}{}
		}
	}

	N := big.NewInt(1)
	for r := range allPrimes {
		minE := int64(-1)
		for i, red := range good {
			if red.p == r {
				continue
			}
			v := factorsByReduction[i][r] // 0 if r does not divide h at this prime
			if minE < 0 || v < minE {
				minE = v
			}
		}
		if minE > 0 {
			N.Mul(N, new(big.Int).Exp(big.NewInt(r), big.NewInt(minE), nil))
		}
	}

	if !N.IsInt64() {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: combined torsion multiple %s does not fit in int", N.String())
	}
	n64 := N.Int64()
	if n64 > math.MaxInt || n64 < math.MinInt {
		return 0, fmt.Errorf("torsionOrderMultipleFromReductions: combined torsion multiple %s does not fit in int", N.String())
	}
	return int(n64), nil
}

// polyMVIsRationalUnivariate reports whether mv is a univariate polynomial in xVar (or a
// bare constant) all of whose coefficients are plain rational numbers -- no other
// variables. This is exactly the shape integerCoeffsModP requires; checking it once up
// front lets torsionOrderMultipleFromReductions fail with a specific, clear error before
// trying any prime, rather than a generic "fewer than 2 good primes" for a curve that was
// never of the right shape to begin with (e.g. a parametric family y^2 = f(x, t)).
func polyMVIsRationalUnivariate(mv *polynomial.PolyMV, xVar string) bool {
	if mv == nil {
		return false
	}
	if mv.Var == "" {
		return true // constant (including the canonical zero) is a bare rational
	}
	if mv.Var != xVar {
		return false
	}
	for t := mv.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.Var != "" || t.Coeff.Const == nil {
			return false
		}
	}
	return true
}

// HasGoodReduction checks if the curve has good reduction at prime p.
// Good reduction means the discriminant is not divisible by p.
//
// For hyperelliptic curves y² = f(x), good reduction at p means:
// 1. The leading coefficient of f is non-zero mod p
// 2. The discriminant of f is non-zero mod p (no repeated roots mod p)
func HasGoodReduction(basis *IntegralBasis, p int64) (bool, error) {
	if basis == nil || basis.Extension == nil {
		return false, fmt.Errorf("HasGoodReduction: nil basis")
	}

	ext := basis.Extension
	minPoly := ext.MinimalPoly

	if minPoly == nil {
		return false, fmt.Errorf("HasGoodReduction: no minimal polynomial")
	}

	// For hyperelliptic y² - f(x) = 0, we need disc(f) != 0 mod p.
	// If a discriminant polynomial was precomputed, validate it directly first.
	if basis.Discriminant != nil {
		ok, err := polyOverFieldNonZeroModPrime(basis.Discriminant, p)
		if err == nil {
			if !ok {
				return false, nil
			}
			// Keep checking below to validate the defining model as well.
		}
	}

	// Fallback/secondary check: compute discriminant of the x-polynomial f
	// from y² - f(x) = 0 and test non-vanishing mod p.
	if minPoly.Degree() == 2 {
		// The completed square Y^2 = b^2 - 4ac for a model with a y-linear term (blocker B2 of
		// round 4: the old extractor read -c alone, the discriminant of a different curve). Y = 2ay
		// + b is an isomorphism of the reductions only where 2 is invertible: at p = 2 a completed
		// square proves nothing, so good reduction there is not claimed.
		fCoeffs, completed := quadraticRadicandPolynomial(minPoly, ext.BaseVar)
		if completed && p == 2 {
			return false, nil
		}
		if fCoeffs != nil {
			disc, err := computePolynomialDiscriminant(fCoeffs, ext.BaseVar)
			if err != nil {
				return false, err
			}

			if disc != nil {
				discConst := rationalFuncToConstRat(disc)
				if discConst != nil {
					pBig := big.NewInt(p)
					rem := new(big.Int).Mod(discConst.Num(), pBig)
					return rem.Sign() != 0, nil
				}

				discPOF, convErr := polynomial.PolyMVToPolyOverFieldByVar(disc.Num, ext.BaseVar)
				if convErr == nil && discPOF != nil && !discPOF.IsZero() {
					return checkContentNotDivisibleByP(discPOF, p), nil
				}
			}
		}
	}

	// Conservative: assume bad reduction if we can't determine
	return false, nil
}

// quadraticMinPolyCoeffs reads a quadratic minimal polynomial a y^2 + b y + c as its three
// coefficients (rational functions of x; b and c may be zero). ok = false when the polynomial is
// not of degree 2 or a coefficient is missing.
func quadraticMinPolyCoeffs(minPoly *polynomial.PolyOverField) (a, b, c *polynomial.RationalFunc, ok bool) {
	if minPoly == nil || minPoly.Degree() != 2 {
		return nil, nil, nil, false
	}
	zero := polynomial.NewRationalConst(new(big.Rat))
	b, c = zero, zero
	if minPoly.Const != nil && !minPoly.Const.IsZero() {
		c = minPoly.Const
	}
	for t := minPoly.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		switch t.Exp {
		case 2:
			a = t.Coeff
		case 1:
			b = t.Coeff
		case 0:
			c = t.Coeff
		default:
			return nil, nil, nil, false
		}
	}
	if a == nil || a.IsZero() {
		return nil, nil, nil, false
	}
	return a, b, c, true
}

// quadraticHasYLinearTerm reports whether the quadratic minimal polynomial has a nonzero
// y-linear coefficient, i.e. is NOT of the form a y^2 + c.
func quadraticHasYLinearTerm(minPoly *polynomial.PolyOverField) bool {
	_, b, _, ok := quadraticMinPolyCoeffs(minPoly)
	return ok && !b.IsZero()
}

// quadraticRadicandRF returns a radicand R in Q(x) with Q(x, y) = Q(x, Y), Y^2 = R (Y and y
// related by a Q(x)-linear change of variable), for any quadratic a y^2 + b y + c:
//
//   - no y-linear term: R = -c/a and Y = y (the curve y^2 = R itself);
//   - otherwise (completing the square, valid in characteristic 0): Y = 2 a y + b and
//     R = b^2 - 4 a c, the discriminant of the quadratic in y.
//
// The genus, the class group and every other invariant of the FUNCTION FIELD can be read off
// Y^2 = R. The coordinates of the original model cannot: a place or L(D) computed for y^2 = R is
// a statement about Y, not y, when completed = true (Ferratica-atoj, blocker B2 of round 4:
// reading -c as the radicand of y^2 + x^2 y - x = 0 solved the genus-0 curve y^2 = x instead of the
// genus-1 curve Y^2 = x^4 + 4x).
func quadraticRadicandRF(minPoly *polynomial.PolyOverField) (R *polynomial.RationalFunc, completed bool, ok bool) {
	a, b, c, okC := quadraticMinPolyCoeffs(minPoly)
	if !okC {
		return nil, false, false
	}
	if b.IsZero() {
		return c.Neg().Div(a), false, true
	}
	four := polynomial.NewRationalConst(big.NewRat(4, 1))
	return b.Mul(b).Sub(four.Mul(a).Mul(c)), true, true
}

// quadraticRadicandPolynomial is quadraticRadicandRF as a polynomial over Q in baseVar, or nil
// when R has a non-constant denominator or a coefficient outside Q.
func quadraticRadicandPolynomial(minPoly *polynomial.PolyOverField, baseVar string) (f *polynomial.PolyOverField, completed bool) {
	R, completed, ok := quadraticRadicandRF(minPoly)
	if !ok || R == nil {
		return nil, false
	}
	R = R.Simplify()
	if R.Den == nil || !R.Den.IsConstant() || R.Den.Const == nil || R.Den.Const.Sign() == 0 {
		return nil, false
	}
	numPoly, err := polynomial.PolyMVToPolyOverFieldByVar(R.Num, baseVar)
	if err != nil || numPoly == nil {
		return nil, false
	}
	invDen := new(big.Rat).Inv(new(big.Rat).Set(R.Den.Const))
	return numPoly.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(invDen))), completed
}

// extractQuadraticMinPolyCoeffs extracts f from a y^2 - a f(x) = 0, i.e. f = -c/a for the model
// a y^2 + c, and returns nil for any other shape -- in particular for a model with a y-linear
// term, whose y does NOT satisfy y^2 = f for any f (Ferratica-atoj, blocker B2 of round 4).
// The old version read only the constant coefficient (and ignored a): on y^2 + x^2 y - x = 0 it
// returned f = x, and the hyperelliptic solver computed L(D) on the genus-0 curve y^2 = x while
// reporting it as exact for the genus-1 curve. Callers that need only an invariant of the function
// field use quadraticRadicandPolynomial (completing the square) instead.
func extractQuadraticMinPolyCoeffs(minPoly *polynomial.PolyOverField, baseVar string) *polynomial.PolyOverField {
	if quadraticHasYLinearTerm(minPoly) {
		return nil
	}
	f, completed := quadraticRadicandPolynomial(minPoly, baseVar)
	if completed {
		return nil
	}
	return f
}

func polyOverFieldNonZeroModPrime(p *polynomial.PolyOverField, prime int64) (bool, error) {
	if p == nil || p.IsZero() {
		return false, nil
	}
	if prime <= 1 {
		return false, fmt.Errorf("polyOverFieldNonZeroModPrime: invalid prime")
	}
	reduced := reducePolyModInt(p, big.NewInt(prime))
	if reduced == nil || reduced.IsZero() {
		return false, nil
	}
	return true, nil
}

// computePolynomialDiscriminant computes the discriminant of a univariate polynomial.
// For f(x) = a_n x^n + ... + a_0, disc(f) = a_n^{2n-2} ∏_{i<j} (r_i - r_j)²
// where r_i are the roots.
//
// Computed via resultant: disc(f) = (-1)^{n(n-1)/2} / a_n · Res(f, f')
func computePolynomialDiscriminant(f *polynomial.PolyOverField, variable string) (*polynomial.RationalFunc, error) {
	if f == nil || f.IsZero() {
		return nil, fmt.Errorf("computePolynomialDiscriminant: nil or zero polynomial")
	}

	deg := f.Degree()
	if deg <= 1 {
		// Linear or constant: discriminant is 1 (no repeated roots possible)
		return polynomial.NewRationalOne(), nil
	}

	// Compute f'
	fPrime, err := f.Differentiate()
	if err != nil {
		return nil, err
	}

	// Compute Res(f, f')
	res, err := polynomial.Resultant(f, fPrime)
	if err != nil {
		return nil, err
	}

	// Discriminant = (-1)^{n(n-1)/2} · Res(f, f') / a_n
	sign := 1
	if (deg*(deg-1)/2)%2 == 1 {
		sign = -1
	}

	lc := f.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, fmt.Errorf("computePolynomialDiscriminant: zero leading coefficient")
	}

	// Convert result to RationalFunc
	resRat := polynomial.NewRationalFunc(res.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	disc := resRat.Div(lc)

	if sign == -1 {
		disc = disc.Neg()
	}

	return disc, nil
}

// exponentialBound returns a heuristic bound based on genus.
// This is a fallback when Weil bound computation fails.
// For genus g, returns 2^(2g+2) which is generous but finite.
func exponentialBound(g int) int {
	if g <= 0 {
		return 1
	}
	// 2^(2g+2)
	return 1 << (2*g + 2)
}

// intPow computes a^b for small integers.
func intPow(a int64, b int) int64 {
	result := int64(1)
	for i := 0; i < b; i++ {
		result *= a
	}
	return result
}

// intSqrt computes floor(sqrt(n)).
func intSqrt(n int64) int64 {
	if n < 0 {
		return 0
	}
	if n == 0 {
		return 0
	}

	x := n
	for {
		y := (x + n/x) / 2
		if y >= x {
			return x
		}
		x = y
	}
}

// gcdIntLocal computes GCD of two positive integers.
// (named differently to avoid conflict with riemann_roch.go)
func gcdIntLocal(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// ReconcileReducedOrders computes the Schultz §4.2 compatibility condition for
// reduced divisor orders at good primes.
//
// For each reduction i at prime p_i with order l_i, a torsion order n must
// satisfy n = l_i * p_i^{a_i}. If no such n exists, D is provably non-torsion.
//
// The returned CandidateOrder is the minimal compatible candidate derived from
// p-adic valuation constraints across all reductions.
func ReconcileReducedOrders(reductions []ReducedDivisorOrder) (*TorsionCompatibilityResult, error) {
	if len(reductions) < 2 {
		return nil, fmt.Errorf("ReconcileReducedOrders: need at least 2 reductions")
	}

	// Collapse duplicate-prime evidence and reject conflicting claims for the
	// same reduction characteristic.
	byPrime := make(map[int64]int64, len(reductions))
	unique := make([]ReducedDivisorOrder, 0, len(reductions))
	for _, r := range reductions {
		if prev, exists := byPrime[r.Prime]; exists {
			if prev != r.Order {
				return &TorsionCompatibilityResult{
					Compatible: false,
					Reason:     fmt.Sprintf("conflicting reduced orders for prime %d", r.Prime),
				}, nil
			}
			continue
		}
		byPrime[r.Prime] = r.Order
		unique = append(unique, r)
	}
	reductions = unique
	if len(reductions) < 2 {
		return nil, fmt.Errorf("ReconcileReducedOrders: need at least 2 distinct reduction primes")
	}

	for i, r := range reductions {
		if r.Prime <= 1 {
			return nil, fmt.Errorf("ReconcileReducedOrders: invalid prime at index %d", i)
		}
		if r.Order <= 0 {
			return nil, fmt.Errorf("ReconcileReducedOrders: invalid order at index %d", i)
		}
	}

	// Collect all relevant rational primes: all reduction primes and all prime
	// divisors of reduced orders.
	allPrimes := map[int64]struct{}{}
	for _, r := range reductions {
		allPrimes[r.Prime] = struct{}{}
		for q := range factorInt64(absInt64(r.Order)) {
			allPrimes[q] = struct{}{}
		}
	}

	valuations := map[int64]int64{}
	for q := range allPrimes {
		// Lower bound from reductions at q itself: v_q(n) >= v_q(l_i) if p_i = q.
		lower := int64(0)
		// Exact constraints from all reductions at p_i != q: v_q(n) = v_q(l_i).
		haveExact := false
		exact := int64(0)
		for _, r := range reductions {
			v := valuationOf(r.Order, q)
			if r.Prime == q {
				if v > lower {
					lower = v
				}
				continue
			}
			if !haveExact {
				haveExact = true
				exact = v
				continue
			}
			if exact != v {
				return &TorsionCompatibilityResult{
					Compatible: false,
					Reason:     fmt.Sprintf("incompatible valuations at prime %d: exact constraints disagree", q),
				}, nil
			}
		}

		if haveExact {
			if exact < lower {
				return &TorsionCompatibilityResult{
					Compatible: false,
					Reason:     fmt.Sprintf("incompatible valuations at prime %d: lower bound exceeds exact constraint", q),
				}, nil
			}
			valuations[q] = exact
		} else {
			valuations[q] = lower
		}
	}

	// Build minimal candidate order n = Π q^{v_q}.
	candidate := big.NewInt(1)
	for q, v := range valuations {
		if v <= 0 {
			continue
		}
		qBig := big.NewInt(q)
		pow := new(big.Int).Exp(qBig, big.NewInt(v), nil)
		candidate.Mul(candidate, pow)
	}

	// Final direct verification: candidate must satisfy n/l_i = p_i^{a_i}.
	for _, r := range reductions {
		if !candidate.IsInt64() {
			// Keep the result mathematically valid for large candidates while
			// still confirming symbolic compatibility.
			continue
		}
		n := candidate.Int64()
		if n%r.Order != 0 {
			return &TorsionCompatibilityResult{
				Compatible: false,
				Reason:     fmt.Sprintf("candidate does not divide by reduced order at prime %d", r.Prime),
			}, nil
		}
		ratio := n / r.Order
		for ratio > 1 && ratio%r.Prime == 0 {
			ratio /= r.Prime
		}
		if ratio != 1 {
			return &TorsionCompatibilityResult{
				Compatible: false,
				Reason:     fmt.Sprintf("candidate/reduced-order at prime %d has forbidden factors", r.Prime),
			}, nil
		}
	}

	return &TorsionCompatibilityResult{
		Compatible:     true,
		CandidateOrder: candidate,
		Reason:         "compatible reduced-order system",
	}, nil
}

// DecideTorsionFromReducedOrders applies Schultz §4.2 to a divisor class:
//  1. Reconcile reduced orders from distinct good primes.
//  2. If incompatible, conclude non-torsion immediately.
//  3. If compatible, verify the candidate by checking n*[D] = 0.
//
// torsion = false with a nil error is a VERDICT (non-torsion): incompatible reductions, or a
// candidate multiple DECIDED nonzero by DivisorClass.IsZero. Every case that cannot be verified
// -- no candidate, a candidate too large to multiply, a failed multiplication, an UNDECIDED zero
// test (an unnormalized class, or IsPrincipal's own undecided answers) -- is an ERROR, never
// torsion = false (Ferratica-atoj): principalDivisorGeneratorExact turns a nil-error
// false into a NonElementaryLogPartError.
func DecideTorsionFromReducedOrders(dc *DivisorClass, basis *IntegralBasis, reductions []ReducedDivisorOrder) (bool, *big.Int, error) {
	if dc == nil || basis == nil {
		return false, nil, fmt.Errorf("DecideTorsionFromReducedOrders: nil divisor class or basis")
	}
	res, err := ReconcileReducedOrders(reductions)
	if err != nil {
		return false, nil, err
	}
	if res == nil {
		return false, nil, fmt.Errorf("DecideTorsionFromReducedOrders: undecided: no reconciliation result")
	}
	if !res.Compatible {
		return false, nil, nil
	}
	if res.CandidateOrder == nil || !res.CandidateOrder.IsInt64() || res.CandidateOrder.Sign() <= 0 {
		return false, res.CandidateOrder, fmt.Errorf("DecideTorsionFromReducedOrders: undecided: candidate order %v cannot be verified", res.CandidateOrder)
	}
	n := int(res.CandidateOrder.Int64())
	if n <= 0 {
		return false, res.CandidateOrder, fmt.Errorf("DecideTorsionFromReducedOrders: undecided: candidate order %v cannot be verified", res.CandidateOrder)
	}

	multiple, err := multiplyDivisorClass(dc, n, basis)
	if err != nil {
		return false, res.CandidateOrder, err
	}
	if multiple == nil {
		return false, res.CandidateOrder, fmt.Errorf("DecideTorsionFromReducedOrders: undecided: the multiple %d[D] could not be formed", n)
	}
	isZero, err := multiple.IsZero(basis)
	if err != nil {
		return false, res.CandidateOrder, err
	}
	return isZero, res.CandidateOrder, nil
}

func multiplyDivisorClass(dc *DivisorClass, n int, basis *IntegralBasis) (*DivisorClass, error) {
	if dc == nil {
		return nil, nil
	}
	if n < 0 {
		return multiplyDivisorClass(dc.Neg(), -n, basis)
	}
	if n == 0 {
		zero := &DivisorClass{
			Representative: NewDivisor(dc.Extension),
			Extension:      dc.Extension,
		}
		return zero, nil
	}
	result, err := multiplyDivisorClass(dc, n/2, basis)
	if err != nil {
		return nil, err
	}
	if result == nil {
		return nil, fmt.Errorf("multiplyDivisorClass: nil intermediate")
	}
	doubled := result.Add(result, basis)
	if doubled == nil {
		return nil, fmt.Errorf("multiplyDivisorClass: doubling failed")
	}
	if n%2 == 0 {
		return doubled, nil
	}
	withOne := doubled.Add(dc, basis)
	if withOne == nil {
		return nil, fmt.Errorf("multiplyDivisorClass: add-one failed")
	}
	return withOne, nil
}

func absInt64(n int64) int64 {
	if n < 0 {
		return -n
	}
	return n
}

func factorInt64(n int64) map[int64]int64 {
	factors := make(map[int64]int64)
	if n <= 1 {
		return factors
	}
	for n%2 == 0 {
		factors[2]++
		n /= 2
	}
	for p := int64(3); p*p <= n; p += 2 {
		for n%p == 0 {
			factors[p]++
			n /= p
		}
	}
	if n > 1 {
		factors[n]++
	}
	return factors
}

func valuationOf(n int64, prime int64) int64 {
	if prime <= 1 || n == 0 {
		return 0
	}
	v := int64(0)
	n = absInt64(n)
	for n > 0 && n%prime == 0 {
		v++
		n /= prime
	}
	return v
}

// OrderWithBound computes the order of a divisor class with automatic bound.
// Uses ClassGroupBound to determine the search limit, providing
// termination guarantees based on good reduction theory.
func OrderWithBound(dc *DivisorClass, basis *IntegralBasis) (int, error) {
	if dc == nil {
		return 1, nil
	}

	// Get a proven bound on torsion order. Since ClassGroupBound no longer has a heuristic
	// fallback, an error here means no proven bound is available for this curve, and
	// falling back to an arbitrary default (the old behavior) would silently give up the
	// termination guarantee the bound exists for -- propagate the error instead.
	bound, err := ClassGroupBound(basis)
	if err != nil {
		return 0, err
	}

	// Search up to the bound
	return dc.Order(basis, bound)
}

// IsFiniteOrder checks if a divisor class has finite order in Pic^0(C).
// Based on the class group bound, this determines if we should keep searching
// or conclude that the class has infinite order.
func IsFiniteOrder(dc *DivisorClass, basis *IntegralBasis) (bool, int, error) {
	if dc == nil {
		return true, 1, nil
	}

	order, err := OrderWithBound(dc, basis)
	if err != nil {
		return false, 0, err
	}

	// order == 0 means "every multiple up to the bound was decided nonzero". That is a proof of
	// infinite order only when the bound is a PROVEN bound for the curve at hand, and
	// ClassGroupBound reads the genus from Genus(basis), which is not certified (a non-squarefree
	// radicand overcounts, and before round 4 a y-linear quadratic was read off its constant term:
	// X_1(13), genus 2, came out genus 1 and got Mazur's 12 for a class of order 19). Its genus-1
	// bound is Mazur's, which also needs a rational point and a class over Q. order == 0 is
	// therefore UNDECIDED here (Ferratica-atoj, B5 of round 4); a caller that needs the
	// verdict must establish those hypotheses itself, as principalDivisorGeneratorWithOrder does.
	if order == 0 {
		return false, 0, fmt.Errorf("IsFiniteOrder: undecided: no multiple n <= the class-group bound is principal, and the bound is not certified for this curve")
	}
	return true, order, nil
}

// TorsionUpperBound returns a quick upper bound on the torsion order
// based solely on the genus, without checking good reduction.
// This is faster but less tight than ClassGroupBound.
func TorsionUpperBound(basis *IntegralBasis) int {
	if basis == nil {
		return 100
	}

	g := Genus(basis)

	switch g {
	case 0:
		return 1
	case 1:
		return 12 // Mazur's theorem
	case 2:
		return 64 // Heuristic for genus 2
	default:
		return exponentialBound(g)
	}
}

// PrincipalDivisorTestWithBound attempts to find a generator for D
// with guaranteed termination based on class group bounds.
//
// Returns (f, true, nil) if D = (f), (nil, false, nil) if D is not principal,
// or (nil, false, err) if an error occurred.
func PrincipalDivisorTestWithBound(D *Divisor, basis *IntegralBasis) (*AlgebraicFunction, bool, error) {
	if D == nil || basis == nil {
		return nil, false, fmt.Errorf("PrincipalDivisorTestWithBound: nil input")
	}

	// Quick check: zero divisor is principal
	if D.IsZero() {
		one := NewAlgebraicFunction(
			polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()),
			basis.Extension,
		)
		return one, true, nil
	}

	// A CERTIFIED nonzero degree means not principal (Stichtenoth Thm 1.4.11): the certified
	// degree sum D_P deg P, or certified bounds that exclude 0 (Ferratica-atoj). The raw
	// D.Degree() undercounts a place of residue degree > 1 and is not a degree here.
	if certifiedDegreeNonzero(D, basis) {
		return nil, false, nil
	}

	// Get torsion bound
	bound := TorsionUpperBound(basis)

	// Create divisor class and check order. With a degree that is not certified the class is
	// unnormalized, and Order is undecided (an error) unless D itself is principal.
	dc := NewDivisorClass(D, basis)
	order, err := dc.Order(basis, bound)
	if err != nil {
		return nil, false, err
	}

	if order == 0 {
		// No multiple up to the bound is zero. Order == 0 is treated as UNDECIDED
		// (Ferratica-atoj): its historic meaning was "infinite or cannot be determined",
		// and TorsionUpperBound is not a proven bound for every genus, so no verdict is read from
		// a failed order search. (Under Order's present contract its n = 1 zero test was DECIDED
		// nonzero; IsPrincipal(D) returns that verdict directly.)
		return nil, false, fmt.Errorf("PrincipalDivisorTestWithBound: undecided: no multiple n <= %d of the class is principal", bound)
	}

	if order > 1 {
		// If order > 1 and we found it, the class is torsion but not trivial
		// This means D is not principal
		return nil, false, nil
	}

	// order == 1 means [D] = 0, so D is principal
	// Use FindGenerator to find the actual generator
	return FindGenerator(D, basis)
}
