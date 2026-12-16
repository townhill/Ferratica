// riemann_roch.go implements Riemann-Roch space computation for hyperelliptic curves.
//
// For a hyperelliptic curve y^2 = f(x), this package computes:
// - The genus g = floor((deg(f) - 1) / 2)
// - The Riemann-Roch space L(D) for a divisor D
//
// The Riemann-Roch theorem states: dim L(D) - dim L(K-D) = deg(D) - g + 1
// where K is the canonical divisor. For large enough deg(D), dim L(D) = deg(D) - g + 1.
package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math/big"
	"sort"
)

// Genus computes the genus of the curve defined by the algebraic extension.
// For hyperelliptic curves y^2 = f(x) with f squarefree:
//
//	g = floor((deg(f) - 1) / 2)
//
// Examples:
//   - y^2 = x: deg=1, g = 0
//   - y^2 = x^2+1: deg=2, g = 0
//   - y^2 = x^3+x: deg=3, g = 1 (elliptic curve)
//   - y^2 = x^5+x: deg=5, g = 2
func Genus(basis *IntegralBasis) int {
	if basis == nil || basis.Extension == nil {
		return 0
	}

	ext := basis.Extension
	minPoly := ext.MinimalPoly

	// Quadratic extensions (hyperelliptic curves) use the closed form below. Higher-degree
	// PURE RADICAL extensions y^n = f(x) (binomial minimal polynomial, polynomial radicand)
	// use the multiplicity-aware Riemann-Hurwitz computation validated by the R1 corpus
	// (polynomial.SuperellipticGenus): the old behavior returned 0 for every degree >= 3
	// curve, which is NOT conservative — it silently blinded the torsion machinery
	// (ClassGroupBound = 1, no reduced-order evidence) and mis-sized Riemann-Roch spaces on
	// cubic radical curves (plan R1.3 probe finding, 2026-06-11). Non-binomial or
	// rational-radicand shapes keep the old 0 fallback.
	if minPoly.Degree() >= 3 {
		if g, ok := genusFromSuperellipticBinomial(minPoly, ext.BaseVar); ok {
			return g
		}
		return 0
	}
	if minPoly.Degree() != 2 {
		return 0
	}

	// Extract f from y^2 - f(x) = 0. A model with a y-linear term, a y^2 + b y + c, is read through
	// its completed square Y^2 = b^2 - 4ac (Y = 2ay + b), which has the same function field and so
	// the same genus. The old code read -c alone whatever the y-linear term: y^2 + x^2 y - x = 0
	// (genus 1, Y^2 = x^4 + 4x) came out genus 0, and X_1(13) written as Y^2 + 2hY + h^2 - f = 0
	// with deg(h^2 - f) = 4 came out genus 1 instead of 2, which put it under Mazur's genus-1 bound
	// (Ferratica-atoj, blockers B2/B3 of round 4). Without a y-linear term the reading is
	// the historic one (-c, the leading coefficient being a nonzero constant changes no degree).
	//
	// This value is NOT certified: a non-squarefree radicand overcounts (y^2 = x^2 (x + 1) is
	// genus 0, reported 1), and a constant field larger than Q is not detected. Decisions that
	// need the genus as a THEOREM use certifiedGenus (principal_certified.go).
	var fRat *polynomial.RationalFunc
	if quadraticHasYLinearTerm(minPoly) {
		R, _, ok := quadraticRadicandRF(minPoly)
		if !ok || R == nil {
			return 0
		}
		fRat = R.Simplify()
	} else {
		if minPoly.Const == nil {
			return 0
		}
		// f = -constant term of minimal poly
		fRat = minPoly.Const.Neg()
	}
	if fRat.IsZero() {
		return 0
	}

	// Get degree of f
	degF := fRat.Num.Degree()
	if !fRat.Den.IsOne() {
		// For y² = N/D, rewrite as Y² = N·D where Y = y·D
		// The genus is computed from deg(N·D) = deg(N) + deg(D)
		degF += fRat.Den.Degree()
	}

	// g = floor((degF - 1) / 2)
	if degF <= 1 {
		return 0
	}
	return (degF - 1) / 2
}

// genusFromSuperellipticBinomial recognizes a pure binomial minimal polynomial
// y^n + c(x) = 0 with polynomial radicand f = -c and returns the multiplicity-aware
// superelliptic genus from polynomial.SuperellipticGenus. ok=false for any other shape
// (callers keep their previous fallback) and for reducible models.
func genusFromSuperellipticBinomial(minPoly *polynomial.PolyOverField, baseVar string) (int, bool) {
	n := minPoly.Degree()
	if n < 2 || minPoly.Head == nil || minPoly.Head.Exp != n || !minPoly.Head.Coeff.IsOne() {
		return 0, false
	}
	if minPoly.Head.Next != nil {
		return 0, false
	}
	if minPoly.Const == nil || minPoly.Const.IsZero() {
		return 0, false
	}
	fRat := minPoly.Const.Neg()
	if fRat == nil || fRat.Num == nil || fRat.Den == nil || !fRat.Den.IsOne() {
		return 0, false
	}
	fPOF, err := polynomial.PolyMVToPolyOverFieldByVar(fRat.Num, baseVar)
	if err != nil || fPOF == nil || fPOF.Degree() < 1 {
		return 0, false
	}
	g, irreducible, gerr := polynomial.SuperellipticGenus(n, fPOF)
	if gerr != nil || !irreducible {
		return 0, false
	}
	return g, true
}

// GenusGeneral attempts to estimate the genus for higher-degree extensions.
// It handles the common superelliptic form y^n = f(x) (monic in y with only
// constant term) and falls back to the quadratic helper or 0 otherwise.
func GenusGeneral(ext *AlgebraicExtension) (int, error) {
	if ext == nil || ext.MinimalPoly == nil {
		return 0, fmt.Errorf("GenusGeneral: nil extension")
	}

	min := ext.MinimalPoly
	n := min.Degree()
	if n == 2 {
		// Reuse existing quadratic computation
		basis, err := ComputeIntegralBasisGeneral(ext)
		if err != nil {
			return 0, err
		}
		return Genus(basis), nil
	}

	// Detect superelliptic y^n + c(x) = 0 with no intermediate terms.
	if min.Head == nil || min.Head.Exp != n || !min.Head.Coeff.IsOne() {
		return 0, nil
	}
	if min.Head.Next != nil {
		return 0, nil
	}
	if min.Const == nil || min.Const.IsZero() {
		return 0, nil
	}
	cRat := min.Const
	// Use degrees of numerator/denominator of the radicand f(x)
	numDeg := cRat.Num.Degree()
	denDeg := cRat.Den.Degree()
	m := numDeg
	if !cRat.Den.IsOne() {
		m += denDeg
	}
	if m <= 1 {
		return 0, nil
	}
	// Superelliptic genus formula g = ( (n-1)(m-1) - gcd(n,m) + 1 ) / 2
	g := ((n-1)*(m-1) - gcdInt(n, m) + 1) / 2
	if g < 0 {
		g = 0
	}
	return g, nil
}

func gcdInt(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	if a < 0 {
		return -a
	}
	return a
}

// ErrRiemannRochUncertified is wrapped by every error RiemannRochBasis and
// RiemannRochBasisGeneral return when they cannot certify the returned space as exactly
// L(D). It means "not computed", never "L(D) = {0}".
var ErrRiemannRochUncertified = errors.New("Riemann-Roch space not certified as L(D)")

// hessRiemannRochComputeHook is hessRiemannRochCompute behind a variable so a test can inject a
// failed self-check and pin that it surfaces as exact = false (never exact = true). Production
// code never reassigns it.
var hessRiemannRochComputeHook = hessRiemannRochCompute

// riemannRochExactSpace computes L(D) EXACTLY, or reports that no exact route applies. It is the
// single place that decides what "exact" means for the callers below:
//
//   - a quadratic extension y^2 = f(x) inside hyperellipticRiemannRochExact's scope (Trager Ch.6
//     §6.1, Ferratica-3lho), tried first;
//   - any extension of degree >= 2 inside hessRiemannRochBasis's scope (Hess, JSC 33 (2002):
//     exact local conditions at every place, then the reduction of Cor 4.3, Ferratica-2uww).
//
// ok = true means space spans EXACTLY L(D) over Q (an empty space is the PROOF L(D) = {0}) and
// weightedDeg is deg_Q D = sum D_P * [k(P):Q], the degree that Riemann-Roch and "a principal
// divisor has degree 0" are about (D.Degree() is the raw coefficient sum and undercounts a place
// of residue degree > 1). ok = false with hessErr == nil is a DECLINE, never a statement about
// L(D); reason says why. hessErr != nil is a failed Hess self-check: the space is NOT certified,
// and callers must fall back to a search span with exact = false (never exact = true).
func riemannRochExactSpace(D *Divisor, basis *IntegralBasis) (space []*AlgebraicFunction, weightedDeg int, ok bool, reason string, hessErr error) {
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, 0, false, "nil divisor or basis", nil
	}
	deg := basis.Extension.MinimalPoly.Degree()
	if deg < 2 {
		return nil, 0, false, fmt.Sprintf("extension degree %d < 2", deg), nil
	}
	if deg == 2 {
		sp, wd, supported, herr := hyperellipticRiemannRochExact(D, basis)
		if herr == nil && supported {
			return sp, wd, true, "", nil
		}
		if herr != nil {
			reason = fmt.Sprintf("hyperelliptic exact solver failed: %v", herr)
		} else {
			reason = "outside the hyperelliptic exact solver's scope"
		}
	}
	res, hessReason, err := hessRiemannRochComputeHook(D, basis)
	if err != nil {
		return nil, 0, false, reason, err
	}
	if res == nil {
		if reason != "" {
			hessReason = reason + "; Hess: " + hessReason
		}
		return nil, 0, false, hessReason, nil
	}
	sp := res.space
	if sp == nil {
		sp = []*AlgebraicFunction{}
	}
	return sp, res.weightedDeg, true, "", nil
}

// certifiedRiemannRochBasis is the shared implementation behind the public RiemannRochBasis
// and RiemannRochBasisGeneral: it computes L(D) exactly via riemannRochExactSpace -- the
// hyperelliptic solver for a quadratic extension y^2 = f(x) inside its scope (Trager Ch.6 §6.1,
// Ferratica-3lho), otherwise Hess's algorithm for any extension degree >= 2 inside its
// scope (riemann_roch_hess.go, Ferratica-2uww) -- and refuses to certify anything else:
// a shape neither solver supports, or a Hess self-check failure, is an error wrapping
// ErrRiemannRochUncertified. The candidate span of the degree >= 3 route
// (computeGeneralLDBasis) is never returned here: it is not a certificate (verified
// counterexample: y^3 = x, D = Q0 - P1 gave dimension 3 for a degree-0 divisor).
func certifiedRiemannRochBasis(D *Divisor, basis *IntegralBasis, caller string) ([]*AlgebraicFunction, error) {
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, fmt.Errorf("%s: nil divisor or basis", caller)
	}
	space, _, ok, reason, hessErr := riemannRochExactSpace(D, basis)
	if hessErr != nil {
		return nil, fmt.Errorf("%s: %w: Hess self-check failed: %w", caller, ErrRiemannRochUncertified, hessErr)
	}
	if !ok {
		return nil, fmt.Errorf("%s: %w: outside the exact solvers' scope (%s); exact L(D) covers y^2 = f(x) with f in Q[x] squarefree of odd degree (hyperelliptic solver) and, for any degree >= 2, the unramified places and totally ramified radical places described in riemann_roch_hess.go", caller, ErrRiemannRochUncertified, reason)
	}
	if space == nil {
		space = []*AlgebraicFunction{}
	}
	return space, nil
}

// RiemannRochBasis returns a basis of EXACTLY the Riemann-Roch space L(D)
//
//	L(D) = { f ∈ K(x,y) | (f) + D ≥ 0 } ∪ {0}
//
// over Q, for an algebraic function field K(x,y) of any degree n >= 2 whose divisor D lies in
// the scope of one of the two exact solvers:
//
//   - a quadratic extension y^2 = f(x) with f ∈ Q[x] squarefree of odd degree, restricted to the
//     divisor shapes hyperellipticRiemannRochExact supports (riemann_roch_hyperelliptic.go):
//     finite places over ramified primes or rational linear primes at split/inert points, and
//     the single ramified place at infinity;
//   - any degree n >= 2, by Hess's algorithm (riemann_roch_hess.go): every place of D, and every
//     place over a prime of its support that needs a condition, must be an unramified place or
//     the totally ramified place of a simple radical y^n = f(x) (gcd(n, v_p(f)) = 1); the
//     constant field must be Q and the defining polynomial monic over Q[x].
//
// An empty slice with a nil error is a PROOF that L(D) = {0}, not "not computed". Any error
// this function returns wraps ErrRiemannRochUncertified (use errors.Is) except for a nil
// divisor/basis, which is a plain usage error. A shape outside both scopes, and a failed Hess
// self-check, are such errors: never an uncertified span.
//
// Callers that only need a search span of CANDIDATES they will verify themselves -- e.g. a
// generator search that checks each candidate's divisor independently -- use the unexported
// riemannRochBasisGeneralExact instead; it returns the same exact space whenever one exists
// (exact = true) and otherwise a heuristic span with exact = false.
func RiemannRochBasis(D *Divisor, basis *IntegralBasis) ([]*AlgebraicFunction, error) {
	return certifiedRiemannRochBasis(D, basis, "RiemannRochBasis")
}

// heuristicQuadraticRiemannRochSpan computes a HEURISTIC span for the quadratic case
// y^2 = f(x): it ignores required zeros (negative finite coefficients of D) and measures
// the pole order at infinity in raw x-degree, ignoring the e=2 ramification there. It is
// never a certificate of L(D) -- only a generator-search span whose candidates callers must
// verify exactly (e.g. via divisorMatchesAtPlaces). See Ferratica-2qmq and
// riemann_roch_hyperelliptic.go for the exact replacement, hyperellipticRiemannRochExact, and
// riemann_roch_hess.go (hessRiemannRochBasis) for the exact route outside its scope.
func heuristicQuadraticRiemannRochSpan(D *Divisor, basis *IntegralBasis) ([]*AlgebraicFunction, error) {
	if D == nil || basis == nil {
		return nil, fmt.Errorf("nil divisor or basis")
	}

	ext := basis.Extension
	if ext.MinimalPoly.Degree() != 2 {
		return nil, fmt.Errorf("heuristicQuadraticRiemannRochSpan only implemented for quadratic extensions")
	}

	// For L(0), the only functions with no poles are constants
	if D.IsZero() {
		one := NewAlgebraicFunction(
			polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()),
			ext,
		)
		return []*AlgebraicFunction{one}, nil
	}

	// Compute genus for Riemann-Roch formula
	g := Genus(basis)

	// Compute degree of D
	degD := D.Degree()

	// By Riemann-Roch: dim L(D) >= deg(D) - g + 1 (for deg(D) > 2g-2)
	// For effective computation, we bound dimension
	if degD < 0 {
		// L(D) = {0} for deg(D) < 0 (except for special cases)
		return []*AlgebraicFunction{}, nil
	}

	// Expected dimension (for large degree)
	expectedDim := degD - g + 1
	if expectedDim < 1 {
		expectedDim = 1
	}

	// For hyperelliptic curves, extract degree bounds from the divisor
	// and construct basis elements

	// Collect infinity conditions
	var infPoleOrder int
	finitePolyDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	for pl, n := range D.Coeffs {
		if pl.IsInfinite() {
			// n is the allowed pole order at infinity
			// For L(D), if D has coefficient n at ∞, we can have poles up to order n
			if n > infPoleOrder {
				infPoleOrder = n
			}
		} else if pl.IsFinite() && pl.Prime != nil && n > 0 {
			// Finite place with positive coefficient: allowed pole
			// Multiply allowed denominator by Prime^n
			for i := 0; i < n; i++ {
				finitePolyDen = finitePolyDen.Mul(pl.Prime)
			}
		}
	}

	// Now construct basis:
	// Elements of L(D) look like (P(x) + Q(x)*y) / d(x)
	// where d(x) divides the finite pole divisor product
	// and deg(P), deg(Q) are bounded by infinity conditions

	return computeHyperellipticLDBasis(ext, basis, finitePolyDen, infPoleOrder, expectedDim)
}

// computeHyperellipticLDBasis computes L(D) basis for hyperelliptic curves.
// Returns functions of form (P(x) + Q(x)*y) / d(x).
func computeHyperellipticLDBasis(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	allowedDenominator *polynomial.PolyOverField,
	infPoleOrder int,
	expectedDim int,
) ([]*AlgebraicFunction, error) {

	// Extract f from y^2 = f(x)
	fRat := ext.MinimalPoly.Const.Neg()
	degF := fRat.Num.Degree()

	// For element (P + Q*y) / d with d of degree degD:
	// - At infinity: valuation of P/d is deg(d) - deg(P) = v_∞(P/d)
	// - At infinity: valuation of Q*y/d is deg(d) - deg(Q) - deg(f)/2
	//
	// For the element to be in L(D), we need:
	//   deg(P) <= deg(d) + infPoleOrder
	//   deg(Q) <= deg(d) + infPoleOrder - (degF+1)/2

	degD := allowedDenominator.Degree()

	// Bounds for polynomial degrees
	maxDegP := degD + infPoleOrder
	if maxDegP < 0 {
		maxDegP = 0
	}

	// For Q*y part, the degree bound is tighter due to y having pole at infinity
	maxDegQ := degD + infPoleOrder - (degF+1)/2
	if maxDegQ < -1 {
		maxDegQ = -1 // -1 means Q = 0
	}

	var resultBasis []*AlgebraicFunction

	// Generate basis for the "even" part (P(x) only)
	// Basis elements: x^k / d for k = 0, 1, ..., maxDegP
	for k := 0; k <= maxDegP; k++ {
		elem := constructBasisElement(ext, allowedDenominator, k, -1) // -1 means no y term
		if elem != nil {
			resultBasis = append(resultBasis, elem)
		}
	}

	// Generate basis for the "odd" part (Q(x)*y)
	// Basis elements: x^k * y / d for k = 0, 1, ..., maxDegQ
	for k := 0; k <= maxDegQ; k++ {
		elem := constructBasisElement(ext, allowedDenominator, -1, k) // -1 means no P term
		if elem != nil {
			resultBasis = append(resultBasis, elem)
		}
	}

	return resultBasis, nil
}

// computeGeneralLDBasis builds a candidate SEARCH SPAN for L(D) for higher-degree extensions
// (e.g., superelliptic y^n = f(x)) using valuation-based filtering and linear algebra over the
// integral basis. The bool it returns is ALWAYS false: this span is not a certificate of L(D)
// (finite poles are not bounded per place, infinite poles are filtered per candidate, the
// x-degree is capped), see Ferratica-2uww. riemannRochBasisGeneralExact reaches it only
// after hessRiemannRochBasis (the exact L(D), riemann_roch_hess.go) has declined.
//
// Algorithm (heuristic):
//  1. Compute dimension bound via Riemann-Roch: dim L(D) ≤ deg(D) - g + 1
//  2. Build candidate space: x^k · ωⱼ for bounded k, all basis elements ωⱼ
//  3. Filter candidates by valuation constraints at each pole
//  4. Extract linearly independent basis via coefficient comparison
func computeGeneralLDBasis(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	allowedDenominator *polynomial.PolyOverField,
	infPoleOrder int,
	expectedDim int,
	zeroConds []rrZeroCondition,
) ([]*AlgebraicFunction, bool, error) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, false, fmt.Errorf("computeGeneralLDBasis: nil extension")
	}

	n := ext.MinimalPoly.Degree()
	if n <= 0 {
		return nil, false, fmt.Errorf("computeGeneralLDBasis: invalid degree")
	}

	baseVar := ext.BaseVar
	extVar := ext.ExtVar

	// Compute genus for bounds
	g, _ := GenusGeneral(ext)

	// Step 1: Compute degree bound for x-polynomials
	// For elements of L(D), the x-degree is bounded by deg(D) + contributions from infinity
	maxDegX := computeGeneralDegBound(allowedDenominator, infPoleOrder, expectedDim, g, n)

	// Required-zero divisors: candidates x^k * b_j / den over the integral basis elements b_j,
	// infinite-pole filtering per candidate, and the zero conditions as rational linear
	// constraints. This is a SEARCH SPAN, never a certificate, and the exact bit it used to
	// carry is gone (Ferratica-2uww): it bounds finite poles only by den (so a place
	// over a ramified prime may carry a pole beyond D_P, and the other places over the same
	// prime are unconstrained), it filters infinite poles candidate by candidate (which equals
	// the lattice condition only for a basis normal at infinity, otherwise a cancelling
	// combination is lost and the span can be a SUBSET), and the x-degree cap has no
	// completeness proof. y^3 = x, D = Q0 - P1 came back with dimension 3 for a degree-0 divisor.
	// The exact L(D) is hessRiemannRochBasis; this route runs only when it declines.
	if len(zeroConds) > 0 && len(basis.Elements) > 0 {
		candidates := buildCandidateSpaceFromIntegralBasis(basis, allowedDenominator, maxDegX, baseVar)
		if len(candidates) == 0 {
			return []*AlgebraicFunction{}, false, nil
		}

		// Infinite pole bound, applied to each candidate. maxDegX is only a generation CAP;
		// without this, monomials like x^2 (pole order 6 at the single infinite place of
		// y^3 = x^2+1) survive an infPoleOrder = 2 bound and crowd out the true L(D) members.
		// A valuation failure keeps the candidate (the span only grows).
		infPl := InfinitePlace(ext)
		kept := make([]*AlgebraicFunction, 0, len(candidates))
		for _, cand := range candidates {
			val, verr := valuationAtInfinitePlace(cand, infPl, basis)
			if verr == nil && val < -infPoleOrder {
				continue
			}
			kept = append(kept, cand)
		}

		constrained, okConstrain := constrainCandidatesByZeroConditions(kept, zeroConds, ext)
		if !okConstrain {
			// Unsupported condition shape: fall back to the unconstrained span (sound for
			// generator SEARCHES since callers verify candidates exactly, but proves
			// nothing when empty).
			result := extractIndependentBasis(kept, expectedDim, baseVar, extVar, n)
			return result, false, nil
		}
		// The nullspace construction returns an independent spanning set already; do not
		// run the truncating signature-based extraction over it.
		return constrained, false, nil
	}

	// Step 2: Build the candidate space {x^k · y^j | 0 ≤ k ≤ maxDegX, 0 ≤ j < n}
	// Each candidate is divided by the allowed denominator
	candidates := buildGeneralCandidateSpace(ext, allowedDenominator, maxDegX, baseVar, extVar, n)

	if len(candidates) == 0 {
		return []*AlgebraicFunction{}, false, nil
	}

	// Step 3: Filter candidates by pole constraints
	// For finite poles: check that ord_P(candidate) >= -ord_D(P)
	filtered := filterCandidatesByPoles(candidates, allowedDenominator, ext)

	// Step 4: Extract linearly independent subset
	// Use coefficient comparison to find a maximal independent set
	result := extractIndependentBasis(filtered, expectedDim, baseVar, extVar, n)

	return result, false, nil
}

// buildCandidateSpaceFromIntegralBasis builds candidates x^k * b_j / den over the integral
// basis elements b_j. Unlike the monomial space {x^k y^j}, this spans the full module of
// integral functions even when the affine model is singular (e.g. y^2/(x^2+1) on
// y^3 = (x^2+1)^2), which the exact L(D) route requires for completeness.
func buildCandidateSpaceFromIntegralBasis(
	basis *IntegralBasis,
	allowedDen *polynomial.PolyOverField,
	maxDegX int,
	baseVar string,
) []*AlgebraicFunction {
	var invDen *polynomial.RationalFunc
	if allowedDen == nil || allowedDen.IsZero() || allowedDen.IsOne() {
		invDen = polynomial.NewRationalOne()
	} else {
		denRF := polynomial.NewRationalFunc(allowedDen.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
		invDen = denRF.Inv()
	}
	var out []*AlgebraicFunction
	for _, b := range basis.Elements {
		if b == nil || b.Rep == nil || b.Rep.IsZero() {
			continue
		}
		for k := 0; k <= maxDegX; k++ {
			var xPower *polynomial.RationalFunc
			if k == 0 {
				xPower = polynomial.NewRationalOne()
			} else {
				xPoly := polynomial.NewPolyVar(baseVar)
				for i := 1; i < k; i++ {
					xPoly = xPoly.Mul(polynomial.NewPolyVar(baseVar))
				}
				xPower = polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			}
			out = append(out, b.Scale(xPower.Mul(invDen)))
		}
	}
	return out
}

// constrainCandidatesByZeroConditions intersects the span of the candidates with the linear
// conditions "ord_P(f) >= m" for each required zero. Each condition at a branch place P with
// local uniformizer t contributes m rows: the coefficients of t^0..t^{m-1} of f along the
// branch series must vanish. The intersection is computed exactly as a rational nullspace.
// Returns ok=false when any condition cannot be expressed exactly (non-linear prime,
// irrational root, pole branch, series failure); the caller then keeps the unconstrained span.
func constrainCandidatesByZeroConditions(
	candidates []*AlgebraicFunction,
	zeroConds []rrZeroCondition,
	ext *AlgebraicExtension,
) ([]*AlgebraicFunction, bool) {
	if len(candidates) == 0 {
		return candidates, true
	}
	var rows [][]*big.Rat
	for _, cond := range zeroConds {
		pl := cond.place
		if cond.order <= 0 {
			continue
		}
		if pl.Prime == nil || pl.Prime.Degree() != 1 {
			return nil, false
		}
		roots, err := extractRootsOfFactor(pl.Prime)
		if err != nil || len(roots) == 0 {
			return nil, false
		}
		a, okRat := ratFromConstRationalFunc(roots[0])
		if !okRat {
			return nil, false
		}
		places, err := ComputePuiseuxPlacesAbove(ext, roots[0])
		if err != nil || places == nil {
			return nil, false
		}
		branchIdx := pl.BranchIdx
		if branchIdx < 0 {
			branchIdx = 0
		}
		if branchIdx >= len(places.Places) {
			return nil, false
		}
		branch := places.Places[branchIdx]
		if branch == nil || branch.PuiseuxBranch == nil || branch.PuiseuxBranch.InitialExp == nil ||
			branch.PuiseuxBranch.InitialExp.Sign() < 0 {
			// Pole branches are not supported here. The offset-indexing hazard that originally
			// forced this guard is gone (evaluatePuiseux now returns a puiseuxExpansion carrying
			// its own base, and constantBranchSeriesCoeffs declines a non-zero base rather than
			// reindexing), so this is no longer a correctness fence -- it is unimplemented
			// coverage: the vanishing conditions below index rows by t^e with e >= 0 and would
			// need restating in absolute exponents for a branch whose expansion starts below 0.
			// Ferratica-syp3 added the machinery; extending Riemann-Roch to use it is
			// tracked separately.
			return nil, false
		}
		probe := cond.order + 4
		condRows := make([][]*big.Rat, cond.order)
		for e := range condRows {
			condRows[e] = make([]*big.Rat, len(candidates))
		}
		for i, cand := range candidates {
			coeffs, okSeries := branch.constantBranchSeriesCoeffs(cand, a, probe)
			if !okSeries {
				return nil, false
			}
			for e := 0; e < cond.order; e++ {
				if e < len(coeffs) && coeffs[e] != nil {
					condRows[e][i] = new(big.Rat).Set(coeffs[e])
				} else {
					condRows[e][i] = new(big.Rat)
				}
			}
		}
		rows = append(rows, condRows...)
	}
	if len(rows) == 0 {
		return candidates, true
	}

	null := rationalNullspaceBasis(rows, len(candidates))
	out := make([]*AlgebraicFunction, 0, len(null))
	for _, vec := range null {
		var combo *AlgebraicFunction
		for i, c := range vec {
			if c == nil || c.Sign() == 0 {
				continue
			}
			term := candidates[i].Scale(polynomial.NewRationalConst(c))
			if combo == nil {
				combo = term
			} else {
				combo = combo.Add(term)
			}
		}
		if combo != nil && combo.Rep != nil && !combo.Rep.IsZero() {
			out = append(out, combo)
		}
	}
	return out, true
}

// rationalNullspaceBasis computes a basis of {v : M v = 0} over Q by Gauss-Jordan
// elimination, for M given as rows of length nCols.
func rationalNullspaceBasis(rows [][]*big.Rat, nCols int) [][]*big.Rat {
	m := len(rows)
	// Working copy.
	mat := make([][]*big.Rat, m)
	for i := range rows {
		mat[i] = make([]*big.Rat, nCols)
		for j := 0; j < nCols; j++ {
			if j < len(rows[i]) && rows[i][j] != nil {
				mat[i][j] = new(big.Rat).Set(rows[i][j])
			} else {
				mat[i][j] = new(big.Rat)
			}
		}
	}

	pivotCols := make([]int, 0, m)
	row := 0
	for col := 0; col < nCols && row < m; col++ {
		pivot := -1
		for r := row; r < m; r++ {
			if mat[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		mat[row], mat[pivot] = mat[pivot], mat[row]
		inv := new(big.Rat).Inv(mat[row][col])
		for j := col; j < nCols; j++ {
			mat[row][j].Mul(mat[row][j], inv)
		}
		for r := 0; r < m; r++ {
			if r == row || mat[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(mat[r][col])
			for j := col; j < nCols; j++ {
				mat[r][j].Sub(mat[r][j], new(big.Rat).Mul(factor, mat[row][j]))
			}
		}
		pivotCols = append(pivotCols, col)
		row++
	}

	isPivot := make([]bool, nCols)
	for _, c := range pivotCols {
		isPivot[c] = true
	}
	var basis [][]*big.Rat
	for free := 0; free < nCols; free++ {
		if isPivot[free] {
			continue
		}
		vec := make([]*big.Rat, nCols)
		for j := range vec {
			vec[j] = new(big.Rat)
		}
		vec[free].SetInt64(1)
		for r, c := range pivotCols {
			vec[c] = new(big.Rat).Neg(mat[r][free])
		}
		basis = append(basis, vec)
	}
	return basis
}

// computeGeneralDegBound computes the maximum x-degree for L(D) elements.
func computeGeneralDegBound(allowedDen *polynomial.PolyOverField, infPoleOrder, expectedDim, g, n int) int {
	denDeg := 0
	if allowedDen != nil {
		denDeg = allowedDen.Degree()
	}

	// Base bound from divisor structure
	baseBound := denDeg + infPoleOrder

	// Add margin for genus contribution
	genusMargin := 2 * g

	// Add margin for extension degree
	extMargin := n

	// Ensure we have enough room for the expected dimension
	dimMargin := expectedDim

	result := baseBound + genusMargin + extMargin + dimMargin
	if result < 0 {
		result = 0
	}

	// Cap to prevent explosion
	const maxCap = 50
	if result > maxCap {
		result = maxCap
	}

	return result
}

// buildGeneralCandidateSpace builds candidates x^k · y^j / den for all valid k, j.
func buildGeneralCandidateSpace(
	ext *AlgebraicExtension,
	allowedDen *polynomial.PolyOverField,
	maxDegX int,
	baseVar, extVar string,
	n int,
) []*AlgebraicFunction {
	var candidates []*AlgebraicFunction

	// Compute 1/den for scaling
	var invDen *polynomial.RationalFunc
	if allowedDen == nil || allowedDen.IsZero() || allowedDen.IsOne() {
		invDen = polynomial.NewRationalOne()
	} else {
		denRF := polynomial.NewRationalFunc(allowedDen.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
		invDen = denRF.Inv()
	}

	for j := 0; j < n; j++ {
		for k := 0; k <= maxDegX; k++ {
			// Build x^k
			var xPower *polynomial.RationalFunc
			if k == 0 {
				xPower = polynomial.NewRationalOne()
			} else {
				xPoly := polynomial.NewPolyVar(baseVar)
				for i := 1; i < k; i++ {
					xPoly = xPoly.Mul(polynomial.NewPolyVar(baseVar))
				}
				xPower = polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			}

			// Scale by 1/den
			coeff := xPower.Mul(invDen)

			// Build y^j term (or constant if j=0)
			var term *polynomial.PolyOverField
			if j == 0 {
				term = polynomial.NewPolyOverFieldConst(coeff)
				// Create a copy with extVar set to avoid mutating shared state
				term = &polynomial.PolyOverField{
					Var:   extVar,
					Head:  term.Head,
					Const: term.Const,
				}
			} else {
				term = polynomial.NewPolyOverFieldMonomial(extVar, coeff, j)
			}

			candidates = append(candidates, NewAlgebraicFunction(term, ext))
		}
	}

	return candidates
}

// filterCandidatesByPoles filters candidates to ensure they satisfy pole constraints.
// For a pole at x=a with order m in D, we require ord_{x=a}(candidate) >= -m.
func filterCandidatesByPoles(
	candidates []*AlgebraicFunction,
	allowedDen *polynomial.PolyOverField,
	ext *AlgebraicExtension,
) []*AlgebraicFunction {
	if allowedDen == nil || allowedDen.IsZero() || allowedDen.IsOne() {
		// No poles allowed - return only those with no poles
		return filterNoPoles(candidates, ext)
	}

	// For general case, candidates are already constructed as multiples of 1/den
	// The constraint is implicit in the construction
	// We still filter out any that might be zero or invalid
	var result []*AlgebraicFunction
	for _, c := range candidates {
		if c != nil && c.Rep != nil && !c.Rep.IsZero() {
			result = append(result, c)
		}
	}

	return result
}

// filterNoPoles returns only candidates with no poles (i.e., polynomials).
func filterNoPoles(candidates []*AlgebraicFunction, ext *AlgebraicExtension) []*AlgebraicFunction {
	var result []*AlgebraicFunction
	for _, c := range candidates {
		if c == nil || c.Rep == nil || c.Rep.IsZero() {
			continue
		}
		// Check if all coefficients have denominator 1
		hasNoPoles := true
		if c.Rep.Const != nil && !c.Rep.Const.IsZero() {
			if !c.Rep.Const.Den.IsOne() {
				hasNoPoles = false
			}
		}
		for t := c.Rep.Head; t != nil && hasNoPoles; t = t.Next {
			if t.Coeff != nil && !t.Coeff.IsZero() {
				if !t.Coeff.Den.IsOne() {
					hasNoPoles = false
				}
			}
		}
		if hasNoPoles {
			result = append(result, c)
		}
	}
	return result
}

// extractIndependentBasis extracts a maximal linearly independent subset.
// Uses coefficient comparison to detect linear dependence.
func extractIndependentBasis(
	candidates []*AlgebraicFunction,
	expectedDim int,
	baseVar, extVar string,
	n int,
) []*AlgebraicFunction {
	if len(candidates) == 0 {
		return []*AlgebraicFunction{}
	}
	if expectedDim <= 0 {
		expectedDim = 1
	}

	// For efficiency, limit to reasonable size
	maxCandidates := expectedDim * 3
	if maxCandidates > len(candidates) {
		maxCandidates = len(candidates)
	}
	candidates = candidates[:maxCandidates]

	// Extract coefficient vectors for each candidate
	// Each candidate Σⱼ cⱼ(x)·yʲ has coefficients in k(x)
	// We compare the leading terms to detect independence
	var result []*AlgebraicFunction
	seenSignatures := make(map[string]bool)

	for _, c := range candidates {
		if len(result) >= expectedDim {
			break
		}

		sig := computeCandidateSignature(c, extVar, n)
		if sig == "" {
			continue
		}

		if !seenSignatures[sig] {
			seenSignatures[sig] = true
			result = append(result, c)
		}
	}

	return result
}

// computeCandidateSignature computes a signature for linear independence detection.
// Two candidates with different signatures are linearly independent over constants.
func computeCandidateSignature(c *AlgebraicFunction, extVar string, n int) string {
	if c == nil || c.Rep == nil || c.Rep.IsZero() {
		return ""
	}

	// Build signature from (j, deg_x of coeff of y^j) pairs
	var parts []string

	// Constant term
	if c.Rep.Const != nil && !c.Rep.Const.IsZero() {
		deg := c.Rep.Const.Num.Degree() - c.Rep.Const.Den.Degree()
		parts = append(parts, fmt.Sprintf("0:%d", deg))
	}

	// Higher terms
	for t := c.Rep.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			deg := t.Coeff.Num.Degree() - t.Coeff.Den.Degree()
			parts = append(parts, fmt.Sprintf("%d:%d", t.Exp, deg))
		}
	}

	if len(parts) == 0 {
		return ""
	}

	sort.Strings(parts)
	return fmt.Sprintf("%v", parts)
}

// constructBasisElement creates a basis element (x^degP + x^degQ * y) / d.
// Use -1 for degP or degQ to omit that component.
func constructBasisElement(
	ext *AlgebraicExtension,
	denominator *polynomial.PolyOverField,
	degP int,
	degQ int,
) *AlgebraicFunction {
	baseVar := ext.BaseVar
	extVar := ext.ExtVar

	// Construct denominator as RationalFunc
	var denRat *polynomial.RationalFunc
	if denominator.IsZero() || denominator.Degree() == 0 {
		denRat = polynomial.NewRationalOne()
	} else {
		denRat = polynomial.NewRationalFunc(denominator.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	}
	invDen := denRat.Inv()

	// Avoid mutating the canonical zero singleton from polynomial.NewPolyOverFieldZero().
	result := &polynomial.PolyOverField{Var: extVar}

	// Add P(x) = x^degP part (constant in y)
	if degP >= 0 {
		var pPoly *polynomial.PolyMV
		if degP == 0 {
			pPoly = polynomial.NewPolyConst(big.NewRat(1, 1))
		} else {
			pPoly = polynomial.NewPolyVar(baseVar)
			for i := 1; i < degP; i++ {
				pPoly = pPoly.Mul(polynomial.NewPolyVar(baseVar))
			}
		}
		pRat := polynomial.NewRationalFunc(pPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
		scaledP := pRat.Mul(invDen)
		constTerm := polynomial.NewPolyOverFieldConst(scaledP)
		// Create a copy with extVar set to avoid mutating shared state
		constTerm = &polynomial.PolyOverField{
			Var:   extVar,
			Head:  constTerm.Head,
			Const: constTerm.Const,
		}
		result = result.Add(constTerm)
	}

	// Add Q(x)*y = x^degQ * y part
	if degQ >= 0 {
		var qPoly *polynomial.PolyMV
		if degQ == 0 {
			qPoly = polynomial.NewPolyConst(big.NewRat(1, 1))
		} else {
			qPoly = polynomial.NewPolyVar(baseVar)
			for i := 1; i < degQ; i++ {
				qPoly = qPoly.Mul(polynomial.NewPolyVar(baseVar))
			}
		}
		qRat := polynomial.NewRationalFunc(qPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
		scaledQ := qRat.Mul(invDen)
		yTerm := polynomial.NewPolyOverFieldMonomial(extVar, scaledQ, 1)
		result = result.Add(yTerm)
	}

	if result.IsZero() {
		return nil
	}

	return NewAlgebraicFunction(result, ext)
}

// IntegrateViaRiemannRoch attempts to integrate f using Riemann-Roch space search.
//
// Strategy:
//  1. Compute divisor of poles of f
//  2. Construct candidate divisor D such that g ∈ L(D) would satisfy g' = f
//  3. Compute basis of L(D)
//  4. Express g = Σ c_i * b_i and solve for constants c_i via differentiation
//  5. If found, return g; otherwise return nil
//
// A nil result means "no antiderivative with these poles was found in L(D_cand)", NOT that the
// integral is non-elementary: D_cand is a heuristic bound (pole divisor of f plus one, and 2g+2 at
// infinity), so even an exact L(D_cand) -- which riemannRochBasisGeneralExact now returns whenever
// the hyperelliptic solver or Hess's algorithm covers D_cand (Ferratica-2uww) -- proves
// nothing about antiderivatives outside it. The single caller (integratePolynomialInExtensionWithField,
// quadratic extensions only) treats nil as a decline. A non-nil result is a solution of the exact
// linear system D(g) = f over the span (solveLinearCombination verifies it), so it does not depend
// on the span being exact; an exact span only makes the search more complete.
func IntegrateViaRiemannRoch(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) (*AlgebraicFunction, error) {
	return IntegrateViaRiemannRochInField(f, basis, D, nil)
}

// IntegrateViaRiemannRochInField is IntegrateViaRiemannRoch with the differential field whose
// constant field K the coefficients of the combination live in (Ferratica-ggwov): the
// linear solve for them is done in K (solveLinearCombinationInField). nil is the field-blind solve,
// exact only when K has no algebraic constants.
func IntegrateViaRiemannRochInField(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*AlgebraicFunction, error) {
	if f == nil || f.Rep.IsZero() {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension), nil
	}

	ext := basis.Extension
	g := Genus(basis)

	// For genus 0, use the fast path (existing integration)
	if g == 0 {
		return nil, fmt.Errorf("genus 0: use existing integration methods")
	}

	// Step 1: Analyze poles of f to construct candidate divisor
	// For the antiderivative g where g' = f, the poles of g are related to poles of f
	fDiv, err := DivisorOf(f, basis)
	if err != nil {
		// Fall back to heuristic
		fDiv = NewDivisor(ext)
	}

	// Step 2: Construct candidate divisor D_cand
	// Heuristic: poles of g are bounded by poles of f plus points where f has residue
	// For safety, take the pole divisor of f and add 1 to each multiplicity
	candidateDivisor := NewDivisor(ext)
	poleFDiv := PoleDivisor(fDiv)
	for pl, n := range poleFDiv.Coeffs {
		candidateDivisor.AddPlace(pl, n+1)
	}

	// Add some positive contribution at infinity for degree search
	infPlaces := InfinitePlaces(ext, basis)
	for _, p := range infPlaces {
		candidateDivisor.AddPlace(p, 2*g+2) // conservative bound
	}

	// Step 3: Compute a span for candidateDivisor. The exactness bit is ignored on purpose: a
	// positive result below is verified by solving D(g) = f exactly, and an empty or unsolvable
	// span is a decline, never a verdict (D_cand is a heuristic bound, so even an exact L(D_cand)
	// would not prove non-elementarity).
	rrBasis, _, err := riemannRochBasisGeneralExact(candidateDivisor, basis)
	if err != nil {
		return nil, fmt.Errorf("riemannRochBasisGeneralExact failed: %w", err)
	}

	if len(rrBasis) == 0 {
		return nil, nil // decline: no function in the search span (not a non-elementarity proof)
	}

	// Step 4: Differentiate each basis element and set up linear system
	// We want to solve: Σ c_i * b_i' = f for constants c_i

	// Compute derivatives of basis elements
	derivs := make([]*AlgebraicFunction, len(rrBasis))
	for i, b := range rrBasis {
		db, err := b.Deriv(D)
		if err != nil {
			continue
		}
		derivs[i] = db
	}

	// Step 5: Solve linear system
	// This is the key step: find c_1, ..., c_n such that Σ c_i * derivs[i] = f
	coeffs, ok := solveLinearCombinationInField(derivs, f, ext, D, field)
	if !ok {
		return nil, nil // decline: no combination of the span differentiates to f
	}

	// Construct result g = Σ c_i * b_i
	result := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for i, c := range coeffs {
		if c != nil && !c.IsZero() {
			term := rrBasis[i].Scale(c)
			result = result.Add(term)
		}
	}

	return result, nil
}

// RiemannRochBasisGeneral returns a basis of EXACTLY the Riemann-Roch space L(D) over Q, for
// any extension degree n >= 2: the same scope and the same contract as RiemannRochBasis (the
// hyperelliptic solver for y^2 = f(x) inside its scope, Hess's algorithm for any degree inside
// its scope -- see riemann_roch_hess.go).
//
// An empty slice with a nil error is a PROOF that L(D) = {0}, not "not computed". Any error
// this function returns wraps ErrRiemannRochUncertified (use errors.Is) except for a nil
// divisor/basis, which is a plain usage error. The candidate span of the degree-n search route
// (computeGeneralLDBasis, whose exact bit was unsound: y^3 = x, D = Q0 - P1 reported exact=true
// with dimension 3 although a degree-0 divisor has l(D) <= 1) is never returned here.
//
// Callers that only need a search span of CANDIDATES they will verify themselves must use the
// unexported riemannRochBasisGeneralExact instead.
func RiemannRochBasisGeneral(D *Divisor, basis *IntegralBasis) ([]*AlgebraicFunction, error) {
	return certifiedRiemannRochBasis(D, basis, "RiemannRochBasisGeneral")
}

// riemannRochBasisGeneralExact is the internal Riemann-Roch routine behind IsPrincipal,
// FindGenerator, the log-divisor generator/torsion search and IntegrateViaRiemannRoch. It
// returns a basis and an exactness bit with ONE meaning, at every degree:
//
//	exact = true   the slice spans EXACTLY L(D) over Q; an empty slice proves L(D) = {0}
//	exact = false  the slice is a heuristic SEARCH SPAN (it may be a superset or a subset of
//	               L(D)); only a candidate the caller verifies by itself means anything, and an
//	               empty or non-matching span proves NOTHING
//
// The routes, in order (Ferratica-2uww; before it the degree >= 3 route could report
// exact = true for a span that was not L(D): y^3 = x, D = Q0 - P1 returned dimension 3 for a
// degree-0 divisor):
//
//  1. degree 2: hyperellipticRiemannRochExact (Trager Ch.6 §6.1, Ferratica-3lho);
//  2. any degree >= 2: hessRiemannRochBasis (Hess 2002, riemann_roch_hess.go), which is exact
//     over its documented scope and DECLINES outside it;
//  3. otherwise the heuristic candidate span (heuristicQuadraticRiemannRochSpan for degree 2,
//     computeGeneralLDBasis for degree >= 3), ALWAYS with exact = false. A failed Hess
//     self-check is logged through mrlDebugf (BL_DEBUG_MRL) and takes this route too: it is never
//     surfaced as exact = true.
func riemannRochBasisGeneralExact(D *Divisor, basis *IntegralBasis) ([]*AlgebraicFunction, bool, error) {
	space, exact, _, _, err := riemannRochBasisGeneralExactDeg(D, basis)
	return space, exact, err
}

// riemannRochBasisGeneralExactDeg is riemannRochBasisGeneralExact plus the weighted degree
// deg_Q D = sum D_P [k(P):Q] when an exact route produced the space (haveDeg = true, which
// implies exact = true). Callers that turn an exact L(-D) of dimension 1 into a generator, or
// decide principality, need that degree: D.Degree() undercounts a place of residue degree > 1.
func riemannRochBasisGeneralExactDeg(D *Divisor, basis *IntegralBasis) (space []*AlgebraicFunction, exact bool, weightedDeg int, haveDeg bool, err error) {
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, false, 0, false, fmt.Errorf("RiemannRochBasisGeneral: nil divisor or basis")
	}
	deg := basis.Extension.MinimalPoly.Degree()
	if deg < 2 {
		out, herr := heuristicQuadraticRiemannRochSpan(D, basis)
		return out, false, 0, false, herr
	}

	sp, wd, ok, reason, hessErr := riemannRochExactSpace(D, basis)
	if hessErr != nil {
		mrlDebugf("riemannRochBasisGeneralExact: Hess self-check failed (%v); falling back to the INEXACT search span", hessErr)
	} else if !ok {
		mrlDebugf("riemannRochBasisGeneralExact: no exact route for this divisor (%s); falling back to the INEXACT search span", reason)
	}
	if ok {
		return sp, true, wd, true, nil
	}

	if deg == 2 {
		out, herr := heuristicQuadraticRiemannRochSpan(D, basis)
		return out, false, 0, false, herr
	}

	ext := basis.Extension

	// If the caller passed an empty basis (only extension), compute one.
	if len(basis.Elements) == 0 {
		var cerr error
		basis, cerr = ComputeIntegralBasisGeneral(ext)
		if cerr != nil {
			return nil, false, 0, false, fmt.Errorf("RiemannRochBasisGeneral: integral basis failed: %w", cerr)
		}
	}

	// Build allowed denominator from finite places of D, and collect the REQUIRED ZEROS
	// (negative finite coefficients). L(D) = {f : div(f) >= -D}, so a coefficient n < 0 at a
	// finite place P forces ord_P(f) >= -n; dropping those conditions silently returned a
	// superset basis truncated to the wrong span (e.g. L(2*inf - 2P) on y^3 = x^2+1 came back
	// as {1} instead of {y-1}, which broke the torsion-order generator search, plan R1.3).
	allowedDenominator := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	infPoleOrder := 0
	infZeroOrder := 0
	var zeroConds []rrZeroCondition
	for pl, n := range D.Coeffs {
		if n < 0 && pl.IsFinite() && pl.Prime != nil {
			zeroConds = append(zeroConds, rrZeroCondition{place: pl, order: -n})
		}
		if n < 0 && pl.IsInfinite() && -n > infZeroOrder {
			infZeroOrder = -n
		}
		if n <= 0 {
			continue
		}
		if pl.IsFinite() && pl.Prime != nil {
			pPow := polynomial.PolyPow(pl.Prime, n)
			allowedDenominator = allowedDenominator.Mul(pPow)
		}
		if pl.IsInfinite() && n > infPoleOrder {
			infPoleOrder = n
		}
	}
	if infZeroOrder > 0 {
		// Required zeros AT INFINITY are not expressible as conditions in this candidate
		// model; the span is a superset.
		zeroConds = nil
	}

	// Genus estimate for dimension bound.
	g, _ := GenusGeneral(ext)
	degD := D.Degree()
	expectedDim := degD - g + 1
	if expectedDim < 1 {
		expectedDim = 1
	}

	out, _, serr := computeGeneralLDBasis(ext, basis, allowedDenominator, infPoleOrder, expectedDim, zeroConds)
	// The candidate span is never a certificate, whatever computeGeneralLDBasis reports.
	return out, false, 0, false, serr
}

// rrZeroCondition records a required zero of order >= order (in the local uniformizer) at a
// branch-resolved finite place, coming from a negative coefficient of the divisor.
type rrZeroCondition struct {
	place Place
	order int
}

// solveLinearCombinationDropsZeroBlocks switches the zero-target block elimination of
// solveLinearCombination (Ferratica-wvm8j); the equivalence tests compare it with the full
// solve. Both are exact.
var solveLinearCombinationDropsZeroBlocks = true

// solveLinearCombinationTrace, when non-nil (tests only), receives the size of each solve: the
// unknowns and the powers of y before the zero-target block elimination, and those kept by it.
var solveLinearCombinationTrace func(unknowns, keptUnknowns, powers, keptPowers int)

// solveLinearCombination attempts to find constants c_i such that Σ c_i * v_i = target.
// Returns the coefficients and success flag.
//
// The identity is split by powers of the algebraic generator y: one block of equations over the
// constants per power y^k, in which unknown i occurs only if v_i has a nonzero y^k coefficient. The
// blocks therefore fall into independent groups, the connected components of "unknown i occurs at
// power k". A group none of whose powers carries a nonzero target coefficient is solved by c = 0, and
// its unknowns occur in no other block, so dropping it changes neither solvability nor the solutions
// of the rest: a solution of the remaining groups padded with zeros solves the whole system, and the
// remaining groups of any full solution solve the reduced one (constantCombinationActiveBlocks). For
// y^2 = P with a target at y^1 and a span whose derivatives each sit at y^0 or at y^1, the y^0 block
// is never built (HANG_INVESTIGATION.md section 8 D). The returned solution is verified against every
// power of every vector, as before.
func solveLinearCombination(
	vectors []*AlgebraicFunction,
	target *AlgebraicFunction,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
) ([]*polynomial.RationalFunc, bool) {
	return solveLinearCombinationInField(vectors, target, ext, D, nil)
}

// solveLinearCombinationInField is solveLinearCombination over the constant field K of field
// (Ferratica-ggwov). The c_i are constants of K (Trager Ch.4 p.266: the computation is over
// K), so when K has algebraic constants the system is eliminated in K
// (polynomial.SolveLinearSystemAugmentedWithField: zero tests modulo the minimal polynomials), every
// coefficient must have a denominator CERTIFIED nonzero in K, and the final check tests the
// residual for zero in K. Field-blind, the solve pivoted on entries that are zero in K and returned
// coefficients that divide by zero there (c0 = 1/(a^2-2) for (a^2-2) c0 + c1 = 1 over Q(sqrt 2),
// accepted by the syntactic check), and it missed solutions whose residual vanishes only modulo the
// minimal polynomial. A nil field, or one without algebraic constants, is the field-blind solve,
// which is exact over Q(params).
func solveLinearCombinationInField(
	vectors []*AlgebraicFunction,
	target *AlgebraicFunction,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]*polynomial.RationalFunc, bool) {
	if !constantFieldHasRelations(field) {
		field = nil
	}
	n := len(vectors)
	if n == 0 || target == nil {
		return nil, false
	}
	// A nil vector is a derivative the caller failed to compute, not a zero one: decline rather
	// than solve over a silently smaller span.
	for _, v := range vectors {
		if v == nil {
			return nil, false
		}
	}
	baseVar := "x"
	if ext != nil && ext.BaseVar != "" {
		baseVar = ext.BaseVar
	}

	allExps := constantCombinationExps(vectors, target)
	active, exps := allUnknowns(n), allExps
	if solveLinearCombinationDropsZeroBlocks {
		active, exps = constantCombinationActiveBlocks(vectors, target)
	}
	if solveLinearCombinationTrace != nil {
		solveLinearCombinationTrace(n, len(active), len(allExps), len(exps))
	}

	sol := make([]*polynomial.RationalFunc, n)
	for i := range sol {
		sol[i] = polynomial.NewRationalZero()
	}
	if len(exps) > 0 {
		sub, ok := solveConstantCombinationBlocks(vectors, target, active, exps, baseVar, D, field)
		if !ok {
			return nil, false
		}
		for j, i := range active {
			sol[i] = sub[j]
		}
	}

	for i := range sol {
		if !isConstantInDerivation(sol[i], D) || !constantDefinedInField(sol[i], field) {
			return nil, false
		}
	}
	// Verify the solution against every power of every vector and of the target.
	for _, exp := range allExps {
		terms := make([]*polynomial.RationalFunc, n)
		for i, v := range vectors {
			terms[i] = constantCombinationCoeff(v, exp)
		}
		if !verifyConstantLinearCombinationInField(terms, coeffAtPolyOverField(target.Rep, exp), sol, field) {
			return nil, false
		}
	}
	return sol, true
}

// solveConstantCombinationBlocks solves the blocks of the powers exps for the unknowns active only
// (columns of the other unknowns are zero there): one coefficient per active unknown, or ok=false
// when the blocks have no solution in constants.
func solveConstantCombinationBlocks(
	vectors []*AlgebraicFunction,
	target *AlgebraicFunction,
	active, exps []int,
	baseVar string,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]*polynomial.RationalFunc, bool) {
	m := len(active)
	var rows [][]*polynomial.RationalFunc
	var rhs []*polynomial.RationalFunc
	for _, exp := range exps {
		terms := make([]*polynomial.RationalFunc, m)
		for j, i := range active {
			terms[j] = constantCombinationCoeff(vectors[i], exp)
		}
		expRows, expRHS, ok := buildConstantLinearEquations(terms, coeffAtPolyOverField(target.Rep, exp), baseVar, D)
		if !ok {
			return nil, false
		}
		rows = append(rows, expRows...)
		rhs = append(rhs, expRHS...)
	}
	sol := make([]*polynomial.RationalFunc, m)
	for j := range sol {
		sol[j] = polynomial.NewRationalZero()
	}
	if len(rows) == 0 {
		return sol, true // no constraint: the zero combination
	}
	if m == 0 {
		return nil, false
	}
	M := polynomial.NewRFMatrix(len(rows), m)
	for r := range rows {
		for j := 0; j < m; j++ {
			M.Set(r, j, rows[r][j])
		}
	}
	solved, err := solveConstantSystemInField(M, rhs, field)
	if err != nil || len(solved) != m {
		return nil, false
	}
	for j, c := range solved {
		if c != nil {
			sol[j] = c
		}
	}
	return sol, true
}

// constantFieldHasRelations reports whether field's constant field has algebraic elements, i.e.
// relations a syntactic zero test does not see (Ferratica-ggwov): a registered algebraic
// constant (AddAlgebraicConstant), or an algebraic tower generator with derivative zero, which is a
// constant too (AddAlgebraicExtension of a minimal polynomial with constant coefficients). Over
// Q(params) a syntactically nonzero rational function is nonzero, and the field-blind solve is exact.
func constantFieldHasRelations(field *polynomial.DifferentialField) bool {
	if field == nil {
		return false
	}
	if field.HasAlgebraicConstants() {
		return true
	}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == polynomial.ExtensionAlgebraic && ext.MinimalPoly != nil &&
			(ext.Deriv == nil || ext.Deriv.IsZero()) {
			return true
		}
	}
	return false
}

// solveConstantSystemInField solves M c = rhs over the constant field: in K, with zero tests
// modulo the minimal polynomials, when field has relations (constantFieldHasRelations); otherwise
// by the plain elimination over Q(params).
func solveConstantSystemInField(M *polynomial.RFMatrix, rhs []*polynomial.RationalFunc, field *polynomial.DifferentialField) ([]*polynomial.RationalFunc, error) {
	if !constantFieldHasRelations(field) {
		return polynomial.SolveLinearSystem(M, rhs)
	}
	aug := polynomial.NewRFMatrix(M.Rows, M.Cols+1)
	for r := 0; r < M.Rows; r++ {
		for c := 0; c < M.Cols; c++ {
			aug.Set(r, c, M.Get(r, c))
		}
		if rhs[r] != nil {
			aug.Set(r, M.Cols, rhs[r])
		}
	}
	return polynomial.SolveLinearSystemAugmentedWithField(aug, field)
}

// constantDefinedInField reports whether c is an element of the constant field: its denominator is
// CERTIFIED nonzero in K (an undecided certificate does not count). Without relations every
// syntactically nonzero denominator is nonzero.
func constantDefinedInField(c *polynomial.RationalFunc, field *polynomial.DifferentialField) bool {
	if c == nil {
		return false
	}
	if !constantFieldHasRelations(field) || c.Den == nil {
		return c.Den != nil && !c.Den.IsZero()
	}
	den := polynomial.NewRationalFunc(c.Den, polynomial.NewPolyConst(big.NewRat(1, 1)))
	return polynomial.CertifyZeroInField(den, field).Status == polynomial.ZeroInFieldNonZero
}

// constantCombinationActiveBlocks returns the unknowns and the powers of the algebraic generator that
// solveLinearCombination must solve for: those in a connected component of "unknown i occurs at power
// k" (vectors[i] has a nonzero y^k coefficient) that contains a power at which the target is nonzero.
// Every other component is solved by zero. Both lists are ascending; nil when empty. A nil vector is
// the zero vector.
func constantCombinationActiveBlocks(vectors []*AlgebraicFunction, target *AlgebraicFunction) (active, exps []int) {
	n := len(vectors)
	parent := make([]int, n)
	for i := range parent {
		parent[i] = i
	}
	find := func(a int) int {
		for parent[a] != a {
			parent[a] = parent[parent[a]]
			a = parent[a]
		}
		return a
	}
	expNode := map[int]int{}
	node := func(exp int) int {
		if id, ok := expNode[exp]; ok {
			return id
		}
		parent = append(parent, len(parent))
		expNode[exp] = len(parent) - 1
		return len(parent) - 1
	}
	for i, v := range vectors {
		if v == nil {
			continue
		}
		for _, exp := range sortedPolyOverFieldExps(v.Rep) {
			if ra, rb := find(i), find(node(exp)); ra != rb {
				parent[ra] = rb
			}
		}
	}
	live := map[int]bool{}
	if target != nil {
		for _, exp := range sortedPolyOverFieldExps(target.Rep) {
			live[find(node(exp))] = true
		}
	}
	for i := 0; i < n; i++ {
		if live[find(i)] {
			active = append(active, i)
		}
	}
	for _, exp := range sortedMapKeys(expNode) {
		if live[find(expNode[exp])] {
			exps = append(exps, exp)
		}
	}
	return active, exps
}

// constantCombinationExps is every power of the algebraic generator at which a vector or the target
// has a nonzero coefficient, ascending.
func constantCombinationExps(vectors []*AlgebraicFunction, target *AlgebraicFunction) []int {
	expSet := make(map[int]struct{})
	for _, v := range vectors {
		if v != nil {
			collectPolyOverFieldExps(v.Rep, expSet)
		}
	}
	if target != nil {
		collectPolyOverFieldExps(target.Rep, expSet)
	}
	exps := make([]int, 0, len(expSet))
	for exp := range expSet {
		exps = append(exps, exp)
	}
	sort.Ints(exps)
	return exps
}

// constantCombinationCoeff is the y^exp coefficient of v; a nil vector is zero.
func constantCombinationCoeff(v *AlgebraicFunction, exp int) *polynomial.RationalFunc {
	if v == nil {
		return polynomial.NewRationalZero()
	}
	return coeffAtPolyOverField(v.Rep, exp)
}

func sortedPolyOverFieldExps(p *polynomial.PolyOverField) []int {
	set := make(map[int]struct{})
	collectPolyOverFieldExps(p, set)
	out := make([]int, 0, len(set))
	for exp := range set {
		out = append(out, exp)
	}
	sort.Ints(out)
	return out
}

func sortedMapKeys(m map[int]int) []int {
	out := make([]int, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Ints(out)
	return out
}

func allUnknowns(n int) []int {
	out := make([]int, n)
	for i := range out {
		out[i] = i
	}
	return out
}

func collectPolyOverFieldExps(p *polynomial.PolyOverField, expSet map[int]struct{}) {
	if p == nil || p.IsZero() {
		return
	}
	if p.Const != nil && !p.Const.IsZero() {
		expSet[0] = struct{}{}
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		expSet[t.Exp] = struct{}{}
	}
}

func coeffAtPolyOverField(p *polynomial.PolyOverField, exp int) *polynomial.RationalFunc {
	if p == nil || p.IsZero() {
		return polynomial.NewRationalZero()
	}
	if exp == 0 {
		if p.Const == nil {
			return polynomial.NewRationalZero()
		}
		return p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == exp {
			if t.Coeff == nil {
				return polynomial.NewRationalZero()
			}
			return t.Coeff
		}
	}
	return polynomial.NewRationalZero()
}

// isConstantRational checks if a RationalFunc is a constant (degree 0 in x).
func isConstantInDerivation(r *polynomial.RationalFunc, D *polynomial.DiffOperator) bool {
	if r == nil {
		return true
	}
	if D == nil {
		return r.IsConstant()
	}
	return polynomial.IsConstantWithDerivation(r, D)
}

type univariateFraction struct {
	num *polynomial.PolyOverField
	den *polynomial.PolyOverField
}

// buildConstantLinearEquations turns sum_i c_i*terms[i] = target, the c_i unknown constants and
// every term a rational function of baseVar over the constants, into linear equations over the
// constants: it multiplies through by a common multiple L of all the denominators and equates the
// coefficients of each power of baseVar.
//
// Any nonzero common multiple gives the same solution set, because multiplication by L != 0 is
// injective on C(baseVar). L is therefore the least common multiple when it can be computed exactly
// (lcmDenominatorCofactors), and the product of the denominators otherwise (Ferratica-
// cz847: in the Riemann-Roch search of RUBI 4.3.1.2 row 231 the product of 43 denominators had
// degree 167 where only 10 were distinct and their lcm had degree 14, and building the system took
// minutes).
func buildConstantLinearEquations(
	terms []*polynomial.RationalFunc,
	target *polynomial.RationalFunc,
	baseVar string,
	D *polynomial.DiffOperator,
) ([][]*polynomial.RationalFunc, []*polynomial.RationalFunc, bool) {
	return buildConstantLinearEquationsWith(terms, target, baseVar, D, true)
}

// buildConstantLinearEquationsWith is buildConstantLinearEquations with the choice of common
// multiple exposed: useLCM = false forces the product of the denominators (the equivalence tests
// compare the two forms).
func buildConstantLinearEquationsWith(
	terms []*polynomial.RationalFunc,
	target *polynomial.RationalFunc,
	baseVar string,
	D *polynomial.DiffOperator,
	useLCM bool,
) ([][]*polynomial.RationalFunc, []*polynomial.RationalFunc, bool) {
	n := len(terms)
	fracs := make([]univariateFraction, n+1)

	for i := 0; i < n; i++ {
		f, ok := rationalFuncToUnivariateFraction(terms[i], baseVar, D)
		if !ok {
			return nil, nil, false
		}
		fracs[i] = f
	}
	fTarget, ok := rationalFuncToUnivariateFraction(target, baseVar, D)
	if !ok {
		return nil, nil, false
	}
	fracs[n] = fTarget

	denoms := make([]*polynomial.PolyOverField, n+1)
	for i := range fracs {
		if fracs[i].den == nil || fracs[i].den.IsZero() {
			return nil, nil, false
		}
		denoms[i] = fracs[i].den
	}

	// cofactors[k] = L/d_k for one common multiple L of every denominator (target last).
	var cofactors []*polynomial.PolyOverField
	if useLCM {
		cofactors = lcmDenominatorCofactors(terms, target, baseVar)
	}
	if cofactors == nil {
		cofactors = productDenominatorCofactors(denoms)
	}

	termPolys := make([]*polynomial.PolyOverField, n)
	termMaps := make([]map[int]*polynomial.RationalFunc, n)
	expSet := make(map[int]struct{})

	for i := 0; i < n; i++ {
		termPolys[i] = fracs[i].num.Mul(cofactors[i])
		coeffs, ok := polyOverFieldCoeffMap(termPolys[i], D)
		if !ok {
			return nil, nil, false
		}
		termMaps[i] = coeffs
		for exp := range coeffs {
			expSet[exp] = struct{}{}
		}
	}

	// RHS: num_target * L/den_target
	rhsPoly := fracs[n].num.Mul(cofactors[n])
	rhsMap, ok := polyOverFieldCoeffMap(rhsPoly, D)
	if !ok {
		return nil, nil, false
	}
	for exp := range rhsMap {
		expSet[exp] = struct{}{}
	}

	if len(expSet) == 0 {
		return nil, nil, true
	}

	exps := make([]int, 0, len(expSet))
	for exp := range expSet {
		exps = append(exps, exp)
	}
	sort.Ints(exps)

	zero := polynomial.NewRationalZero()
	var rows [][]*polynomial.RationalFunc
	var rhs []*polynomial.RationalFunc

	for _, exp := range exps {
		row := make([]*polynomial.RationalFunc, n)
		allZero := true
		for i := 0; i < n; i++ {
			coeff := termMaps[i][exp]
			if coeff == nil {
				coeff = zero
			}
			row[i] = coeff
			if !coeff.IsZero() {
				allZero = false
			}
		}
		b := rhsMap[exp]
		if b == nil {
			b = zero
		}
		// A row with no unknown and a nonzero right-hand side is kept, not declared inconsistent here:
		// b may be zero in the constant field without being so syntactically (Ferratica-ggwov),
		// and only the solve knows the field. Over Q(params) the solve rejects it as before.
		if allZero && b.IsZero() {
			continue
		}
		rows = append(rows, row)
		rhs = append(rhs, b)
	}

	return rows, rhs, true
}

// productDenominatorCofactors returns, for every k, the product of all denominators except
// denoms[k]: the cofactors of L = the product of all of them. It always succeeds.
func productDenominatorCofactors(denoms []*polynomial.PolyOverField) []*polynomial.PolyOverField {
	m := len(denoms)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	prefix := make([]*polynomial.PolyOverField, m+1)
	suffix := make([]*polynomial.PolyOverField, m+1)
	prefix[0] = one
	for i := 0; i < m; i++ {
		prefix[i+1] = prefix[i].Mul(denoms[i])
	}
	suffix[m] = one
	for i := m - 1; i >= 0; i-- {
		suffix[i] = denoms[i].Mul(suffix[i+1])
	}
	cofactors := make([]*polynomial.PolyOverField, m)
	for i := 0; i < m; i++ {
		cofactors[i] = prefix[i].Mul(suffix[i+1])
	}
	return cofactors
}

// lcmDenominatorCofactors returns L/d_k as polynomials in baseVar, one for each denominator d_k of
// terms and then of target (a zero fraction has denominator 1), where L is the least common
// multiple of the d_k in Q[all variables]. A multiple there is a multiple in C[baseVar] for the
// constants C the coefficients live in. nil means "not computed" and the caller uses the product.
//
// Every cofactor comes from an exact division of L by d_k (PolyMVExactDiv fails on a nonzero
// remainder), so L = cofactor*d_k is certified for every k even when PolyMVGCD gives up and returns
// a smaller common divisor (L is then a larger common multiple, which is still correct).
func lcmDenominatorCofactors(
	terms []*polynomial.RationalFunc,
	target *polynomial.RationalFunc,
	baseVar string,
) []*polynomial.PolyOverField {
	dens := make([]*polynomial.PolyMV, 0, len(terms)+1)
	for _, r := range append(append([]*polynomial.RationalFunc(nil), terms...), target) {
		if r == nil || r.IsZero() || r.Den == nil {
			dens = append(dens, polynomial.NewPolyConst(big.NewRat(1, 1)))
			continue
		}
		dens = append(dens, r.Den)
	}
	lcm, ok := lcmPolyMV(dens)
	if !ok {
		return nil
	}
	cofactors := make([]*polynomial.PolyOverField, len(dens))
	for k, d := range dens {
		q, err := polynomial.PolyMVExactDiv(lcm, d)
		if err != nil || q == nil || q.IsZero() {
			return nil
		}
		p, err := polynomial.PolyMVToPolyOverFieldByVar(q, baseVar)
		if err != nil || p == nil || p.IsZero() {
			return nil
		}
		cofactors[k] = p
	}
	return cofactors
}

// lcmPolyMV is a common multiple of dens, the least one when PolyMVGCD decides every gcd: a
// denominator that already divides the running multiple (a repeated or nested one) is skipped,
// and otherwise the multiple is extended by d/gcd(multiple, d).
func lcmPolyMV(dens []*polynomial.PolyMV) (*polynomial.PolyMV, bool) {
	if len(dens) == 0 || dens[0] == nil || dens[0].IsZero() {
		return nil, false
	}
	lcm := dens[0]
	for _, d := range dens[1:] {
		if d == nil || d.IsZero() {
			return nil, false
		}
		if _, err := polynomial.PolyMVExactDiv(lcm, d); err == nil {
			continue
		}
		g := polynomial.PolyMVGCD(lcm, d)
		if g == nil || g.IsZero() {
			return nil, false
		}
		dOverG, err := polynomial.PolyMVExactDiv(d, g)
		if err != nil || dOverG == nil {
			return nil, false
		}
		lcm = lcm.Mul(dOverG)
	}
	return lcm, true
}

func verifyConstantLinearCombination(
	terms []*polynomial.RationalFunc,
	target *polynomial.RationalFunc,
	coeffs []*polynomial.RationalFunc,
) bool {
	return verifyConstantLinearCombinationInField(terms, target, coeffs, nil)
}

// verifyConstantLinearCombinationInField checks sum coeffs[i]*terms[i] = target, in the constant
// field of field when it has relations (a residual zero only modulo a minimal polynomial is zero in
// K; IsZeroInField proves zero or answers false), syntactically otherwise (Ferratica-ggwov).
func verifyConstantLinearCombinationInField(
	terms []*polynomial.RationalFunc,
	target *polynomial.RationalFunc,
	coeffs []*polynomial.RationalFunc,
	field *polynomial.DifferentialField,
) bool {
	if len(terms) != len(coeffs) {
		return false
	}

	sum := polynomial.NewRationalZero()
	for i := range terms {
		ci := coeffs[i]
		if ci == nil || ci.IsZero() {
			continue
		}
		ti := terms[i]
		if ti == nil || ti.IsZero() {
			continue
		}
		sum = sum.Add(ci.Mul(ti))
	}

	if target == nil {
		target = polynomial.NewRationalZero()
	}

	diff := sum.Sub(target)
	if constantFieldHasRelations(field) {
		return polynomial.IsZeroInField(diff, field)
	}
	return diff.IsZero()
}

func rationalFuncToUnivariateFraction(r *polynomial.RationalFunc, baseVar string, D *polynomial.DiffOperator) (univariateFraction, bool) {
	if r == nil || r.IsZero() {
		return univariateFraction{
			num: polynomial.NewPolyOverFieldZero(),
			den: polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()),
		}, true
	}

	if baseVar == "" {
		baseVar = "x"
	}

	num, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, baseVar)
	if err != nil {
		return univariateFraction{}, false
	}
	den, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, baseVar)
	if err != nil {
		return univariateFraction{}, false
	}
	if den.IsZero() {
		return univariateFraction{}, false
	}
	if !polyOverFieldCoeffsAreConstants(num, D) || !polyOverFieldCoeffsAreConstants(den, D) {
		return univariateFraction{}, false
	}
	return univariateFraction{num: num, den: den}, true
}

func polyOverFieldCoeffsAreConstants(p *polynomial.PolyOverField, D *polynomial.DiffOperator) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Const != nil && !p.Const.IsZero() && !isConstantInDerivation(p.Const, D) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() && !isConstantInDerivation(t.Coeff, D) {
			return false
		}
	}
	return true
}

func polyOverFieldCoeffMap(p *polynomial.PolyOverField, D *polynomial.DiffOperator) (map[int]*polynomial.RationalFunc, bool) {
	if p == nil || p.IsZero() {
		return map[int]*polynomial.RationalFunc{}, true
	}
	if !polyOverFieldCoeffsAreConstants(p, D) {
		return nil, false
	}
	m := make(map[int]*polynomial.RationalFunc)
	if p.Const != nil && !p.Const.IsZero() {
		m[0] = p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		m[t.Exp] = t.Coeff
	}
	return m, true
}
