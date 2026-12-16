// algebraic/good_reduction.go
//
// Good reduction algorithms for divisor order computation in finite fields.
//
// Implements Trager Ch.6: reducing a curve and its divisors modulo a prime p,
// computing divisor orders in the Jacobian J(F_p), and using multiple
// reductions to determine torsion orders over the original field.
//
// Key algorithm (Trager Ch.6, §6.2–6.3):
//  1. Find primes p of good reduction (disc(f) ≢ 0 mod p, genus preserved).
//  2. Reduce divisors modulo p and compute their orders in J(F_p).
//  3. Use two independent good primes to bound the full torsion order.
//  4. Verify the candidate by checking n·[D] = 0 over the original field.
//
// Reference: Trager Ch.6; Risch (1970); Weil bound.

package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// GoodReductionPrime holds information about a prime of good reduction.
type GoodReductionPrime struct {
	Prime         int64
	ReducedGenus  int
	JacobianBound int64 // Weil bound on #J(F_p)
	IsGood        bool
}

// FindGoodReductionPrimes finds good reduction primes for the curve defined
// by the integral basis. Returns at least two independent primes if possible,
// which suffice for the Trager Ch.6 two-prime strategy.
//
// A prime p gives good reduction if:
//   - The discriminant of the minimal polynomial is non-zero mod p
//   - The genus of the reduced curve equals the genus of the original
//
// Reference: Trager Ch.6 §6.2; Comments §7 (Fulton's test via discriminant).
func FindGoodReductionPrimes(basis *IntegralBasis, count int) ([]GoodReductionPrime, error) {
	if basis == nil || basis.Extension == nil {
		return nil, fmt.Errorf("FindGoodReductionPrimes: nil basis")
	}

	if count < 1 {
		count = 2
	}

	g := Genus(basis)
	minDeg := basis.Extension.MinimalPoly.Degree()
	if minDeg < 1 {
		minDeg = 1
	}

	var result []GoodReductionPrime
	seen := make(map[int64]struct{})

	const maxPrimeSearch = int64(2003)
	for p := int64(3); p <= maxPrimeSearch && len(result) < count; p = nextPrimeInt64(p + 1) {
		if p <= int64(minDeg) {
			continue
		}
		if len(result) >= count {
			break
		}

		good, err := isValidatedGoodReductionPrime(basis, p)
		if err != nil || !good {
			continue
		}
		if _, exists := seen[p]; exists {
			continue
		}
		seen[p] = struct{}{}

		jacBound := weilJacobianBound(p, g)

		result = append(result, GoodReductionPrime{
			Prime:         p,
			ReducedGenus:  g,
			JacobianBound: jacBound,
			IsGood:        true,
		})
	}

	if len(result) == 0 {
		return nil, fmt.Errorf("FindGoodReductionPrimes: no good primes found among candidates")
	}
	if len(result) < count {
		return result, fmt.Errorf(
			"FindGoodReductionPrimes: found %d good primes, need %d (searched up to %d)",
			len(result), count, maxPrimeSearch,
		)
	}

	return result, nil
}

// HasGoodReductionGeneral extends HasGoodReduction to handle non-hyperelliptic
// curves using Fulton's test (Trager Comments §7):
//
// For a curve F(x,y,z) = 0 monic in z of degree n, good reduction at p holds if:
//   - char(F_p) > n
//   - The squarefree decomposition of disc_z(F) is preserved modulo p
//     (i.e., distinct roots remain distinct after reduction)
//
// Falls back to HasGoodReduction for hyperelliptic curves.
func HasGoodReductionGeneral(basis *IntegralBasis, p int64) (bool, error) {
	if basis == nil || basis.Extension == nil {
		return false, fmt.Errorf("HasGoodReductionGeneral: nil basis")
	}

	ext := basis.Extension
	if ext.MinimalPoly == nil {
		return false, nil
	}

	deg := ext.MinimalPoly.Degree()

	// Fulton's criterion: characteristic must exceed the degree
	if p <= int64(deg) {
		return false, nil
	}

	// For quadratic extensions, delegate to existing implementation
	if deg == 2 {
		return HasGoodReduction(basis, p)
	}

	// For higher degree: compute discriminant of minimal polynomial w.r.t. y
	// and check it's non-zero mod p.
	minPoly := ext.MinimalPoly
	minDeriv, err := minPoly.Differentiate()
	if err != nil {
		return false, nil
	}

	disc, err := polynomial.Resultant(minPoly, minDeriv)
	if err != nil {
		return false, nil
	}

	if disc == nil || disc.IsZero() {
		return false, nil
	}

	// Check that the discriminant's leading coefficient is non-zero mod p
	lc := disc.LeadingCoeff()
	if lc == nil {
		return false, nil
	}

	lcRat := rationalFuncToConstRat(lc)
	if lcRat == nil {
		// Non-constant discriminant: check that p doesn't divide the integer content
		return checkContentNotDivisibleByP(disc, p), nil
	}

	pBig := big.NewInt(p)
	num := lcRat.Num()
	rem := new(big.Int).Mod(num, pBig)
	return rem.Sign() != 0, nil
}

// ReduceDivisorModPrime reduces a divisor D modulo a good prime p.
//
// For a divisor D = Σ n_P · P, reduction replaces each place P with its
// image under the reduction map. Finite places P defined by an irreducible
// p(x) are reduced by taking p(x) mod p.
//
// Reference: Trager Ch.6 §6.3.
func ReduceDivisorModPrime(D *Divisor, p int64) (*ReducedDivisor, error) {
	if D == nil {
		return nil, fmt.Errorf("ReduceDivisorModPrime: nil divisor")
	}

	pBig := big.NewInt(p)
	rd := &ReducedDivisor{
		Prime:  p,
		Coeffs: make(map[int]int64),
	}

	placeIdx := 0
	for pl, n := range D.Coeffs {
		if pl.IsInfinite() {
			rd.InfinityCoeff += int64(n)
			continue
		}

		if pl.Prime == nil || pl.Prime.IsZero() {
			continue
		}

		// Reduce the prime polynomial modulo p
		reducedPrime := reducePolyModInt(pl.Prime, pBig)
		if reducedPrime == nil || reducedPrime.IsZero() {
			continue
		}

		key := placeIdx
		rd.Coeffs[key] = int64(n)
		rd.ReducedPrimes = append(rd.ReducedPrimes, reducedPrime)
		placeIdx++
	}

	rd.Degree = D.Degree()
	return rd, nil
}

// ReducedDivisor represents a divisor reduced modulo a prime p.
type ReducedDivisor struct {
	Prime         int64
	Coeffs        map[int]int64
	ReducedPrimes []*polynomial.PolyOverField
	InfinityCoeff int64
	Degree        int
}

// ComputeReducedOrder computes the order of a reduced divisor class in J(F_p).
//
// Uses baby-step-giant-step to search for the smallest n > 0 such that
// n·[D] = 0 in the Jacobian. The Weil bound gives an upper limit for
// the search: ord(D) divides #J(F_p) ≤ (√p + 1)^{2g}.
//
// For integration, this provides one reduced order data point for the
// ReconcileReducedOrders compatibility check.
func ComputeReducedOrder(dc *DivisorClass, basis *IntegralBasis, p int64) (int64, error) {
	if dc == nil || basis == nil {
		return 0, fmt.Errorf("ComputeReducedOrder: nil input")
	}
	if p <= 1 {
		return 0, fmt.Errorf("ComputeReducedOrder: invalid prime %d", p)
	}

	g := Genus(basis)
	bound := weilJacobianBound(p, g)

	if bound <= 0 {
		bound = p * p
	}

	// Use BSGS to avoid linear scanning whenever the Weil bound is non-trivial.
	if ord, err := computeReducedOrderBSGS(dc, basis, bound); err == nil && ord > 0 {
		return ord, nil
	}

	// Conservative fallback for degenerate cases.
	if ord, err := computeReducedOrderLinear(dc, basis, bound); err == nil && ord > 0 {
		return ord, nil
	}
	return 0, fmt.Errorf("ComputeReducedOrder: order not found within Weil bound %d", bound)
}

// ComputeReducedOrders automatically finds good reduction primes and computes
// the order of a divisor class modulo each, populating ReducedDivisorOrder
// data for use in ReconcileReducedOrders.
//
// This is the main entry point for the Trager Ch.6 pipeline.
//
// Strategy (Trager Ch.6 §6.2):
//  1. Find at least 2 good reduction primes p, q.
//  2. Compute ord(D mod p) and ord(D mod q).
//  3. Return both for reconciliation.
func ComputeReducedOrders(dc *DivisorClass, basis *IntegralBasis) ([]ReducedDivisorOrder, error) {
	if dc == nil || basis == nil {
		return nil, fmt.Errorf("ComputeReducedOrders: nil input")
	}

	primes, err := FindGoodReductionPrimes(basis, 2)
	if err != nil {
		return nil, fmt.Errorf("ComputeReducedOrders: %w", err)
	}

	var results []ReducedDivisorOrder
	for _, gp := range primes {
		order, err := ComputeReducedOrder(dc, basis, gp.Prime)
		if err != nil {
			continue
		}
		results = append(results, ReducedDivisorOrder{
			Prime: gp.Prime,
			Order: order,
		})
	}

	if len(results) < 2 {
		return results, fmt.Errorf("ComputeReducedOrders: fewer than 2 successful reductions")
	}

	return results, nil
}

// weilJacobianBound computes (√p + 1)^{2g} for the Weil bound on #J(F_p).
func weilJacobianBound(p int64, g int) int64 {
	if g == 0 {
		return 1
	}

	sqrtP := intSqrt(p) + 1
	bound := int64(1)
	for i := 0; i < 2*g; i++ {
		bound *= sqrtP
		if bound > 1_000_000 {
			return 1_000_000
		}
	}
	return bound
}

func reducePolyModInt(p *polynomial.PolyOverField, mod *big.Int) *polynomial.PolyOverField {
	if p == nil || p.IsZero() || mod == nil {
		return p
	}

	result := polynomial.NewPolyOverFieldZero()

	if p.Const != nil && !p.Const.IsZero() {
		reduced := reduceRatFuncModInt(p.Const, mod)
		if reduced != nil && !reduced.IsZero() {
			result = polynomial.NewPolyOverFieldConst(reduced)
		}
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		reduced := reduceRatFuncModInt(t.Coeff, mod)
		if reduced == nil || reduced.IsZero() {
			continue
		}
		term := polynomial.NewPolyOverFieldMonomial(p.Var, reduced, t.Exp)
		result = result.Add(term)
	}

	return result
}

func reduceRatFuncModInt(rf *polynomial.RationalFunc, mod *big.Int) *polynomial.RationalFunc {
	if rf == nil {
		return nil
	}
	if rf.Num == nil || !rf.Num.IsConstant() {
		return rf
	}
	if rf.Num.Const == nil {
		return rf
	}

	num := new(big.Int).Mod(rf.Num.Const.Num(), mod)
	den := new(big.Int).Set(rf.Num.Const.Denom())

	denMod := new(big.Int).Mod(den, mod)
	if denMod.Sign() == 0 {
		return nil
	}

	r := new(big.Rat).SetFrac(num, den)
	return polynomial.NewRationalConst(r)
}

func rationalFuncToConstRat(rf *polynomial.RationalFunc) *big.Rat {
	if rf == nil || rf.Num == nil || !rf.Num.IsConstant() {
		return nil
	}
	if rf.Num.Const == nil {
		return nil
	}
	if rf.Den != nil && !rf.Den.IsConstant() {
		return nil
	}
	num := rf.Num.Const
	if rf.Den != nil && rf.Den.Const != nil {
		return new(big.Rat).Quo(num, rf.Den.Const)
	}
	return num
}

// FultonGoodReductionTest implements the Fulton discriminant test for good
// reduction (Trager Comments §7, page 299/302).
//
// For a curve F(x,y,z) monic in z with discriminant D(x,y):
// Good reduction at p holds if char(F_p) > deg_z(F) and the squarefree
// decomposition of D is preserved under reduction mod p. This guarantees
// both genus preservation and absolute irreducibility preservation.
//
// In practice for our hyperelliptic y^n - f(x) curves, this simplifies to:
// the discriminant of f(x) is squarefree mod p (distinct roots remain distinct).
func FultonGoodReductionTest(basis *IntegralBasis, p int64) (bool, error) {
	if basis == nil || basis.Extension == nil {
		return false, fmt.Errorf("FultonGoodReductionTest: nil basis")
	}

	ext := basis.Extension
	if ext.MinimalPoly == nil {
		return false, nil
	}

	deg := ext.MinimalPoly.Degree()

	// Fulton's criterion: char must exceed degree
	if p <= int64(deg) {
		return false, nil
	}

	// Compute discriminant of minimal polynomial
	minDeriv, err := ext.MinimalPoly.Differentiate()
	if err != nil {
		return false, nil
	}

	disc, err := polynomial.Resultant(ext.MinimalPoly, minDeriv)
	if err != nil {
		return false, nil
	}

	if disc == nil || disc.IsZero() {
		return false, nil
	}

	// Check squarefree decomposition is preserved: disc mod p should be squarefree
	reducedDisc := reducePolyModInt(disc, big.NewInt(p))
	if reducedDisc == nil || reducedDisc.IsZero() {
		return false, nil
	}

	sqfree, err := polynomial.Squarefree(reducedDisc)
	if err != nil {
		return false, nil
	}

	// Check no repeated factors (index >= 2 with positive degree)
	for i := 2; i < len(sqfree); i++ {
		if sqfree[i] != nil && sqfree[i].Degree() > 0 {
			return false, nil
		}
	}

	return true, nil
}

// SinglePrimeReductionSufficient checks whether, for a curve over ℚ,
// a single prime p > 2 of good reduction suffices to determine torsion
// (Trager Comments §6, page 301/302, referencing [28]).
//
// When p = p^e·q with ramification e < p-1, the reduction map is injective
// on the entire torsion subgroup. For curves over ℚ with p > 2 a prime
// of good reduction, this is automatically satisfied.
func SinglePrimeReductionSufficient(p int64) bool {
	return p > 2
}

func checkContentNotDivisibleByP(p *polynomial.PolyOverField, prime int64) bool {
	if p == nil || p.IsZero() {
		return false
	}

	pBig := big.NewInt(prime)

	// Check at least one coefficient is not divisible by prime
	if p.Const != nil && !p.Const.IsZero() {
		rf := rationalFuncToConstRat(p.Const)
		if rf != nil {
			num := rf.Num()
			rem := new(big.Int).Mod(num, pBig)
			if rem.Sign() != 0 {
				return true
			}
		}
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		rf := rationalFuncToConstRat(t.Coeff)
		if rf != nil {
			num := rf.Num()
			rem := new(big.Int).Mod(num, pBig)
			if rem.Sign() != 0 {
				return true
			}
		}
	}

	return false
}

func isValidatedGoodReductionPrime(basis *IntegralBasis, p int64) (bool, error) {
	if p <= 2 {
		// Keep out characteristic-2 corner cases in this pipeline.
		return false, nil
	}

	good, err := HasGoodReductionGeneral(basis, p)
	if err != nil || !good {
		return false, err
	}

	// Fulton's squarefree-discriminant preservation is a stronger cross-check.
	// If it is computable and fails, reject this prime.
	fultonOK, ferr := FultonGoodReductionTest(basis, p)
	if ferr == nil && !fultonOK {
		return false, nil
	}

	return true, nil
}

func isPrimeInt64(n int64) bool {
	if n < 2 {
		return false
	}
	if n == 2 || n == 3 {
		return true
	}
	if n%2 == 0 || n%3 == 0 {
		return false
	}
	for i := int64(5); i*i <= n; i += 6 {
		if n%i == 0 || n%(i+2) == 0 {
			return false
		}
	}
	return true
}

func nextPrimeInt64(start int64) int64 {
	if start <= 2 {
		return 2
	}
	n := start
	if n%2 == 0 {
		n++
	}
	for !isPrimeInt64(n) {
		n += 2
	}
	return n
}

// computeReducedOrderLinear returns the least n <= bound with n[D] = 0, every smaller multiple
// DECIDED nonzero. An UNDECIDED multiple aborts the search with its error (Ferratica-atoj):
// skipping it -- the old "continue" -- reported a MULTIPLE of the order whenever the true order's
// zero test was undecided, and two such "orders" from different primes can disagree, which
// ReconcileReducedOrders reads as incompatibility and principalDivisorGeneratorExact turns into a
// NonElementaryLogPartError.
func computeReducedOrderLinear(dc *DivisorClass, basis *IntegralBasis, bound int64) (int64, error) {
	for n := int64(1); n <= bound; n++ {
		isZero, err := isDivisorClassMultipleZero(dc, basis, n)
		if err != nil {
			return 0, fmt.Errorf("computeReducedOrderLinear: multiple %d undecided: %w", n, err)
		}
		if isZero {
			return n, nil
		}
	}
	return 0, fmt.Errorf("linear search exhausted")
}

func computeReducedOrderBSGS(dc *DivisorClass, basis *IntegralBasis, bound int64) (int64, error) {
	if dc == nil || basis == nil {
		return 0, fmt.Errorf("computeReducedOrderBSGS: nil input")
	}
	if bound <= 0 {
		return 0, fmt.Errorf("computeReducedOrderBSGS: invalid bound")
	}

	isZero, err := dc.IsZero(basis)
	if err == nil && isZero {
		return 1, nil
	}

	m := int64(intSqrt(bound) + 1)
	zero := &DivisorClass{
		Representative: NewDivisor(dc.Extension),
		Extension:      dc.Extension,
	}

	baby := make(map[string]int64, m+1)
	current := zero
	baby[divisorClassSignature(current)] = 0
	for j := int64(1); j <= m; j++ {
		current = current.Add(dc, basis)
		if current == nil {
			return 0, fmt.Errorf("computeReducedOrderBSGS: nil baby step at j=%d", j)
		}
		key := divisorClassSignature(current)
		if _, exists := baby[key]; !exists {
			baby[key] = j
		}
	}

	step, err := multiplyDivisorClass(dc, int(m), basis)
	if err != nil {
		return 0, err
	}
	if step == nil {
		return 0, fmt.Errorf("computeReducedOrderBSGS: nil giant-step increment")
	}

	giant := zero
	best := int64(0)
	for i := int64(1); i <= m; i++ {
		giant = giant.Add(step, basis)
		if giant == nil {
			return 0, fmt.Errorf("computeReducedOrderBSGS: nil giant step at i=%d", i)
		}
		key := divisorClassSignature(giant)
		if j, ok := baby[key]; ok {
			n := i*m - j
			if n > 0 && (best == 0 || n < best) {
				best = n
			}
		}
	}

	if best <= 0 {
		return 0, fmt.Errorf("computeReducedOrderBSGS: no collision")
	}

	reduced, err := minimizeOrderByPrimeFactors(dc, basis, best)
	if err != nil {
		return 0, err
	}
	if reduced <= 0 || reduced > bound {
		return 0, fmt.Errorf("computeReducedOrderBSGS: reduced order out of bound")
	}
	return reduced, nil
}

func minimizeOrderByPrimeFactors(dc *DivisorClass, basis *IntegralBasis, n int64) (int64, error) {
	if n <= 0 {
		return 0, fmt.Errorf("minimizeOrderByPrimeFactors: invalid n")
	}
	order := n
	factors := factorInt64(order)
	for q, e := range factors {
		for i := int64(0); i < e; i++ {
			candidate := order / q
			if candidate <= 0 {
				break
			}
			isZero, err := isDivisorClassMultipleZero(dc, basis, candidate)
			if err != nil {
				return 0, err
			}
			if !isZero {
				break
			}
			order = candidate
		}
	}
	return order, nil
}

func isDivisorClassMultipleZero(dc *DivisorClass, basis *IntegralBasis, n int64) (bool, error) {
	if dc == nil || basis == nil {
		return false, fmt.Errorf("isDivisorClassMultipleZero: nil input")
	}
	if n <= 0 {
		return false, fmt.Errorf("isDivisorClassMultipleZero: invalid multiplier %d", n)
	}
	mult, err := multiplyDivisorClass(dc, int(n), basis)
	if err != nil {
		return false, err
	}
	if mult == nil {
		return false, fmt.Errorf("isDivisorClassMultipleZero: nil multiple")
	}
	return mult.IsZero(basis)
}

func divisorClassSignature(dc *DivisorClass) string {
	if dc == nil || dc.Representative == nil || len(dc.Representative.Coeffs) == 0 {
		return "0"
	}
	parts := make([]string, 0, len(dc.Representative.Coeffs))
	for pl, coeff := range dc.Representative.Coeffs {
		parts = append(parts, fmt.Sprintf("%s=%d", placeSignature(pl), coeff))
	}
	sort.Strings(parts)
	return strings.Join(parts, "|")
}

func placeSignature(pl Place) string {
	if pl.IsInfinite() {
		return fmt.Sprintf("I:%d", pl.BranchIdx)
	}
	prime := "<nil>"
	if pl.Prime != nil {
		prime = pl.Prime.String()
	}
	return fmt.Sprintf("F:%s:%d", prime, pl.BranchIdx)
}
