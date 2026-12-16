// polynomial/absolute_irreducibility.go
//
// Absolute irreducibility testing for polynomials.
//
// A polynomial f ∈ K[x] is absolutely irreducible if it remains irreducible
// when viewed as a polynomial over the algebraic closure K̄. For univariate
// polynomials over ℚ, this means f is irreducible and degree ≤ 1 (linear),
// since any polynomial of degree > 1 over ℚ splits completely over ℚ̄.
//
// For bivariate polynomials F(x, y), absolute irreducibility is more subtle:
// F is absolutely irreducible iff it defines a geometrically irreducible curve.
// This is important for integration because it determines whether log arguments
// can be factored further.
//
// Key theorem (Trager Ch.3 Thm 3.4, p.259): if F is irreducible over a perfect
// field k, then F is absolutely irreducible iff k is algebraically closed in
// k(x, y). Every criterion here therefore needs irreducibility over k FIRST,
// and every verdict carries an exact certificate. A squarefree discriminant is
// not one: y^2 - 1 has the constant discriminant 4 and still factors. When no
// certificate is found the functions return ErrIrreducibilityUndecided instead
// of a verdict.

package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// ErrIrreducibilityUndecided reports that no exact certificate decided
// irreducibility either way. Declining is not a proof: it is neither
// "irreducible" nor "reducible".
var ErrIrreducibilityUndecided = errors.New("irreducibility undecided: no exact certificate found")

// IsAbsolutelyIrreducible tests if f(x) is absolutely irreducible.
// For univariate polynomials over ℚ:
//   - Degree 0: constants are not considered irreducible
//   - Degree 1: linear polynomials are absolutely irreducible
//   - Degree > 1: never absolutely irreducible (always split over algebraic closure)
//
// This is useful for determining if log arguments can be factored further.
func IsAbsolutelyIrreducible(f *PolyOverField) (bool, error) {
	if f == nil || f.IsZero() {
		return false, fmt.Errorf("cannot test irreducibility of zero polynomial")
	}

	deg := f.Degree()

	// Constants are not irreducible
	if deg == 0 {
		return false, nil
	}

	// Linear polynomials are absolutely irreducible
	if deg == 1 {
		return true, nil
	}

	// Higher degree univariate polynomials always factor over ℚ̄
	// (they have roots in the algebraic closure)
	return false, nil
}

// IsAbsolutelyIrreducibleInK tests if f(x) is absolutely irreducible in K[x],
// where K = ℚ(α) is an algebraic extension with the given minimal polynomial.
//
// K̄ = ℚ̄ is algebraically closed, so a univariate f ∈ K[x] is absolutely
// irreducible exactly when deg f = 1, whatever K is; minPoly and algVar do
// not affect the verdict. In particular no norm test applies: x^2 - 2 over
// ℚ(√2) has norm (x^2 - 2)^2 with a factor of degree 2, yet it splits as
// (x - √2)(x + √2) already over K.
func IsAbsolutelyIrreducibleInK(f *PolyOverField, minPoly *PolyOverField, algVar string) (bool, error) {
	if f == nil || f.IsZero() {
		return false, fmt.Errorf("cannot test irreducibility of zero polynomial")
	}
	return f.Degree() == 1, nil
}

// IsAbsolutelyIrreducibleByDegreeGCD applies the Trager Ch.3 degree-gcd criterion:
// if gcd(deg_x(F), deg_y(F)) = 1, then [K^0 : K] must be 1, so F is absolutely
// irreducible (assuming F is irreducible over K).
//
// More generally, compute d = gcd of the degrees of all monomials x^i y^j
// appearing in F (taking gcd over all i and j values). If d = 1, F is
// absolutely irreducible.
//
// Reference: Trager Ch.3, degree divisibility remark after Corollary 3.5.
func IsAbsolutelyIrreducibleByDegreeGCD(F *PolyOverField, xVar, yVar string) bool {
	if F == nil || F.IsZero() {
		return false
	}

	degX := 0
	degY := 0
	collectDegrees(F, xVar, yVar, &degX, &degY)

	if degX == 0 && degY == 0 {
		return false
	}

	g := gcdIntAI(degX, degY)
	return g == 1
}

func collectDegrees(p *PolyOverField, xVar, yVar string, maxX, maxY *int) {
	if p == nil {
		return
	}
	if p.Var == xVar {
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp > *maxX {
				*maxX = t.Exp
			}
			if t.Coeff != nil {
				collectDegreesInRF(t.Coeff, yVar, maxY)
			}
		}
		if p.Const != nil {
			collectDegreesInRF(p.Const, yVar, maxY)
		}
	} else if p.Var == yVar {
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp > *maxY {
				*maxY = t.Exp
			}
			if t.Coeff != nil {
				collectDegreesInRF(t.Coeff, xVar, maxX)
			}
		}
		if p.Const != nil {
			collectDegreesInRF(p.Const, xVar, maxX)
		}
	}
}

func collectDegreesInRF(rf *RationalFunc, targetVar string, maxDeg *int) {
	if rf == nil {
		return
	}
	if rf.Num != nil {
		d := polyMVDegreeIn(rf.Num, targetVar)
		if d > *maxDeg {
			*maxDeg = d
		}
	}
}

func polyMVDegreeIn(p *PolyMV, targetVar string) int {
	if p == nil {
		return 0
	}
	if p.Var == targetVar {
		return p.Degree()
	}
	maxD := 0
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil {
			d := polyMVDegreeIn(t.Coeff, targetVar)
			if d > maxD {
				maxD = d
			}
		}
	}
	// p.Const is *big.Rat (a scalar), so it contributes degree 0 in any variable.
	return maxD
}

func gcdIntAI(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// IsBinomialIrreducible tests irreducibility of x^n - a over a field K.
//
// By Trager Ch.3 Theorem 3.6: x^n - a is irreducible in K[x] provided:
//   - For all primes p | n: a ∉ K^p (a is not a p-th power in K)
//   - If 4 | n: a ∉ -4·K^4
//
// For K = ℚ, this checks that a is not a perfect p-th power rational for any
// prime p dividing n, and if 4 | n, that a ≠ -4·r^4 for any rational r.
func IsBinomialIrreducible(n int, a *big.Rat) bool {
	if n <= 1 || a == nil || a.Sign() == 0 {
		return false
	}

	for p := 2; p <= n; p++ {
		if !isPrime(p) || n%p != 0 {
			continue
		}
		if isRationalPthPower(a, p) {
			return false
		}
	}

	if n%4 == 0 {
		neg4 := new(big.Rat).SetFrac64(-4, 1)
		if a.Cmp(neg4) == 0 {
			return false
		}
		quotient := new(big.Rat).Quo(a, neg4)
		if isRationalPthPower(quotient, 4) {
			return false
		}
	}

	return true
}

// BinomialIrreducibleOverQx reports whether y^n - f(x) is irreducible over Q(x),
// where f is a polynomial with rational coefficients, via Capelli's theorem
// (Trager Ch.3 Thm 3.6): y^n - a is irreducible over a field K iff a ∉ K^p for
// every prime p | n, and (if 4 | n) a ∉ -4·K^4. Here K = Q(x), a = f.
//
// `decided` is false when the criterion cannot be evaluated exactly (f is not a
// rational-coefficient polynomial, or a squarefree-factorization failure); the
// caller must then fall back to general factorization. When decided is true,
// `irreducible` is exact. This lets the algebraic function-algebra detector skip
// the expensive bivariate factorization for the common (irreducible) simple-
// radical case (Ferratica-jzdf).
func BinomialIrreducibleOverQx(n int, f *PolyOverField) (irreducible bool, decided bool) {
	if n <= 1 || f == nil || f.IsZero() {
		return false, false
	}
	if !polyOverFieldHasConstantCoeffs(f) {
		return false, false
	}
	for p := 2; p <= n; p++ {
		if !isPrime(p) || n%p != 0 {
			continue
		}
		isPth, ok := polyIsPthPowerOverQx(f, p)
		if !ok {
			return false, false
		}
		if isPth {
			return false, true // f is a p-th power ⇒ y^n - f is reducible
		}
	}
	if n%4 == 0 {
		// Reducible if f ∈ -4·Q(x)^4, i.e. f·(-1/4) is a 4th power.
		scaled := f.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 4))))
		isPth, ok := polyIsPthPowerOverQx(scaled, 4)
		if !ok {
			return false, false
		}
		if isPth {
			return false, true
		}
	}
	return true, true
}

// polyOverFieldHasConstantCoeffs reports whether every coefficient of f is a
// constant (rational), i.e. f is a univariate rational polynomial in its own
// variable with no dependence on any other tower variable.
func polyOverFieldHasConstantCoeffs(f *PolyOverField) bool {
	if f == nil {
		return false
	}
	if f.Const != nil && !f.Const.IsConstant() {
		return false
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Coeff == nil || !t.Coeff.IsConstant() {
			return false
		}
	}
	return true
}

// polyIsPthPowerOverQx reports whether f is a p-th power in Q(x): exactly when
// the leading coefficient is a p-th power in Q and every irreducible factor's
// multiplicity is divisible by p. ok is false if the test cannot be evaluated.
func polyIsPthPowerOverQx(f *PolyOverField, p int) (isPth bool, ok bool) {
	lc, good := rationalFuncAsRat(f.LeadingCoeff())
	if !good {
		return false, false
	}
	if !isRationalPthPower(lc, p) {
		return false, true
	}
	sqfree, err := Squarefree(f)
	if err != nil {
		return false, false
	}
	// Squarefree returns the content at index 0 and the product of multiplicity-k
	// irreducible factors at index k. f is a p-th power iff every present
	// multiplicity is divisible by p.
	for k := 1; k < len(sqfree); k++ {
		if sqfree[k] != nil && sqfree[k].Degree() > 0 && k%p != 0 {
			return false, true
		}
	}
	return true, true
}

func isPrime(n int) bool {
	if n < 2 {
		return false
	}
	if n == 2 || n == 3 {
		return true
	}
	if n%2 == 0 || n%3 == 0 {
		return false
	}
	for i := 5; i*i <= n; i += 6 {
		if n%i == 0 || n%(i+2) == 0 {
			return false
		}
	}
	return true
}

func isRationalPthPower(r *big.Rat, p int) bool {
	if r == nil || r.Sign() == 0 {
		return true
	}
	if p <= 0 {
		return false
	}
	num := new(big.Int).Set(r.Num())
	den := new(big.Int).Set(r.Denom())
	return isIntPthPower(num, p) && isIntPthPower(den, p)
}

// isIntPthPower reports whether n = m^p for some integer m. A negative n is a
// p-th power only for odd p (-8 = (-2)^3); for even p it never is, so
// x^2 + 1 = x^2 - (-1) stays irreducible under Capelli (Trager Thm 3.6, p.261).
func isIntPthPower(n *big.Int, p int) bool {
	if n.Sign() == 0 {
		return true
	}
	if n.Sign() < 0 && p%2 == 0 {
		return false
	}
	abs := new(big.Int).Abs(n)
	if p == 2 {
		root := new(big.Int).Sqrt(abs)
		return new(big.Int).Mul(root, root).Cmp(abs) == 0
	}
	pBig := big.NewInt(int64(p))
	lo := big.NewInt(1)
	hi := new(big.Int).Set(abs)
	for lo.Cmp(hi) <= 0 {
		mid := new(big.Int).Add(lo, hi)
		mid.Rsh(mid, 1)
		power := new(big.Int).Exp(mid, pBig, nil)
		cmp := power.Cmp(abs)
		if cmp == 0 {
			return true
		} else if cmp < 0 {
			lo.Add(mid, big.NewInt(1))
		} else {
			hi.Sub(mid, big.NewInt(1))
		}
	}
	return false
}

// IsIrreducibleBivariate tests if a bivariate polynomial F(x, y) is irreducible
// in ℚ[x, y]. F's main variable must be xVar or yVar, with coefficients that are
// polynomials over ℚ in the other one.
//
// Every verdict is certified; when none is found the error wraps
// ErrIrreducibilityUndecided. Write m for F's main variable, o for the other,
// n = deg_m F, and c(o) for the content (the gcd of the coefficients in ℚ[o]):
//   - reducible when deg c > 0 and n > 0, since F = c · pp(F);
//   - irreducible when F is primitive and n = 1 (a factorization would put a
//     factor of m-degree 0 into the content);
//   - irreducible when F is primitive and some specialization F(o0, m) with
//     lc_m(F)(o0) ≠ 0 is irreducible of degree n over ℚ, by certified
//     factorization. A splitting F = G·H has both factors of positive m-degree
//     (F is primitive) and both keep their m-degree at o0, so F(o0, m) would
//     split too;
//   - reducible when FactorBivariateQ returns two or more non-constant factors,
//     whose product it has verified equals F.
func IsIrreducibleBivariate(F *PolyOverField, xVar, yVar string) (bool, error) {
	if F == nil || F.IsZero() {
		return false, fmt.Errorf("cannot test irreducibility of zero polynomial")
	}
	mainVar, otherVar, _, ok := orientBivariateForSpecialization(F, xVar, yVar)
	if !ok {
		return false, fmt.Errorf("IsIrreducibleBivariate: main variable %q is neither %q nor %q", F.Var, xVar, yVar)
	}
	coeffs, ok := bivariateCoefficientsOverQ(F, otherVar)
	if !ok {
		return false, fmt.Errorf("IsIrreducibleBivariate: %s is not a polynomial over Q in %s and %s", F.String(), xVar, yVar)
	}
	content, err := univariatePolyContent(coeffs)
	if err != nil {
		return false, fmt.Errorf("IsIrreducibleBivariate: content: %w", err)
	}
	n := F.Degree()
	if n == 0 {
		// F = c(o) lies in ℚ[o].
		return univariateIrreducibleOverQCertified(content)
	}
	if content.Degree() > 0 {
		return false, nil
	}
	if n == 1 {
		return true, nil
	}

	independentOfOther := true
	for _, c := range coeffs {
		if c.Degree() > 0 {
			independentOfOther = false
			break
		}
	}
	for _, k := range tragerSpecializationSearchIntegers {
		spec := specializePolyOverFieldAtInteger(F, otherVar, k)
		if spec == nil || spec.IsZero() || spec.Var != mainVar || spec.Degree() != n || !polyOverFieldHasOnlyRationalConstantCoeffs(spec) {
			continue
		}
		factors, certified, err := FactorUnivariateQCertified(spec)
		if err != nil || !certified {
			continue
		}
		if factorsAreOneOfFullDegree(factors, n) {
			return true, nil
		}
		if independentOfOther {
			// F(o0, m) is F itself, and its certified factorization splits.
			return false, nil
		}
	}

	if mv, ok := polyOverFieldToPolyMVExact(F); ok {
		if factors, err := FactorBivariateQ(mv); err == nil && countNonConstantPolyMVFactors(factors) >= 2 {
			return false, nil
		}
	}
	return false, fmt.Errorf("IsIrreducibleBivariate(%s): %w", F.String(), ErrIrreducibilityUndecided)
}

// bivariateCoefficientsOverQ returns the coefficients of F in its main variable
// as polynomials over ℚ in otherVar, or false when F is not in
// ℚ[F.Var, otherVar]: a non-constant denominator or a third variable.
func bivariateCoefficientsOverQ(F *PolyOverField, otherVar string) ([]*PolyOverField, bool) {
	var out []*PolyOverField
	add := func(rf *RationalFunc) bool {
		if rf == nil || rf.IsZero() {
			return true
		}
		if rf.Num == nil || rf.Den == nil || !rf.Den.IsConstant() || rf.Den.Const == nil || rf.Den.Const.Sign() == 0 {
			return false
		}
		if !polyMVVarsSubset(rf.Num, map[string]bool{otherVar: true}) {
			return false
		}
		num, err := PolyMVToPolyOverFieldSafe(rf.Num, otherVar)
		if err != nil || num == nil {
			return false
		}
		num = normalizePolyOverFieldInput(num)
		if num.Degree() > 0 && num.Var != otherVar {
			return false
		}
		if !polyOverFieldHasOnlyRationalConstantCoeffs(num) {
			return false
		}
		inv := NewRationalConst(new(big.Rat).Inv(rf.Den.Const))
		out = append(out, num.Mul(NewPolyOverFieldConst(inv)))
		return true
	}
	if !add(F.Const) {
		return nil, false
	}
	for t := F.Head; t != nil; t = t.Next {
		if !add(t.Coeff) {
			return nil, false
		}
	}
	return out, len(out) > 0
}

// univariatePolyContent is the gcd in ℚ[o] of the given polynomials, by the
// Euclidean PolyGCD (exact over a field).
func univariatePolyContent(polys []*PolyOverField) (*PolyOverField, error) {
	var g *PolyOverField
	for _, p := range polys {
		if p == nil || p.IsZero() {
			continue
		}
		if g == nil {
			g = p
			continue
		}
		next, err := PolyGCD(g, p)
		if err != nil {
			return nil, err
		}
		g = next
	}
	if g == nil {
		return nil, fmt.Errorf("all coefficients are zero")
	}
	return normalizePolyOverFieldInput(g), nil
}

// univariateIrreducibleOverQCertified decides irreducibility of a univariate p
// over ℚ by certified factorization; constants are units, not irreducible.
func univariateIrreducibleOverQCertified(p *PolyOverField) (bool, error) {
	if p == nil || p.IsZero() || p.Degree() <= 0 {
		return false, nil
	}
	factors, certified, err := FactorUnivariateQCertified(p)
	if err != nil {
		return false, fmt.Errorf("factoring %s: %w", p.String(), err)
	}
	if countNonConstantFactors(factors) >= 2 {
		return false, nil
	}
	if !certified {
		return false, fmt.Errorf("%s: %w", p.String(), ErrIrreducibilityUndecided)
	}
	return factorsAreOneOfFullDegree(factors, p.Degree()), nil
}

// factorsAreOneOfFullDegree reports whether a factor list holds exactly one
// non-constant factor and that factor has degree n, i.e. the factored
// polynomial of degree n is irreducible (a repeated factor is either listed
// twice or has degree below n).
func factorsAreOneOfFullDegree(factors []*PolyOverField, n int) bool {
	var only *PolyOverField
	for _, f := range factors {
		if f == nil || f.Degree() <= 0 {
			continue
		}
		if only != nil {
			return false
		}
		only = f
	}
	return only != nil && only.Degree() == n
}

func countNonConstantPolyMVFactors(factors []*PolyMV) int {
	count := 0
	for _, f := range factors {
		if f != nil && !f.IsZero() && !f.IsConstant() {
			count++
		}
	}
	return count
}

// IsAbsolutelyIrreducibleBivariate tests if F(x, y) is absolutely irreducible,
// i.e. irreducible over ℚ̄[x, y]. The steps, each certified:
//  1. F must be irreducible over ℚ (IsIrreducibleBivariate); Trager's criteria
//     all assume it (Thm 3.4 and Cor 3.5, p.259).
//  2. Degree-gcd fast path: [K^0 : K] divides deg_x F and deg_y F (p.259).
//  3. Specialization/lift (isAbsolutelyIrreducibleByTragerSpecializationLift).
//
// When none of them decides, the error wraps ErrIrreducibilityUndecided.
func IsAbsolutelyIrreducibleBivariate(F *PolyOverField, xVar, yVar string) (bool, error) {
	irred, err := IsIrreducibleBivariate(F, xVar, yVar)
	if err != nil {
		return false, err
	}
	if !irred {
		return false, nil
	}
	if IsAbsolutelyIrreducibleByDegreeGCD(F, xVar, yVar) {
		return true, nil
	}
	if abs, decided := isAbsolutelyIrreducibleByTragerSpecializationLift(F, xVar, yVar); decided {
		return abs, nil
	}
	return false, fmt.Errorf("IsAbsolutelyIrreducibleBivariate(%s): %w", F.String(), ErrIrreducibilityUndecided)
}

var tragerSpecializationSearchIntegers = []int{
	0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5,
	6, -6, 7, -7, 8, -8, 9, -9, 10, -10,
	11, -11, 12, -12, 13, -13, 14, -14, 15, -15,
}

type absoluteSpecializationCandidate struct {
	value *big.Rat
	poly  *PolyOverField
}

// isAbsolutelyIrreducibleByTragerSpecializationLift runs steps 1-3 of Trager's
// algorithm (Ch.3 §2, thesis pp.36-37; p.260 of the Raab-Singer reprint, which
// is missing from Trager/images). F must already be irreducible over ℚ. It
// returns (verdict, decided); decided is false whenever no certificate was found.
// Trager's step 4, "factor f(x,y) over K[w]/(f1(w))", needs bivariate factoring
// over a number field, which the repo lacks (Ferratica-qdb3q), so a
// geometrically split F is left undecided rather than guessed.
func isAbsolutelyIrreducibleByTragerSpecializationLift(F *PolyOverField, xVar, yVar string) (bool, bool) {
	mainVar, specializeVar, oriented, ok := orientBivariateForSpecialization(F, xVar, yVar)
	if !ok {
		return false, false
	}

	expectedDegree := oriented.Degree()
	if expectedDegree <= 0 {
		return false, false
	}
	if expectedDegree == 1 {
		return true, true
	}

	seed, err := findSquarefreeSpecializationForAbsoluteFactor(oriented, specializeVar, mainVar, expectedDegree, nil)
	if err != nil || seed == nil || seed.poly == nil {
		return false, false
	}

	factorsAtSeed, certified, err := FactorUnivariateQCertified(seed.poly)
	if err != nil || !certified {
		return false, false
	}
	minFactor := leastDegreeNonConstantFactor(factorsAtSeed)
	if minFactor == nil {
		return false, false
	}

	// The seed is squarefree with lc ≠ 0, so a root w of f1 gives a nonsingular
	// point (x0, w) whose place has residue field ℚ(w). The exact coefficient
	// field K^0 embeds in every residue field, so [K^0 : ℚ] divides deg f1, and
	// deg f1 = 1 forces K^0 = ℚ: F is absolutely irreducible by Thm 3.4.
	if minFactor.Degree() == 1 {
		return true, true
	}

	// Otherwise K^0 embeds in ℚ(w) = ℚ[w]/(f1(w)). If some specialization F(x1, y)
	// with lc ≠ 0 stays irreducible over ℚ(w) (certified), then F is irreducible
	// over ℚ(w), hence over K^0, and absolutely irreducible by Cor 3.5 (p.259).
	// A specialization that splits proves nothing (x1 may be a Hilbert-exceptional
	// value), so the search only ever returns "absolutely irreducible".
	algVar := auxAlgebraicVarAvoiding(xVar, yVar)
	minPoly := copyPolyOverFieldWithMainVar(minFactor, algVar)
	if minPoly == nil || minPoly.IsZero() || minPoly.Degree() <= 0 {
		return false, false
	}

	exclude := map[string]struct{}{
		seed.value.RatString(): {},
	}
	for {
		nextSpec, err := findSquarefreeSpecializationForAbsoluteFactor(oriented, specializeVar, mainVar, expectedDegree, exclude)
		if err != nil || nextSpec == nil || nextSpec.value == nil || nextSpec.poly == nil {
			break
		}
		exclude[nextSpec.value.RatString()] = struct{}{}

		extFactors, certified, err := FactorOverNumberFieldCertified(nextSpec.poly, minPoly, algVar, mainVar)
		if err != nil || !certified {
			continue
		}
		if factorsAreOneOfFullDegree(extFactors, expectedDegree) {
			return true, true
		}
	}
	return false, false
}

// auxAlgebraicVarAvoiding names the generator of ℚ[w]/(f1(w)) so that it cannot
// capture one of the polynomial's own variables.
func auxAlgebraicVarAvoiding(xVar, yVar string) string {
	name := "w"
	for name == xVar || name == yVar {
		name += "_"
	}
	return name
}

func orientBivariateForSpecialization(F *PolyOverField, xVar, yVar string) (mainVar, specializeVar string, oriented *PolyOverField, ok bool) {
	if F == nil || F.IsZero() || xVar == "" || yVar == "" || xVar == yVar {
		return "", "", nil, false
	}
	switch F.Var {
	case yVar:
		return yVar, xVar, F, true
	case xVar:
		return xVar, yVar, F, true
	default:
		return "", "", nil, false
	}
}

func findSquarefreeSpecializationForAbsoluteFactor(F *PolyOverField, specializeVar, mainVar string, expectedDegree int, exclude map[string]struct{}) (*absoluteSpecializationCandidate, error) {
	if F == nil || F.IsZero() {
		return nil, fmt.Errorf("cannot specialize zero polynomial")
	}
	if specializeVar == "" || mainVar == "" || specializeVar == mainVar {
		return nil, fmt.Errorf("invalid specialization variables")
	}

	for _, n := range tragerSpecializationSearchIntegers {
		value := big.NewRat(int64(n), 1)
		key := value.RatString()
		if exclude != nil {
			if _, skip := exclude[key]; skip {
				continue
			}
		}
		spec := specializePolyOverFieldAtInteger(F, specializeVar, n)
		if !isValidAbsoluteFactorSpecialization(spec, mainVar, expectedDegree) {
			continue
		}
		return &absoluteSpecializationCandidate{
			value: value,
			poly:  spec,
		}, nil
	}

	return nil, nil
}

func specializePolyOverFieldAtInteger(F *PolyOverField, varName string, value int) *PolyOverField {
	sub := substituteVarInPolyOverField(F, varName, NewRationalConst(big.NewRat(int64(value), 1)))
	return normalizePolyOverFieldInput(sub)
}

func isValidAbsoluteFactorSpecialization(spec *PolyOverField, mainVar string, expectedDegree int) bool {
	if spec == nil || spec.IsZero() {
		return false
	}
	spec = normalizePolyOverFieldInput(spec)
	if spec.Degree() != expectedDegree {
		// Leading coefficient vanished at this specialization.
		return false
	}
	if spec.Var != mainVar {
		return false
	}
	if !polyOverFieldHasOnlyRationalConstantCoeffs(spec) {
		return false
	}
	return isSquarefreeUnivariateOverQ(spec)
}

func polyOverFieldHasOnlyRationalConstantCoeffs(p *PolyOverField) bool {
	if p == nil {
		return false
	}
	if !rationalFuncIsRationalConstant(p.Const) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !rationalFuncIsRationalConstant(t.Coeff) {
			return false
		}
	}
	return true
}

func rationalFuncIsRationalConstant(rf *RationalFunc) bool {
	if rf == nil || rf.IsZero() {
		return true
	}
	if !rf.IsConstant() {
		return false
	}
	if rf.Num == nil || rf.Den == nil {
		return false
	}
	return rf.Num.IsConstant() && rf.Den.IsConstant()
}

func isSquarefreeUnivariateOverQ(p *PolyOverField) bool {
	sqfree, err := Squarefree(p)
	if err != nil {
		return false
	}
	for i := 2; i < len(sqfree); i++ {
		if sqfree[i] != nil && sqfree[i].Degree() > 0 {
			return false
		}
	}
	return true
}

func leastDegreeNonConstantFactor(factors []*PolyOverField) *PolyOverField {
	var best *PolyOverField
	for _, f := range factors {
		if f == nil || f.Degree() <= 0 {
			continue
		}
		if best == nil || f.Degree() < best.Degree() {
			best = f
		}
	}
	return best
}

func copyPolyOverFieldWithMainVar(p *PolyOverField, newVar string) *PolyOverField {
	if p == nil {
		return nil
	}
	if p.IsZero() {
		return NewPolyOverFieldZero()
	}
	if p.Degree() == 0 {
		return NewPolyOverFieldConst(p.Const)
	}

	out := NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		out = out.Add(NewPolyOverFieldConst(p.Const))
	}
	for t := p.Head; t != nil; t = t.Next {
		out = out.Add(NewPolyOverFieldMonomial(newVar, t.Coeff, t.Exp))
	}
	return normalizePolyOverFieldInput(out)
}

func countNonConstantFactors(factors []*PolyOverField) int {
	count := 0
	for _, f := range factors {
		if f == nil {
			continue
		}
		if f.Degree() > 0 {
			count++
		}
	}
	return count
}

// MinimalFieldForPolynomial determines the smallest extension K/ℚ over which
// a polynomial f can be fully factored. For integration, this tells us if we
// need to extend the constant field.
//
// This is useful for optimizing log arguments: if log(f(x)) can be written as
// Σ cᵢ·log(fᵢ(x)) where fᵢ are linear factors over some K, we want to find
// the minimal such K.
//
// Returns the minimal polynomial of a primitive element of K, or nil if K = ℚ.
func MinimalFieldForPolynomial(f *PolyOverField) (*PolyOverField, error) {
	if f == nil || f.IsZero() {
		return nil, nil
	}

	// For degree 1, K = ℚ
	if f.Degree() <= 1 {
		return nil, nil
	}

	// For degree 2: f = ax² + bx + c
	// Factors over ℚ(√Δ) where Δ = b² - 4ac
	if f.Degree() == 2 {
		delta, err := computeDiscriminant2(f)
		if err != nil {
			return nil, err
		}

		// Check if Δ is a perfect square (factors over ℚ)
		if delta != nil && delta.IsConstant() {
			// Extract the constant value: delta = Num/Den where both are constants
			if delta.Num.IsConstant() && delta.Den.IsConstant() && delta.Num.Const != nil && delta.Den.Const != nil {
				rat := new(big.Rat).Quo(delta.Num.Const, delta.Den.Const)
				if rat.Sign() == 0 {
					return nil, nil // Double root over ℚ
				}
				_, isPerfectSquare := isRationalPerfectSquare(rat)
				if isPerfectSquare {
					return nil, nil // Factors over ℚ
				}
				// Need ℚ(√Δ), minimal poly is t² - Δ
				minPoly := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
				minPoly = minPoly.Sub(NewPolyOverFieldConst(NewRationalConst(rat)))
				return minPoly, nil
			}
		}
	}

	// For higher degrees, we'd need to factor over ℚ̄ and determine the
	// splitting field. This is complex and beyond the scope of integration.
	return nil, fmt.Errorf("minimal field computation not supported for degree %d", f.Degree())
}

// computeDiscriminant2 computes the discriminant Δ = b² - 4ac for a quadratic ax² + bx + c.
func computeDiscriminant2(f *PolyOverField) (*RationalFunc, error) {
	if f.Degree() != 2 {
		return nil, fmt.Errorf("expected degree 2 polynomial")
	}

	// Extract coefficients a, b, c
	var a, b, c *RationalFunc

	for t := f.Head; t != nil; t = t.Next {
		switch t.Exp {
		case 2:
			a = t.Coeff
		case 1:
			b = t.Coeff
		}
	}
	c = f.Const
	if c == nil {
		c = NewRationalZero()
	}
	if a == nil {
		a = NewRationalZero()
	}
	if b == nil {
		b = NewRationalZero()
	}

	// Δ = b² - 4ac
	bSquared := b.Mul(b)
	four := NewRationalConst(big.NewRat(4, 1))
	ac := a.Mul(c)
	fourAC := four.Mul(ac)

	return bSquared.Sub(fourAC), nil
}
