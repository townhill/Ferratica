// divisor.go
package algebraic

import (
	"ferratica/polynomial"
	"fmt"
)

// PlaceKind distinguishes between finite and infinite places of K(x, y).
type PlaceKind int

const (
	PlaceFinite   PlaceKind = iota // finite place lying over a finite point of the x-line
	PlaceInfinite                  // place(s) lying over x = ∞
)

// Place represents a place of the function field K(x, y).
//
// For hyperelliptic curves y^2 = f(x):
//   - Finite places are encoded by an irreducible factor P(x) in k[x]
//   - Infinite places use BranchIdx to distinguish multiple points at infinity
//     (e.g., for y^2 = x^3+x there is one point at infinity with BranchIdx=0)
type Place struct {
	Kind      PlaceKind
	Prime     *polynomial.PolyOverField // factor in k[x]; nil for infinity
	BranchIdx int                       // distinguishes branches at same x-value
}

func (p Place) String() string {
	switch p.Kind {
	case PlaceFinite:
		return fmt.Sprintf("Place(x-root of %v, branch=%d)", p.Prime, p.BranchIdx)
	case PlaceInfinite:
		return fmt.Sprintf("Place(∞, branch=%d)", p.BranchIdx)
	default:
		return "Place(<unknown>)"
	}
}

// IsFinite returns true if this is a finite place.
func (p Place) IsFinite() bool {
	return p.Kind == PlaceFinite
}

// IsInfinite returns true if this is an infinite place.
func (p Place) IsInfinite() bool {
	return p.Kind == PlaceInfinite
}

// Divisor is a formal sum Σ n_P · P over places P of K(x, y).
//
// Coeffs only stores non-zero coefficients. All divisors carry a pointer
// to the underlying algebraic extension so we do not accidentally mix
// divisors from different fields.
// DivisorDescent records what has been PROVED about the field of definition of a divisor's
// class. It exists because one theorem in this package -- Mazur's bound on E(Q)_tors element
// orders -- is valid only over Q, and nothing in Divisor previously recorded whether that
// hypothesis held (Ferratica-2e36).
//
// The zero value is DivisorDescentUnknown, so anything that does not explicitly prove descent
// fails closed and cannot be used to license a Q-only conclusion.
type DivisorDescent int

const (
	// DivisorDescentUnknown is the default: no claim has been proved about the field of
	// definition. Q-specific negative certificates must NOT be issued for such a divisor.
	DivisorDescentUnknown DivisorDescent = iota

	// DivisorDescentQ means the class has been PROVED to lie in J(Q). Only set this where the
	// proof is actually available -- see markDivisorDescentQ.
	DivisorDescentQ

	// DivisorDescentNumberField means the class is known to live over a proper number field
	// extension of Q. Mazur's order-12 bound does NOT apply: orders 16 and 18 already occur
	// over quadratic fields.
	DivisorDescentNumberField
)

type Divisor struct {
	Extension     *AlgebraicExtension
	Coeffs        map[Place]int
	ReducedOrders []ReducedDivisorOrder // Optional Schultz §4.2 evidence from good reductions

	// Descent is the field-of-definition certificate. It gates Q-only conclusions such as the
	// Mazur torsion-order bound; see principalDivisorGeneratorWithOrder. Deliberately NOT
	// inferred from the shape of Coeffs: a place can carry a Q[x] prime while the selected
	// branch needs an extension, so support-primes are not a proof of Galois stability.
	Descent DivisorDescent
}

// markDivisorDescentQ records a PROOF that this divisor's class descends to J(Q).
//
// The proof obligation is on the caller and is deliberately narrow: it is not enough that the
// residues are rational, because an automorphism of Qbar/Q can move the coefficients of the
// ambient curve or differential while fixing a rational residue. The ambient data must itself be
// defined over Q, which in this codebase means the differential field carries NO algebraic
// constants.
func markDivisorDescentQ(d *Divisor) *Divisor {
	if d != nil {
		d.Descent = DivisorDescentQ
	}
	return d
}

// NewDivisor constructs an empty divisor for the given extension.
func NewDivisor(ext *AlgebraicExtension) *Divisor {
	return &Divisor{
		Extension: ext,
		Coeffs:    make(map[Place]int),
	}
}

func (d *Divisor) clone() *Divisor {
	res := NewDivisor(d.Extension)
	for pl, n := range d.Coeffs {
		res.Coeffs[pl] = n
	}
	if len(d.ReducedOrders) > 0 {
		res.ReducedOrders = append([]ReducedDivisorOrder(nil), d.ReducedOrders...)
	}
	return res
}

// AddPlace adds n·p to the divisor (in-place).
func (d *Divisor) AddPlace(p Place, n int) {
	if n == 0 {
		return
	}
	if d.Extension == nil {
		panic("Divisor.AddPlace: nil Extension")
	}
	old := d.Coeffs[p]
	newVal := old + n
	if newVal == 0 {
		delete(d.Coeffs, p)
	} else {
		d.Coeffs[p] = newVal
	}
}

// Add returns d + other. Both divisors must belong to the same extension.
func (d *Divisor) Add(other *Divisor) *Divisor {
	if d.Extension != other.Extension {
		panic("Divisor.Add: cannot add divisors from different extensions")
	}
	res := d.clone()
	for pl, n := range other.Coeffs {
		res.AddPlace(pl, n)
	}
	return res
}

// Neg returns −d.
func (d *Divisor) Neg() *Divisor {
	res := NewDivisor(d.Extension)
	for pl, n := range d.Coeffs {
		res.Coeffs[pl] = -n
	}
	return res
}

// Sub returns d − other.
func (d *Divisor) Sub(other *Divisor) *Divisor {
	return d.Add(other.Neg())
}

// IsZero reports whether d is the zero divisor.
func (d *Divisor) IsZero() bool {
	return len(d.Coeffs) == 0
}

// Degree returns the degree of the divisor: Σ n_P.
func (d *Divisor) Degree() int {
	sum := 0
	for _, n := range d.Coeffs {
		sum += n
	}
	return sum
}

func (d *Divisor) String() string {
	if len(d.Coeffs) == 0 {
		return "0"
	}
	s := ""
	first := true
	for pl, n := range d.Coeffs {
		if !first {
			s += " + "
		}
		first = false
		s += fmt.Sprintf("%d·(%s)", n, pl.String())
	}
	return s
}

// InfinitePlace returns a canonical infinite place for the given extension: BranchIdx 0.
//
// CAVEAT: when x = ∞ splits, this names only the FIRST place of InfinitePlaces. Callers that
// bound pole order at infinity (the candidate spans in k_divisor_sum.go and k_ladder.go) really
// want the minimum over all infinite places, and on a curve whose infinite places have
// different ramification the two differ. Use InfinitePlaces and take the minimum instead of
// relying on this when the answer must hold at every place.
func InfinitePlace(ext *AlgebraicExtension) Place {
	_ = ext
	return Place{Kind: PlaceInfinite, Prime: nil, BranchIdx: 0}
}

// InfinitePlaces returns all places lying over x = ∞ for the given extension.
//
// For extensions of degree > 2 the decomposition is computed exactly, from the Newton polygon
// of the defining polynomial at t = 1/x = 0 (see infinite_places.go). Reporting a single place
// there — as this function used to do for every non-quadratic extension — is wrong whenever
// infinity splits: y³ = 1 − x³ has three geometric branches at infinity forming two places
// over ℚ, and the resulting pole accounting made whole candidate spans collapse to the
// constants (Riemann–Roch searches at infinity then had nothing to search).
//
// For quadratic extensions y^2 = f(x) the historical rule is kept unchanged:
//   - If deg(f) is odd: 1 place at infinity (ramified)
//   - If deg(f) is even: 2 places at infinity (split) or 0 places (if ramified differently)
//
// Uses the InfinityOrders from the IntegralBasis to determine the structure.
func InfinitePlaces(ext *AlgebraicExtension, basis *IntegralBasis) []Place {
	// The Newton-polygon decomposition needs no integral basis, so it runs before the
	// basis-less fallback below.
	if ext != nil && ext.MinimalPoly != nil && ext.MinimalPoly.Degree() > 2 {
		if infos, ok := infinitePlacesAtInfinityCached(ext); ok {
			places := make([]Place, len(infos))
			for i := range infos {
				places[i] = Place{Kind: PlaceInfinite, Prime: nil, BranchIdx: i}
			}
			return places
		}
	}

	if basis == nil || len(basis.InfinityOrders) == 0 {
		// Fallback: assume single place at infinity
		return []Place{{Kind: PlaceInfinite, Prime: nil, BranchIdx: 0}}
	}

	// For quadratic extensions y^2 = f(x):
	// The number of places at infinity depends on degree of f
	n := ext.MinimalPoly.Degree()
	if n != 2 {
		// For non-quadratic extensions, conservatively return 1 place
		return []Place{{Kind: PlaceInfinite, Prime: nil, BranchIdx: 0}}
	}

	// Extract f from y^2 - f = 0
	if ext.MinimalPoly.Const == nil {
		return []Place{{Kind: PlaceInfinite, Prime: nil, BranchIdx: 0}}
	}

	// f = -constant term
	fRat := ext.MinimalPoly.Const.Neg()
	if fRat.IsZero() {
		return []Place{{Kind: PlaceInfinite, Prime: nil, BranchIdx: 0}}
	}

	// Compute degree of f
	fPoly := fRat.Num
	degF := fPoly.Degree()

	if degF%2 == 1 {
		// Odd degree: single ramified point at infinity
		return []Place{{Kind: PlaceInfinite, Prime: nil, BranchIdx: 0}}
	}

	// Even degree: two points at infinity (or they could be conjugate)
	// For simplicity in hyperelliptic case, return 2 places
	return []Place{
		{Kind: PlaceInfinite, Prime: nil, BranchIdx: 0},
		{Kind: PlaceInfinite, Prime: nil, BranchIdx: 1},
	}
}

// valuationAtFinitePlace computes valuation at a finite place.
// For hyperelliptic curves, uses the norm to compute valuation.
func valuationAtFinitePlace(f *AlgebraicFunction, p Place, basis *IntegralBasis) (int, error) {
	if p.Prime == nil {
		return 0, fmt.Errorf("finite place has no prime")
	}

	// Compute the norm N(f) = Resultant(f, minPoly)
	// The valuation of f at P is v_P(f) = v_P(N(f)) / n where n = [K:k]
	norm, err := f.Norm()
	if err != nil {
		return 0, fmt.Errorf("norm computation failed: %w", err)
	}

	if norm.IsZero() {
		return 0, fmt.Errorf("norm is zero")
	}

	ext := f.Extension
	n := ext.MinimalPoly.Degree()

	// Compute v_P(norm.Num) - v_P(norm.Den)
	numVal := polynomialValuation(norm.Num, p.Prime, ext.BaseVar)
	denVal := polynomialValuation(norm.Den, p.Prime, ext.BaseVar)

	// v_P(f) = (v_P(N(f))) / n
	normVal := numVal - denVal

	// For hyperelliptic case n=2, the valuation might not evenly divide
	// We return the floor
	return normVal / n, nil
}

// polynomialValuation computes the exponent of prime P in the factorization of poly.
func polynomialValuation(poly *polynomial.PolyMV, prime *polynomial.PolyOverField, baseVar string) int {
	if poly == nil || poly.IsZero() {
		return 0 // Convention: v(0) = +∞, but we use 0 for simplicity
	}

	// Convert poly to PolyOverField in baseVar, regardless of poly's canonical variable.
	polyPOF, err := polynomial.PolyMVToPolyOverFieldByVar(poly, baseVar)
	if err != nil || polyPOF.IsZero() {
		return 0
	}

	// Count how many times prime divides poly
	val := 0
	current := polyPOF
	for {
		quot, rem, err := polynomial.PolyDivide(current, prime)
		if err != nil || !rem.IsZero() {
			break
		}
		val++
		current = quot
		if current.IsZero() || current.Degree() < prime.Degree() {
			break
		}
	}

	return val
}

// valuationAtInfinitePlace computes valuation at an infinite place.
// For hyperelliptic curves, uses the degree formula.
func valuationAtInfinitePlace(f *AlgebraicFunction, p Place, basis *IntegralBasis) (int, error) {
	// We estimate valuations at infinity via the norm:
	//   div(Norm(g)) = π_*(div(g))
	// so v_∞(Norm(g)) equals the sum of valuations at places above infinity
	// (weighted by residue degrees, which are 1 for the quadratic cases we handle here).
	//
	// When there is a single place above ∞ (odd-degree hyperelliptic curves), this
	// directly equals v_P(g) at that place.
	// When ∞ splits into multiple places (even degree), we conservatively distribute
	// the valuation equally across those places.
	//
	// Source: Trager/images/Chapter 2/page-253.png–page-254.png (normalisation at infinity and
	// the role of norms), and Trager/images/Chapter 5/page_276.png–page_278.png (divisors).
	val, err := valuationAtInfinityFromNorm(f)
	if err != nil {
		return 0, err
	}
	return valuationAtInfinitePlaceFromNormValuation(f.Extension, p, basis, val)
}

// basisNormValuations memoizes v_∞(Norm(b)) per integral-basis element for one candidate-span
// build, so the candidates b·x^j cost one norm per element instead of one each
// (valuationAtInfinitePlaceFromNormValuation; Ferratica-vr98d).
type basisNormValuations map[*AlgebraicFunction]basisNormValuation

type basisNormValuation struct {
	val int
	err error
}

// candidateValuation is valuationAtInfinitePlace(b·x^j, p, basis), from the memoized norm valuation
// of b.
func (m basisNormValuations) candidateValuation(b *AlgebraicFunction, j int, p Place, basis *IntegralBasis) (int, error) {
	e, ok := m[b]
	if !ok {
		v, err := valuationAtInfinityFromNorm(b)
		e = basisNormValuation{val: v, err: err}
		m[b] = e
	}
	if e.err != nil {
		return 0, e.err
	}
	return valuationAtInfinitePlaceFromNormValuation(b.Extension, p, basis, e.val-j*b.Extension.MinimalPoly.Degree())
}

// valuationAtInfinitePlaceFromNormValuation is valuationAtInfinitePlace from val = v_∞(Norm(g)),
// for callers that know the norm valuation without a norm: Norm is multiplicative and
// Norm(x^j·b) = x^(j·n)·Norm(b), so v_∞(Norm(x^j·b)) = v_∞(Norm(b)) − j·n (Ferratica-vr98d).
func valuationAtInfinitePlaceFromNormValuation(ext *AlgebraicExtension, p Place, basis *IntegralBasis, val int) (int, error) {

	// Degree > 2: use the exact (e_P, f_P) decomposition instead of the place COUNT.
	//
	// The norm gives the WEIGHTED TOTAL v_∞(Norm(g)) = Σ_{P|∞} f_P·v_P(g), so splitting it by
	// the number of places is only right when every place is unramified with residue degree 1.
	// Keeping the same modelling assumption the count-split already made — that all places see
	// the same normalized valuation ṽ, i.e. v_P = ṽ·e_P — gives ṽ = val/n and hence
	// v_P = val·e_P/n, with n = Σ_P e_P·f_P = deg of the defining polynomial.
	//
	// That is exact for the x-powers and integral-basis products the candidate spans are built
	// from. Where the assumption fails, val/n is a weighted average of the ṽ_P and therefore
	// never below their minimum, so the returned valuation only ever OVERSTATES how regular g
	// is at P. Pole-budget filters then admit a superset of the eligible functions, and every
	// candidate remains gated by exact verification downstream: completeness improves,
	// soundness is untouched.
	if ext != nil && ext.MinimalPoly != nil && ext.MinimalPoly.Degree() > 2 {
		if infos, ok := infinitePlacesAtInfinityCached(ext); ok &&
			p.BranchIdx >= 0 && p.BranchIdx < len(infos) {
			n := ext.MinimalPoly.Degree()
			scaled := val * infos[p.BranchIdx].Ramification
			if scaled%n == 0 {
				return scaled / n, nil
			}
			return val, nil
		}
	}

	nInf := 1
	if basis != nil {
		places := InfinitePlaces(ext, basis)
		if len(places) > 0 {
			nInf = len(places)
		}
	}
	if nInf <= 0 {
		nInf = 1
	}
	if val%nInf != 0 {
		// If we cannot evenly distribute, return the aggregate as a fallback.
		// This still preserves correctness for single-infinity-place curves.
		return val, nil
	}
	return val / nInf, nil
}

// DivisorOfRationalFuncFinite builds the divisor of a rational function
// f ∈ k(x) viewed inside K(x, y), restricted to finite places (x finite).
//
// It works by:
//  1. Converting Num and Den (PolyMV in x) into PolyOverField in BaseVar.
//  2. Performing square-free factorisation of those polynomials.
//  3. For each square-free factor V_i, adding i·Place(V_i) for zeros
//     and −i·Place(V_i) for poles.
//
// This mirrors how your Hermite reduction already uses Squarefree(D),
// but packages it as an explicit divisor.
func DivisorOfRationalFuncFinite(ext *AlgebraicExtension, f *polynomial.RationalFunc) (*Divisor, error) {
	d := NewDivisor(ext)
	if f.IsZero() {
		return d, nil
	}

	base := ext.BaseVar

	// Convert numerator and denominator (PolyMV) into univariate
	// PolyOverField in the base variable.
	numPOF, err := polyMVToPolyOverField(f.Num, base)
	if err != nil {
		return nil, fmt.Errorf("DivisorOfRationalFuncFinite: converting numerator: %w", err)
	}
	denPOF, err := polyMVToPolyOverField(f.Den, base)
	if err != nil {
		return nil, fmt.Errorf("DivisorOfRationalFuncFinite: converting denominator: %w", err)
	}

	// Square-free factorisation
	numFactors, err := polynomial.Squarefree(numPOF)
	if err != nil {
		return nil, fmt.Errorf("DivisorOfRationalFuncFinite: squarefree(numerator) failed: %w", err)
	}
	denFactors, err := polynomial.Squarefree(denPOF)
	if err != nil {
		return nil, fmt.Errorf("DivisorOfRationalFuncFinite: squarefree(denominator) failed: %w", err)
	}

	// Zeros: A = c * A1 * A2^2 * A3^3 * ...
	// numFactors[0] is the content; skip it.
	for i := 1; i < len(numFactors); i++ {
		V := numFactors[i]
		if V.IsZero() || V.Degree() <= 0 {
			continue
		}
		pl := Place{
			Kind:      PlaceFinite,
			Prime:     V,
			BranchIdx: 0,
		}
		d.AddPlace(pl, i)
	}

	// Poles: analogous with negative multiplicity.
	for i := 1; i < len(denFactors); i++ {
		V := denFactors[i]
		if V.IsZero() || V.Degree() <= 0 {
			continue
		}
		pl := Place{
			Kind:      PlaceFinite,
			Prime:     V,
			BranchIdx: 0,
		}
		d.AddPlace(pl, -i)
	}

	return d, nil
}

// DivisorOf computes the principal divisor (f) for an algebraic function.
// Returns the divisor of zeros minus poles.
func DivisorOf(f *AlgebraicFunction, basis *IntegralBasis) (*Divisor, error) {
	if f == nil || f.Rep.IsZero() {
		return nil, fmt.Errorf("cannot compute divisor of zero")
	}

	ext := f.Extension
	d := NewDivisor(ext)

	// For hyperelliptic curves, we can use the norm to find finite zeros/poles
	norm, err := f.Norm()
	if err != nil {
		return nil, fmt.Errorf("norm computation failed: %w", err)
	}

	// Finite part: factorize the norm
	finiteDiv, err := DivisorOfRationalFuncFinite(ext, norm)
	if err != nil {
		return nil, fmt.Errorf("finite divisor failed: %w", err)
	}

	// The actual valuation in the extension is v_P(f) = v_P(N(f)) / n
	n := ext.MinimalPoly.Degree()
	for pl, val := range finiteDiv.Coeffs {
		d.AddPlace(pl, val/n)
	}

	// Add infinite places
	infPlaces := InfinitePlaces(ext, basis)
	for _, p := range infPlaces {
		val, err := valuationAtInfinitePlace(f, p, basis)
		if err != nil {
			continue
		}
		if val != 0 {
			d.AddPlace(p, val)
		}
	}

	return d, nil
}

// PoleDivisor returns the negative part of a divisor (poles): -min(0, n_P) for each P.
func PoleDivisor(d *Divisor) *Divisor {
	res := NewDivisor(d.Extension)
	for pl, n := range d.Coeffs {
		if n < 0 {
			res.Coeffs[pl] = -n
		}
	}
	return res
}
