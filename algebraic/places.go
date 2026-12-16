package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math/big"
)

// PuiseuxPlace represents a point on the algebraic curve F(x,y) = 0 with
// its Puiseux series expansion. This is distinct from the simpler Place type
// in divisor.go which uses polynomial primes for hyperelliptic curves.
//
// For non-radical curves, places above a point x=a are determined by Puiseux branches.
// Each PuiseuxPlace corresponds to a branch of the curve at that point.
type PuiseuxPlace struct {
	// BasePoint is the x-coordinate (as a rational function for generality)
	// For finite places, this is a constant. For the place at infinity, it's nil.
	BasePoint *polynomial.RationalFunc

	// PuiseuxBranch is the Puiseux series expansion at this place
	PuiseuxBranch *PuiseuxSeries

	// Ramification is the ramification index e (denominator of leading exponent)
	Ramification int

	// IsInfinity indicates if this is a place at infinity
	IsInfinity bool

	// Extension is the algebraic extension this place belongs to
	Extension *AlgebraicExtension

	// Certificate records that the stored Puiseux branch has been checked
	// against the local defining equation to a requested uniformizer order.
	Certificate *PuiseuxPlaceCertificate

	// ResidueDegree is f(P | x - a), the degree of the place's residue field over Q (finite
	// places over a rational point; 0 on historic places means 1). A place with ResidueDegree > 1
	// has no Q-rational Puiseux branch, so PuiseuxBranch is nil (Ferratica-0y53q.7; see
	// finite_point_places.go).
	ResidueDegree int

	// UniformizerScale is mu in x - a = mu*t^e when the branch is written in a SCALED uniformizer
	// because its leading coefficient (x - a)^{p/e} would be irrational (nil means 1). The branch
	// is then a branch of the local model F(a + mu*s, y) at s = 0, held in local; every
	// coefficient-reading method delegates to local (finite_point_places.go).
	UniformizerScale *big.Rat

	local  *PuiseuxPlace     // the same place on the local model F(a + mu*s, y), scaled places only
	newton *newtonPointPlace // the certified (segment, residual factor) this place realises
}

// PuiseuxPlaceCollection represents all places above a given point x=a.
type PuiseuxPlaceCollection struct {
	BasePoint *polynomial.RationalFunc
	Places    []*PuiseuxPlace

	// TotalRamification is sum(e_P * f_P) over Places (f_P = ResidueDegree, 1 for a historic
	// rational place), and ExpectedDegree is deg_y(F). By the Fundamental Equality (Stichtenoth
	// Thm 3.1.11, printed p.74) the two are equal for the complete set of places over a point.
	TotalRamification int
	ExpectedDegree    int

	// rootsUncertified records that a rational root the branch producers looked for came from a
	// factorization that could NOT be certified complete (puiseuxExpansionCertified,
	// Ferratica-peu9), so a rational place may be missing. IsComplete is then false
	// whatever the counts say.
	rootsUncertified bool

	// newtonCertified records that the places were CERTIFIED by the Newton polygon of the local
	// model (newtonPointPlacesAtOrigin, Ferratica-0y53q.7): one place per irreducible
	// factor of each squarefree residual polynomial, with e from the slope and f from the factor
	// degree. Only such a collection can be complete; newtonWhy says why the certificate failed.
	newtonCertified bool
	newtonWhy       string
}

// ErrIncompletePlaceSet reports that the places above a point do not account for the whole
// degree, so any computation that sums over the places would be summing over a partial set.
var ErrIncompletePlaceSet = errors.New("incomplete Puiseux place set")

// IsComplete reports whether the collection is CERTIFIED to hold every place above the base point:
// the Newton polygon of the local model certified one place per irreducible factor of each
// (squarefree) residual polynomial and sum(e_P f_P) = deg_y(F) (Fundamental Equality, Stichtenoth
// Thm 3.1.11, printed p.74). See finite_point_places.go (Ferratica-0y53q.7).
//
// The historic enumeration alone never certifies completeness any more. Its sum(e_P) could reach
// n while the places were not distinct places (a repeated edge root listed once per occurrence, a
// spurious c = 0 from absolute edge exponents; finite_places_newton.go), and it emitted the DOUBLE
// root 0 of F(0, y) = y^2 on y^2 = x^3 - x as an e = 1 branch (review finding A4). A collection
// whose Newton certificate failed -- a residual polynomial with a repeated factor, an uncertified
// factorization (Ferratica-peu9), coefficients outside Q, a non-rational point, or the
// collection at infinity, which records no ExpectedDegree -- is INCOMPLETE.
//
// WHERE IT MATTERS. The test is which DIRECTION a missing place moves the conclusion:
//
//   - It matters where the conclusion is drawn from the ABSENCE of something across all places:
//     the residue-at-infinity suppression in computeResiduePolynomialAtInfinity, and the residue
//     divisor of residueDivisorWithPuiseux (Trager Prop 5.3, printed p.277: a place missing from
//     D_c is a residue the log part never accounts for, and a non-principality proof about the
//     wrong divisor is a false "not elementary"). Both require a complete set and decline
//     otherwise.
//   - It does NOT matter for the Riemann-Roch zero conditions: a missing place means FEWER
//     vanishing conditions, hence a LARGER nullspace, so an empty computed space still proves the
//     true L(-D) is empty and principalDivisorGeneratorExact's negative certificate stays sound.
//     (Gating it was tried and reverted: it cost positive generator discoveries --
//     TestMazurLadderFindsOrderTwo, TestVerifyLogPartDerivativeEndToEnd -- to guard a conclusion
//     that was never at risk.)
//   - It does not matter for valuationAtPlaceWithPuiseux, which reads one named place (exactly,
//     through exactValuationAt, when the set is complete).
func (c *PuiseuxPlaceCollection) IsComplete() bool {
	if c == nil || c.ExpectedDegree <= 0 || c.rootsUncertified || !c.newtonCertified {
		return false
	}
	return c.TotalRamification == c.ExpectedDegree
}

// RequireComplete returns ErrIncompletePlaceSet, wrapped with the reason, unless the place set is
// certified complete. Use it in any computation whose correctness depends on seeing EVERY place
// above the point -- residue sums, divisor degrees, the residue theorem.
func (c *PuiseuxPlaceCollection) RequireComplete() error {
	if c == nil {
		return fmt.Errorf("%w: no place collection", ErrIncompletePlaceSet)
	}
	if c.IsComplete() {
		return nil
	}
	if c.rootsUncertified {
		return fmt.Errorf("%w above x=%v: a rational root was read off a factorization not certified complete (sum(e_P f_P)=%d, deg_y(F)=%d)",
			ErrIncompletePlaceSet, c.BasePoint, c.TotalRamification, c.ExpectedDegree)
	}
	if !c.newtonCertified {
		why := c.newtonWhy
		if why == "" {
			why = "the places were not certified by the Newton polygon"
		}
		return fmt.Errorf("%w above x=%v: %s (sum(e_P f_P)=%d, deg_y(F)=%d)",
			ErrIncompletePlaceSet, c.BasePoint, why, c.TotalRamification, c.ExpectedDegree)
	}
	return fmt.Errorf("%w above x=%v: sum(e_P f_P)=%d but deg_y(F)=%d",
		ErrIncompletePlaceSet, c.BasePoint, c.TotalRamification, c.ExpectedDegree)
}

// ComputePuiseuxPlacesAbove computes the places of the curve F(x,y)=0 above a given point x=a.
//
// The historic Puiseux enumeration (puiseuxExpansionCertified) supplies the branches in its
// established order, which is the repo's BranchIdx convention over a linear prime. When a is
// rational and the Newton polygon of F(x + a, y) certifies the place structure
// (newtonPointPlacesAtOrigin), each historic branch is matched to the certified place it denotes
// (an unmatched one -- e.g. a branch at a multiple root -- is dropped) and every certified place
// no branch denotes is APPENDED: a ramified place whose leading coefficient is irrational gets a
// branch in a scaled uniformizer, a place of residue degree > 1 gets no branch
// (finite_point_places.go, Ferratica-0y53q.7). The collection is then complete. Otherwise
// the historic branches are returned and the collection is incomplete.
func ComputePuiseuxPlacesAbove(ext *AlgebraicExtension, a *polynomial.RationalFunc) (*PuiseuxPlaceCollection, error) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, fmt.Errorf("ComputePuiseuxPlacesAbove: nil extension")
	}

	minPoly := ext.MinimalPoly
	xVar := ext.BaseVar
	yVar := ext.ExtVar
	if aRat, ok := ratFromConstRationalFunc(a); ok {
		// Normalize a rational point to num/1: shiftPolyByConstant (here and in the place
		// certificate) reads a.Num.Const, which is the point only when the denominator is 1.
		a = polynomial.NewRationalConst(aRat)
	}

	// Substitute x -> x + a (shift to origin) for local analysis
	shifted, err := shiftPolyByConstant(minPoly, xVar, a)
	if err != nil {
		return nil, fmt.Errorf("ComputePuiseuxPlacesAbove: shift failed: %w", err)
	}

	// Compute Puiseux expansion at the origin (which corresponds to x=a). The rational roots are
	// read off factorizations certified complete where possible; rootsCertified = false marks the
	// collection incomplete (Ferratica-peu9).
	branches, rootsCertified, err := puiseuxExpansionCertified(shifted, xVar, yVar, 3)
	if err != nil {
		return nil, fmt.Errorf("ComputePuiseuxPlacesAbove: Puiseux expansion failed: %w", err)
	}

	coll := &PuiseuxPlaceCollection{
		BasePoint:        a,
		ExpectedDegree:   minPoly.Degree(),
		rootsUncertified: !rootsCertified,
	}

	var specs []newtonPointPlace
	why := ""
	if _, ok := ratFromConstRationalFunc(a); !ok {
		// shiftPolyByConstant cannot move a non-rational point to the origin.
		why = "the point is not a rational constant"
	} else {
		specs, why = newtonPointPlacesAtOrigin(shifted, xVar, yVar)
	}

	var places []*PuiseuxPlace
	if why == "" {
		places = newtonPlacesFromLegacy(ext, a, shifted, branches, specs)
		coll.newtonCertified = true
		coll.rootsUncertified = false // the certified Newton places supersede the root lists
	} else {
		coll.newtonWhy = why
		for _, branch := range branches {
			places = append(places, &PuiseuxPlace{
				BasePoint:     a,
				PuiseuxBranch: branch,
				Ramification:  branch.Ramification,
				IsInfinity:    false,
				Extension:     ext,
			})
		}
	}

	total := 0
	for _, place := range places {
		e := place.Ramification
		if e <= 0 {
			e = 1
		}
		total += e * place.residueDegreeOrOne()
	}
	coll.Places = places
	coll.TotalRamification = total
	return coll, nil
}

// ComputePuiseuxPlaceAtInfinity computes places at infinity on the curve.
// It uses the reciprocal substitution x -> 1/t and computes places at t=0.
func ComputePuiseuxPlaceAtInfinity(ext *AlgebraicExtension) (*PuiseuxPlaceCollection, error) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, fmt.Errorf("ComputePuiseuxPlaceAtInfinity: nil extension")
	}

	// Use reciprocal extension (x -> 1/t)
	recExt, err := reciprocalExtension(ext)
	if err != nil {
		return nil, fmt.Errorf("ComputePuiseuxPlaceAtInfinity: reciprocal extension failed: %w", err)
	}

	xVar := recExt.BaseVar
	yVar := recExt.ExtVar

	// Compute Puiseux expansion at t=0
	branches, rootsCertified, err := puiseuxExpansionCertified(recExt.MinimalPoly, xVar, yVar, 3)
	if err != nil {
		return nil, fmt.Errorf("ComputePuiseuxPlaceAtInfinity: Puiseux expansion failed: %w", err)
	}

	var places []*PuiseuxPlace
	for _, branch := range branches {
		place := &PuiseuxPlace{
			BasePoint:     nil, // nil indicates infinity
			PuiseuxBranch: branch,
			Ramification:  branch.Ramification,
			IsInfinity:    true,
			Extension:     ext,
		}
		places = append(places, place)
	}

	return &PuiseuxPlaceCollection{
		BasePoint:        nil,
		Places:           places,
		rootsUncertified: !rootsCertified,
	}, nil
}

// PuiseuxValuation computes the valuation of an algebraic function at this Puiseux place.
// The valuation is the order of vanishing (positive for zeros, negative for poles).
func (p *PuiseuxPlace) PuiseuxValuation(f *AlgebraicFunction) (int, error) {
	if p == nil || f == nil || f.Rep == nil {
		return 0, fmt.Errorf("Place.Valuation: nil input")
	}

	// For a specific place, use the Puiseux branch when available.
	if p.PuiseuxBranch == nil {
		return 0, fmt.Errorf("Place.Valuation: no Puiseux branch (residue degree %d)", p.residueDegreeOrOne())
	}
	if p.local != nil {
		// Scaled uniformizer x - a = mu*s^e: the substitution x -> a + mu*s is an isomorphism of
		// function fields carrying this place to the local model's place at s = 0, so orders are
		// read there (Ferratica-0y53q.7).
		lf, err := p.localizeFunction(f)
		if err != nil {
			return 0, fmt.Errorf("Place.Valuation: %w", err)
		}
		return p.local.PuiseuxValuation(lf)
	}
	if _, err := ensurePuiseuxPlaceCertified(p, 1); err != nil {
		return 0, fmt.Errorf("Place.Valuation: uncertified Puiseux branch: %w", err)
	}

	if val, ok := quadraticBranchValuation(f, p); ok {
		return val, nil
	}

	// Constant branches (InitialExp = 0): evaluate f at the branch point first; nonzero
	// means valuation 0. On cancellation, compute the EXACT order by evaluating f along the
	// (extended) Puiseux series — the previous fallback returned the ramification index n
	// ("without exact order"), i.e. it reported every zero as a simple zero. That
	// under-count broke the Riemann-Roch place matching for higher-order zeros — e.g.
	// ord_P(y-1) = 2 at P = (0, 1) on y^3 = x^2 + 1 read as 1, which made the order-2
	// generator search fail and would have produced a WRONG non-torsion certificate
	// (plan R1.3).
	if p.BasePoint != nil && p.BasePoint.IsConstant() && p.Extension != nil {
		branch := p.PuiseuxBranch
		if branch.InitialExp != nil && branch.InitialExp.Sign() == 0 && len(branch.Coefficients) > 0 {
			aRat, ok := ratFromConstRationalFunc(p.BasePoint)
			if ok && branch.Coefficients[0] != nil {
				val, ok := evalAlgebraicFunctionAtBranch(f, p.Extension.BaseVar, aRat, branch.Coefficients[0])
				if ok {
					if val.Sign() != 0 {
						return 0, nil
					}
					n := p.Ramification
					if n <= 0 {
						n = 1
					}
					if exact, ok := p.exactConstantBranchOrder(f, aRat); ok {
						return exact, nil
					}
					// Conservative legacy fallback: at least a simple zero.
					return n, nil
				}
			}
		}
	}

	// Get the leading exponent from the Puiseux branch
	alpha := p.PuiseuxBranch.InitialExp
	if alpha == nil {
		return 0, nil
	}

	// For the extension variable y, the valuation at this place is:
	// val(y) = α (the leading exponent)

	// For f = Σ c_i y^i, val(f) = min{i * α + val(c_i)}
	// where val(c_i) is the valuation in the base field

	n := p.Ramification
	if n <= 0 {
		n = 1
	}

	minVal := int(^uint(0) >> 1) // max int
	baseVar := "x"
	if p.Extension != nil && p.Extension.BaseVar != "" {
		baseVar = p.Extension.BaseVar
	}
	if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
		// Constant term: valuation comes from the rational function coefficient
		constVal := rationalFuncValuationInVar(f.Rep.Const, baseVar, p.BasePoint)
		if constVal*n < minVal {
			minVal = constVal * n
		}
	}

	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		// Valuation of c_i * y^i is val(c_i) + i * α
		coeffVal := rationalFuncValuationInVar(t.Coeff, baseVar, p.BasePoint)
		// α is InitialExp = p/q, so i * α = i*p/q
		// We work with valuation in the local uniformizer t by scaling the base
		// valuation by n (since x-a = t^n).
		expContrib := t.Exp * int(alpha.Num().Int64()) * n / int(alpha.Denom().Int64())
		totalVal := coeffVal*n + expContrib
		if totalVal < minVal {
			minVal = totalVal
		}
	}

	if minVal == int(^uint(0)>>1) {
		return 0, nil
	}

	// Return valuation in the local uniformizer t (integer-valued).
	return minVal, nil
}

func quadraticBranchValuation(f *AlgebraicFunction, p *PuiseuxPlace) (int, bool) {
	if p == nil || f == nil || f.Rep == nil {
		return 0, false
	}
	ext := p.Extension
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return 0, false
	}
	if p.BasePoint == nil || !p.BasePoint.IsConstant() {
		return 0, false
	}
	if p.PuiseuxBranch == nil || p.PuiseuxBranch.InitialExp == nil || p.PuiseuxBranch.InitialExp.Sign() != 0 {
		return 0, false
	}
	if len(p.PuiseuxBranch.Coefficients) == 0 || p.PuiseuxBranch.Coefficients[0] == nil {
		return 0, false
	}

	b := p.PuiseuxBranch.Coefficients[0]
	if b.Sign() == 0 {
		return 0, false
	}

	n := f.Rep.Const
	if n == nil {
		n = polynomial.NewRationalZero()
	}

	var m *polynomial.RationalFunc
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			m = t.Coeff
			break
		}
	}
	if m == nil || m.IsZero() {
		return rationalFuncValuationInVar(n, ext.BaseVar, p.BasePoint), true
	}

	valM := rationalFuncValuationInVar(m, ext.BaseVar, p.BasePoint)

	bRF := polynomial.NewRationalConst(new(big.Rat).Set(b))
	nPlusMB := n.Add(m.Mul(bRF))
	valNPlusMB := rationalFuncValuationInVar(nPlusMB, ext.BaseVar, p.BasePoint)

	g := ext.MinimalPoly.Const
	if g == nil {
		return 0, false
	}
	g = g.Neg()
	b2 := new(big.Rat).Mul(b, b)
	gMinus := g.Add(polynomial.NewRationalConst(new(big.Rat).Neg(b2)))
	valYMinusB := rationalFuncValuationInVar(gMinus, ext.BaseVar, p.BasePoint)

	valCandidate := valM + valYMinusB
	if valNPlusMB < valCandidate {
		return valNPlusMB, true
	}
	return valCandidate, true
}

// Residue computes the residue of an algebraic function at this place.
// res(f) = coefficient of (local parameter)^{-1} in the Laurent expansion
func (p *PuiseuxPlace) PuiseuxResidue(f *AlgebraicFunction, D *polynomial.DiffOperator) (*polynomial.RationalFunc, error) {
	if p == nil || f == nil {
		return nil, fmt.Errorf("Place.Residue: nil input")
	}

	// For simple poles, res(f) = lim_{x->a} (x-a) * f
	// For algebraic curves, we use Puiseux series

	return computePuiseuxResidue(f, p, D)
}

// rationalFuncValuationInVar computes the valuation of a rational function at x=a,
// interpreting the numerator/denominator as polynomials in xVar.
//
// valuation = ord_a(numerator) - ord_a(denominator)
func rationalFuncValuationInVar(r *polynomial.RationalFunc, xVar string, a *polynomial.RationalFunc) int {
	if r == nil || r.IsZero() {
		return int(^uint(0) >> 1) // +infinity for zero
	}

	// Get the order of vanishing at x=a
	numOrd := polyMVOrderAtInVar(r.Num, xVar, a)
	denOrd := polyMVOrderAtInVar(r.Den, xVar, a)

	return numOrd - denOrd
}

// polyMVOrderAtInVar computes the order of vanishing of p, viewed as a polynomial in xVar, at x=a.
func polyMVOrderAtInVar(p *polynomial.PolyMV, xVar string, a *polynomial.RationalFunc) int {
	if p == nil || p.IsZero() {
		return int(^uint(0) >> 1) // +infinity for zero
	}

	if a == nil || !a.IsConstant() {
		// For non-constant a or nil, return 0 (regular point)
		return 0
	}

	// For constant a, count how many times (x-a) divides p when p is univariate.
	alpha, ok := ratFromConstRationalFunc(a)
	if !ok {
		return 0
	}

	if p.Var == "" {
		// Constant polynomial
		if p.Const == nil || p.Const.Sign() == 0 {
			return int(^uint(0) >> 1)
		}
		return 0 // Constant doesn't vanish
	}

	if xVar == "" {
		xVar = "x"
	}
	pPOF, err := polynomial.PolyMVToPolyOverFieldByVar(p, xVar)
	if err != nil || pPOF == nil || pPOF.IsZero() {
		return 0
	}

	xPoly := polynomial.NewPolyOverFieldVar(xVar)
	prime := xPoly.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(alpha)))

	val := 0
	cur := pPOF
	for {
		quot, rem, err := polynomial.PolyDivide(cur, prime)
		if err != nil || rem == nil || !rem.IsZero() {
			break
		}
		val++
		cur = quot
		if cur == nil || cur.IsZero() || cur.Degree() < prime.Degree() {
			break
		}
	}

	return val
}

func ratFromConstRationalFunc(r *polynomial.RationalFunc) (*big.Rat, bool) {
	if r == nil || !r.IsConstant() {
		return nil, false
	}
	if r.IsZero() {
		return big.NewRat(0, 1), true
	}
	if r.Num == nil || r.Den == nil || r.Den.IsZero() {
		return nil, false
	}
	if r.Num.Var != "" || r.Num.Head != nil {
		return nil, false
	}
	if r.Den.Var != "" || r.Den.Head != nil {
		return nil, false
	}
	if r.Num.Const == nil || r.Den.Const == nil || r.Den.Const.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const), true
}

func evalAlgebraicFunctionAtBranch(
	f *AlgebraicFunction,
	baseVar string,
	alpha *big.Rat,
	yVal *big.Rat,
) (*big.Rat, bool) {
	if f == nil || f.Rep == nil {
		return nil, false
	}
	if alpha == nil || yVal == nil {
		return nil, false
	}

	sum := big.NewRat(0, 1)

	if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
		cVal, ok := evalRationalFuncAtRat(f.Rep.Const, baseVar, alpha)
		if !ok {
			return nil, false
		}
		sum.Add(sum, cVal)
	}

	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		cVal, ok := evalRationalFuncAtRat(t.Coeff, baseVar, alpha)
		if !ok {
			return nil, false
		}
		pow := powRat(yVal, t.Exp)
		term := new(big.Rat).Mul(cVal, pow)
		sum.Add(sum, term)
	}

	return sum, true
}

// computeResidueViaPuiseux computes the residue of f at a place using Puiseux expansion.
// For f = g(x,y) dx, the residue is the coefficient of t^{-1} when f dx is expressed
// in terms of the local parameter t.
func computePuiseuxResidue(f *AlgebraicFunction, place *PuiseuxPlace, D *polynomial.DiffOperator) (*polynomial.RationalFunc, error) {
	if place == nil || place.PuiseuxBranch == nil || f == nil {
		return nil, fmt.Errorf("computePuiseuxResidue: nil input")
	}

	ext := place.Extension
	if ext == nil {
		return nil, fmt.Errorf("computeResidueViaPuiseux: nil extension")
	}

	if !place.IsInfinity && place.local != nil {
		// Scaled uniformizer x - a = mu*s^e (Ferratica-0y53q.7): f dx = f(a + mu*s) mu ds,
		// so the residue is mu times the residue of the localized function at the local place.
		lf, err := place.localizeFunction(f)
		if err != nil {
			return nil, fmt.Errorf("computePuiseuxResidue: %w", err)
		}
		res, err := computeFinitePuiseuxResidue(lf, place.local)
		if err != nil {
			return nil, err
		}
		return res.Mul(polynomial.NewRationalConst(new(big.Rat).Set(place.UniformizerScale))), nil
	}

	if place.IsInfinity {
		// Reduce infinity residue to a finite residue at t=0 under x=1/t:
		//   f(x,y) dx = -(f(1/t,y))/t^2 dt.
		recExt, err := reciprocalExtension(ext)
		if err != nil {
			return nil, fmt.Errorf("computeResidueViaPuiseux: reciprocal extension failed: %w", err)
		}
		recVar := recExt.BaseVar
		if recVar == "" {
			return nil, fmt.Errorf("computeResidueViaPuiseux: reciprocal base variable missing")
		}

		recF, err := transformDifferentialToReciprocal(f, ext.BaseVar, recVar, recExt)
		if err != nil {
			return nil, fmt.Errorf("computeResidueViaPuiseux: reciprocal transform failed: %w", err)
		}

		zero := polynomial.NewRationalZero()
		finitePlace := &PuiseuxPlace{
			BasePoint:     zero,
			PuiseuxBranch: place.PuiseuxBranch,
			Ramification:  place.Ramification,
			IsInfinity:    false,
			Extension:     recExt,
		}
		return computeFinitePuiseuxResidue(recF, finitePlace)
	}

	return computeFinitePuiseuxResidue(f, place)
}

func transformDifferentialToReciprocal(
	f *AlgebraicFunction,
	fromVar string,
	recVar string,
	recExt *AlgebraicExtension,
) (*AlgebraicFunction, error) {
	if f == nil || f.Rep == nil {
		return nil, fmt.Errorf("nil algebraic function")
	}
	if fromVar == "" || recVar == "" {
		return nil, fmt.Errorf("missing variables in reciprocal transform")
	}

	one := big.NewRat(1, 1)
	minusOne := big.NewRat(-1, 1)
	tPoly := polynomial.NewPolyVar(recVar)
	t2 := tPoly.Mul(tPoly)
	dxFactor := polynomial.NewRationalFunc(polynomial.NewPolyConst(minusOne), t2) // dx = -dt/t^2

	out := polynomial.NewPolyOverFieldZero()
	addCoeff := func(coeff *polynomial.RationalFunc, exp int) error {
		sub, err := substituteRationalFuncReciprocal(coeff, fromVar, recVar)
		if err != nil {
			return err
		}
		sub = sub.Mul(dxFactor).Simplify()
		if exp == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(sub))
		} else {
			out = out.Add(polynomial.NewPolyOverFieldMonomial(f.Rep.Var, sub, exp))
		}
		return nil
	}

	if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
		if err := addCoeff(f.Rep.Const, 0); err != nil {
			return nil, err
		}
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if err := addCoeff(t.Coeff, t.Exp); err != nil {
			return nil, err
		}
	}

	if out.IsZero() {
		out = polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(0, 1)), polynomial.NewPolyConst(one)))
	}
	return NewAlgebraicFunction(out, recExt), nil
}

func computeFinitePuiseuxResidue(f *AlgebraicFunction, place *PuiseuxPlace) (*polynomial.RationalFunc, error) {
	if place == nil || place.Extension == nil || place.PuiseuxBranch == nil || f == nil {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: nil input")
	}
	if place.BasePoint == nil || !place.BasePoint.IsConstant() {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: finite place requires constant base point")
	}

	e := place.Ramification
	if e <= 0 {
		e = 1
	}
	if _, err := ensurePuiseuxPlaceCertified(place, 1); err != nil {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: uncertified Puiseux branch: %w", err)
	}

	alpha, ok := ratFromConstRationalFunc(place.BasePoint)
	if !ok {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: non-rational base point")
	}

	// f ∈ K(x): no branch is needed. At a place of ramification e over x = alpha the residue
	// of f dx is e·Res_{x=alpha}(f dx), the (x−alpha)^(-1) Laurent coefficient of a rational
	// function, at any pole order. The branch-series route below can only read a finite window
	// and declined dx itself on y² = x³+x at infinity (a pole of order 4 in the local
	// parameter), which left the residues at infinity undecided.
	if f.Rep.Head == nil {
		if c, ok := rationalLaurentResidue(f.Rep.Const, place.Extension.BaseVar, alpha); ok {
			// Keep the place's certificate as current as the branch route would (it records
			// the simple-pole local convention); the value above does not depend on it.
			_, _ = ensurePuiseuxPlaceCertified(place, e+1)
			return polynomial.NewRationalConst(new(big.Rat).Mul(big.NewRat(int64(e), 1), c)), nil
		}
	}

	val, err := place.PuiseuxValuation(f)
	if err != nil {
		return nil, err
	}
	if val > -e {
		return polynomial.NewRationalZero(), nil
	}
	if val < -e {
		// HIGHER-ORDER POLE (Ferratica-4mwq). The residue is no longer the leading
		// coefficient: with x - alpha = t^e we have dx = e*t^(e-1) dt, so for
		// f = sum_k c_k t^k the differential is e*sum_k c_k t^(k+e-1) dt and the residue is
		// the coefficient of t^(-1), namely e*c_(-e). When val = -e that is the leading term,
		// which is the branch-limit case handled below; when val < -e it sits deeper in the
		// expansion and has to be read off the local Laurent series.
		res, err := higherOrderPuiseuxResidue(f, place, e, val, alpha)
		if err != nil {
			return nil, err
		}
		return res, nil
	}
	requiredOrder := e + 1
	if requiredOrder < 2 {
		requiredOrder = 2
	}
	if _, err := ensurePuiseuxPlaceCertified(place, requiredOrder); err != nil {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: Puiseux branch not certified to residue order %d: %w", requiredOrder, err)
	}

	series := place.PuiseuxBranch
	if len(series.Coefficients) == 0 || series.Coefficients[0] == nil {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: missing branch leading coefficient")
	}

	baseVar := place.Extension.BaseVar
	if baseVar == "" {
		baseVar = "x"
	}

	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(baseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	aRF := polynomial.NewRationalConst(new(big.Rat).Set(alpha))
	xMinusA := xRF.Sub(aRF).Simplify()
	scaled := f.Scale(xMinusA)

	yEval, err := branchLimitYAtBasepoint(series, scaled)
	if err != nil {
		return nil, err
	}
	branchVal, ok := evalAlgebraicFunctionAtBranch(scaled, baseVar, alpha, yEval)
	if !ok {
		// A 0/0 form at the basepoint: the limit exists but cannot be taken by substitution.
		// Fall back to reading e*[t^-e] f off the local Laurent expansion, which is the same
		// quantity computed without a pointwise quotient (Ferratica-l2bv).
		if res, rerr := puiseuxResidueFromExpansion(f, place, e, alpha); rerr == nil {
			return res, nil
		}
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: branch evaluation failed")
	}

	res := new(big.Rat).Mul(big.NewRat(int64(e), 1), branchVal)
	return polynomial.NewRationalConst(res), nil
}

// rationalLaurentResidue returns the coefficient of (x−a)^(-1) in the Laurent expansion of
// r ∈ Q(x) at x = a. ok is false when r has coefficients outside Q (symbolic parameters) or
// cannot be expanded.
func rationalLaurentResidue(r *polynomial.RationalFunc, xVar string, a *big.Rat) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return big.NewRat(0, 1), true
	}
	if a == nil || xVar == "" {
		return nil, false
	}
	denPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, xVar)
	if err != nil || denPOF == nil {
		return nil, false
	}
	numPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, xVar)
	if err != nil || numPOF == nil {
		return nil, false
	}
	dDeg, nDeg := denPOF.Degree(), numPOF.Degree()
	if dDeg < 0 {
		return nil, false
	}
	if nDeg < 0 {
		nDeg = 0
	}
	// den = (x−a)^s·u with u(a) != 0; r = num/(x−a)^s/u, and the wanted coefficient is the
	// (x−a)^(s−1) Taylor coefficient of num/u.
	denC, ok := polyLocalTaylorCoeffs(r.Den, xVar, a, dDeg+1)
	if !ok {
		return nil, false
	}
	s := -1
	for i, v := range denC {
		if v.Sign() != 0 {
			s = i
			break
		}
	}
	if s < 0 {
		return nil, false
	}
	if s == 0 {
		return big.NewRat(0, 1), true // no pole at a
	}
	need := s // Taylor coefficients 0..s−1 of num/u
	numC, ok := polyLocalTaylorCoeffs(r.Num, xVar, a, nDeg+need+1)
	if !ok {
		return nil, false
	}
	coeffAt := func(cs []*big.Rat, i int) *big.Rat {
		if i < len(cs) && cs[i] != nil {
			return cs[i]
		}
		return big.NewRat(0, 1)
	}
	u := func(i int) *big.Rat { return coeffAt(denC, i+s) }
	// q = num/u as a power series: q_k = (num_k − sum_{j=1..k} u_j·q_{k−j}) / u_0.
	u0 := u(0)
	if u0.Sign() == 0 {
		return nil, false
	}
	q := make([]*big.Rat, need)
	for k := 0; k < need; k++ {
		acc := new(big.Rat).Set(coeffAt(numC, k))
		for j := 1; j <= k; j++ {
			acc.Sub(acc, new(big.Rat).Mul(u(j), q[k-j]))
		}
		q[k] = acc.Quo(acc, u0)
	}
	return q[need-1], true
}

func branchLimitYAtBasepoint(series *PuiseuxSeries, f *AlgebraicFunction) (*big.Rat, error) {
	if series == nil {
		return nil, fmt.Errorf("branchLimitYAtBasepoint: nil series")
	}
	if len(series.Coefficients) == 0 || series.Coefficients[0] == nil {
		return nil, fmt.Errorf("branchLimitYAtBasepoint: missing coefficients")
	}
	if series.InitialExp == nil {
		return nil, fmt.Errorf("branchLimitYAtBasepoint: missing initial exponent")
	}
	if series.InitialExp.Sign() == 0 {
		return new(big.Rat).Set(series.Coefficients[0]), nil
	}
	if series.InitialExp.Sign() > 0 {
		return big.NewRat(0, 1), nil
	}

	// y -> ∞ at the base point for negative leading exponent. If f still depends on y
	// after scaling by (x-a), we would need deeper local-series arithmetic.
	if f != nil && f.Rep != nil {
		for t := f.Rep.Head; t != nil; t = t.Next {
			if t.Coeff != nil && !t.Coeff.IsZero() && t.Exp > 0 {
				return nil, fmt.Errorf("branchLimitYAtBasepoint: negative branch exponent with y-dependent scaled function")
			}
		}
	}
	return big.NewRat(0, 1), nil
}

// shiftPolyByConstant computes F(x + a, y) from F(x, y).
func shiftPolyByConstant(F *polynomial.PolyOverField, xVar string, a *polynomial.RationalFunc) (*polynomial.PolyOverField, error) {
	if F == nil || F.IsZero() {
		return F, nil
	}

	if a == nil || a.IsZero() {
		return F, nil
	}

	// For now, return the original polynomial if shift is zero
	// A full implementation would substitute x -> x + a in all coefficients

	// Check if a is constant
	if !a.IsConstant() {
		return F, nil // Can't shift by non-constant
	}

	aConst := a.Num.Const
	if aConst == nil || aConst.Sign() == 0 {
		return F, nil
	}

	// Apply shift to each coefficient
	result := polynomial.NewPolyOverFieldZero()

	if F.Const != nil && !F.Const.IsZero() {
		shiftedCoeff, err := shiftRationalFuncByConstant(F.Const, xVar, aConst)
		if err != nil {
			return nil, err
		}
		result = polynomial.NewPolyOverFieldConst(shiftedCoeff)
	}

	for t := F.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		shiftedCoeff, err := shiftRationalFuncByConstant(t.Coeff, xVar, aConst)
		if err != nil {
			return nil, err
		}
		term := polynomial.NewPolyOverFieldMonomial(F.Var, shiftedCoeff, t.Exp)
		result = result.Add(term)
	}

	return result, nil
}

// shiftRationalFuncByConstant computes f(x + a) from f(x).
func shiftRationalFuncByConstant(f *polynomial.RationalFunc, xVar string, a *big.Rat) (*polynomial.RationalFunc, error) {
	if f == nil || f.IsZero() {
		return f, nil
	}

	if a == nil || a.Sign() == 0 {
		return f, nil
	}

	base := polynomial.NewRationalFunc(polynomial.NewPolyVar(xVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	shift := polynomial.NewRationalConst(new(big.Rat).Set(a))
	repl := base.Add(shift).Simplify()
	return substituteRationalWithMap(f, map[string]*polynomial.RationalFunc{xVar: repl})
}

// exactConstantBranchOrder computes the exact zero order of f at a constant Puiseux branch
// (InitialExp = 0) above x = a, by clearing unit denominators, shifting to the local origin,
// extending the branch series, and reading the lowest nonzero exponent of f evaluated along
// the series. Returns ok=false when the shape is unsupported (x-dependent denominators
// vanishing at a, evaluation failure, or an inconclusive all-zero truncation), in which case
// the caller keeps its conservative behavior.
func (p *PuiseuxPlace) exactConstantBranchOrder(f *AlgebraicFunction, a *big.Rat) (int, bool) {
	const orderProbeTerms = 8
	remainder, ok := p.constantBranchSeriesCoeffs(f, a, orderProbeTerms)
	if !ok {
		return 0, false
	}
	for idx, c := range remainder {
		if c != nil && c.Sign() != 0 {
			return idx, true
		}
	}
	// All-zero truncation: inconclusive (order beyond the probe window).
	return 0, false
}

// polyLocalTaylorCoeffs returns b_0..b_{depth-1} of p(a+u) = sum_m b_m u^m for a polynomial p
// in xVar whose coefficients are rational constants. The expansion is done by direct binomial
// expansion of each x^k, NOT via shiftPolyByConstant: that helper substitutes x -> x+a inside
// the COEFFICIENTS of a polynomial in another main variable, so calling it on a polynomial whose
// own main variable is xVar leaves the x-powers untouched and silently returns p unchanged.
//
// Every coefficient of p contributes to every lower Taylor coefficient when a != 0, so the raw
// coefficients are collected in full before the expansion; truncating p first would be wrong.
func polyLocalTaylorCoeffs(p *polynomial.PolyMV, xVar string, a *big.Rat, depth int) ([]*big.Rat, bool) {
	if depth < 1 {
		depth = 1
	}
	pof, err := polynomial.PolyMVToPolyOverFieldByVar(p, xVar)
	if err != nil || pof == nil {
		return nil, false
	}
	raw := make(map[int]*big.Rat)
	add := func(exp int, coeff *polynomial.RationalFunc) bool {
		r := extractRationalConst(coeff)
		if r == nil {
			return false // coefficient outside Q: unsupported here
		}
		if cur, ok := raw[exp]; ok {
			cur.Add(cur, r)
		} else {
			raw[exp] = new(big.Rat).Set(r)
		}
		return true
	}
	if pof.Const != nil && !pof.Const.IsZero() {
		if !add(0, pof.Const) {
			return nil, false
		}
	}
	for t := pof.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if !add(t.Exp, t.Coeff) {
			return nil, false
		}
	}

	out := make([]*big.Rat, depth)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for k, c := range raw {
		if c == nil || c.Sign() == 0 || k < 0 {
			continue
		}
		if a.Sign() == 0 {
			if k < depth {
				out[k].Add(out[k], c)
			}
			continue
		}
		// x^k = ((x-a)+a)^k = sum_m C(k,m) a^(k-m) u^m
		pow := new(big.Rat).SetInt64(1) // a^(k-m), starting at m = k
		for m := k; m >= 0; m-- {
			if m < depth {
				bin := new(big.Rat).SetInt(new(big.Int).Binomial(int64(k), int64(m)))
				term := new(big.Rat).Mul(c, bin)
				term.Mul(term, pow)
				out[m].Add(out[m], term)
			}
			pow.Mul(pow, a)
		}
	}
	return out, true
}

// branchSeriesExpansion evaluates f along the Puiseux branch above x = a, returning the local
// expansion of f in the uniformizer t (x - a = t^n) with an explicit absolute-exponent base.
// The series is extended to at least probeTerms terms. Returns ok=false when the shape is
// unsupported (x-dependent denominators vanishing at a, shift/extension/evaluation failure);
// callers keep their conservative behavior in that case.
//
// Unlike the constantBranchSeriesCoeffs wrapper below, this does NOT require a constant branch:
// the returned puiseuxExpansion carries its own base, so a caller reading a specific exponent
// gets the right coefficient on ramified and pole branches alike (Ferratica-syp3).
func (p *PuiseuxPlace) branchSeriesExpansion(f *AlgebraicFunction, a *big.Rat, probeTerms int) (*puiseuxExpansion, bool) {
	if p == nil || p.Extension == nil || f == nil || f.Rep == nil || f.Rep.IsZero() {
		return nil, false
	}
	if p.local != nil {
		// Scaled uniformizer (Ferratica-0y53q.7): expand f(a + mu*s, y) at the local
		// place, i.e. in t with x - a = mu*t^e. A coefficient of t^k differs from the one in the
		// unscaled t' = mu^(1/e) t by the factor mu^(k/e), the same for every function, so
		// vanishing conditions are unchanged; residues apply the factor mu explicitly
		// (computePuiseuxResidue).
		lf, err := p.localizeFunction(f)
		if err != nil {
			return nil, false
		}
		return p.local.branchSeriesExpansion(lf, new(big.Rat), probeTerms)
	}
	if probeTerms < 1 {
		probeTerms = 1
	}
	if _, err := ensurePuiseuxPlaceCertified(p, probeTerms); err != nil {
		return nil, false
	}
	ext := p.Extension
	xVar := ext.BaseVar
	yVar := ext.ExtVar
	if xVar == "" || yVar == "" {
		return nil, false
	}

	// Split each coefficient's denominator as (x-a)^r * u(x) with u(a) != 0. A nonzero r means the
	// coefficient is NOT a local unit -- precisely the case this helper used to decline outright.
	// The expansion is then built for (x-a)^R * f with R = max_j r_j, which has no vanishing
	// denominator, and the resulting R*n shift is removed from the base at the end.
	//
	// This is what lets a pole carried by a COEFFICIENT rather than by the overall valuation be
	// expanded at all (Ferratica-l2bv). Scaling by (x-alpha)^m with m = ceil(-val/e), as
	// higherOrderPuiseuxResidue does, is not always enough: on y^3 = x^2 at x = 0 (e = 3,
	// InitialExp = 2/3) the function 1/x + y^2/x^2 has val = -3, so m = 1, while the y^2
	// coefficient needs 2. The prescaling suffices only when |InitialExp*e| = 1, because then the
	// branch offsets s_j lie in a window narrower than e and the term with the largest r also
	// carries the most negative valuation; for |InitialExp*e| > 1 that ordering breaks.
	denomOrder := func(den *polynomial.PolyMV) (int, bool) {
		pof, err := polynomial.PolyMVToPolyOverFieldByVar(den, xVar)
		if err != nil || pof == nil {
			return 0, false
		}
		probe := pof.Degree() + 2
		denC, okDen := polyLocalTaylorCoeffs(den, xVar, a, probe)
		if !okDen {
			return 0, false
		}
		for i, v := range denC {
			if v.Sign() != 0 {
				return i, true
			}
		}
		// Vanishes to every probed order: the denominator is zero at a beyond its own degree,
		// which cannot happen for a nonzero polynomial. Decline rather than guess.
		return 0, false
	}

	maxDenOrder := 0
	scanOrder := func(c *polynomial.RationalFunc) bool {
		if c == nil || c.IsZero() || c.Den == nil || c.Den.IsOne() {
			return true
		}
		r, ok := denomOrder(c.Den)
		if !ok {
			return false
		}
		if r > maxDenOrder {
			maxDenOrder = r
		}
		return true
	}
	if !scanOrder(f.Rep.Const) {
		return nil, false
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if !scanOrder(t.Coeff) {
			return nil, false
		}
	}
	R := maxDenOrder

	// Denominators are expanded as exact local Taylor series to this many terms; the caller
	// reads at most probeTerms coefficients, so a couple of spare terms suffice. The R extra
	// terms cover the (x-a)^R rescaling applied below.
	depth := probeTerms + 2 + R

	xMinusALocal := polynomial.NewPolyVar(xVar).Sub(polynomial.NewPolyConst(new(big.Rat).Set(a)))
	shiftUp := func(q *polynomial.PolyMV, k int) *polynomial.PolyMV {
		for i := 0; i < k; i++ {
			q = q.Mul(xMinusALocal)
		}
		return q
	}

	cleared := polynomial.NewPolyOverFieldZero()
	collect := func(c *polynomial.RationalFunc, exp int) bool {
		if c == nil || c.IsZero() {
			return true
		}
		num := c.Num
		if c.Den != nil && !c.Den.IsOne() {
			// Replace 1/den(x) by its EXACT truncated Taylor series about x = a, written as a
			// polynomial in (x - a) so the global shift below carries it to the local
			// coordinate along with everything else.
			//
			// The previous code substituted the CONSTANT 1/den(a) here. That multiplies f by
			// the unit den(a)/den(x), which preserves the ORDER of vanishing -- enough for the
			// leading-coefficient consumers this helper was written for -- but corrupts every
			// coefficient after the first, and exactConstantBranchOrder and the Riemann-Roch
			// vanishing conditions in riemann_roch.go both read deeper than the first.
			// Taylor-expand the denominator deep enough to see past its vanishing order r and
			// still have `depth` coefficients of the unit part u.
			denC, okDen := polyLocalTaylorCoeffs(c.Den, xVar, a, depth+R+1)
			if !okDen {
				return false
			}
			r := -1
			for i, v := range denC {
				if v.Sign() != 0 {
					r = i
					break
				}
			}
			if r < 0 || r > R {
				return false
			}
			// den = (x-a)^r * u with u(a) != 0; uC are the Taylor coefficients of u.
			uC := denC[r:]
			// Reciprocal series of u: e_0 = 1/u_0, e_m = -(1/u_0) * sum_{j=1..m} u_j * e_{m-j}.
			inv := make([]*big.Rat, depth)
			inv[0] = new(big.Rat).Inv(uC[0])
			for m := 1; m < depth; m++ {
				acc := new(big.Rat)
				for j := 1; j <= m && j < len(uC); j++ {
					acc.Add(acc, new(big.Rat).Mul(uC[j], inv[m-j]))
				}
				inv[m] = new(big.Rat).Neg(new(big.Rat).Mul(acc, inv[0]))
			}
			// invPoly = sum_m e_m * (x - a)^m, in the ORIGINAL coordinate.
			invPoly := polynomial.NewPolyZero()
			pow := polynomial.NewPolyConst(big.NewRat(1, 1))
			for m := 0; m < depth; m++ {
				if inv[m].Sign() != 0 {
					invPoly = invPoly.Add(polynomial.NewPolyConst(inv[m]).Mul(pow))
				}
				pow = pow.Mul(xMinusALocal)
			}
			// Contribute (x-a)^(R-r) * num * (1/u): the global (x-a)^R factor cancels this
			// coefficient's own (x-a)^-r exactly, leaving a polynomial.
			scaled := polynomial.NewRationalFunc(
				shiftUp(num.Mul(invPoly), R-r),
				polynomial.NewPolyConst(big.NewRat(1, 1)))
			cleared = cleared.Add(polynomial.NewPolyOverFieldMonomial(yVar, scaled, exp))
			return true
		}
		cleared = cleared.Add(polynomial.NewPolyOverFieldMonomial(yVar,
			polynomial.NewRationalFunc(shiftUp(num, R), polynomial.NewPolyConst(big.NewRat(1, 1))), exp))
		return true
	}
	if !collect(f.Rep.Const, 0) {
		return nil, false
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if !collect(t.Coeff, t.Exp) {
			return nil, false
		}
	}
	if cleared.IsZero() {
		return nil, false
	}

	// Shift to the local origin x -> x + a (the branch series is local at a).
	shifted := cleared
	if a.Sign() != 0 {
		var err error
		shifted, err = shiftPolyByConstant(cleared, xVar, polynomial.NewRationalConst(a))
		if err != nil || shifted == nil {
			return nil, false
		}
	}

	// Extend the series enough to expose probeTerms coefficients, then evaluate.
	series := p.PuiseuxBranch
	if series.NumTerms < probeTerms+R && ext.MinimalPoly != nil {
		local := ext.MinimalPoly
		if a.Sign() != 0 {
			if sh, err := shiftPolyByConstant(ext.MinimalPoly, xVar, polynomial.NewRationalConst(a)); err == nil && sh != nil {
				local = sh
			} else {
				return nil, false
			}
		}
		if extended, err := ExtendPuiseux(local, series, xVar, yVar, probeTerms+R-series.NumTerms); err == nil && extended != nil {
			series = extended
		}
	}

	remainder, err := evaluatePuiseux(shifted, series, xVar, yVar)
	if err != nil {
		return nil, false
	}
	// The expansion was built for (x-a)^R * f = t^(R*n) * f, so shift the base back down.
	if R > 0 && remainder != nil {
		ram := remainder.Ram
		if ram <= 0 {
			ram = 1
		}
		remainder.BaseExp -= int64(R) * ram
	}
	return remainder, true
}

// constantBranchSeriesCoeffs is the 0-based view of branchSeriesExpansion, in which index i is
// the coefficient of t^i. It is the form the zero-order and Riemann-Roch consumers expect.
//
// It declines whenever the expansion does not actually start at exponent 0, i.e. on a branch
// with genuinely negative local exponents. Those callers previously guarded themselves against
// that case by inspecting InitialExp before calling; keeping the check here as well makes the
// requirement a property of the accessor rather than of each call site, so a fixed index can
// never be read out of an offset slice.
func (p *PuiseuxPlace) constantBranchSeriesCoeffs(f *AlgebraicFunction, a *big.Rat, probeTerms int) ([]*big.Rat, bool) {
	exp, ok := p.branchSeriesExpansion(f, a, probeTerms)
	if !ok {
		return nil, false
	}
	coeffs, ok := exp.baseZeroSlice()
	if !ok {
		return nil, false
	}
	return coeffs, true
}

// puiseuxResidueFromExpansion computes res_P(f dx) = e * [t^(-e)] f directly from the local
// Laurent expansion, without evaluating any quotient pointwise.
//
// It exists for the case where the branch-limit evaluation is a 0/0 form: when a coefficient's
// denominator vanishes at alpha, evalAlgebraicFunctionAtBranch cannot substitute x = alpha and the
// branch value of y, even though the limit is perfectly well defined. On y^3 = x^2 at x = 0 the
// function 1/x + y^2/x^2 has val = -e = -3, so the branch-limit path is selected, and its scaled
// form 1 + y^2/x evaluates to 1 + 0/0 pointwise while the true limit is 1 and the residue is 3.
//
// branchSeriesExpansion now expands such coefficients (it splits den = (x-a)^r * u), and the
// expansion reports absolute exponents, so the coefficient of t^(-e) can simply be read off.
func puiseuxResidueFromExpansion(
	f *AlgebraicFunction,
	place *PuiseuxPlace,
	e int,
	alpha *big.Rat,
) (*polynomial.RationalFunc, error) {
	if f == nil || place == nil || alpha == nil {
		return nil, fmt.Errorf("puiseuxResidueFromExpansion: nil input")
	}
	if e <= 0 {
		e = 1
	}
	probe := e + 8
	exp, ok := place.branchSeriesExpansion(f, alpha, probe)
	if !ok {
		return nil, fmt.Errorf("puiseuxResidueFromExpansion: local expansion unavailable")
	}
	want := int64(-e)
	if want < exp.BaseExp {
		// The pole is deeper than the window that was built; reporting zero here would invent a
		// residue, so decline instead.
		return nil, fmt.Errorf("puiseuxResidueFromExpansion: expansion starts at t^%d, above t^%d",
			exp.BaseExp, want)
	}
	if want > exp.maxExpUnit() {
		// Past the top of the window: either an exact finite expansion or a truncation. Ask for a
		// substantially deeper window; an exact expansion does not grow, a truncated one does.
		deeper, ok2 := place.branchSeriesExpansion(f, alpha, probe+16)
		if !ok2 || deeper.maxExpUnit() != exp.maxExpUnit() {
			return nil, fmt.Errorf("puiseuxResidueFromExpansion: series truncated before t^%d", want)
		}
		return polynomial.NewRationalZero(), nil
	}
	c := exp.coeffAtUnit(want)
	if c == nil {
		return polynomial.NewRationalZero(), nil
	}
	return polynomial.NewRationalConst(new(big.Rat).Mul(big.NewRat(int64(e), 1), c)), nil
}

// higherOrderPuiseuxResidue extracts the residue at a finite place whose pole order EXCEEDS the
// ramification, i.e. v_P(f) < -e (Ferratica-4mwq). Below that threshold the residue is
// the branch limit; here it is a deeper Laurent coefficient.
//
// THE IDENTITY. With x - alpha = t^e the differential is f dx = e*t^(e-1)*f dt, so
//
//	res_P(f dx) = e * [t^(-e)] f
//
// STRATEGY. branchSeriesExpansion can expand a function that is REGULAR at the place, but
// declines when a denominator vanishes there -- which is precisely what a pole is. So the pole is
// cleared first: g = (x-alpha)^m * f with m = ceil(-val/e) has non-negative valuation, and since
// (x-alpha)^m = t^(m*e),
//
//	[t^(-e)] f = [t^(m*e - e)] g
//
// which is an ordinary series coefficient of a regular function. The multiplication cancels the
// pole exactly when it comes from an explicit denominator power; when it does not cancel, the
// series helper declines and so does this, leaving the previous typed error rather than guessing.
func higherOrderPuiseuxResidue(
	f *AlgebraicFunction,
	place *PuiseuxPlace,
	e, val int,
	alpha *big.Rat,
) (*polynomial.RationalFunc, error) {
	if f == nil || place == nil || place.Extension == nil || alpha == nil {
		return nil, fmt.Errorf("higherOrderPuiseuxResidue: nil input")
	}
	if e <= 0 {
		e = 1
	}
	branch := place.PuiseuxBranch
	if branch == nil || branch.InitialExp == nil {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: higher-order pole requires deeper series (val=%d, e=%d)", val, e)
	}

	m := (-val + e - 1) / e // ceil(-val/e)
	if m < 1 {
		m = 1
	}
	shift := m * e
	idx := shift - e
	if idx < 0 {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: higher-order pole requires deeper series (val=%d, e=%d)", val, e)
	}

	baseVar := place.Extension.BaseVar
	if baseVar == "" {
		baseVar = "x"
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(baseVar), one)
	xMinusA := xRF.Sub(polynomial.NewRationalConst(new(big.Rat).Set(alpha))).Simplify()

	scale := polynomial.NewRationalConst(big.NewRat(1, 1))
	for i := 0; i < m; i++ {
		scale = scale.Mul(xMinusA)
	}
	g := f.Scale(scale.Simplify())

	// Read the coefficient by ABSOLUTE local exponent. branchSeriesExpansion carries its own
	// base, so this is correct on a constant branch, on a ramified branch with InitialExp != 0,
	// and on a branch whose own expansion carries negative exponents. Indexing a bare slice
	// here would have silently read the wrong coefficient in the last case, which is why this
	// path used to require InitialExp == 0 (Ferratica-syp3).
	exp, ok := place.branchSeriesExpansion(g, alpha, idx+4)
	if !ok {
		return nil, fmt.Errorf("computeFinitePuiseuxResidue: higher-order pole requires deeper series (val=%d, e=%d)", val, e)
	}
	if int64(idx) > exp.maxExpUnit() {
		// The window ended before the coefficient being read. That is either an EXACT finite
		// expansion -- clearing the pole often leaves a polynomial, e.g. x^2*(1/x^2) = 1, whose
		// series simply stops -- or a truncation, and reporting zero for a truncation would
		// invent a residue. Distinguish them by asking for a substantially deeper window: if
		// the expansion is exact its top exponent does not move, whereas a truncated one grows.
		deeper, ok2 := place.branchSeriesExpansion(g, alpha, idx+16)
		if !ok2 || deeper.maxExpUnit() != exp.maxExpUnit() {
			return nil, fmt.Errorf("computeFinitePuiseuxResidue: higher-order pole series truncated before t^%d (val=%d, e=%d)", idx, val, e)
		}
		return polynomial.NewRationalZero(), nil
	}
	c := exp.coeffAtUnit(int64(idx))
	if c == nil {
		return polynomial.NewRationalZero(), nil
	}
	return polynomial.NewRationalConst(new(big.Rat).Mul(big.NewRat(int64(e), 1), c)), nil
}
