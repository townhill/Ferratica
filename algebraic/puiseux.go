package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// PuiseuxSeries represents a fractional power series branch y = Σ c_k x^{k/n}.
type PuiseuxSeries struct {
	Ramification int        // n (denominator of exponents)
	InitialExp   *big.Rat   // first exponent k0/n
	Coefficients []*big.Rat // coefficients starting at k0
	NumTerms     int        // number of terms computed
}

// PuiseuxExpansion computes Puiseux branches of F(x,y)=0 at x=0 up to numTerms.
func PuiseuxExpansion(F *polynomial.PolyOverField, xVar, yVar string, numTerms int) ([]*PuiseuxSeries, error) {
	branches, _, err := puiseuxExpansionCertified(F, xVar, yVar, numTerms)
	return branches, err
}

// puiseuxExpansionCertified is PuiseuxExpansion plus whether every RATIONAL root the branch
// producers looked for was found by a factorization CERTIFIED complete (Ferratica-peu9):
// rootsCertified = false means some specialization or characteristic polynomial was factored
// without a completeness certificate, so a rational branch may be missing (the branches returned
// are still genuine: a linear factor of a correct factorization is a true factor). The flag says
// nothing about IRRATIONAL branches, which the producers never return; PuiseuxPlaceCollection
// .IsComplete accounts for those through sum(e_P) = deg_y(F).
func puiseuxExpansionCertified(F *polynomial.PolyOverField, xVar, yVar string, numTerms int) (branchesOut []*PuiseuxSeries, rootsCertified bool, err error) {
	if F == nil || F.IsZero() {
		return nil, true, nil
	}
	if numTerms <= 0 {
		numTerms = 1
	}

	// If the specialized polynomial F(0,y) has at least two distinct rational roots,
	// then x=0 is an unramified point with constant leading terms y=r+...
	//
	// For our current uses (branch identification + valuation in log-divisor construction),
	// these constant branches are the correct primary representation.
	//
	// This avoids generating spurious non-constant leading exponents from Newton polygon
	// edges in cases like y^2 - x - 1 at x=0, where the correct branches are y=±1.
	//
	// Source: Trager/images/Chapter 5/page_276.png–page_278.png (branch distinctions above
	// a finite prime are essential to build the correct residue divisors).
	constRoots, constCert := constantRootsAtOriginCertified(F, xVar, yVar)
	// An uncertified F(0, y) may hide rational roots whichever path runs below (a hidden second
	// root would even have selected the constant path), so the flag starts from it.
	rootsCertified = constCert
	if roots := constRoots; len(roots) > 1 {
		branches := make([]*PuiseuxSeries, 0, len(roots))
		for _, r := range roots {
			series := &PuiseuxSeries{
				Ramification: 1,
				InitialExp:   big.NewRat(0, 1),
				Coefficients: []*big.Rat{r},
				NumTerms:     1,
			}
			if numTerms > 1 {
				if extended, err := ExtendPuiseux(F, series, xVar, yVar, numTerms-1); err == nil && extended != nil {
					series = extended
				}
			}
			branches = append(branches, series)
		}
		return branches, rootsCertified, nil
	}

	np := ComputeNewtonPolygon(F, xVar, yVar)
	var branches []*PuiseuxSeries
	for _, edge := range np.Edges {
		// Get characteristic polynomial and try to find linear/constant roots.
		charPoly := edge.CharacteristicPolynomial(F, xVar, yVar)
		if charPoly == nil || charPoly.IsZero() {
			continue
		}
		roots, edgeCert := characteristicRootsCertified(charPoly)
		if !edgeCert {
			rootsCertified = false
		}

		// The Puiseux exponent α satisfies: terms on edge have same weighted degree i + j·α
		// For edge with slope Δj/Δi, we have α = -Δi/Δj = -1/slope
		exp := negReciprocal(edge.Slope)
		if exp == nil {
			continue
		}
		// Ramification is the denominator of the reduced exponent
		ram := int(exp.Denom().Int64())
		if ram <= 0 {
			ram = 1
		}

		// One CYCLE per place, not one per root (Ferratica-lk3l). A place of
		// ramification r carries all r determinations t -> zeta_r^j t of a single
		// expansion — Schultz: the expansion "gives r solutions for y", and it is the
		// cycles, not the solutions, "whose values of r total n"
		// (pdf/done/IntegrationOnCurves.md:54).
		//
		// With InitialExp = k1/r in lowest terms the conjugates' leading coefficients are
		// zeta_r^(j*k1)*c, and since gcd(k1,r) = 1 that orbit is {zeta_r^m * c}. For a
		// nonzero RATIONAL c its only rational members are c and, when r is even, -c. So for
		// even r the pair {c,-c} is ONE place and emitting both duplicates it: y^2 = x above
		// x = 0 yielded two places of e = 2 where the field has one, and every sum over
		// places was doubled. For odd r each rational root is already its own orbit.
		if ram%2 == 0 {
			roots = dedupRootsUpToSign(roots)
		}

		for _, r := range roots {
			series := &PuiseuxSeries{
				Ramification: ram,
				InitialExp:   exp,
				Coefficients: []*big.Rat{r},
				NumTerms:     1,
			}
			if numTerms > 1 {
				if extended, err := ExtendPuiseux(F, series, xVar, yVar, numTerms-1); err == nil && extended != nil {
					series = extended
				}
			}
			branches = append(branches, series)
		}
	}
	if len(branches) == 0 {
		for _, r := range constRoots {
			series := &PuiseuxSeries{
				Ramification: 1,
				InitialExp:   big.NewRat(0, 1),
				Coefficients: []*big.Rat{r},
				NumTerms:     1,
			}
			if numTerms > 1 {
				if extended, err := ExtendPuiseux(F, series, xVar, yVar, numTerms-1); err == nil && extended != nil {
					series = extended
				}
			}
			branches = append(branches, series)
		}
	}
	return branches, rootsCertified, nil
}

func constantRootsAtOrigin(F *polynomial.PolyOverField, xVar, yVar string) []*big.Rat {
	roots, _ := constantRootsAtOriginCertified(F, xVar, yVar)
	return roots
}

// constantRootsAtOriginCertified is constantRootsAtOrigin plus whether the root list is the
// COMPLETE list of simple rational roots of F(0, y): true for the closed-form degree-1 and
// degree-2 cases and for a degree >= 3 specialization whose factorization is certified complete
// (rationalRootsCertified). false never removes a root: every root returned is a genuine
// simple root.
func constantRootsAtOriginCertified(F *polynomial.PolyOverField, xVar, yVar string) ([]*big.Rat, bool) {
	if F == nil || F.IsZero() || F.Var != yVar {
		return nil, true
	}

	coeffs := make(map[int]*big.Rat)
	maxExp := 0

	if F.Const != nil && !F.Const.IsZero() {
		c, ok := evalRationalFuncAtRat(F.Const, xVar, big.NewRat(0, 1))
		if !ok {
			return nil, false
		}
		coeffs[0] = c
	}

	for t := F.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, ok := evalRationalFuncAtRat(t.Coeff, xVar, big.NewRat(0, 1))
		if !ok {
			return nil, false
		}
		coeffs[t.Exp] = c
		if t.Exp > maxExp {
			maxExp = t.Exp
		}
	}

	if maxExp == 0 {
		return nil, true
	}

	switch maxExp {
	case 1:
		a1 := coeffs[1]
		a0 := coeffs[0]
		if a1 == nil || a1.Sign() == 0 {
			return nil, false
		}
		if a0 == nil {
			a0 = big.NewRat(0, 1)
		}
		root := new(big.Rat).Neg(a0)
		root.Quo(root, a1)
		return []*big.Rat{root}, true
	case 2:
		a2 := coeffs[2]
		a1 := coeffs[1]
		a0 := coeffs[0]
		if a2 == nil || a2.Sign() == 0 {
			return nil, false
		}
		if a1 == nil {
			a1 = big.NewRat(0, 1)
		}
		if a0 == nil {
			a0 = big.NewRat(0, 1)
		}
		disc := new(big.Rat).Mul(a1, a1)
		tmp := new(big.Rat).Mul(big.NewRat(4, 1), a2)
		tmp.Mul(tmp, a0)
		disc.Sub(disc, tmp)
		sqrtDisc, ok := sqrtRatIfSquare(disc)
		if !ok || sqrtDisc == nil {
			return nil, true // no rational root: the (empty) list is complete
		}
		twoA := new(big.Rat).Mul(big.NewRat(2, 1), a2)
		r1 := new(big.Rat).Neg(a1)
		r1.Add(r1, sqrtDisc)
		r1.Quo(r1, twoA)

		r2 := new(big.Rat).Neg(a1)
		r2.Sub(r2, sqrtDisc)
		r2.Quo(r2, twoA)
		if r1.Cmp(r2) == 0 {
			// A zero discriminant is a DOUBLE root: it belongs to the Newton-polygon path, exactly
			// as the degree >= 3 case below keeps simple roots only. Returning it here made the
			// fallback emit y = 0 as an unramified branch of y^2 = x^3 - x above x = 0, where the
			// one place has e = 2 (review finding A4, Ferratica-0y53q.7).
			return nil, true
		}
		return []*big.Rat{r1, r2}, true
	default:
		// Degree >= 3: extract the SIMPLE rational roots of F(0, y) exactly via
		// Q-factorization (linear monic factors with multiplicity 1). Multiple roots are
		// excluded — they indicate ramification and belong to the Newton-polygon path.
		// This unblocks unramified points whose specialized polynomial has a single
		// rational root among irrational/complex conjugates, e.g. y^3 - 1 at x = 0 on
		// y^3 = x^2 + 1 (the R1 corpus pieces): previously this returned nil and
		// ComputePuiseuxPlacesAbove found NO places above such points, so genuine
		// rational-residue divisors came back empty (plan R1.3 probe finding).
		pof := polynomial.NewPolyOverFieldZero()
		for exp, c := range coeffs {
			if c == nil || c.Sign() == 0 {
				continue
			}
			pof = pof.Add(polynomial.NewPolyOverFieldMonomial(yVar, polynomial.NewRationalConst(c), exp))
		}
		if pof.IsZero() || pof.Degree() != maxExp {
			return nil, false
		}
		// Ferratica-peu9: the roots must come from a factorization CERTIFIED complete, or
		// the list must say it may be partial. FactorUnivariateQ leaves a unit binomial of degree
		// >= 32 unfactored, so y^33 + 1 (y^33 = x - 1 above x = 0) yielded no root although
		// y = -1 is one. rationalRootsCertified keeps the historic factor ORDER (it is the
		// BranchIdx convention over a linear prime) and appends what the certified factorization
		// adds.
		return rationalRootsCertified(pof, xVar, true)
	}
}

// rationalRootsCertified returns the rational roots of the univariate pof over Q read off its
// LINEAR factors -- simpleOnly: each root whose linear factor occurs exactly once (simple roots);
// otherwise one entry per occurrence of a linear factor -- and whether that list is COMPLETE.
//
// Order is part of the contract: the roots come in the order of FactorUnivariateQ's linear
// factors, because the Puiseux places above a point are numbered in that order and that numbering
// is the repo's BranchIdx convention. The historic factorization is therefore read first
// (polynomial.FactorUnivariateQWithCertificate, unchanged output plus an honest completeness
// flag). Only when it is NOT certified is polynomial.FactorUnivariateQCertified consulted, and
// the roots it adds are APPENDED (existing indices never move). complete = false then reports
// that even the certified factorization could not be certified. Every root returned is a genuine
// root (a linear factor of a correct factorization is a true factor), and multiplicities are
// exact either way: both factorizations split f into squarefree layers first.
func rationalRootsCertified(pof *polynomial.PolyOverField, xVar string, simpleOnly bool) ([]*big.Rat, bool) {
	factors, cert, err := factorUnivariateQWithCertificateFn(pof)
	if err != nil {
		return nil, false
	}
	out := rationalRootsOfLinearFactors(factors, xVar, simpleOnly)
	if cert {
		return out, true
	}
	cFactors, cCert, cErr := factorUnivariateQCertifiedFn(pof)
	if cErr != nil {
		return out, false
	}
	seen := make(map[string]bool, len(out))
	for _, r := range out {
		seen[r.RatString()] = true
	}
	for _, r := range rationalRootsOfLinearFactors(cFactors, xVar, simpleOnly) {
		if !seen[r.RatString()] { // a root the historic list missed (every occurrence of it)
			out = append(out, r)
		}
	}
	return out, cCert
}

// rationalRootsOfLinearFactors reads the rational roots off the linear factors c1*y + c0 of a
// factorization, in factor order. simpleOnly keeps only the roots whose linear factor occurs once
// (constantRootsAtOrigin: a multiple root belongs to the Newton-polygon path); otherwise every
// occurrence is returned (characteristicRoots).
func rationalRootsOfLinearFactors(factors []*polynomial.PolyOverField, xVar string, simpleOnly bool) []*big.Rat {
	counts := make(map[string]int)
	rootByKey := make(map[string]*big.Rat)
	order := []string{}
	var all []*big.Rat
	for _, f := range factors {
		if f == nil || f.Degree() != 1 {
			continue
		}
		// Monic linear factor y + c0/c1: root = -c0/c1.
		lc := f.LeadingCoeff()
		if lc == nil || lc.IsZero() {
			continue
		}
		lcVal, ok := evalRationalFuncAtRat(lc, xVar, big.NewRat(0, 1))
		if !ok || lcVal == nil || lcVal.Sign() == 0 {
			continue
		}
		c0 := big.NewRat(0, 1)
		if f.Const != nil && !f.Const.IsZero() {
			v, ok := evalRationalFuncAtRat(f.Const, xVar, big.NewRat(0, 1))
			if !ok || v == nil {
				continue
			}
			c0 = v
		}
		root := new(big.Rat).Neg(c0)
		root.Quo(root, lcVal)
		all = append(all, root)
		key := root.RatString()
		if _, seen := counts[key]; !seen {
			order = append(order, key)
			rootByKey[key] = root
		}
		counts[key]++
	}
	if !simpleOnly {
		return all
	}
	var out []*big.Rat
	for _, key := range order {
		if counts[key] == 1 { // simple roots only
			out = append(out, rootByKey[key])
		}
	}
	return out
}

// dedupRootsUpToSign keeps one representative of each {c, -c} pair, preserving order. It
// collapses the rational characteristic roots of an even-ramification Newton-polygon edge, where
// c and -c are two determinations of the SAME cycle rather than two places.
func dedupRootsUpToSign(roots []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, 0, len(roots))
	for _, r := range roots {
		if r == nil {
			continue
		}
		dup := false
		for _, kept := range out {
			if kept.Cmp(r) == 0 || new(big.Rat).Neg(kept).Cmp(r) == 0 {
				dup = true
				break
			}
		}
		if !dup {
			out = append(out, r)
		}
	}
	return out
}

// characteristicRootsCertified is characteristicRoots plus whether the list holds EVERY rational
// root (closed forms for degree <= 2; for degree >= 3 a factorization certified complete, through
// rationalRootsCertified, Ferratica-peu9). false never removes a root.
func characteristicRootsCertified(p *polynomial.PolyMV) ([]*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return nil, true
	}
	// Expect variable "c"
	if p.Var == "" && p.Const != nil {
		return []*big.Rat{new(big.Rat).Set(p.Const)}, true
	}
	if p.Var != "c" {
		return nil, false
	}
	coeffs, deg := polyCoeffsInC(p)
	if deg == 1 && len(coeffs) >= 2 {
		a1 := coeffs[1]
		a0 := coeffs[0]
		if a1 != nil && a1.Sign() != 0 {
			root := new(big.Rat).Neg(a0)
			root.Quo(root, a1)
			return []*big.Rat{root}, true
		}
	}
	if deg == 2 && len(coeffs) >= 3 {
		a2 := coeffs[2]
		a1 := coeffs[1]
		a0 := coeffs[0]
		if a2 == nil || a2.Sign() == 0 {
			return nil, false
		}
		if a1 == nil {
			a1 = big.NewRat(0, 1)
		}
		if a0 == nil {
			a0 = big.NewRat(0, 1)
		}
		disc := new(big.Rat).Mul(a1, a1) // b^2
		tmp := new(big.Rat).Mul(big.NewRat(4, 1), a2)
		tmp.Mul(tmp, a0) // 4ac
		disc.Sub(disc, tmp)
		if sqrt, ok := sqrtRat(disc); ok {
			twoA := new(big.Rat).Mul(big.NewRat(2, 1), a2)
			r1 := new(big.Rat).Neg(a1)
			r1.Add(r1, sqrt)
			r1.Quo(r1, twoA)

			r2 := new(big.Rat).Neg(a1)
			r2.Sub(r2, sqrt)
			r2.Quo(r2, twoA)
			return []*big.Rat{r1, r2}, true
		}
		// special case with zero linear term
		if a1.Sign() == 0 {
			val := new(big.Rat).Neg(a0)
			val.Quo(val, a2)
			if sqrt, ok := sqrtRat(val); ok {
				return []*big.Rat{sqrt, new(big.Rat).Neg(sqrt)}, true
			}
		}
		return nil, true // a non-square discriminant: no rational root, the empty list is complete
	}
	// General fallback: exact rational roots of a higher-degree characteristic polynomial via
	// factorization (e.g. c³−1 on the ramified edge of y³−x², whose branch is y = x^{2/3};
	// previously only degree ≤ 2 characteristic polynomials produced branches, so every
	// ramification-3 edge yielded no Puiseux places at all).
	//
	// Ferratica-peu9: certified through rationalRootsCertified (historic factor order,
	// then the roots a certified factorization adds), so an unfactored unit binomial such as
	// c^33 - 1 can no longer hide the rational root c = 1 while the edge reports its roots found.
	if deg >= 3 {
		if pf, err := polyMVToPolyOverField(p, "c"); err == nil && pf != nil {
			return rationalRootsCertified(pf, "c", false)
		}
		return nil, false
	}
	return nil, deg <= 2
}

// negReciprocal returns -1/r, handling nil and zero.
// Used to convert Newton polygon slope to Puiseux exponent.
func negReciprocal(r *big.Rat) *big.Rat {
	if r == nil || r.Sign() == 0 {
		return nil
	}
	// -1/r = -(denom/numer)
	result := new(big.Rat).SetFrac(r.Denom(), r.Num())
	return result.Neg(result)
}

// polyCoeffsInC flattens a PolyMV in variable "c" to coefficient slice coeffs[i]=c^i.
func polyCoeffsInC(p *polynomial.PolyMV) ([]*big.Rat, int) {
	if p == nil {
		return nil, 0
	}
	deg := p.Degree()
	coeffs := make([]*big.Rat, deg+1)
	var walk func(q *polynomial.PolyMV)
	walk = func(q *polynomial.PolyMV) {
		if q == nil || q.IsZero() {
			return
		}
		if q.Var == "" {
			if q.Const != nil {
				coeffs[0] = q.Const
			}
			return
		}
		if q.Var != "c" {
			// treat whole polynomial as constant coefficient
			if q.Const != nil {
				coeffs[0] = q.Const
			}
			return
		}
		if q.Const != nil {
			coeffs[0] = q.Const
		}
		for t := q.Head; t != nil; t = t.Next {
			if t.Exp >= 0 && t.Exp < len(coeffs) {
				if t.Coeff != nil && t.Coeff.Const != nil {
					coeffs[t.Exp] = t.Coeff.Const
				}
			}
		}
	}
	walk(p)
	return coeffs, deg
}

// NewPuiseuxSeries is a helper to build a simple series with one term.
func NewPuiseuxSeries(ram int, exp *big.Rat, coeff *big.Rat) (*PuiseuxSeries, error) {
	if ram <= 0 {
		return nil, fmt.Errorf("ramification must be positive")
	}
	if exp == nil {
		exp = big.NewRat(0, 1)
	}
	if coeff == nil {
		coeff = big.NewRat(0, 1)
	}
	return &PuiseuxSeries{
		Ramification: ram,
		InitialExp:   exp,
		Coefficients: []*big.Rat{coeff},
		NumTerms:     1,
	}, nil
}

// ExtendPuiseux computes additional terms of a Puiseux series using Newton iteration.
// Given y = c₀x^α + c₁x^{α+1/n} + ... and F(x,y) = 0, it substitutes the current
// truncation into F, extracts the coefficient of the next power, and solves for
// the next coefficient.
//
// Algorithm:
// 1. Let y_k = Σ_{i=0}^{k-1} c_i * x^{α + i/n} be the current truncation
// 2. Substitute into F(x,y) to get F(x, y_k)
// 3. Find the leading term of F(x, y_k) - should be of the form a_k * x^{β_k}
// 4. Compute ∂F/∂y evaluated at y_k to get the coefficient b_k
// 5. Solve: c_k = -a_k / b_k
// 6. Append c_k to the series
func ExtendPuiseux(F *polynomial.PolyOverField, series *PuiseuxSeries, xVar, yVar string, numNewTerms int) (*PuiseuxSeries, error) {
	if F == nil || F.IsZero() || series == nil {
		return nil, fmt.Errorf("ExtendPuiseux: nil input")
	}
	if numNewTerms <= 0 {
		return series, nil
	}

	// Make a copy of the series to extend
	result := &PuiseuxSeries{
		Ramification: series.Ramification,
		InitialExp:   new(big.Rat).Set(series.InitialExp),
		Coefficients: make([]*big.Rat, len(series.Coefficients)),
		NumTerms:     series.NumTerms,
	}
	for i, c := range series.Coefficients {
		if c != nil {
			result.Coefficients[i] = new(big.Rat).Set(c)
		} else {
			result.Coefficients[i] = big.NewRat(0, 1)
		}
	}

	n := int64(result.Ramification)
	if n <= 0 {
		n = 1
	}

	// Compute ∂F/∂y once (it doesn't change structure, only evaluation changes)
	Fy := partialDerivativeY(F, yVar)
	if Fy == nil || Fy.IsZero() {
		return nil, fmt.Errorf("ExtendPuiseux: ∂F/∂y is zero")
	}

	for iter := 0; iter < numNewTerms; iter++ {
		// Current exponent for the new term
		termIdx := result.NumTerms
		newExp := new(big.Rat).Set(result.InitialExp)
		newExp.Add(newExp, big.NewRat(int64(termIdx), n))

		// Evaluate F at the current truncated series
		// This is a symbolic operation - we substitute y = Σ c_i t^{exp_i} into F
		remainder, err := evaluatePuiseux(F, result, xVar, yVar)
		if err != nil {
			return nil, fmt.Errorf("ExtendPuiseux: evaluatePuiseux failed: %w", err)
		}

		if remainder.isEmpty() {
			// Series is exact - no more terms needed
			break
		}

		// Find the leading term coefficient a_k at exponent newExp
		ak := remainder.coeffAtExp(newExp)
		if ak == nil || ak.Sign() == 0 {
			// No term at this exponent - either we're done or there's a gap
			result.Coefficients = append(result.Coefficients, big.NewRat(0, 1))
			result.NumTerms++
			continue
		}

		// Evaluate ∂F/∂y at the current truncated series
		FyAtSeries, err := evaluatePuiseux(Fy, result, xVar, yVar)
		if err != nil {
			return nil, fmt.Errorf("ExtendPuiseux: evaluating Fy failed: %w", err)
		}

		// Get coefficient at exponent 0 (or the appropriate exponent)
		// For simple cases, this is the leading term of ∂F/∂y
		bk := FyAtSeries.coeffAtExp(big.NewRat(0, 1))
		if bk == nil || bk.Sign() == 0 {
			// Try the initial exponent
			bk = FyAtSeries.coeffAtExp(result.InitialExp)
		}
		if bk == nil || bk.Sign() == 0 {
			// Fallback: use the first non-zero coefficient
			for _, c := range FyAtSeries.coeffSlice() {
				if c != nil && c.Sign() != 0 {
					bk = c
					break
				}
			}
		}
		if bk == nil || bk.Sign() == 0 {
			return nil, fmt.Errorf("ExtendPuiseux: ∂F/∂y coefficient is zero at term %d", termIdx)
		}

		// c_k = -a_k / b_k
		ck := new(big.Rat).Neg(ak)
		ck.Quo(ck, bk)

		result.Coefficients = append(result.Coefficients, ck)
		result.NumTerms++
	}

	return result, nil
}

// partialDerivativeY computes ∂F/∂y for a polynomial in y over k(x).
func partialDerivativeY(F *polynomial.PolyOverField, yVar string) *polynomial.PolyOverField {
	if F == nil || F.IsZero() || F.Var != yVar {
		return polynomial.NewPolyOverFieldZero()
	}

	result := polynomial.NewPolyOverFieldZero()
	for t := F.Head; t != nil; t = t.Next {
		if t.Exp > 0 && t.Coeff != nil && !t.Coeff.IsZero() {
			// Derivative of c * y^j is j * c * y^{j-1}
			newCoeff := t.Coeff.Mul(polynomial.NewRationalConst(big.NewRat(int64(t.Exp), 1)))
			term := polynomial.NewPolyOverFieldMonomial(yVar, newCoeff, t.Exp-1)
			result = result.Add(term)
		}
	}
	return result
}

// puiseuxExpansion is the expansion of a polynomial along a Puiseux branch, carrying an
// UNAMBIGUOUS absolute-exponent contract:
//
//	Coeffs[i] is the coefficient of t^(BaseExp+i)
//
// where t is the local uniformizer at the place (x - a = t^Ram), so exponents are counted in
// units of 1/Ram and BaseExp may be negative.
//
// WHY THIS TYPE EXISTS. evaluatePuiseux previously returned a bare []*big.Rat whose index meant
// the absolute exponent when the lowest exponent was >= 0, but a MinExp-relative offset when it
// was negative -- with nothing in the returned value to say which convention applied. Reading a
// fixed index out of an offset slice silently returns the WRONG coefficient, so every consumer
// that reads a specific exponent had to decline on pole branches rather than risk it
// (Ferratica-syp3, and the InitialExp guards in places.go and riemann_roch.go).
// Carrying BaseExp alongside the coefficients removes the ambiguity at the source.
type puiseuxExpansion struct {
	Coeffs  []*big.Rat
	BaseExp int64
	Ram     int64
}

// isEmpty reports whether the expansion carries no coefficients at all.
func (e *puiseuxExpansion) isEmpty() bool { return e == nil || len(e.Coeffs) == 0 }

// coeffAtUnit returns the coefficient of t^k (k an ABSOLUTE exponent in units of 1/Ram), or
// nil when k lies outside the computed window. A nil return means "not known", not "zero":
// callers that need to distinguish an exact finite expansion from a truncated one must compare
// k against maxExpUnit.
func (e *puiseuxExpansion) coeffAtUnit(k int64) *big.Rat {
	if e.isEmpty() {
		return nil
	}
	idx := k - e.BaseExp
	if idx < 0 || idx >= int64(len(e.Coeffs)) {
		return nil
	}
	return e.Coeffs[idx]
}

// coeffAtExp returns the coefficient of t^(exp*Ram) for a rational x-exponent exp.
func (e *puiseuxExpansion) coeffAtExp(exp *big.Rat) *big.Rat {
	if e.isEmpty() || exp == nil {
		return nil
	}
	ram := e.Ram
	if ram <= 0 {
		ram = 1
	}
	return e.coeffAtUnit((exp.Num().Int64() * ram) / exp.Denom().Int64())
}

// maxExpUnit returns the highest absolute exponent present in the computed window.
func (e *puiseuxExpansion) maxExpUnit() int64 {
	if e.isEmpty() {
		return 0
	}
	return e.BaseExp + int64(len(e.Coeffs)) - 1
}

// firstNonzeroUnit returns the absolute exponent of the lowest nonzero coefficient.
func (e *puiseuxExpansion) firstNonzeroUnit() (int64, bool) {
	if e.isEmpty() {
		return 0, false
	}
	for i, c := range e.Coeffs {
		if c != nil && c.Sign() != 0 {
			return e.BaseExp + int64(i), true
		}
	}
	return 0, false
}

// baseZeroSlice returns the legacy 0-based view, in which index i is the absolute exponent i.
// It is available ONLY when BaseExp == 0; a pole branch (BaseExp < 0) cannot be represented
// this way and is declined rather than silently reindexed.
func (e *puiseuxExpansion) baseZeroSlice() ([]*big.Rat, bool) {
	if e == nil {
		return nil, false
	}
	if e.BaseExp != 0 {
		return nil, false
	}
	return e.Coeffs, true
}

// evaluatePuiseux substitutes a Puiseux series into a polynomial and returns the coefficient
// series of the result as a puiseuxExpansion, i.e. with an explicit absolute-exponent base.
func evaluatePuiseux(F *polynomial.PolyOverField, series *PuiseuxSeries, xVar, yVar string) (*puiseuxExpansion, error) {
	if F == nil || F.IsZero() {
		return nil, nil
	}

	n := int64(series.Ramification)
	if n <= 0 {
		n = 1
	}

	// For a simplified computation, we compute up to a fixed number of terms
	maxTerms := series.NumTerms + 5

	// Result coefficients indexed by exponent * n (to handle fractional exponents as integers)
	// Exponent k/n is stored at index k
	resultMap := make(map[int64]*big.Rat)

	// Expand an x-dependent coefficient c(x) = Σ a_m x^m into (m, a_m) pairs. The previous
	// implementation extracted only CONSTANT rationals here, silently DROPPING every
	// x-dependent coefficient — e.g. on y^3 - (x^2+1) the constant term's -x^2 vanished, so
	// Newton iteration in ExtendPuiseux saw a zero remainder and never computed the higher
	// series coefficients (the R1.3 finding: ord_P(y-1) read 1 instead of 2 on the corpus
	// curve, which would have produced a WRONG non-torsion certificate).
	expandCoeff := func(r *polynomial.RationalFunc) (map[int64]*big.Rat, bool) {
		out := make(map[int64]*big.Rat)
		if r == nil || r.IsZero() {
			return out, true
		}
		den := big.NewRat(1, 1)
		if r.Den != nil && !r.Den.IsOne() {
			if !r.Den.IsConstant() || r.Den.Const == nil || r.Den.Const.Sign() == 0 {
				return nil, false // x-dependent denominator: unsupported here
			}
			den = r.Den.Const
		}
		pof, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, xVar)
		if err != nil || pof == nil {
			return nil, false
		}
		add := func(m int64, c *big.Rat) {
			if c == nil || c.Sign() == 0 {
				return
			}
			v := new(big.Rat).Quo(c, den)
			if existing, ok := out[m]; ok {
				existing.Add(existing, v)
			} else {
				out[m] = v
			}
		}
		if pof.Const != nil && !pof.Const.IsZero() {
			c := extractRationalConst(pof.Const)
			if c == nil {
				return nil, false
			}
			add(0, c)
		}
		for tt := pof.Head; tt != nil; tt = tt.Next {
			c := extractRationalConst(tt.Coeff)
			if c == nil {
				return nil, false
			}
			add(int64(tt.Exp), c)
		}
		return out, true
	}

	// Constant (y^0) term: expand its x-dependence; x^m contributes at exponent m = m*n/n.
	if F.Const != nil && !F.Const.IsZero() {
		expansion, ok := expandCoeff(F.Const)
		if !ok {
			return nil, fmt.Errorf("evaluatePuiseux: unsupported constant-term coefficient")
		}
		for m, c := range expansion {
			addToMap(resultMap, m*n, c)
		}
	}

	// For each term c_j(x) * y^j, substitute y = Σ c_i x^{α+i/n} and expand c_j(x) too.
	for t := F.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		j := t.Exp
		if j == 0 {
			continue // already handled by constant term
		}
		expansion, ok := expandCoeff(t.Coeff)
		if !ok {
			return nil, fmt.Errorf("evaluatePuiseux: unsupported y^%d coefficient", j)
		}
		if len(expansion) == 0 {
			continue
		}

		// Compute y^j symbolically (simplified: only lead terms)
		yPow := computeSeriesPower(series.Coefficients, j, maxTerms, n)
		for expIdx, c := range yPow {
			if c == nil || c.Sign() == 0 {
				continue
			}
			alphaNum := series.InitialExp.Num().Int64()
			alphaDen := series.InitialExp.Denom().Int64()
			baseExpNum := (int64(j)*alphaNum*n)/alphaDen + int64(expIdx)
			for m, cm := range expansion {
				contribution := new(big.Rat).Mul(cm, c)
				addToMap(resultMap, baseExpNum+m*n, contribution)
			}
		}
	}

	// Convert map to slice
	if len(resultMap) == 0 {
		return nil, nil
	}

	// Find min and max exponents
	var minExp, maxExp int64 = 0, 0
	first := true
	for exp := range resultMap {
		if first || exp < minExp {
			minExp = exp
		}
		if first || exp > maxExp {
			maxExp = exp
		}
		first = false
	}

	// Choose the slice base and REPORT it in the returned puiseuxExpansion. Regular branches
	// keep base 0, so index i is the absolute exponent i exactly as before; only a branch with
	// genuinely negative exponents gets base = minExp. Because the base travels with the
	// coefficients, a consumer reading a specific exponent can no longer confuse the two
	// conventions -- which is what forced pole branches to be declined (Ferratica-syp3).
	base := int64(0)
	if minExp < 0 {
		base = minExp
	}
	size := int(maxExp - base + 1)
	if size > maxTerms*int(n) {
		size = maxTerms * int(n)
	}
	result := make([]*big.Rat, size)
	for exp, c := range resultMap {
		idx := int(exp - base)
		if idx >= 0 && idx < len(result) {
			result[idx] = c
		}
	}

	return &puiseuxExpansion{Coeffs: result, BaseExp: base, Ram: n}, nil
}

// computeSeriesPower computes (Σ c_i x^i)^j using simple convolution.
func computeSeriesPower(coeffs []*big.Rat, j, maxTerms int, n int64) []*big.Rat {
	if j <= 0 {
		// Return 1
		return []*big.Rat{big.NewRat(1, 1)}
	}
	if j == 1 {
		result := make([]*big.Rat, len(coeffs))
		copy(result, coeffs)
		return result
	}

	// Start with coeffs and repeatedly multiply
	result := make([]*big.Rat, len(coeffs))
	copy(result, coeffs)

	for k := 1; k < j; k++ {
		result = convolve(result, coeffs, maxTerms)
	}
	return result
}

// convolve multiplies two coefficient series.
func convolve(a, b []*big.Rat, maxLen int) []*big.Rat {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	resLen := len(a) + len(b) - 1
	if resLen > maxLen {
		resLen = maxLen
	}
	result := make([]*big.Rat, resLen)
	for i := range result {
		result[i] = big.NewRat(0, 1)
	}

	for i, ai := range a {
		if ai == nil || ai.Sign() == 0 {
			continue
		}
		for j, bj := range b {
			if bj == nil || bj.Sign() == 0 {
				continue
			}
			idx := i + j
			if idx < resLen {
				term := new(big.Rat).Mul(ai, bj)
				result[idx].Add(result[idx], term)
			}
		}
	}
	return result
}

// extractRationalConst extracts a rational constant from a RationalFunc.
func extractRationalConst(r *polynomial.RationalFunc) *big.Rat {
	if r == nil || r.IsZero() {
		return nil
	}
	// Try to get constant value
	if r.Num != nil && r.Num.IsConstant() && r.Den != nil && r.Den.IsConstant() {
		num := r.Num.Const
		den := r.Den.Const
		if den == nil || den.Sign() == 0 {
			return nil
		}
		if num == nil {
			return big.NewRat(0, 1)
		}
		return new(big.Rat).Quo(num, den)
	}
	return nil
}

// addToMap adds a coefficient to a map, summing if already present.
func addToMap(m map[int64]*big.Rat, exp int64, c *big.Rat) {
	if c == nil || c.Sign() == 0 {
		return
	}
	if existing, ok := m[exp]; ok {
		existing.Add(existing, c)
	} else {
		m[exp] = new(big.Rat).Set(c)
	}
}

// coeffSlice exposes the raw coefficients for scans that do not care about exponents.
func (e *puiseuxExpansion) coeffSlice() []*big.Rat {
	if e == nil {
		return nil
	}
	return e.Coeffs
}

// String returns a human-readable representation of the Puiseux series.
func (s *PuiseuxSeries) String() string {
	if s == nil || len(s.Coefficients) == 0 {
		return "0"
	}
	result := ""
	n := int64(s.Ramification)
	if n <= 0 {
		n = 1
	}
	for i, c := range s.Coefficients {
		if c == nil || c.Sign() == 0 {
			continue
		}
		if result != "" {
			if c.Sign() > 0 {
				result += " + "
			} else {
				result += " - "
				c = new(big.Rat).Neg(c)
			}
		}
		// Exponent: α + i/n
		expNum := s.InitialExp.Num().Int64()*n + int64(i)*s.InitialExp.Denom().Int64()
		expDen := s.InitialExp.Denom().Int64() * n
		// Simplify
		gcd := gcdInt64(abs64(expNum), abs64(expDen))
		if gcd > 0 {
			expNum /= gcd
			expDen /= gcd
		}
		if expDen == 1 {
			if expNum == 0 {
				result += c.RatString()
			} else if expNum == 1 {
				result += fmt.Sprintf("%s*x", c.RatString())
			} else {
				result += fmt.Sprintf("%s*x^%d", c.RatString(), expNum)
			}
		} else {
			result += fmt.Sprintf("%s*x^(%d/%d)", c.RatString(), expNum, expDen)
		}
	}
	if result == "" {
		return "0"
	}
	return result
}

func gcdInt64(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func abs64(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}
