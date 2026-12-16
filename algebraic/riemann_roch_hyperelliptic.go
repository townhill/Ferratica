// riemann_roch_hyperelliptic.go
//
// Exact Riemann-Roch space computation for quadratic (hyperelliptic) extensions
// y^2 = f(x), for the divisor shapes described in the SCOPE section below.
//
// Source: Trager, Integration of Algebraic Functions, Ch.6 §6.1 Prop 6.1 / Thm 6.3
// (printed pp. 281-282): a divisor D is principal iff some function has exactly
// the orders of D at every place, finite and infinite, and
//
//	L(D) = { F : ord_Q(F) >= -D_Q for all places Q } ∪ {0}.
//
// riemannRochBasisGeneralExact previously delegated every quadratic extension to
// RiemannRochBasis / computeHyperellipticLDBasis, which (a) silently dropped
// negative (required-zero) finite coefficients of D and (b) measured the pole
// order at infinity in raw x-degree, ignoring that the single place at infinity
// of an odd-degree model is RAMIFIED: ord_inf(x) = -2, not -1. On y^2 = x^5-x,
// L(inf - P0) with P0 = (0,0) therefore came back as {1, x} when the true space
// is {0}, and IsPrincipal concluded [(0,0)] - [inf] was principal for a class of
// exact order 2 (Ferratica-3lho).
//
// This file computes L(D) directly from the local order conditions instead.
// Since f is squarefree, {1, y} is an integral basis, so every F in L(D) can be
// written F = (A + B*y)/den with A, B in Q[x]:
//
//   - e_Q = 2 at the (unique) ramified place above a prime P | f, e_Q = 1 at a
//     split or inert place above a linear prime x-a not dividing f.
//   - For each finite prime P in supp(D), m_P = max(0, max_{Q|P} ceil(D_Q/e_Q)).
//     den = prod_P P^{m_P} clears every ALLOWED pole; required zeros (D_Q < 0)
//     never contribute to den (their ceil(D_Q/e_Q) is negative, so the max(0,-)
//     leaves m_P alone), but they still enter the vanishing order below.
//   - t_Q = e_Q*m_P - D_Q >= 0 is the order to which G = A + B*y must vanish at
//     Q; a condition is imposed only where t_Q > 0.
//   - Ramified Q over P: ord_Q(A + B*y) = min(2*v_P(A), 2*v_P(B)+1) (the two
//     terms have different parity in the local uniformizer, so they never
//     cancel), giving A ≡ 0 mod P^{ceil(t_Q/2)} and B ≡ 0 mod P^{ceil((t_Q-1)/2)}.
//   - Inert Q over x-a (f(a) not a rational square): ord_Q(A+B*y) =
//     min(v_P(A), v_P(B)), giving A ≡ 0 and B ≡ 0 mod (x-a)^{t_Q}.
//   - Split Q_i over x-a (f(a) a nonzero rational square, two rational places):
//     A + B*Y_i ≡ 0 mod (x-a)^{t_Q}, where Y_i(u) is the power series square
//     root of f(a+u) with the sign fixed by the branch convention below.
//   - At infinity: ord_inf(x^i) = -2i (even) and ord_inf(x^i * y) = -2i - deg(f)
//     (odd) never cancel, so with Ninf = D_inf + 2*deg(den) the bounds
//     deg(A) <= floor(Ninf/2) and deg(B) <= floor((Ninf-deg(f))/2) are EXACT.
//
// Every condition above is linear in the unknown coefficients of A and B, so
// L(D) is exactly the nullspace of the resulting rational matrix (computed by
// the existing rationalNullspaceBasis in riemann_roch.go).
//
// SPLIT-BRANCH CONVENTION. For a linear prime x-a not dividing f with f(a) a
// nonzero square, ComputePuiseuxPlacesAbove(ext, a) returns exactly two places,
// each with Ramification 1; Place{Prime: x-a, BranchIdx: i} is identified with
// Places[i], matching the convention already used by the generator verifier
// divisorMatchesAtPlaces in log_divisor.go. Y_i is the constant term of y along
// Places[i] (constantBranchSeriesCoeffs(yFunction, a, 1)[0]); the two branches
// satisfy Y_0 = -Y_1 != 0 and Y_i^2 = f(a) exactly, since y and -y are the only
// two square roots of f(x) near x=a. That identity extends to the full power
// series (Y_1(u) = -Y_0(u) for every coefficient, not just the leading one), so
// only one Newton/Hensel square-root series is computed per split prime.
//
// SCOPE (CLAUDE.md §7 explicit override). hyperellipticRiemannRochExact reports
// supported=false, leaving callers to fall back to the old heuristic span with
// exact=false, whenever:
//   - deg(f) is even. A single ramified place at infinity is assumed throughout;
//     an even-degree model has TWO places at infinity instead, which needs the
//     Puiseux expansion of y at infinity (ComputePuiseuxPlaceAtInfinity) to get
//     local orders there, and that path is not implemented by this file.
//   - f is not squarefree, or has a coefficient that is not a rational constant
//     (e.g. a symbolic parameter). {1, y} is only an integral basis for
//     squarefree f, and the linear-algebra construction assumes rational
//     arithmetic throughout.
//   - a finite place of D lies over an unramified prime of degree > 1 (its
//     residue field is a genuine degree > 2 extension of Q, and expressing the
//     vanishing condition would need a square root IN that residue field, which
//     is not implemented), or over a prime with a non-constant-coefficient
//     representation, or carries a BranchIdx outside the place's valid range
//     (0 for ramified/inert, {0,1} for split, 0 at infinity).
//
// Outside this scope the function returns (nil, 0, false, nil): "not supported",
// not "L(D) is empty" -- callers must not treat supported=false as a proof about
// dimension.
package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// hyperellipticFinitePrimeKind classifies how a finite prime P of D's support
// sits over the quadratic extension y^2 = f(x).
type hyperellipticFinitePrimeKind int

const (
	hyperellipticPrimeRamified hyperellipticFinitePrimeKind = iota
	hyperellipticPrimeSplit
	hyperellipticPrimeInert
)

// hyperellipticFinitePrimeGroup accumulates every coefficient of D lying over one
// (monic-normalized) prime, indexed by branch. D.Coeffs is keyed by Place, which
// carries a *polynomial.PolyOverField POINTER, so two Place entries with equal
// content but different Prime pointers must be merged here rather than treated
// as distinct primes.
type hyperellipticFinitePrimeGroup struct {
	prime         *polynomial.PolyOverField // monic
	kind          hyperellipticFinitePrimeKind
	root          *big.Rat // rational root, set for split/inert (deg(prime) == 1)
	coeffByBranch map[int]int
}

// hyperellipticFiniteCondition records the local vanishing-order data needed to
// build the linear conditions on A, B for one finite prime in supp(D).
type hyperellipticFiniteCondition struct {
	group *hyperellipticFinitePrimeGroup
	// Ramified: tA, tB are the required P-power exponents on A, B respectively
	// (0 means no condition). Inert: tBoth is the shared exponent for both A and
	// B mod (x-a). Split: t0, t1 are the required (x-a)-power exponents at
	// Places[0], Places[1] respectively.
	tA, tB int
	tBoth  int
	t0, t1 int
}

// hyperellipticRiemannRochExact computes L(D) exactly for a quadratic extension
// y^2 = f(x) with f squarefree of odd degree, restricted to the divisor shapes
// described in the file comment. It reports supported=false (not an error) for
// any curve or divisor shape outside that scope; callers then keep their
// existing heuristic behaviour.
//
// weightedDegree is deg(D) with each finite place weighted by the degree of the
// residue field it defines -- deg(P) at a ramified place over P (any degree), 1
// at a split branch over a linear x-a, 2 at the inert place over a linear x-a,
// and 1 at the (single, BranchIdx 0) place at infinity. This is NOT D.Degree(),
// which just sums the raw map coefficients and so undercounts an inert place by
// a factor of 2. It is returned even when space is empty (or supported is
// false, in which case it is 0), since IsPrincipal needs deg(-D) to decide
// principality independently of finding a generator.
func hyperellipticRiemannRochExact(D *Divisor, basis *IntegralBasis) (space []*AlgebraicFunction, weightedDegree int, supported bool, err error) {
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, 0, false, fmt.Errorf("hyperellipticRiemannRochExact: nil divisor or basis")
	}
	ext := basis.Extension
	minPoly := ext.MinimalPoly
	if minPoly.Degree() != 2 {
		return nil, 0, false, nil
	}
	baseVar := ext.BaseVar
	extVar := ext.ExtVar

	f := extractQuadraticMinPolyCoeffs(minPoly, baseVar)
	if f == nil || !polyOverFieldIsSquarefree(f) {
		return nil, 0, false, nil
	}
	degF := f.Degree()
	if degF < 1 || degF%2 == 0 {
		return nil, 0, false, nil
	}
	fMV, ok := f.ToPolyMVOK()
	if !ok {
		return nil, 0, false, nil
	}
	// Validate (and, as a side effect, extract) f's own coefficients: a Taylor
	// shift by a = 0 just returns f's raw coefficients, and polyLocalTaylorCoeffs
	// already declines whenever a coefficient is not a genuine rational constant
	// (e.g. carries a symbolic parameter).
	if _, ok := polyLocalTaylorCoeffs(fMV, baseVar, big.NewRat(0, 1), degF+1); !ok {
		return nil, 0, false, nil
	}

	// --- Group D's finite places by (monic-normalized prime, branch). ---
	groups := make(map[string]*hyperellipticFinitePrimeGroup)
	infCoeff := 0
	for pl, n := range D.Coeffs {
		if pl.IsInfinite() {
			if pl.BranchIdx != 0 {
				return nil, 0, false, nil
			}
			infCoeff += n
			continue
		}
		if !pl.IsFinite() || pl.Prime == nil || pl.Prime.Degree() < 1 {
			return nil, 0, false, nil
		}
		monic := makeMonic(pl.Prime)
		key := monic.String()
		g := groups[key]
		if g == nil {
			g = &hyperellipticFinitePrimeGroup{prime: monic, coeffByBranch: make(map[int]int)}
			groups[key] = g
		}
		g.coeffByBranch[pl.BranchIdx] += n
	}

	// --- Classify each prime group and validate its branch indices. ---
	for _, g := range groups {
		divides, divOK := polyDividesPolyOverField(f, g.prime)
		if !divOK {
			return nil, 0, false, nil
		}
		if divides {
			// A Place's Prime must be irreducible: a reducible P | f (x^2-1 on y^2 = x^5-x)
			// is several ramified places, and treating it as one degree-2 place would put
			// the wrong vanishing conditions on A and B.
			if g.prime.Degree() > 1 && !polyOverFieldIrreducibleOverQ(g.prime) {
				return nil, 0, false, nil
			}
			g.kind = hyperellipticPrimeRamified
			for b := range g.coeffByBranch {
				if b != 0 {
					return nil, 0, false, nil
				}
			}
			continue
		}
		if g.prime.Degree() != 1 {
			// Unramified prime of degree > 1: would need a residue-field square
			// root, which this file does not implement (file-comment SCOPE).
			return nil, 0, false, nil
		}
		roots, rerr := extractRootsOfFactor(g.prime)
		if rerr != nil || len(roots) != 1 {
			return nil, 0, false, nil
		}
		a, aok := ratFromConstRationalFunc(roots[0])
		if !aok {
			return nil, 0, false, nil
		}
		fAtA, fok := polyLocalTaylorCoeffs(fMV, baseVar, a, 1)
		if !fok || len(fAtA) < 1 || fAtA[0].Sign() == 0 {
			// f(a) == 0 would mean g.prime divides f, contradicting divides==false.
			return nil, 0, false, nil
		}
		g.root = a
		if _, isSquare := ratSquareRoot(fAtA[0]); isSquare {
			g.kind = hyperellipticPrimeSplit
			for b := range g.coeffByBranch {
				if b != 0 && b != 1 {
					return nil, 0, false, nil
				}
			}
		} else {
			g.kind = hyperellipticPrimeInert
			for b := range g.coeffByBranch {
				if b != 0 {
					return nil, 0, false, nil
				}
			}
		}
	}

	// --- m_P, den, weighted degree, and the per-place vanishing conditions. ---
	den := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	denDeg := 0
	weighted := infCoeff
	var conds []hyperellipticFiniteCondition

	for _, g := range groups {
		switch g.kind {
		case hyperellipticPrimeRamified:
			DQ := g.coeffByBranch[0]
			weighted += DQ * g.prime.Degree()
			mP := 0
			if DQ > 0 {
				mP = ceilDivNonNeg(DQ, 2)
				den = den.Mul(polynomial.PolyPow(g.prime, mP))
				denDeg += mP * g.prime.Degree()
			}
			tQ := 2*mP - DQ
			if tQ > 0 {
				conds = append(conds, hyperellipticFiniteCondition{
					group: g,
					tA:    ceilDivNonNeg(tQ, 2),
					tB:    ceilDivNonNeg(tQ-1, 2),
				})
			}
		case hyperellipticPrimeInert:
			DQ := g.coeffByBranch[0]
			weighted += DQ * 2
			mP := 0
			if DQ > 0 {
				mP = DQ
				den = den.Mul(polynomial.PolyPow(g.prime, mP))
				denDeg += mP
			}
			tQ := mP - DQ
			if tQ > 0 {
				conds = append(conds, hyperellipticFiniteCondition{group: g, tBoth: tQ})
			}
		case hyperellipticPrimeSplit:
			DQ0 := g.coeffByBranch[0]
			DQ1 := g.coeffByBranch[1]
			weighted += DQ0 + DQ1
			mP := 0
			if DQ0 > mP {
				mP = DQ0
			}
			if DQ1 > mP {
				mP = DQ1
			}
			if mP > 0 {
				den = den.Mul(polynomial.PolyPow(g.prime, mP))
				denDeg += mP
			}
			t0 := mP - DQ0
			t1 := mP - DQ1
			if t0 > 0 || t1 > 0 {
				conds = append(conds, hyperellipticFiniteCondition{group: g, t0: t0, t1: t1})
			}
		}
	}

	// --- Exact infinity bounds (Ninf, alpha, beta -- see file comment). ---
	Ninf := infCoeff + 2*denDeg
	alpha := -1
	if Ninf >= 0 {
		alpha = Ninf / 2
	}
	beta := -1
	if diff := Ninf - degF; diff >= 0 {
		beta = diff / 2
	}
	nA := 0
	if alpha >= 0 {
		nA = alpha + 1
	}
	nB := 0
	if beta >= 0 {
		nB = beta + 1
	}
	nCols := nA + nB

	// --- Build the homogeneous linear system over Q. ---
	var rows [][]*big.Rat
	for _, c := range conds {
		switch c.group.kind {
		case hyperellipticPrimeRamified:
			if c.tA > 0 && nA > 0 {
				cols, cok := primePowerRemainders(c.group.prime, c.tA, alpha, baseVar)
				if !cok {
					return nil, 0, false, fmt.Errorf("hyperellipticRiemannRochExact: ramified A-condition failed for prime %s", c.group.prime)
				}
				appendRemainderRows(&rows, nCols, 0, cols)
			}
			if c.tB > 0 && nB > 0 {
				cols, cok := primePowerRemainders(c.group.prime, c.tB, beta, baseVar)
				if !cok {
					return nil, 0, false, fmt.Errorf("hyperellipticRiemannRochExact: ramified B-condition failed for prime %s", c.group.prime)
				}
				appendRemainderRows(&rows, nCols, nA, cols)
			}
		case hyperellipticPrimeInert:
			if c.tBoth > 0 {
				if nA > 0 {
					cols, cok := primePowerRemainders(c.group.prime, c.tBoth, alpha, baseVar)
					if !cok {
						return nil, 0, false, fmt.Errorf("hyperellipticRiemannRochExact: inert A-condition failed for prime %s", c.group.prime)
					}
					appendRemainderRows(&rows, nCols, 0, cols)
				}
				if nB > 0 {
					cols, cok := primePowerRemainders(c.group.prime, c.tBoth, beta, baseVar)
					if !cok {
						return nil, 0, false, fmt.Errorf("hyperellipticRiemannRochExact: inert B-condition failed for prime %s", c.group.prime)
					}
					appendRemainderRows(&rows, nCols, nA, cols)
				}
			}
		case hyperellipticPrimeSplit:
			maxT := c.t0
			if c.t1 > maxT {
				maxT = c.t1
			}
			maxDeg := alpha
			if beta > maxDeg {
				maxDeg = beta
			}
			if maxT > 0 && maxDeg >= 0 {
				y0Series, sok := splitBranchSquareRootSeries(ext, fMV, baseVar, extVar, c.group.root, maxT)
				if !sok {
					// Convention checks failed (not exactly 2 unramified rational
					// places, Y_0 != -Y_1, or Y_i^2 != f(a)): treat as unsupported,
					// per the "if any of that fails -> unsupported" rule.
					return nil, 0, false, nil
				}
				taylor := make([][]*big.Rat, maxDeg+1)
				for k := 0; k <= maxDeg; k++ {
					tc, tok := monomialTaylorCoeffs(baseVar, k, maxT, c.group.root)
					if !tok {
						return nil, 0, false, fmt.Errorf("hyperellipticRiemannRochExact: split-branch Taylor expansion failed at x=%v", c.group.root)
					}
					taylor[k] = tc
				}
				if c.t0 > 0 {
					appendSplitConditionRows(&rows, nCols, nA, alpha, beta, taylor, y0Series, c.t0)
				}
				if c.t1 > 0 {
					appendSplitConditionRows(&rows, nCols, nA, alpha, beta, taylor, negateRatSlice(y0Series), c.t1)
				}
			}
		}
	}

	nullspace := rationalNullspaceBasis(rows, nCols)

	var invDen *polynomial.RationalFunc
	if den.IsZero() || den.Degree() == 0 {
		invDen = polynomial.NewRationalOne()
	} else {
		invDen = ratFuncFromPolyOverField(den).Inv()
	}

	for _, vec := range nullspace {
		aPoly := polyOverFieldFromRatCoeffs(baseVar, vec[:nA])
		bPoly := polyOverFieldFromRatCoeffs(baseVar, vec[nA:nA+nB])

		rep := &polynomial.PolyOverField{Var: extVar}
		if !aPoly.IsZero() {
			aRat := ratFuncFromPolyOverField(aPoly).Mul(invDen)
			constTerm := polynomial.NewPolyOverFieldConst(aRat)
			rep = rep.Add(&polynomial.PolyOverField{Var: extVar, Head: constTerm.Head, Const: constTerm.Const})
		}
		if !bPoly.IsZero() {
			bRat := ratFuncFromPolyOverField(bPoly).Mul(invDen)
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial(extVar, bRat, 1))
		}
		if rep.IsZero() {
			continue
		}
		space = append(space, NewAlgebraicFunction(rep, ext))
	}

	return space, weighted, true, nil
}

// polyDividesPolyOverField reports whether P divides f exactly (remainder zero).
// The second return is false only if the division itself could not be carried
// out (should not happen for the well-formed polynomials this file builds).
func polyDividesPolyOverField(f, P *polynomial.PolyOverField) (bool, bool) {
	if f == nil || f.IsZero() || P == nil || P.IsZero() {
		return false, false
	}
	_, rem, err := polynomial.PolyDivide(f, P)
	if err != nil {
		return false, false
	}
	return rem.IsZero(), true
}

// polyOverFieldIrreducibleOverQ reports whether P (degree >= 1, rational coefficients) is
// PROVEN irreducible over Q: true only when the certified factorization
// (polynomial.FactorUnivariateQCertified) is certified complete and has a single non-constant
// factor. A factorization failure, or an uncertified one, counts as "not proven irreducible".
//
// Before Ferratica-peu9 this read FactorUnivariateQ, which returns unit binomials of
// degree >= 32 unfactored and can under-factor in its bounded LLL tier, so x^32 - 1 and x^36 + 1
// were reported irreducible (one "place" over a product of several primes in Hess).
func polyOverFieldIrreducibleOverQ(P *polynomial.PolyOverField) bool {
	irreducible, certified := polyOverFieldIrreducibilityOverQ(P)
	return irreducible && certified
}

// polyOverFieldIrreducibilityOverQ is the two-valued form: certified = false means the
// factorization of P could not be certified complete (or failed), so neither answer is proven;
// with certified = true, irreducible is exact.
func polyOverFieldIrreducibilityOverQ(P *polynomial.PolyOverField) (irreducible, certified bool) {
	if P == nil || P.Degree() < 1 {
		return false, true
	}
	if P.Degree() == 1 {
		return true, true // a linear polynomial is irreducible; no factorization needed
	}
	factors, cert, err := factorUnivariateQCertifiedFn(P)
	if err != nil || !cert {
		return false, false
	}
	nonConstant := 0
	for _, fac := range factors {
		if fac != nil && fac.Degree() > 0 {
			nonConstant++
			if fac.Degree() != P.Degree() {
				return false, true
			}
		}
	}
	return nonConstant == 1, true
}

// ceilDivNonNeg returns ceil(a/b) for a >= 0, b > 0.
func ceilDivNonNeg(a, b int) int {
	return (a + b - 1) / b
}

// primePowerRemainders returns, for k = 0..maxDeg, the coefficient vector of
// x^k mod P^m (length deg(P)*m) as an element of Q[x]/(P^m). These are exactly
// the columns needed to express "A ≡ 0 mod P^m" (A's monomial coefficients up
// to degree maxDeg being the unknowns) as deg(P)*m homogeneous linear rows.
// Returns ok=false only if a coefficient could not be read as an exact
// rational, which does not happen for the rational-coefficient primes this
// file restricts itself to.
func primePowerRemainders(P *polynomial.PolyOverField, m, maxDeg int, baseVar string) ([][]*big.Rat, bool) {
	if maxDeg < 0 {
		return nil, true
	}
	if P == nil || P.Degree() < 1 || m <= 0 {
		return nil, false
	}
	Pm := polynomial.PolyPow(P, m)
	length := P.Degree() * m
	cols := make([][]*big.Rat, maxDeg+1)
	cur := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for k := 0; k <= maxDeg; k++ {
		vec, ok := polyOverFieldDenseCoeffs(cur, length)
		if !ok {
			return nil, false
		}
		cols[k] = vec
		if k < maxDeg {
			next := polynomial.NewPolyOverFieldVar(baseVar).Mul(cur)
			_, rem, err := polynomial.PolyDivide(next, Pm)
			if err != nil {
				return nil, false
			}
			cur = rem
		}
	}
	return cols, true
}

// polyOverFieldDenseCoeffs extracts the first `length` coefficients of p (as a
// dense vector in x^0..x^{length-1}) provided every coefficient is a rational
// constant and p's degree is < length.
func polyOverFieldDenseCoeffs(p *polynomial.PolyOverField, length int) ([]*big.Rat, bool) {
	vec := make([]*big.Rat, length)
	for i := range vec {
		vec[i] = new(big.Rat)
	}
	if p == nil || p.IsZero() {
		return vec, true
	}
	if p.Const != nil && !p.Const.IsZero() {
		c, ok := ratFromConstRationalFunc(p.Const)
		if !ok || length == 0 {
			return nil, false
		}
		vec[0] = c
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, ok := ratFromConstRationalFunc(t.Coeff)
		if !ok || t.Exp < 0 || t.Exp >= length {
			return nil, false
		}
		vec[t.Exp] = c
	}
	return vec, true
}

// appendRemainderRows turns the columns produced by primePowerRemainders into
// rows of the global homogeneous system: one row per remainder-coefficient
// position, entries placed at colStart+k for each monomial degree k.
func appendRemainderRows(rows *[][]*big.Rat, nCols, colStart int, cols [][]*big.Rat) {
	if len(cols) == 0 {
		return
	}
	numRows := len(cols[0])
	for r := 0; r < numRows; r++ {
		row := make([]*big.Rat, nCols)
		for i := range row {
			row[i] = new(big.Rat)
		}
		for k, vec := range cols {
			if r < len(vec) && vec[r] != nil && vec[r].Sign() != 0 {
				row[colStart+k] = new(big.Rat).Set(vec[r])
			}
		}
		*rows = append(*rows, row)
	}
}

// monomialTaylorCoeffs returns the Taylor coefficients b_0..b_{depth-1} of
// x^k, viewed as a function of u = x-a, i.e. (a+u)^k = sum_m b_m u^m.
func monomialTaylorCoeffs(baseVar string, k, depth int, a *big.Rat) ([]*big.Rat, bool) {
	return polyLocalTaylorCoeffs(monomialPolyMV(baseVar, k), baseVar, a, depth)
}

func monomialPolyMV(baseVar string, k int) *polynomial.PolyMV {
	if k <= 0 {
		return polynomial.NewPolyConst(big.NewRat(1, 1))
	}
	p := polynomial.NewPolyVar(baseVar)
	for i := 1; i < k; i++ {
		p = p.Mul(polynomial.NewPolyVar(baseVar))
	}
	return p
}

// splitBranchSquareRootSeries verifies the split-branch convention (file
// comment) at x = a and returns the power series coefficients Y_0(u), u = x-a,
// of the branch identified with Places[0], truncated to `terms` coefficients.
// Y_1(u) (the branch identified with Places[1]) is -Y_0(u) termwise; callers
// negate the returned slice rather than calling this again.
func splitBranchSquareRootSeries(
	ext *AlgebraicExtension,
	fMV *polynomial.PolyMV,
	baseVar, extVar string,
	a *big.Rat,
	terms int,
) ([]*big.Rat, bool) {
	aRF := polynomial.NewRationalConst(new(big.Rat).Set(a))
	places, err := ComputePuiseuxPlacesAbove(ext, aRF)
	if err != nil || places == nil || len(places.Places) != 2 {
		return nil, false
	}
	for _, pl := range places.Places {
		if pl == nil || pl.Ramification != 1 {
			return nil, false
		}
	}

	yFunc := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1), ext)
	c0, ok0 := places.Places[0].constantBranchSeriesCoeffs(yFunc, a, 1)
	c1, ok1 := places.Places[1].constantBranchSeriesCoeffs(yFunc, a, 1)
	if !ok0 || !ok1 || len(c0) < 1 || len(c1) < 1 || c0[0] == nil || c1[0] == nil {
		return nil, false
	}
	y0, y1 := c0[0], c1[0]
	if y0.Sign() == 0 {
		return nil, false
	}
	if sum := new(big.Rat).Add(y0, y1); sum.Sign() != 0 {
		return nil, false // Y_0 must equal -Y_1
	}

	fAtA, fok := polyLocalTaylorCoeffs(fMV, baseVar, a, 1)
	if !fok || len(fAtA) < 1 {
		return nil, false
	}
	if new(big.Rat).Mul(y0, y0).Cmp(fAtA[0]) != 0 {
		return nil, false // Y_0^2 must equal f(a) exactly
	}

	fTaylor, tok := polyLocalTaylorCoeffs(fMV, baseVar, a, terms)
	if !tok {
		return nil, false
	}
	return powerSeriesSquareRoot(fTaylor, y0, terms), true
}

// powerSeriesSquareRoot computes s_0..s_{n-1} of a power series s(u) with
// s(u)^2 = g(u), given g's coefficients (g[0] must equal s0^2) and s0 = s(0).
// Standard recursion: 2*s0*s_k = g_k - sum_{j=1}^{k-1} s_j*s_{k-j} for k >= 1.
func powerSeriesSquareRoot(g []*big.Rat, s0 *big.Rat, n int) []*big.Rat {
	s := make([]*big.Rat, n)
	if n == 0 {
		return s
	}
	s[0] = new(big.Rat).Set(s0)
	twoS0 := new(big.Rat).Add(s0, s0)
	for k := 1; k < n; k++ {
		gk := new(big.Rat)
		if k < len(g) && g[k] != nil {
			gk.Set(g[k])
		}
		sum := new(big.Rat)
		for j := 1; j < k; j++ {
			sum.Add(sum, new(big.Rat).Mul(s[j], s[k-j]))
		}
		num := new(big.Rat).Sub(gk, sum)
		s[k] = new(big.Rat).Quo(num, twoS0)
	}
	return s
}

func negateRatSlice(s []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(s))
	for i, v := range s {
		if v == nil {
			out[i] = new(big.Rat)
			continue
		}
		out[i] = new(big.Rat).Neg(v)
	}
	return out
}

// appendSplitConditionRows adds the t rows for "A(a+u) + B(a+u)*Y(u) ≡ 0 mod
// u^t" (u = x-a), where taylor[k] holds the Taylor coefficients of x^k at a
// (shared by both the A and B unknowns, since both range over the same
// monomial basis) and ySeries holds Y's coefficients for the branch in question.
func appendSplitConditionRows(rows *[][]*big.Rat, nCols, nA, alpha, beta int, taylor [][]*big.Rat, ySeries []*big.Rat, t int) {
	for m := 0; m < t; m++ {
		row := make([]*big.Rat, nCols)
		for i := range row {
			row[i] = new(big.Rat)
		}
		for k := 0; k <= alpha; k++ {
			tc := taylor[k]
			if m < len(tc) && tc[m] != nil && tc[m].Sign() != 0 {
				row[k] = new(big.Rat).Set(tc[m])
			}
		}
		for k := 0; k <= beta; k++ {
			tc := taylor[k]
			conv := new(big.Rat)
			for i := 0; i <= m; i++ {
				if i < len(tc) && tc[i] != nil && (m-i) < len(ySeries) && ySeries[m-i] != nil {
					conv.Add(conv, new(big.Rat).Mul(tc[i], ySeries[m-i]))
				}
			}
			if conv.Sign() != 0 {
				row[nA+k] = conv
			}
		}
		*rows = append(*rows, row)
	}
}

// polyOverFieldFromRatCoeffs builds sum_k coeffs[k]*v^k as a PolyOverField in
// variable v, skipping nil/zero entries.
func polyOverFieldFromRatCoeffs(v string, coeffs []*big.Rat) *polynomial.PolyOverField {
	res := polynomial.NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		res = res.Add(polynomial.NewPolyOverFieldMonomial(v, polynomial.NewRationalConst(new(big.Rat).Set(c)), k))
	}
	return res
}

// ratFuncFromPolyOverField embeds a PolyOverField as a RationalFunc with
// denominator 1 (the same "numerator over 1" idiom used by
// buildCandidateSpaceFromIntegralBasis and constructBasisElement elsewhere in
// this package).
func ratFuncFromPolyOverField(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	if p == nil || p.IsZero() {
		return polynomial.NewRationalZero()
	}
	return polynomial.NewRationalFunc(p.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
}
