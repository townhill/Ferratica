// function_algebra.go
//
// Function algebra support for multi-component algebraic curves.
// Implements Schultz §7.1–7.2 (Lemma 7.4): when the defining polynomial
// T(x,y) is reducible over k(x), the algebra k(x)[y]/T decomposes into
// a direct product of function fields. Integration proceeds on each
// component independently, then results are reassembled using indicator
// functions (idempotents summing to 1).

package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// FunctionAlgebra represents a finite-dimensional commutative k(x)-algebra
// A = k(x)[y] / T(x,y) that may decompose into multiple function field
// components when T is reducible.
//
// Reference: Schultz §7.1, Definition 7.1.
type FunctionAlgebra struct {
	// DefiningPoly is the (possibly reducible) polynomial T(x,y) ∈ k(x)[y].
	DefiningPoly *polynomial.PolyOverField

	// BaseVar is the transcendental generator (e.g. "x").
	BaseVar string

	// ExtVar is the algebraic generator (e.g. "y").
	ExtVar string

	// Components are the irreducible factors of T, each defining a function
	// field component k(x)[y]/Tᵢ(x,y).
	Components []*AlgebraicExtension

	// ComponentPolys are the irreducible factors Tᵢ(x,y) of T.
	ComponentPolys []*polynomial.PolyOverField

	// Indicators are the indicator (idempotent) functions eᵢ ∈ A satisfying:
	//   eᵢ ≡ 1 mod Tᵢ  and  eᵢ ≡ 0 mod Tⱼ for j ≠ i.
	// They satisfy Σeᵢ = 1 and eᵢ² = eᵢ (mod T).
	Indicators []*AlgebraicFunction

	// ComponentBases stores integral bases for each irreducible component field.
	// These are computed on demand by ComputeFunctionAlgebraIntegralBasis.
	ComponentBases []*IntegralBasis
}

// FunctionAlgebraUndefinedComponentError reports that an integrand is not
// well-defined on a component of a reducible function algebra.
// This corresponds to Schultz §7.2's exclusion: integration can proceed only
// when the function is defined on every component.
type FunctionAlgebraUndefinedComponentError struct {
	ComponentIndex int
	Reason         string
}

func (e *FunctionAlgebraUndefinedComponentError) Error() string {
	if e == nil {
		return "undefined component"
	}
	return fmt.Sprintf("function undefined on component %d: %s", e.ComponentIndex, e.Reason)
}

// FunctionAlgebraIntegralBasis represents an integral basis for a reducible
// function algebra A = k(x)[y]/T with T = Π T_i.
//
// Mathematically A is the direct product of component fields K_i = k(x)[y]/T_i,
// so its integral closure equals the direct product of the component integral
// closures. We represent a global basis by lifting each component basis element
// with the corresponding CRT idempotent.
//
// Source: Schultz §7.3 (Lemma 7.6), combined with the CRT decomposition from
// Schultz §7.1–§7.2.
type FunctionAlgebraIntegralBasis struct {
	Algebra *FunctionAlgebra

	// One integral basis per irreducible component T_i.
	ComponentBases []*IntegralBasis

	// Global basis elements in A, formed as e_i * lift(w_{i,j}).
	Elements []*AlgebraicFunction

	// Infinity metadata copied component-wise (idempotents are regular in each
	// component factor, so these orders are inherited from w_{i,j}).
	InfinityOrders      []*big.Rat
	InfinityAdjustments []int

	// Row-reduction matrix U over k[x] with H = U*M, where M is the cleared
	// coefficient matrix of Elements in the power basis.
	FiniteRowTransform [][]*polynomial.PolyOverField
	// Matrix after finite row and infinity-column reductions (column reduction
	// performed as HNF on transpose).
	ReducedChangeMatrix [][]*polynomial.PolyOverField
	// Diagonal powers delta_i when diagonal entries are monomials c*x^{delta_i};
	// otherwise -1.
	DiagonalPowers []int
}

// DetectFunctionAlgebra checks whether the algebraic extension has a reducible
// defining polynomial. If T(x,y) factors into multiple irreducible components,
// it returns a FunctionAlgebra with the decomposition. Otherwise returns nil, false.
//
// Reference: Schultz §7.1, Lemma 7.4 step (M).
func DetectFunctionAlgebra(ext *AlgebraicExtension) (*FunctionAlgebra, bool) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, false
	}

	T := ext.MinimalPoly
	if T.Var != ext.ExtVar {
		return nil, false
	}

	// Factor T(x,y) over k(x)[y].
	factors, err := factorPolyOverKx(T, ext.BaseVar)
	if err != nil || len(factors) <= 1 {
		return nil, false
	}

	// Build components and algebra.
	algebra := &FunctionAlgebra{
		DefiningPoly:   T,
		BaseVar:        ext.BaseVar,
		ExtVar:         ext.ExtVar,
		ComponentPolys: factors,
		Components:     make([]*AlgebraicExtension, len(factors)),
	}

	for i, f := range factors {
		algebra.Components[i] = NewAlgebraicExtension(f, ext.BaseVar, ext.ExtVar)
	}

	// Compute indicator functions via CRT.
	indicators, err := computeIndicatorFunctions(algebra)
	if err != nil {
		return nil, false
	}
	algebra.Indicators = indicators

	return algebra, true
}

// factorPolyOverKx factors T ∈ k(x)[y] into irreducible components over k(x).
// It first removes repeated factors with gcd(T,T'), then applies a Kronecker
// substitution split pipeline to obtain exact candidate factors and refines
// them by gcd in k(x)[y].
func factorPolyOverKx(T *polynomial.PolyOverField, baseVar string) ([]*polynomial.PolyOverField, error) {
	if T == nil || T.IsZero() {
		return nil, fmt.Errorf("cannot factor zero polynomial")
	}

	deg := T.Degree()
	if deg <= 1 {
		return []*polynomial.PolyOverField{T}, nil
	}

	// Fast path (Ferratica-jzdf): for a pure binomial y^n - f, decide
	// irreducibility over k(x) with Capelli's criterion instead of the expensive
	// bivariate Kronecker factorization. For a properly reduced radical y^n - f
	// is irreducible (the common case), and confirming that via factorization is
	// what made high-degree single-radical integration hang. Only skip when the
	// criterion is decided AND irreducible; otherwise fall through to the exact
	// general factorization (so reducible/uncertain cases stay correct).
	if irr, decided := binomialIrreducibleOverKx(T, baseVar); decided && irr {
		return []*polynomial.PolyOverField{T}, nil
	}

	// Step 1: Compute T' = dT/dy (formal derivative w.r.t. the main variable).
	Tprime := formalDerivativePolyOverField(T)
	if Tprime == nil || Tprime.IsZero() {
		return []*polynomial.PolyOverField{T}, nil
	}

	// Step 2: gcd(T, T') detects repeated factors.
	g, err := polynomial.PolyGCD(T, Tprime)
	if err != nil {
		return []*polynomial.PolyOverField{T}, nil
	}

	if g.Degree() >= 1 {
		// Non-trivial GCD: T has repeated factors or shared roots.
		// Extract: T/gcd is the squarefree part (has all roots but each once).
		quotient, _, err := polynomial.PolyDivide(T, g)
		if err != nil {
			return []*polynomial.PolyOverField{T}, nil
		}

		// Now recursively factor both quotient and g.
		return collectFactors(quotient, g, T, baseVar)
	}

	// Step 3: T is squarefree. Split via Kronecker substitution candidates.
	return splitSquarefreeViaKronecker(T, baseVar)
}

// binomialIrreducibleOverKx detects whether T is a pure binomial y^n - f(x)
// with a rational-polynomial radicand and, if so, applies Capelli's criterion
// (polynomial.BinomialIrreducibleOverQx) to decide irreducibility over k(x)
// without factoring. Returns (irreducible, decided); decided is false unless T
// is such a binomial and the criterion could be evaluated exactly.
func binomialIrreducibleOverKx(T *polynomial.PolyOverField, baseVar string) (bool, bool) {
	if T == nil || T.Head == nil {
		return false, false
	}
	n := T.Degree()
	if n <= 1 {
		return false, false
	}
	// Leading term must be a monic y^n with no intermediate terms.
	if T.Head.Exp != n || !T.Head.Coeff.IsOne() || T.Head.Next != nil {
		return false, false
	}
	if T.Const == nil || T.Const.IsZero() {
		return false, false
	}
	// f(x) = -constant term; must be a polynomial (denominator 1).
	fRat := T.Const.Neg()
	if !fRat.Den.IsOne() {
		return false, false
	}
	fPoly, err := polyMVToPolyOverField(fRat.Num, baseVar)
	if err != nil || fPoly == nil {
		return false, false
	}
	return polynomial.BinomialIrreducibleOverQx(n, fPoly)
}

// collectFactors collects irreducible factors from a quotient and remaining GCD.
func collectFactors(quotient, g, original *polynomial.PolyOverField, baseVar string) ([]*polynomial.PolyOverField, error) {
	var allFactors []*polynomial.PolyOverField

	if quotient.Degree() >= 1 {
		qFactors, err := factorPolyOverKx(quotient, baseVar)
		if err != nil {
			allFactors = append(allFactors, quotient)
		} else {
			allFactors = append(allFactors, qFactors...)
		}
	}

	if g.Degree() >= 1 {
		gFactors, err := factorPolyOverKx(g, baseVar)
		if err != nil {
			allFactors = append(allFactors, g)
		} else {
			allFactors = append(allFactors, gFactors...)
		}
	}

	if len(allFactors) == 0 {
		return []*polynomial.PolyOverField{original}, nil
	}

	// Deduplicate: keep each irreducible factor exactly once.
	return deduplicateFactors(allFactors), nil
}

// splitSquarefreeViaKronecker splits squarefree T using exact candidates from a
// Kronecker substitution factorization in one variable, then gcd-refines over
// k(x)[y]. If no split can be proven, it returns T unchanged.
func splitSquarefreeViaKronecker(T *polynomial.PolyOverField, baseVar string) ([]*polynomial.PolyOverField, error) {
	deg := T.Degree()
	if deg <= 1 {
		return []*polynomial.PolyOverField{T}, nil
	}

	if baseVar == "" {
		baseVar = inferBaseVarFromPolyOverField(T)
		if baseVar == "" {
			// Coefficients are in Q: use exact univariate factorization.
			//
			// Components are the NON-CONSTANT factors only. FactorUnivariateQ puts the sign and
			// content of T in a separate constant factor at index 0 (Ferratica-4r0j), so
			// -y^3+2 comes back as [-1, y^3-2] and 2y^3-4 as [2, y^3-2]. Counting that constant
			// with len() would return it as a "component" and report an irreducible T as split.
			var factors []*polynomial.PolyOverField
			if all, err := polynomial.FactorUnivariateQ(T); err == nil {
				for _, f := range all {
					if f != nil && f.Degree() >= 1 {
						factors = append(factors, f)
					}
				}
			}
			if len(factors) <= 1 {
				return []*polynomial.PolyOverField{T}, nil
			}
			return deduplicateFactors(factors), nil
		}
	}
	fallbackSplit := func() ([]*polynomial.PolyOverField, error) {
		// Exact fallback 1: power substitution y -> y^k when all exponents share k>1.
		if powFactors, ok := splitByPowerSubstitution(T, baseVar); ok && len(powFactors) > 1 {
			if validated, okv := validateComponentSplit(T, powFactors); okv {
				return validated, nil
			}
		}
		// Exact fallback 2: affine-in-x linear factor candidate, accepted only
		// after exact gcd/division validation against T.
		if linFactors, ok := splitByAffineLinearRootScan(T, baseVar); ok && len(linFactors) > 1 {
			if validated, okv := validateComponentSplit(T, linFactors); okv {
				return validated, nil
			}
		}
		// Do not use legacy heuristic splits here. If we cannot certify a split
		// over k(x), keep T unsplit.
		return []*polynomial.PolyOverField{T}, nil
	}

	lifted, err := clearDenominatorsInBaseVar(T, baseVar)
	if err != nil || lifted == nil || lifted.IsZero() {
		return fallbackSplit()
	}

	B := degreeInBaseVar(lifted, baseVar) + 1
	if B < 2 {
		B = 2
	}

	uni, err := kroneckerSubstituteToUnivariate(lifted, baseVar, T.Var, "z_kr", B)
	if err != nil || uni == nil || uni.IsZero() {
		return fallbackSplit()
	}
	uni = makeMonic(uni)

	uniFactors, err := polynomial.FactorUnivariateQ(uni)
	if err != nil || len(uniFactors) <= 1 {
		return fallbackSplit()
	}

	var atomic []*polynomial.PolyOverField
	for _, uf := range uniFactors {
		if uf == nil || uf.IsZero() || uf.Degree() <= 0 {
			continue
		}
		atomic = append(atomic, makeMonic(uf))
	}
	if len(atomic) == 0 {
		return fallbackSplit()
	}

	trySplitWithLifted := func(rem *polynomial.PolyOverField, lifted *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
		if rem == nil || rem.IsZero() || rem.Degree() <= 1 || lifted == nil || lifted.IsZero() {
			return nil, false
		}
		g, gerr := polynomial.PolyGCD(rem, lifted)
		if gerr != nil || g == nil || g.IsZero() {
			return nil, false
		}
		g = makeMonic(g)
		if g.Degree() <= 0 || g.Degree() >= rem.Degree() {
			return nil, false
		}
		return g, true
	}

	// Fast path: single atomic lifted factors.
	remaining := makeMonic(T)
	var factors []*polynomial.PolyOverField
	progress := true
	for progress {
		progress = false
		for _, uf := range atomic {
			back, berr := kroneckerLiftToBivariate(uf, baseVar, T.Var, B)
			if berr != nil || back == nil || back.IsZero() {
				continue
			}
			if g, ok := trySplitWithLifted(remaining, makeMonic(back)); ok {
				q, rem, derr := polynomial.PolyDivide(remaining, g)
				if derr != nil || (rem != nil && !rem.IsZero()) {
					continue
				}
				factors = append(factors, g)
				remaining = makeMonic(q)
				progress = true
			}
		}
	}

	// Subset recombination path: Kronecker images can over-factor. Search for
	// products of lifted atomic factors that recover true k(x)[y] factors.
	if remaining.Degree() > 1 {
		k := len(atomic)
		// Guard combinatorics while still covering practical cases.
		if k > 14 {
			k = 14
		}
		upper := 1 << k
		var splitFound bool
		for mask := 1; mask < upper-1 && !splitFound; mask++ {
			prod := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
			for i := 0; i < k; i++ {
				if ((mask >> i) & 1) == 1 {
					prod = prod.Mul(atomic[i])
				}
			}
			back, berr := kroneckerLiftToBivariate(prod, baseVar, T.Var, B)
			if berr != nil || back == nil || back.IsZero() {
				continue
			}
			back = makeMonic(back)
			if back.Degree() <= 0 || back.Degree() >= remaining.Degree() {
				continue
			}
			g, ok := trySplitWithLifted(remaining, back)
			if !ok {
				continue
			}
			q, rem, derr := polynomial.PolyDivide(remaining, g)
			if derr != nil || (rem != nil && !rem.IsZero()) {
				continue
			}
			factors = append(factors, g)
			remaining = makeMonic(q)
			splitFound = true
		}
	}

	if len(factors) == 0 {
		return fallbackSplit()
	}
	if remaining != nil && !remaining.IsZero() && remaining.Degree() >= 1 {
		factors = append(factors, remaining)
	}

	// Recurse each non-linear piece for deeper splits.
	var refined []*polynomial.PolyOverField
	for _, f := range deduplicateFactors(factors) {
		if f == nil || f.IsZero() {
			continue
		}
		if f.Degree() > 1 {
			sub, serr := splitSquarefreeViaKronecker(f, baseVar)
			if serr == nil && len(sub) > 1 {
				refined = append(refined, sub...)
				continue
			}
		}
		refined = append(refined, f)
	}
	res := deduplicateFactors(refined)
	if len(res) <= 1 {
		return fallbackSplit()
	}
	return res, nil
}

func splitByPowerSubstitution(T *polynomial.PolyOverField, baseVar string) ([]*polynomial.PolyOverField, bool) {
	if T == nil || T.IsZero() || T.Degree() <= 1 {
		return nil, false
	}
	gexp := 0
	for t := T.Head; t != nil; t = t.Next {
		if t.Exp <= 0 {
			continue
		}
		if gexp == 0 {
			gexp = t.Exp
		} else {
			gexp = gcdInt(gexp, t.Exp)
		}
	}
	if gexp <= 1 {
		return nil, false
	}

	collapsed := polynomial.NewPolyOverFieldZero()
	if T.Const != nil && !T.Const.IsZero() {
		collapsed = collapsed.Add(polynomial.NewPolyOverFieldConst(T.Const))
	}
	for t := T.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		exp := t.Exp / gexp
		collapsed = collapsed.Add(polynomial.NewPolyOverFieldMonomial(T.Var, t.Coeff, exp))
	}
	collapsed = makeMonic(collapsed)
	if collapsed.Degree() <= 1 {
		return nil, false
	}

	var subFactors []*polynomial.PolyOverField
	if collapsed.Degree() == 2 {
		if qf, ok := splitQuadraticOverKx(collapsed); ok {
			subFactors = qf
		}
	}
	if len(subFactors) == 0 {
		sf, err := factorPolyOverKx(collapsed, baseVar)
		if err == nil && len(sf) > 1 {
			subFactors = sf
		}
	}
	if len(subFactors) <= 1 {
		return nil, false
	}

	var lifted []*polynomial.PolyOverField
	for _, sf := range subFactors {
		if sf == nil || sf.IsZero() {
			continue
		}
		f := substituteMainVarPower(sf, gexp)
		if f != nil && !f.IsZero() {
			lifted = append(lifted, makeMonic(f))
		}
	}
	if len(lifted) <= 1 {
		return nil, false
	}
	return deduplicateFactors(lifted), true
}

func splitQuadraticOverKx(P *polynomial.PolyOverField) ([]*polynomial.PolyOverField, bool) {
	if P == nil || P.IsZero() || P.Degree() != 2 {
		return nil, false
	}
	a := P.LeadingCoeff()
	if a == nil || a.IsZero() {
		return nil, false
	}
	if !a.IsOne() {
		// Keep implementation simple and robust: handle monic case.
		return nil, false
	}

	b := polynomial.NewRationalZero()
	c := polynomial.NewRationalZero()
	for t := P.Head; t != nil; t = t.Next {
		switch t.Exp {
		case 1:
			b = t.Coeff
		case 2:
			// already handled via leading coefficient
		}
	}
	if P.Const != nil {
		c = P.Const
	}
	disc := b.Mul(b).Sub(c.Mul(polynomial.NewRationalConst(big.NewRat(4, 1)))).Simplify()
	sqrtDisc := sqrtRational(disc)
	if sqrtDisc == nil {
		return nil, false
	}

	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	root1 := b.Neg().Add(sqrtDisc).Mul(half).Simplify()
	root2 := b.Neg().Sub(sqrtDisc).Mul(half).Simplify()

	y := polynomial.NewPolyOverFieldVar(P.Var)
	f1 := y.Sub(polynomial.NewPolyOverFieldConst(root1))
	f2 := y.Sub(polynomial.NewPolyOverFieldConst(root2))

	prod := makeMonic(f1.Mul(f2))
	if prod == nil || prod.IsZero() {
		return nil, false
	}
	diff := prod.Sub(makeMonic(P))
	if diff != nil && !diff.IsZero() {
		return nil, false
	}
	return []*polynomial.PolyOverField{makeMonic(f1), makeMonic(f2)}, true
}

func substituteMainVarPower(P *polynomial.PolyOverField, k int) *polynomial.PolyOverField {
	if P == nil || P.IsZero() {
		return polynomial.NewPolyOverFieldZero()
	}
	if k <= 1 {
		return P
	}
	out := polynomial.NewPolyOverFieldZero()
	if P.Const != nil && !P.Const.IsZero() {
		out = out.Add(polynomial.NewPolyOverFieldConst(P.Const))
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(P.Var, t.Coeff, t.Exp*k))
	}
	return out
}

func splitByAffineLinearRootScan(T *polynomial.PolyOverField, baseVar string) ([]*polynomial.PolyOverField, bool) {
	if T == nil || T.IsZero() || T.Degree() <= 1 || baseVar == "" {
		return nil, false
	}
	type sampleRoots struct {
		x     int64
		roots []*big.Rat
	}
	var samples []sampleRoots
	for _, xv := range []int64{0, 1, -1, 2, -2, 3, -3, 4, -4} {
		pv, ok := evaluatePolyAtBaseValue(T, baseVar, big.NewRat(xv, 1))
		if !ok || pv == nil || pv.IsZero() {
			continue
		}
		roots := extractRationalLinearRoots(pv)
		if len(roots) == 0 {
			continue
		}
		samples = append(samples, sampleRoots{x: xv, roots: roots})
	}
	if len(samples) < 2 {
		return nil, false
	}

	y := polynomial.NewPolyOverFieldVar(T.Var)
	for i := 0; i < len(samples); i++ {
		for j := i + 1; j < len(samples); j++ {
			x0 := big.NewRat(samples[i].x, 1)
			x1 := big.NewRat(samples[j].x, 1)
			den := new(big.Rat).Sub(x1, x0)
			if den.Sign() == 0 {
				continue
			}
			for _, r0 := range samples[i].roots {
				for _, r1 := range samples[j].roots {
					m := new(big.Rat).Sub(r1, r0)
					m.Quo(m, den)
					b := new(big.Rat).Mul(m, x0)
					b.Sub(r0, b)

					xRF := polynomial.NewRationalFunc(
						polynomial.NewPolyVar(baseVar),
						polynomial.NewPolyConst(big.NewRat(1, 1)),
					)
					rootRF := xRF.Mul(polynomial.NewRationalConst(m)).Add(polynomial.NewRationalConst(b)).Simplify()
					lin := y.Sub(polynomial.NewPolyOverFieldConst(rootRF))

					g, err := polynomial.PolyGCD(T, lin)
					if err != nil || g == nil || g.IsZero() || g.Degree() <= 0 || g.Degree() >= T.Degree() {
						continue
					}
					q, rem, derr := polynomial.PolyDivide(T, g)
					if derr != nil || (rem != nil && !rem.IsZero()) {
						continue
					}
					parts := []*polynomial.PolyOverField{makeMonic(g)}
					q = makeMonic(q)
					if q != nil && !q.IsZero() && q.Degree() >= 1 {
						parts = append(parts, q)
					}
					return deduplicateFactors(parts), true
				}
			}
		}
	}
	return nil, false
}

func evaluatePolyAtBaseValue(T *polynomial.PolyOverField, baseVar string, x *big.Rat) (*polynomial.PolyOverField, bool) {
	if T == nil || T.IsZero() || x == nil {
		return nil, false
	}
	out := polynomial.NewPolyOverFieldZero()
	evalCoeff := func(c *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
		if c == nil || c.IsZero() {
			return polynomial.NewRationalZero(), true
		}
		v, ok := evalRationalFuncAtRat(c, baseVar, x)
		if !ok {
			return nil, false
		}
		return polynomial.NewRationalConst(v), true
	}
	if T.Const != nil && !T.Const.IsZero() {
		cv, ok := evalCoeff(T.Const)
		if !ok {
			return nil, false
		}
		out = out.Add(polynomial.NewPolyOverFieldConst(cv))
	}
	for t := T.Head; t != nil; t = t.Next {
		cv, ok := evalCoeff(t.Coeff)
		if !ok {
			return nil, false
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(T.Var, cv, t.Exp))
	}
	return makeMonic(out), true
}

func extractRationalLinearRoots(p *polynomial.PolyOverField) []*big.Rat {
	if p == nil || p.IsZero() || p.Degree() <= 0 {
		return nil
	}
	factors, err := polynomial.FactorUnivariateQ(p)
	if err != nil || len(factors) == 0 {
		return nil
	}
	var roots []*big.Rat
	for _, f := range factors {
		if f == nil || f.IsZero() || f.Degree() != 1 {
			continue
		}
		lc := f.LeadingCoeff()
		if lc == nil || lc.IsZero() {
			continue
		}
		c0 := f.Const
		if c0 == nil {
			c0 = polynomial.NewRationalZero()
		}
		root := c0.Neg().Div(lc).Simplify()
		if !root.IsConstant() {
			continue
		}
		if root.Num == nil || root.Num.Const == nil {
			continue
		}
		roots = append(roots, new(big.Rat).Set(root.Num.Const))
	}
	return roots
}

func inferBaseVarFromPolyOverField(T *polynomial.PolyOverField) string {
	if T == nil {
		return ""
	}
	for t := T.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			vars := extractVarsFromRational(t.Coeff)
			if len(vars) > 0 {
				return vars[0]
			}
		}
	}
	if T.Const != nil && !T.Const.IsZero() {
		vars := extractVarsFromRational(T.Const)
		if len(vars) > 0 {
			return vars[0]
		}
	}
	return ""
}

func clearDenominatorsInBaseVar(T *polynomial.PolyOverField, baseVar string) (*polynomial.PolyOverField, error) {
	if T == nil {
		return nil, fmt.Errorf("nil polynomial")
	}
	var dens []*polynomial.PolyOverField
	collectDen := func(r *polynomial.RationalFunc) error {
		if r == nil || r.IsZero() || r.Den == nil || r.Den.IsOne() {
			return nil
		}
		d, err := polyMVToPolyOverField(r.Den, baseVar)
		if err != nil {
			return err
		}
		dens = append(dens, d)
		return nil
	}
	if err := collectDen(T.Const); err != nil {
		return nil, err
	}
	for t := T.Head; t != nil; t = t.Next {
		if err := collectDen(t.Coeff); err != nil {
			return nil, err
		}
	}

	lcm := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	if len(dens) > 0 {
		var err error
		lcm, err = polynomial.PolyLCMList(dens)
		if err != nil || lcm == nil || lcm.IsZero() {
			return nil, fmt.Errorf("denominator lcm failed")
		}
	}
	lcmRF := zPolyToRationalFunc(lcm)

	result := polynomial.NewPolyOverFieldZero()
	acc := func(exp int, coeff *polynomial.RationalFunc) error {
		if coeff == nil || coeff.IsZero() {
			return nil
		}
		c := coeff.Mul(lcmRF).Simplify()
		if c == nil || c.IsZero() {
			return nil
		}
		if c.Den == nil || !c.Den.IsOne() {
			return fmt.Errorf("coefficient not polynomial after denominator clear")
		}
		cp, err := polyMVToPolyOverField(c.Num, baseVar)
		if err != nil {
			return err
		}
		if exp == 0 {
			result = result.Add(polynomial.NewPolyOverFieldConst(zPolyToRationalFunc(cp)))
		} else {
			result = result.Add(polynomial.NewPolyOverFieldMonomial(T.Var, zPolyToRationalFunc(cp), exp))
		}
		return nil
	}
	if err := acc(0, T.Const); err != nil {
		return nil, err
	}
	for t := T.Head; t != nil; t = t.Next {
		if err := acc(t.Exp, t.Coeff); err != nil {
			return nil, err
		}
	}
	return result, nil
}

func degreeInBaseVar(T *polynomial.PolyOverField, baseVar string) int {
	if T == nil || T.IsZero() {
		return 0
	}
	maxD := 0
	update := func(c *polynomial.RationalFunc) {
		if c == nil || c.IsZero() {
			return
		}
		if cp, err := polyMVToPolyOverField(c.Num, baseVar); err == nil && cp != nil {
			if d := cp.Degree(); d > maxD {
				maxD = d
			}
		}
	}
	update(T.Const)
	for t := T.Head; t != nil; t = t.Next {
		update(t.Coeff)
	}
	return maxD
}

func kroneckerSubstituteToUnivariate(
	T *polynomial.PolyOverField,
	baseVar, yVar, zVar string,
	B int,
) (*polynomial.PolyOverField, error) {
	if T == nil {
		return nil, fmt.Errorf("nil polynomial")
	}
	out := polynomial.NewPolyOverFieldZero()
	addCoeffAt := func(expZ int, coeff *big.Rat) {
		if coeff == nil || coeff.Sign() == 0 {
			return
		}
		term := polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalConst(coeff), expZ)
		out = out.Add(term)
	}
	accCoeffPoly := func(expY int, c *polynomial.RationalFunc) error {
		if c == nil || c.IsZero() {
			return nil
		}
		if !c.Den.IsOne() {
			return fmt.Errorf("non-polynomial coefficient in base variable")
		}
		cp, err := polyMVToPolyOverField(c.Num, baseVar)
		if err != nil {
			return err
		}
		if cp == nil || cp.IsZero() {
			return nil
		}
		if cp.Const != nil && !cp.Const.IsZero() {
			if !cp.Const.IsConstant() {
				return fmt.Errorf("non-constant numeric coefficient")
			}
			addCoeffAt(expY*B, new(big.Rat).Set(cp.Const.Num.Const))
		}
		for tx := cp.Head; tx != nil; tx = tx.Next {
			if tx.Coeff == nil || tx.Coeff.IsZero() {
				continue
			}
			if !tx.Coeff.IsConstant() {
				return fmt.Errorf("non-constant coefficient in base polynomial")
			}
			addCoeffAt(expY*B+tx.Exp, new(big.Rat).Set(tx.Coeff.Num.Const))
		}
		return nil
	}
	if err := accCoeffPoly(0, T.Const); err != nil {
		return nil, err
	}
	for ty := T.Head; ty != nil; ty = ty.Next {
		if err := accCoeffPoly(ty.Exp, ty.Coeff); err != nil {
			return nil, err
		}
	}
	if out == nil || out.IsZero() {
		return polynomial.NewPolyOverFieldZero(), nil
	}
	return out, nil
}

func kroneckerLiftToBivariate(
	U *polynomial.PolyOverField,
	baseVar, yVar string,
	B int,
) (*polynomial.PolyOverField, error) {
	if U == nil || U.IsZero() {
		return polynomial.NewPolyOverFieldZero(), nil
	}
	if B <= 0 {
		return nil, fmt.Errorf("invalid Kronecker base")
	}
	if U.Const != nil && !U.Const.IsZero() {
		if !U.Const.IsConstant() {
			return nil, fmt.Errorf("non-constant univariate coefficient")
		}
	}

	coeffByY := map[int]*polynomial.PolyOverField{}
	addTerm := func(expZ int, coeff *polynomial.RationalFunc) error {
		if coeff == nil || coeff.IsZero() {
			return nil
		}
		if !coeff.IsConstant() {
			return fmt.Errorf("non-constant univariate coefficient")
		}
		expY := expZ / B
		expX := expZ % B
		xPart := polynomial.NewPolyOverFieldMonomial(baseVar, coeff, expX)
		if curr, ok := coeffByY[expY]; ok {
			coeffByY[expY] = curr.Add(xPart)
		} else {
			coeffByY[expY] = xPart
		}
		return nil
	}
	if U.Const != nil && !U.Const.IsZero() {
		if err := addTerm(0, U.Const); err != nil {
			return nil, err
		}
	}
	for tz := U.Head; tz != nil; tz = tz.Next {
		if err := addTerm(tz.Exp, tz.Coeff); err != nil {
			return nil, err
		}
	}

	out := polynomial.NewPolyOverFieldZero()
	for expY, coeffX := range coeffByY {
		if coeffX == nil || coeffX.IsZero() {
			continue
		}
		rf := zPolyToRationalFunc(coeffX)
		if expY == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(rf))
		} else {
			out = out.Add(polynomial.NewPolyOverFieldMonomial(yVar, rf, expY))
		}
	}
	if out == nil {
		return polynomial.NewPolyOverFieldZero(), nil
	}
	return out, nil
}

// extractVarsFromRational extracts variable names from a RationalFunc's numerator.
func extractVarsFromRational(r *polynomial.RationalFunc) []string {
	if r == nil || r.IsZero() {
		return nil
	}
	return collectPolyMVVars(r.Num)
}

// collectPolyMVVars collects all variable names appearing in a PolyMV.
func collectPolyMVVars(p *polynomial.PolyMV) []string {
	if p == nil || p.IsConstant() {
		return nil
	}
	seen := make(map[string]bool)
	collectPolyMVVarsHelper(p, seen)
	var vars []string
	for v := range seen {
		vars = append(vars, v)
	}
	return vars
}

func collectPolyMVVarsHelper(p *polynomial.PolyMV, seen map[string]bool) {
	if p == nil || p.IsConstant() {
		return
	}
	if p.Var != "" {
		seen[p.Var] = true
	}
	for t := p.Head; t != nil; t = t.Next {
		collectPolyMVVarsHelper(t.Coeff, seen)
	}
}

// makeMonic divides a polynomial by its leading coefficient to make it monic.
func makeMonic(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}
	lc := p.LeadingCoeff()
	if lc == nil || lc.IsOne() {
		return p
	}
	result, err := p.DivByCoeff(lc)
	if err != nil {
		return p
	}
	return result
}

// formalDerivativePolyOverField computes dT/dy where T is a polynomial in y
// with coefficients in k(x). This is the formal derivative w.r.t. the main variable.
func formalDerivativePolyOverField(T *polynomial.PolyOverField) *polynomial.PolyOverField {
	if T == nil || T.IsZero() || T.Var == "" {
		return polynomial.NewPolyOverFieldZero()
	}

	// dT/dy = Σ i * a_i * y^{i-1}
	result := polynomial.NewPolyOverFieldZero()
	for t := T.Head; t != nil; t = t.Next {
		if t.Exp <= 0 || t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		// i * coeff * y^{i-1}
		iRat := polynomial.NewRationalConst(big.NewRat(int64(t.Exp), 1))
		scaledCoeff := t.Coeff.Mul(iRat)
		if scaledCoeff.IsZero() {
			continue
		}
		if t.Exp == 1 {
			term := polynomial.NewPolyOverFieldConst(scaledCoeff)
			result = result.Add(term)
		} else {
			term := polynomial.NewPolyOverFieldMonomial(T.Var, scaledCoeff, t.Exp-1)
			result = result.Add(term)
		}
	}

	return result
}

// deduplicateFactors removes duplicate factors from the list,
// comparing by divisibility: f ~ g iff f | g and g | f.
func deduplicateFactors(factors []*polynomial.PolyOverField) []*polynomial.PolyOverField {
	var unique []*polynomial.PolyOverField
	for _, f := range factors {
		isDup := false
		for _, u := range unique {
			if polyDivides(f, u) && polyDivides(u, f) {
				isDup = true
				break
			}
		}
		if !isDup {
			unique = append(unique, f)
		}
	}
	return unique
}

// validateComponentSplit accepts a split only when it is exact:
//  1. each factor is non-constant,
//  2. factors are pairwise coprime in k(x)[y],
//  3. the monic product equals the monic original polynomial.
func validateComponentSplit(T *polynomial.PolyOverField, factors []*polynomial.PolyOverField) ([]*polynomial.PolyOverField, bool) {
	if T == nil || T.IsZero() {
		return nil, false
	}
	clean := deduplicateFactors(factors)
	if len(clean) <= 1 {
		return nil, false
	}
	for _, f := range clean {
		if f == nil || f.IsZero() || f.Degree() <= 0 {
			return nil, false
		}
	}

	for i := 0; i < len(clean); i++ {
		for j := i + 1; j < len(clean); j++ {
			g, err := polynomial.PolyGCD(clean[i], clean[j])
			if err != nil {
				return nil, false
			}
			if g != nil && !g.IsZero() && g.Degree() > 0 {
				return nil, false
			}
		}
	}

	prod := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for _, f := range clean {
		prod = makeMonic(prod.Mul(makeMonic(f)))
	}
	diff := makeMonic(T).Sub(makeMonic(prod))
	if diff != nil && !diff.IsZero() {
		return nil, false
	}
	return clean, true
}

// polyDivides checks if a | b (a divides b) in k(x)[y].
func polyDivides(a, b *polynomial.PolyOverField) bool {
	if a == nil || a.IsZero() {
		return false
	}
	_, r, err := polynomial.PolyDivide(b, a)
	if err != nil {
		return false
	}
	return r == nil || r.IsZero()
}

// computeIndicatorFunctions computes the CRT-based indicator functions
// (idempotents) for a function algebra with multiple components.
//
// Given T = T₁ · T₂ · ... · Tₘ with Tᵢ pairwise coprime,
// the indicator eᵢ satisfies:
//
//	eᵢ ≡ 1 (mod Tᵢ) and eᵢ ≡ 0 (mod Tⱼ) for j ≠ i.
//
// By CRT: let Sᵢ = T / Tᵢ. Since gcd(Sᵢ, Tᵢ) = 1, compute
//
//	uᵢ·Sᵢ + vᵢ·Tᵢ = 1  (extended GCD)
//
// Then eᵢ = uᵢ · Sᵢ (mod T).
//
// Reference: Schultz §7.1, Lemma 7.4.
func computeIndicatorFunctions(algebra *FunctionAlgebra) ([]*AlgebraicFunction, error) {
	m := len(algebra.Components)
	if m < 2 {
		return nil, fmt.Errorf("need at least 2 components for indicator functions")
	}

	T := algebra.DefiningPoly
	ext := NewAlgebraicExtension(T, algebra.BaseVar, algebra.ExtVar)
	indicators := make([]*AlgebraicFunction, m)

	for i := 0; i < m; i++ {
		// Sᵢ = T / Tᵢ
		Si, _, err := polynomial.PolyDivide(T, algebra.ComponentPolys[i])
		if err != nil {
			return nil, fmt.Errorf("computing S_%d = T/T_%d: %w", i, i, err)
		}

		// Extended GCD: uᵢ·Sᵢ + vᵢ·Tᵢ = 1 (since Sᵢ and Tᵢ are coprime)
		_, u, _, err := polynomial.PolyXGCD(Si, algebra.ComponentPolys[i])
		if err != nil {
			return nil, fmt.Errorf("extended GCD for component %d: %w", i, err)
		}

		// eᵢ = uᵢ · Sᵢ mod T
		eiPoly := Si.Mul(u)
		indicators[i] = NewAlgebraicFunction(eiPoly, ext)
	}

	return indicators, nil
}

// ProjectToComponent reduces an algebraic function f ∈ k(x)[y]/T(x,y)
// to its image in the i-th component k(x)[y]/Tᵢ(x,y).
//
// This is simply f mod Tᵢ.
func ProjectToComponent(f *AlgebraicFunction, component *AlgebraicExtension) *AlgebraicFunction {
	if f == nil {
		return nil
	}
	return NewAlgebraicFunction(f.Rep, component)
}

// IntegrateOnFunctionAlgebra integrates an algebraic function on a reducible curve
// by decomposing into components and integrating each independently.
//
// Given f ∈ A = k(x)[y]/T with T = T₁·...·Tₘ:
//  1. Project f onto each component: fᵢ = f mod Tᵢ
//  2. Integrate each fᵢ independently: Fᵢ = ∫fᵢ dx in k(x)[y]/Tᵢ
//  3. Combine: ∫f dx = Σ eᵢ · Fᵢ (mod T)
//
// Reference: Schultz §7.2.
func IntegrateOnFunctionAlgebra(
	f *AlgebraicFunction,
	algebra *FunctionAlgebra,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, error) {
	if algebra == nil || len(algebra.Components) < 2 {
		return nil, fmt.Errorf("function algebra requires at least 2 components")
	}

	m := len(algebra.Components)

	fab, err := ComputeFunctionAlgebraIntegralBasis(algebra)
	if err != nil {
		return nil, fmt.Errorf("function algebra integral basis: %w", err)
	}
	if len(fab.ComponentBases) != m {
		return nil, fmt.Errorf("function algebra integral basis size mismatch")
	}

	// Step 1: Project and integrate on each component.
	componentResults := make([]*IntegrationResult, m)
	for i := 0; i < m; i++ {
		fi := ProjectToComponent(f, algebra.Components[i])
		if err := ensureFunctionDefinedOnComponent(fi, algebra.Components[i], i); err != nil {
			return nil, err
		}
		// f_i = f mod T_i (Schultz §7.2) as an element of K(x)[y]/T_i: coefficients that
		// still carry y (1/y on the component y = 1) break the K(x)[y] representation every
		// later stage assumes -- the local series at infinity could not expand -1/(y·t²) and
		// the residues there went undecided.
		if r := zPolyToRationalFunc(fi.Rep); r != nil {
			if reduced, ok := rationalToAlgebraic(r, algebra.Components[i]); ok && reduced != nil {
				fi = reduced
			}
		}

		// Integral basis for this component (already computed).
		basis := fab.ComponentBases[i]
		if basis == nil {
			return nil, fmt.Errorf("integral basis for component %d is nil", i)
		}

		// Integrate on this component.
		result, err := IntegrateWithField(fi, basis, D, field)
		if err != nil {
			return nil, fmt.Errorf("integration on component %d: %w", i, err)
		}
		if result == nil {
			return nil, fmt.Errorf("integration on component %d returned nil", i)
		}
		componentResults[i] = result
	}

	// Step 2: Combine results using indicator functions.
	fullExt := functionAlgebraWorkingExtension(algebra)

	combinedRational := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), fullExt)
	var combinedLogTerms []LogTerm
	var combinedArctanTerms []*polynomial.RealLogTerm
	isElementary := true

	for i := 0; i < m; i++ {
		result := componentResults[i]
		if !result.IsElementary {
			isElementary = false
		}

		// Lift the rational part back to the full algebra and multiply by indicator.
		if result.RationalPart != nil {
			liftedRat := liftToFullAlgebra(result.RationalPart, fullExt)
			ei := liftToFullAlgebra(algebra.Indicators[i], fullExt)
			term := ei.Mul(liftedRat)
			combinedRational = combinedRational.Add(term)
		}

		// Log terms: lift arguments to the full algebra.
		for _, lt := range result.LogTerms {
			liftedLT := lt
			if liftedLT.Argument != nil {
				liftedLT.Argument = liftToFullAlgebra(liftedLT.Argument, fullExt)
			}
			combinedLogTerms = append(combinedLogTerms, liftedLT)
		}

		combinedArctanTerms = append(combinedArctanTerms, result.ArctanTerms...)
	}

	return &IntegrationResult{
		RationalPart: combinedRational,
		LogTerms:     combinedLogTerms,
		ArctanTerms:  combinedArctanTerms,
		IsElementary: isElementary,
	}, nil
}

// ComputeFunctionAlgebraIntegralBasis computes an integral basis for a reducible
// function algebra by combining component integral bases through CRT idempotents.
//
// For each irreducible component T_i, we compute a basis normal at infinity via
// the existing Trager machinery, then embed it into A with e_i.
func ComputeFunctionAlgebraIntegralBasis(algebra *FunctionAlgebra) (*FunctionAlgebraIntegralBasis, error) {
	if algebra == nil {
		return nil, fmt.Errorf("nil function algebra")
	}
	m := len(algebra.Components)
	if m < 2 {
		return nil, fmt.Errorf("function algebra requires at least 2 components")
	}
	if len(algebra.Indicators) != m {
		return nil, fmt.Errorf("indicator/component count mismatch")
	}

	fullExt := functionAlgebraWorkingExtension(algebra)
	componentBases := make([]*IntegralBasis, m)
	var elems []*AlgebraicFunction
	var infOrders []*big.Rat
	var infAdj []int

	for i := 0; i < m; i++ {
		comp := algebra.Components[i]
		if comp == nil {
			return nil, fmt.Errorf("component %d is nil", i)
		}
		basis, err := ComputeIntegralBasisNormalAtInfinity(comp)
		if err != nil {
			// Robust fallback for components where explicit infinity normalization
			// fails numerically: still return a valid component integral basis.
			basis, err = ComputeIntegralBasisGeneral(comp)
			if err != nil {
				return nil, fmt.Errorf("component %d integral basis failed: %w", i, err)
			}
		}
		componentBases[i] = basis

		ei := liftToFullAlgebra(algebra.Indicators[i], fullExt)
		if ei == nil {
			return nil, fmt.Errorf("indicator %d is nil", i)
		}

		for j, w := range basis.Elements {
			if w == nil {
				continue
			}
			lifted := liftToFullAlgebra(w, fullExt)
			elems = append(elems, ei.Mul(lifted))

			ord := big.NewRat(0, 1)
			if j < len(basis.InfinityOrders) && basis.InfinityOrders[j] != nil {
				ord = new(big.Rat).Set(basis.InfinityOrders[j])
			}
			adj := 0
			if j < len(basis.InfinityAdjustments) {
				adj = basis.InfinityAdjustments[j]
			}
			infOrders = append(infOrders, ord)
			infAdj = append(infAdj, adj)
		}
	}

	algebra.ComponentBases = componentBases
	reducedChange, rowTransform, deltas, err := reduceFunctionAlgebraChangeMatrix(elems, algebra.BaseVar)
	if err != nil {
		// Keep the integral basis even if matrix diagnostics fail.
		reducedChange, rowTransform, deltas = nil, nil, nil
	}
	return &FunctionAlgebraIntegralBasis{
		Algebra:             algebra,
		ComponentBases:      componentBases,
		Elements:            elems,
		InfinityOrders:      infOrders,
		InfinityAdjustments: infAdj,
		FiniteRowTransform:  rowTransform,
		ReducedChangeMatrix: reducedChange,
		DiagonalPowers:      deltas,
	}, nil
}

func functionAlgebraWorkingExtension(algebra *FunctionAlgebra) *AlgebraicExtension {
	if algebra == nil {
		return nil
	}
	for _, ei := range algebra.Indicators {
		if ei != nil && ei.Extension != nil {
			return ei.Extension
		}
	}
	return NewAlgebraicExtension(algebra.DefiningPoly, algebra.BaseVar, algebra.ExtVar)
}

// liftToFullAlgebra re-interprets an algebraic function from a component
// extension k(x)[y]/Tᵢ in the full algebra k(x)[y]/T.
func liftToFullAlgebra(f *AlgebraicFunction, fullExt *AlgebraicExtension) *AlgebraicFunction {
	if f == nil {
		return nil
	}
	return NewAlgebraicFunction(f.Rep, fullExt)
}

func ensureFunctionDefinedOnComponent(
	f *AlgebraicFunction,
	component *AlgebraicExtension,
	componentIdx int,
) error {
	if f == nil || f.Rep == nil || component == nil || component.MinimalPoly == nil {
		return nil
	}

	checkDen := func(den *polynomial.PolyMV) error {
		if den == nil || den.IsZero() {
			return &FunctionAlgebraUndefinedComponentError{
				ComponentIndex: componentIdx,
				Reason:         "zero denominator encountered",
			}
		}
		containsExtVar := false
		for _, v := range collectPolyMVVars(den) {
			if v == component.ExtVar {
				containsExtVar = true
				break
			}
		}
		if !containsExtVar {
			return nil
		}

		denPOF, err := polynomial.PolyMVToPolyOverFieldByVar(den, component.ExtVar)
		if err != nil || denPOF == nil || denPOF.IsZero() {
			return &FunctionAlgebraUndefinedComponentError{
				ComponentIndex: componentIdx,
				Reason:         "failed to interpret denominator in component variable",
			}
		}
		g, err := polynomial.PolyGCD(denPOF, component.MinimalPoly)
		if err != nil {
			return &FunctionAlgebraUndefinedComponentError{
				ComponentIndex: componentIdx,
				Reason:         "failed to check denominator invertibility",
			}
		}
		if g != nil && g.Degree() > 0 {
			return &FunctionAlgebraUndefinedComponentError{
				ComponentIndex: componentIdx,
				Reason:         "denominator is not invertible on this component",
			}
		}
		return nil
	}

	if f.Rep.Const != nil && f.Rep.Const.Den != nil {
		if err := checkDen(f.Rep.Const.Den); err != nil {
			return err
		}
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Coeff != nil && t.Coeff.Den != nil {
			if err := checkDen(t.Coeff.Den); err != nil {
				return err
			}
		}
	}
	return nil
}

func reduceFunctionAlgebraChangeMatrix(
	elems []*AlgebraicFunction,
	baseVar string,
) ([][]*polynomial.PolyOverField, [][]*polynomial.PolyOverField, []int, error) {
	if len(elems) == 0 {
		return nil, nil, nil, nil
	}
	n := len(elems)
	for i := range elems {
		if elems[i] == nil || elems[i].Rep == nil {
			return nil, nil, nil, fmt.Errorf("nil element at index %d", i)
		}
	}

	ratRows := make([][]*polynomial.RationalFunc, n)
	var denoms []*polynomial.PolyOverField
	for i := 0; i < n; i++ {
		row := getCoeffVector(elems[i], n)
		ratRows[i] = row
		for _, rat := range row {
			if rat == nil || rat.Den == nil || rat.Den.IsOne() {
				continue
			}
			d, err := polyMVToPolyOverField(rat.Den, baseVar)
			if err != nil || d == nil || d.IsZero() {
				continue
			}
			denoms = append(denoms, d)
		}
	}

	commonDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	if len(denoms) > 0 {
		if lcm, err := polynomial.PolyLCMList(denoms); err == nil && lcm != nil && !lcm.IsZero() {
			commonDen = lcm
		}
	}
	commonDenRat := zPolyToRationalFunc(commonDen)

	M := make([][]*polynomial.PolyOverField, n)
	for i := 0; i < n; i++ {
		M[i] = make([]*polynomial.PolyOverField, n)
		for j := 0; j < n; j++ {
			val := ratRows[i][j]
			if val == nil {
				M[i][j] = polynomial.NewPolyOverFieldZero()
				continue
			}
			cleared := val.Mul(commonDenRat)
			p, err := polyMVToPolyOverField(cleared.Num, baseVar)
			if err != nil || p == nil {
				M[i][j] = polynomial.NewPolyOverFieldZero()
			} else {
				M[i][j] = p
			}
		}
	}

	rowReduced, rowTransform := computeHNFWithTransform(M)
	colReducedT, _ := computeHNFWithTransform(transposePolyMatrix(rowReduced))
	reduced := transposePolyMatrix(colReducedT)

	deltas := extractDiagonalPowers(reduced, baseVar)
	return reduced, rowTransform, deltas, nil
}

func transposePolyMatrix(M [][]*polynomial.PolyOverField) [][]*polynomial.PolyOverField {
	if len(M) == 0 {
		return nil
	}
	rows := len(M)
	cols := len(M[0])
	T := make([][]*polynomial.PolyOverField, cols)
	for i := 0; i < cols; i++ {
		T[i] = make([]*polynomial.PolyOverField, rows)
		for j := 0; j < rows; j++ {
			T[i][j] = M[j][i]
		}
	}
	return T
}

func extractDiagonalPowers(M [][]*polynomial.PolyOverField, baseVar string) []int {
	if len(M) == 0 {
		return nil
	}
	n := len(M)
	if len(M[0]) < n {
		n = len(M[0])
	}
	out := make([]int, n)
	for i := 0; i < n; i++ {
		p := M[i][i]
		delta, ok := monomialPowerInBaseVar(p, baseVar)
		if !ok {
			out[i] = -1
			continue
		}
		out[i] = delta
	}
	return out
}

func monomialPowerInBaseVar(p *polynomial.PolyOverField, baseVar string) (int, bool) {
	if p == nil || p.IsZero() {
		return 0, false
	}
	if p.Var == "" && p.Const != nil {
		q, err := polyMVToPolyOverField(p.Const.Num, baseVar)
		if err == nil && q != nil {
			p = q
		}
	}
	monic, _, err := polynomial.PolyMonic(p)
	if err == nil && monic != nil && !monic.IsZero() {
		p = monic
	}
	if p.Var != baseVar && p.Var != "" {
		return 0, false
	}
	if p.Const != nil && !p.Const.IsZero() {
		if p.Head == nil {
			return 0, true
		}
		return 0, false
	}
	if p.Head == nil || p.Head.Next != nil {
		return 0, false
	}
	if p.Head.Coeff == nil || !p.Head.Coeff.IsOne() {
		return 0, false
	}
	return p.Head.Exp, true
}
