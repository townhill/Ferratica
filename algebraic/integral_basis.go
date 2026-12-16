package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math"
	"math/big"
	"strings"
)

// IntegralBasis represents the integral closure of k[x] in the extension K(x, y).
// It is defined by a basis w_1, ..., w_n such that any integral element
// is a k[x]-linear combination of these basis elements.
type IntegralBasis struct {
	Elements            []*AlgebraicFunction
	Extension           *AlgebraicExtension
	Degree              int
	Discriminant        *polynomial.PolyOverField
	InfinityOrders      []*big.Rat
	InfinityAdjustments []int
}

// maxIntegralBasisModelSize bounds the size of the algebraic-curve model —
// extension degree n times the largest base-variable degree among the minimal
// polynomial's coefficients — for which single-radical algebraic INTEGRATION is
// attempted. Beyond this the end-to-end integrate path effectively hangs — e.g.
// the degree-60 radical (x^4*(1-x)^3)^(1/60) that the radical-compositum
// decomposition reforms from x^(1/15)*(1-x)^(1/20).
//
// HISTORY / why this stays at 32 even though the hang is gone:
//   - 4bd4: fastIntegralBasisSimpleRadical now computes infinity orders in closed
//     form (no per-element Norm resultants), so the integral BASIS for n=60 is ~1s.
//   - jzdf: DetectFunctionAlgebra now decides binomial irreducibility via Capelli
//     (no bivariate Kronecker factorization), removing the function-algebra hang.
//
// With both, end-to-end single-radical integration of high-degree radicands no
// longer HANGS — it is bounded (verified: model up to ~420 returns in ≤~13s, most
// in 1-3s). The bound is therefore no longer hang-prevention; it is a LATENCY
// choice. Above it the integrand is virtually always non-elementary, and declining
// returns that correct verdict instantly versus seconds-to-~13s of exact work for
// the same answer. The residue/log (function-field norm/division) part still has
// ~13s outliers for some structures; until that is sped up (follow-up jzdf-adjacent)
// the guard stays at 32 to keep integration snappy. It is now SAFE to raise (no
// hang risk) if computing — rather than declining — high-degree radicals is wanted.
//
// EXPLICIT COMPLEXITY GUARDRAIL (CLAUDE.md §7; Ferratica-v8p4, plan
// Phase B4-a). When the model exceeds this bound the integrator DECLINES via the
// conservative non-elementary-remainder path in integrateFromPolynomial. This is a
// fail-fast, never a wrong answer: it cannot emit a false elementary primitive (the
// decomposition/verification layers still require an exact certificate). It can, in
// rare cases, report a genuinely-elementary high-degree radical as non-elementary.
// The bound (32) sits above every model the passing test suite exercises (max
// ~12-20, e.g. (1+x^3)^(1/4) => n*d = 12). Degree-2 (sqrt) extensions are exempt:
// they use the efficient fastIntegralBasisQuadraticPure path regardless of radicand
// degree, so the bound only applies to n >= 3.
const maxIntegralBasisModelSize = 32

// integralBasisModelSize returns (n, modelSize): n is the extension degree and
// modelSize = n * (max base-variable degree among the minimal polynomial's
// coefficient numerators and denominators), a cheap proxy for the genus/cost of
// the curve model used by maxIntegralBasisModelSize.
func integralBasisModelSize(ext *AlgebraicExtension) (int, int) {
	if ext == nil || ext.MinimalPoly == nil {
		return 0, 0
	}
	min := ext.MinimalPoly
	n := min.Degree()
	if n <= 0 {
		return n, 0
	}
	coeffDeg := func(rf *polynomial.RationalFunc) int {
		if rf == nil {
			return 0
		}
		d := 0
		if rf.Num != nil {
			if pof, err := polyMVToPolyOverField(rf.Num, ext.BaseVar); err == nil && pof != nil && pof.Degree() > 0 {
				d = pof.Degree()
			}
		}
		if rf.Den != nil {
			if pof, err := polyMVToPolyOverField(rf.Den, ext.BaseVar); err == nil && pof != nil && pof.Degree() > 0 {
				d += pof.Degree()
			}
		}
		return d
	}
	maxDeg := coeffDeg(min.Const)
	for t := min.Head; t != nil; t = t.Next {
		if d := coeffDeg(t.Coeff); d > maxDeg {
			maxDeg = d
		}
	}
	return n, n * maxDeg
}

func integralBasisModelTooLargeError(ext *AlgebraicExtension) error {
	n, model := integralBasisModelSize(ext)
	if n >= 3 && model > maxIntegralBasisModelSize {
		return fmt.Errorf("integral basis model too large (extension degree %d, model size %d > %d): integral basis iteration exceeded tractable bound", n, model, maxIntegralBasisModelSize)
	}
	return nil
}

// ComputeIntegralBasis computes the integral basis for the given extension.
// This follows Trager's algorithm: iteratively enlarge the basis using the
// radical/idealizer loop until the discriminant has no square factors.
func ComputeIntegralBasis(ext *AlgebraicExtension) (*IntegralBasis, error) {
	if _, err := ValidateCurveModel(ext); err != nil {
		return nil, err
	}
	// Complexity guardrail (Ferratica-v8p4): decline intractably large
	// curve models rather than hanging in integral-basis / residue reduction.
	// The error is classified as an integral-basis iteration failure so the
	// integration caller (integrateFromPolynomial) degrades to a conservative
	// non-elementary remainder instead of erroring out. n=2 (sqrt) is exempt.
	if err := integralBasisModelTooLargeError(ext); err != nil {
		return nil, err
	}
	if _, err := ValidateFunctionFieldModel(ext); err != nil {
		return nil, err
	}

	// Non-radical extensions (e.g., y³ + xy + 1 = 0) must use the full Trager
	// algorithm. Check for this first to avoid slow/incorrect fast paths.
	if ext != nil && ext.MinimalPoly != nil && isNonRadicalAlgebraic(ext.MinimalPoly, ext) {
		return computeIntegralBasis(ext, true)
	}

	// Fast path for quadratic extensions y^2 = f(x)
	if fast, ok, err := fastIntegralBasisQuadraticPure(ext); ok {
		return fast, err
	}

	// Fast path for simple radical extensions y^n = f(x) (Trager Section 2.5)
	if fast, ok, err := fastIntegralBasisSimpleRadical(ext); ok {
		return fast, err
	}

	return computeIntegralBasis(ext, true)
}

// ComputeIntegralBasisGeneral computes the integral basis for arbitrary extensions.
// It uses fast paths for quadratic and simple radical extensions, and falls back
// to the full Trager algorithm for non-radical curves (e.g., y³ + xy + 1 = 0).
func ComputeIntegralBasisGeneral(ext *AlgebraicExtension) (*IntegralBasis, error) {
	if _, err := ValidateCurveModel(ext); err != nil {
		return nil, err
	}
	// Use the same complexity bound as ComputeIntegralBasis. Several callers
	// reach the general entry point directly (function-algebra and Riemann-Roch
	// helpers), and they must not bypass the single-radical never-hang guard.
	if err := integralBasisModelTooLargeError(ext); err != nil {
		return nil, err
	}
	if _, err := ValidateFunctionFieldModel(ext); err != nil {
		return nil, err
	}

	// Non-radical extensions must use the full Trager algorithm
	if ext != nil && ext.MinimalPoly != nil && isNonRadicalAlgebraic(ext.MinimalPoly, ext) {
		return computeIntegralBasis(ext, true)
	}

	// Fast path for simple radicals y^n = f(x)
	if ext != nil && ext.MinimalPoly != nil && ext.MinimalPoly.Degree() > 2 {
		if fast, ok, err := fastIntegralBasisSimpleRadical(ext); ok {
			return fast, err
		}
	}
	return computeIntegralBasis(ext, true)
}

// fastIntegralBasisSimpleRadical handles simple radical extensions y^n = f(x)
// where f is a polynomial in x. Uses the formula from Trager Section 2.5:
// basis element i is y^i / d_i where d_i = product of p^{floor(i*v_p(f)/n)} over primes p|f.
func fastIntegralBasisSimpleRadical(ext *AlgebraicExtension) (*IntegralBasis, bool, error) {
	min := ext.MinimalPoly
	if min == nil || min.Var != ext.ExtVar {
		return nil, false, nil
	}

	n := min.Degree()
	if n < 2 {
		return nil, false, nil
	}

	// Check if minimal poly has form y^n + c where c is a polynomial in x
	// (i.e., y^n = -c = f(x))
	if min.Head == nil || min.Head.Exp != n || !min.Head.Coeff.IsOne() {
		return nil, false, nil
	}
	// Check no intermediate terms
	for t := min.Head.Next; t != nil; t = t.Next {
		return nil, false, nil
	}

	if min.Const == nil || min.Const.IsZero() {
		return nil, false, nil
	}

	// f(x) = -constant term of minimal poly (so y^n = f(x))
	fRat := min.Const.Neg()
	if !fRat.Den.IsOne() {
		// f must be a polynomial, not a rational function
		return nil, false, nil
	}
	fPoly := fRat.Num
	// f may carry symbolic parameters (y^2 = (x-a)^2*(x-1)); PolyMV's canonical variable
	// ordering then makes fPoly.Var the PARAMETER, not the base variable. Rejecting on
	// fPoly.Var != ext.BaseVar therefore pushed every parametric radical curve into the
	// general Trager loop. polyMVToPolyOverField below reinterprets a nested polynomial as
	// a univariate in ext.BaseVar, so only reject what it cannot express that way.
	if fPoly.Var != "" && polyMVMentionsVar(fPoly, ext.ExtVar) {
		return nil, false, nil
	}

	// Factor f to get prime powers
	fOverField, err := polyMVToPolyOverField(fPoly, ext.BaseVar)
	if err != nil {
		return nil, false, nil
	}

	// Get squarefree factorization to find prime factors with their multiplicities
	sqfree, err := polynomial.Squarefree(fOverField)
	if err != nil {
		return nil, false, nil
	}

	// Build prime factor list: (prime, exponent) pairs
	type primePower struct {
		prime *polynomial.PolyOverField
		exp   int
	}
	var primes []primePower
	for mult := 1; mult < len(sqfree); mult++ {
		factor := sqfree[mult]
		if factor.Degree() > 0 {
			primes = append(primes, primePower{prime: factor, exp: mult})
		}
	}

	// Compute d_i = product of p^{floor(i*e_p/n)} for each basis element.
	// Retain deg_x(d_i) so the infinity orders can be computed in closed form
	// (see the orders loop below) instead of via n expensive Norm resultants.
	elements := make([]*AlgebraicFunction, n)
	diDegrees := make([]int, n)
	for i := 0; i < n; i++ {
		// Compute d_i
		di := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		for _, pp := range primes {
			exp := (i * pp.exp) / n // floor division
			if exp > 0 {
				pPow := polynomial.PolyPow(pp.prime, exp)
				di = di.Mul(pPow)
			}
		}
		diDegrees[i] = di.Degree()
		if diDegrees[i] < 0 {
			diDegrees[i] = 0
		}

		// Element i is y^i / d_i
		var elem *AlgebraicFunction
		if i == 0 {
			elem = NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
		} else {
			yPow := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), i)
			elem = NewAlgebraicFunction(yPow, ext)
		}

		if di.Degree() > 0 || (di.Const != nil && !di.Const.IsOne()) {
			diRat := zPolyToRationalFunc(di)
			elem = elem.Scale(diRat.Inv())
		}

		elements[i] = elem
	}

	// Compute discriminant (could be approximated, but let's compute properly)
	// For y^n = f, disc = (-1)^{n(n-1)/2} * n^n * f^{n-1} * (leading coeff of f)^{???}
	// For simplicity, compute via trace matrix of the computed basis
	newtonSums, err := NewtonSums(ext.MinimalPoly, 2*n)
	if err != nil {
		return nil, false, fmt.Errorf("Newton sums failed: %w", err)
	}
	traceMat, err := buildTraceMatrix(elements, newtonSums, n)
	if err != nil {
		return nil, false, fmt.Errorf("trace matrix failed: %w", err)
	}
	tracePoly, lcmPoly, err := clearDenominators(traceMat, ext.BaseVar)
	if err != nil {
		return nil, false, fmt.Errorf("clear denominators failed: %w", err)
	}
	detScaled := tracePoly.Determinant()
	lcmRat, err := polynomial.PolyOverFieldToRationalFuncMultivariate(lcmPoly)
	if err != nil {
		return nil, false, err
	}
	if lcmRat == nil {
		lcmRat = polynomial.NewRationalOne()
	}
	lcmPow := powRational(lcmRat, n)
	discRat := detScaled.Div(lcmPow)
	disc, err := rationalDiscToPoly(discRat, ext.BaseVar)
	if err != nil {
		return nil, false, fmt.Errorf("disc conversion failed: %w", err)
	}

	// Compute infinity orders in CLOSED FORM (no per-element Norm resultants).
	//
	// For a simple radical y^n = f, the norm is multiplicative with Norm(y) =
	// (-1)^{n+1} f and Norm(c) = c^n for c in the base field, so
	//   Norm(y^i / d_i) = ±f^i / d_i^n.
	// valuationAtInfinityFromNorm uses RationalFuncValuationAtInfinity =
	// deg(den) - deg(num), and this degree difference is invariant under any gcd
	// cancellation between f^i and d_i^n, hence exactly:
	//   val_i = n*deg(d_i) - i*deg(f),   order_i = val_i / n.
	// This replaces the previous O(n) loop of degree-n Norm/resultant
	// computations (the integral-basis hang on high-degree radicals; v8p4, 4bd4).
	degF := fOverField.Degree()
	if degF < 0 {
		degF = 0
	}
	orders := make([]*big.Rat, n)
	adjustments := make([]int, n)
	for i := 0; i < n; i++ {
		val := n*diDegrees[i] - i*degF
		orders[i] = big.NewRat(int64(val), int64(n))
		adjustments[i] = 0
	}

	return &IntegralBasis{
		Elements:            elements,
		Extension:           ext,
		Degree:              n,
		Discriminant:        disc,
		InfinityOrders:      orders,
		InfinityAdjustments: adjustments,
	}, true, nil
}

// fastIntegralBasisQuadraticPure handles the special case of a monic quadratic
// extension defined by y^2 - f(x) with f in k[x]. For these inputs the generic
// Trager-style algorithm can become very slow because of repeated dense
// polynomial conversions, yet the integral basis is easy to describe: {1,
// y/x^k} where k = floor(deg(f)/2). The discriminant is 4*f, the infinity order
// of 1 is 0, and the infinity order of y/x^k is -(deg(f)-2k)/2.
func fastIntegralBasisQuadraticPure(ext *AlgebraicExtension) (*IntegralBasis, bool, error) {
	min := ext.MinimalPoly
	if min == nil || min.Degree() != 2 || min.Var != ext.ExtVar {
		return nil, false, nil
	}

	// Require a monic leading term y^2 and no other y terms.
	if min.Head == nil || min.Head.Exp != 2 || !min.Head.Coeff.IsOne() || min.Head.Next != nil {
		return nil, false, nil
	}

	if min.Const == nil || !min.Const.Den.IsOne() {
		return nil, false, nil
	}

	// Constant term must be present; allow it to depend on other variables (mixed case).
	f := min.Const.Num
	if f == nil {
		return nil, false, nil
	}

	degF := f.Degree()

	// Check if f is squarefree. If not, this fast path is invalid because
	// y/s is integral for any factor s^2 of f.
	fOverField, err := polyMVToPolyOverField(f, ext.BaseVar)
	if err != nil {
		return nil, false, nil
	}
	sqfree, err := polynomial.Squarefree(fOverField)
	if err != nil {
		return nil, false, nil
	}
	// Squarefree returns [u, s_1, s_2, ...] where u is unit/content.
	// If any s_i with i >= 2 has degree > 0, then f is not squarefree.
	for i := 2; i < len(sqfree); i++ {
		if sqfree[i].Degree() > 0 {
			return nil, false, nil
		}
	}

	// Build basis elements {1, y}.
	// We do NOT scale by x^-k because that would introduce poles at x=0 if f has no factor x^2k.
	// Integral basis must be integral over K[x] (finite primes).
	one := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	yTerm := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1)
	scaledY := NewAlgebraicFunction(yTerm, ext)

	elements := []*AlgebraicFunction{one, scaledY}

	// Discriminant of y^2 - f is 4*f.
	discCoeff := polynomial.NewRationalConst(big.NewRat(4, 1))
	discRat := discCoeff.Mul(min.Const)
	disc := polynomial.NewPolyOverFieldConst(discRat)

	// Infinity orders:
	// ord_inf(1) = 0
	// ord_inf(y) = -deg(f)/2
	orders := []*big.Rat{
		big.NewRat(0, 1),
		big.NewRat(int64(-degF), 2),
	}

	adjustments := []int{0, 0}

	return &IntegralBasis{
		Elements:            elements,
		Extension:           ext,
		Degree:              len(elements),
		Discriminant:        disc,
		InfinityOrders:      orders,
		InfinityAdjustments: adjustments,
	}, true, nil
}

// integralGeneratorScale returns the least d ∈ K[x] (as a RationalFunc with unit
// denominator) for which ŷ = d·y is integral over K[x].
//
// Trager Ch.2, printed p.246 (Trager/images/Chapter 2/page-248.png): the integral-basis
// iteration is given "f(x,y) ... an irreducible separable polynomial of degree n over K[x]",
// made monic by "ŷ = ay where a is the leading coefficient", and starts from
// [1, ŷ, ..., ŷ^(n-1)] BECAUSE ŷ is integral; "each iteration ... will produce a basis for
// a strictly larger integral K[x] module". The iteration only ever enlarges the module, so a
// non-integral start is never repaired. Printed p.245 gives the test: a function is integral
// iff the coefficients of its monic minimal polynomial lie in K[x].
//
// The field builder produces models such as y² = (2x+5)/x for sqrt(2+5/x), whose monic
// minimal polynomial y^n + a_1 y^(n-1) + ... + a_n has a_i ∈ K(x). Then d^i·a_i ∈ K[x] for
// all i is exactly the condition for d·y to be integral, and the least such d has
// v_p(d) = max_i ceil(v_p(den a_i)/i) at every prime p. Per coefficient that exponent is
// read off the squarefree decomposition den a_i = ∏ s_k^k as ∏ s_k^ceil(k/i); d is their lcm.
func integralGeneratorScale(ext *AlgebraicExtension) (*polynomial.RationalFunc, error) {
	one := polynomial.NewRationalOne()
	if ext == nil || ext.MinimalPoly == nil {
		return one, nil
	}
	n := ext.MinimalPoly.Degree()
	lc := ext.MinimalPoly.LeadingCoeff()
	if n < 1 || lc == nil || lc.IsZero() {
		return one, nil
	}
	coeffAt := func(exp int) *polynomial.RationalFunc {
		if exp == 0 {
			return ext.MinimalPoly.Const
		}
		for t := ext.MinimalPoly.Head; t != nil; t = t.Next {
			if t.Exp == exp {
				return t.Coeff
			}
		}
		return nil
	}
	var parts []*polynomial.PolyOverField
	for i := 1; i <= n; i++ {
		c := coeffAt(n - i)
		if c == nil || c.IsZero() {
			continue
		}
		ai := c.Div(lc)
		num, err := polyMVToPolyOverField(ai.Num, ext.BaseVar)
		if err != nil {
			return nil, err
		}
		den, err := polyMVToPolyOverField(ai.Den, ext.BaseVar)
		if err != nil {
			return nil, err
		}
		if den.Degree() <= 0 {
			continue
		}
		if g, gerr := polynomial.PolyGCD(num, den); gerr == nil && g != nil && g.Degree() > 0 {
			if q, rem, derr := polynomial.PolyDivide(den, g); derr == nil && rem.IsZero() {
				den = q
			}
		}
		if den.Degree() <= 0 {
			continue
		}
		sq, err := polynomial.Squarefree(den)
		if err != nil {
			return nil, err
		}
		di := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		for k := 1; k < len(sq); k++ {
			if sq[k] == nil || sq[k].Degree() <= 0 {
				continue
			}
			e := (k + i - 1) / i // ceil(k/i)
			di = di.Mul(polynomial.PolyPow(sq[k], e))
		}
		if di.Degree() > 0 {
			parts = append(parts, di)
		}
	}
	if len(parts) == 0 {
		return one, nil
	}
	d, err := polynomial.PolyLCMList(parts)
	if err != nil {
		return nil, err
	}
	dRat, err := polynomial.PolyOverFieldToRationalFuncMultivariate(d)
	if err != nil {
		return nil, err
	}
	if dRat == nil || dRat.IsZero() {
		return one, nil
	}
	return dRat, nil
}

// integralGeneratorModel returns the model of the same function field generated by
// ŷ = d·y, d = integralGeneratorScale(ext): its minimal polynomial
// ŷ^n + d·a_1·ŷ^(n-1) + ... + d^n·a_n is monic with coefficients in K[x] (Trager Ch.2, printed
// p.246). invScale = 1/d maps an element written in y to the same element written in ŷ
// (y = invScale·ŷ, apply with scalePolyVar). changed is false when y is already integral.
func integralGeneratorModel(ext *AlgebraicExtension) (*AlgebraicExtension, *polynomial.RationalFunc, bool, error) {
	if ext == nil || ext.MinimalPoly == nil {
		return ext, nil, false, nil
	}
	d, err := integralGeneratorScale(ext)
	if err != nil {
		return nil, nil, false, err
	}
	if d == nil || d.IsOne() || !polyMVContainsVar(d.Num, ext.BaseVar) {
		return ext, nil, false, nil
	}
	n := ext.MinimalPoly.Degree()
	lc := ext.MinimalPoly.LeadingCoeff()
	coeffAt := func(exp int) *polynomial.RationalFunc {
		if exp == 0 {
			return ext.MinimalPoly.Const
		}
		for t := ext.MinimalPoly.Head; t != nil; t = t.Next {
			if t.Exp == exp {
				return t.Coeff
			}
		}
		return nil
	}
	minPoly := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), n)
	dPow := polynomial.NewRationalOne()
	for i := 1; i <= n; i++ {
		dPow = dPow.Mul(d)
		c := coeffAt(n - i)
		if c == nil || c.IsZero() {
			continue
		}
		coeff := c.Div(lc).Mul(dPow)
		if reduced, ok := cancelCoordinateInBaseRing(coeff, ext.BaseVar); ok {
			coeff = reduced
		}
		if n-i == 0 {
			minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(coeff))
		} else {
			minPoly = minPoly.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, coeff, n-i))
		}
	}
	return NewAlgebraicExtension(minPoly, ext.BaseVar, ext.ExtVar), d.Inv(), true, nil
}

func computeIntegralBasis(ext *AlgebraicExtension, allowReciprocal bool) (*IntegralBasis, error) {
	n := ext.MinimalPoly.Degree()
	// First approximation [1, ŷ, ..., ŷ^(n-1)] with ŷ = d·y integral (Trager Ch.2 p.246).
	// d = 1 whenever the model already has polynomial coefficients.
	d, err := integralGeneratorScale(ext)
	if err != nil {
		return nil, err
	}
	elements := make([]*AlgebraicFunction, n)
	dPow := polynomial.NewRationalOne()
	for i := 0; i < n; i++ {
		term := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, dPow, i)
		elements[i] = NewAlgebraicFunction(term, ext)
		dPow = dPow.Mul(d)
	}

	// Trager's radical/idealizer loop (Ch.2, printed pp.247-252; see
	// integral_basis_idealizer.go): the next order is the IDEALIZER of the trace radical, not
	// the span of the kernel vectors u with u/p individually integral (Ferratica-wr1r).
	currentBasis, finalDisc, err := computeIntegralClosureTrager(ext, elements, false)
	if err != nil {
		return nil, err
	}

	normalized, orders, adjustments, err := NormalizeIntegralBasisAtInfinity(ext, currentBasis, allowReciprocal)
	if err != nil {
		return nil, err
	}

	return &IntegralBasis{
		Elements:            normalized,
		Extension:           ext,
		Degree:              len(normalized),
		Discriminant:        finalDisc,
		InfinityOrders:      orders,
		InfinityAdjustments: adjustments,
	}, nil
}

// elementIsIntegralByPowerTraces decides whether g is integral over K[x]. Trager Ch.2
// (printed p.245): g is integral iff the coefficients of its characteristic polynomial lie in
// K[x]. In characteristic 0 those coefficients are polynomials iff the power sums
// Tr(g^k), k = 1..n, are (Newton's identities, dividing only by the integers 1..n), so the
// test needs nothing but the traces already used for the trace matrix.
func elementIsIntegralByPowerTraces(g *AlgebraicFunction, newtonSums []*polynomial.RationalFunc, n int, baseVar string) (bool, error) {
	if g == nil || g.Rep == nil || g.Rep.IsZero() {
		return true, nil
	}
	pow := g
	for k := 1; k <= n; k++ {
		if k > 1 {
			pow = pow.Mul(g)
		}
		tr, err := traceWithSums(pow, newtonSums, n)
		if err != nil {
			return false, err
		}
		if tr == nil || tr.IsZero() {
			continue
		}
		den, err := polyMVToPolyOverField(tr.Den, baseVar)
		if err != nil {
			return false, err
		}
		if den.Degree() > 0 {
			num, err := polyMVToPolyOverField(tr.Num, baseVar)
			if err != nil {
				return false, err
			}
			if _, rem, derr := polynomial.PolyDivide(num, den); derr != nil || !rem.IsZero() {
				return false, nil
			}
		}
	}
	return true, nil
}

// elementIsIntegralAtPrimeByPowerTraces is the local form of elementIsIntegralByPowerTraces:
// g is integral over the local ring at the prime p iff no power sum Tr(g^k), k = 1..n, has p
// in its reduced denominator.
func elementIsIntegralAtPrimeByPowerTraces(g *AlgebraicFunction, newtonSums []*polynomial.RationalFunc, n int, baseVar string, p *polynomial.PolyOverField) (bool, error) {
	if g == nil || g.Rep == nil || g.Rep.IsZero() {
		return true, nil
	}
	pow := g
	for k := 1; k <= n; k++ {
		if k > 1 {
			pow = pow.Mul(g)
		}
		tr, err := traceWithSums(pow, newtonSums, n)
		if err != nil {
			return false, err
		}
		if tr == nil || tr.IsZero() {
			continue
		}
		num, err := polyMVToPolyOverField(tr.Num, baseVar)
		if err != nil {
			return false, err
		}
		den, err := polyMVToPolyOverField(tr.Den, baseVar)
		if err != nil {
			return false, err
		}
		if den.Degree() <= 0 {
			continue
		}
		if cancel, gerr := polynomial.PolyGCD(num, den); gerr == nil && cancel != nil && cancel.Degree() > 0 {
			if q, rem, derr := polynomial.PolyDivide(den, cancel); derr == nil && rem.IsZero() {
				den = q
			}
		}
		if den.Degree() <= 0 {
			continue
		}
		common, err := polynomial.PolyGCD(den, p)
		if err != nil {
			return false, err
		}
		if common != nil && common.Degree() > 0 {
			return false, nil
		}
	}
	return true, nil
}

func integralBasisSignature(basis []*AlgebraicFunction) string {
	if len(basis) == 0 {
		return "<empty>"
	}
	var b strings.Builder
	for i, e := range basis {
		if i > 0 {
			b.WriteString("||")
		}
		if e == nil || e.Rep == nil {
			b.WriteString("<nil>")
			continue
		}
		b.WriteString(e.Rep.String())
	}
	return b.String()
}

func squareFactorMeasure(sqFactors []*polynomial.PolyOverField) int {
	measure := 0
	for i := 2; i < len(sqFactors); i++ {
		f := sqFactors[i]
		if f == nil || f.IsZero() {
			continue
		}
		d := f.Degree()
		if d > 0 {
			measure += (i - 1) * d
		}
	}
	return measure
}

// Helper to compute trace using precomputed sums
func traceWithSums(g *AlgebraicFunction, sums []*polynomial.RationalFunc, n int) (*polynomial.RationalFunc, error) {
	trace := polynomial.NewRationalZero()
	if g.Rep.Const != nil {
		nRat := polynomial.NewRationalConst(big.NewRat(int64(n), 1))
		term := g.Rep.Const.Mul(nRat)
		trace = trace.Add(term)
	}
	for t := g.Rep.Head; t != nil; t = t.Next {
		if t.Exp >= len(sums) {
			return nil, fmt.Errorf("traceWithSums: exponent %d out of range", t.Exp)
		}
		term := t.Coeff.Mul(sums[t.Exp])
		trace = trace.Add(term)
	}
	return trace, nil
}

// Scale multiplies an algebraic function by a scalar (RationalFunc)
func (f *AlgebraicFunction) Scale(s *polynomial.RationalFunc) *AlgebraicFunction {
	if f.Rep.IsZero() || s.IsZero() {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	}
	newRep := f.Rep.Mul(polynomial.NewPolyOverFieldConst(s))
	return NewAlgebraicFunction(newRep, f.Extension)
}

func buildTraceMatrix(basis []*AlgebraicFunction, sums []*polynomial.RationalFunc, n int) (*Matrix, error) {
	mat := NewMatrix(n, n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			prod := basis[i].Mul(basis[j])
			tr, err := traceWithSums(prod, sums, n)
			if err != nil {
				return nil, err
			}
			mat.Set(i, j, tr)
		}
	}
	return mat, nil
}

// clearDenominators multiplies all entries of mat by a common denominator so
// that every entry is in k[x] (denominator 1). It returns the scaled matrix and
// the common denominator used.
func clearDenominators(mat *Matrix, baseVar string) (*Matrix, *polynomial.PolyOverField, error) {
	rows, cols := mat.Rows, mat.Cols
	var denoms []*polynomial.PolyOverField
	for i := 0; i < rows; i++ {
		for j := 0; j < cols; j++ {
			r := mat.Get(i, j)
			if !r.Den.IsOne() {
				d, err := polyMVToPolyOverField(r.Den, baseVar)
				if err != nil {
					return nil, nil, err
				}
				denoms = append(denoms, d)
			}
		}
	}
	lcm, _ := polynomial.PolyLCMList(denoms)
	if lcm == nil {
		lcm = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	lcmRat, err := polynomial.PolyOverFieldToRationalFuncMultivariate(lcm)
	if err != nil {
		return nil, nil, err
	}
	if lcmRat == nil {
		lcmRat = polynomial.NewRationalOne()
	}
	res := NewMatrix(rows, cols)
	for i := 0; i < rows; i++ {
		for j := 0; j < cols; j++ {
			res.Set(i, j, mat.Get(i, j).Mul(lcmRat))
		}
	}
	return res, lcm, nil
}

func powRational(r *polynomial.RationalFunc, exp int) *polynomial.RationalFunc {
	res := polynomial.NewRationalOne()
	for i := 0; i < exp; i++ {
		res = res.Mul(r)
	}
	return res
}

// NormalizeIntegralBasisAtInfinity inspects each basis element, estimates its
// order at infinity via the norm, and rescales by an appropriate power of the
// base variable whenever that order is integral. The routine returns the
// normalized basis, the detected orders (as rationals), and the adjustment
// exponents that were applied. If fractional orders remain and allowReciprocal
// is true, a reciprocal change of variables is applied to finish the
// normalization as described in Trager §2.3.
func NormalizeIntegralBasisAtInfinity(ext *AlgebraicExtension, basis []*AlgebraicFunction, allowReciprocal bool) ([]*AlgebraicFunction, []*big.Rat, []int, error) {
	if len(basis) == 0 {
		return nil, nil, nil, nil
	}
	deg := ext.MinimalPoly.Degree()
	if deg <= 0 {
		return nil, nil, nil, fmt.Errorf("extension degree must be positive")
	}

	normalized := make([]*AlgebraicFunction, len(basis))
	orders := make([]*big.Rat, len(basis))
	adjustments := make([]int, len(basis))

	hasFractional := false

	for i, elem := range basis {
		val, err := valuationAtInfinityFromNorm(elem)
		if err != nil {
			return nil, nil, nil, fmt.Errorf("failed to compute infinity order for basis element %d: %w", i, err)
		}

		order := big.NewRat(int64(val), int64(deg))
		orders[i] = order
		// The GLOBAL basis element is kept as is. Trager §2.3 (printed pp.253-254,
		// Trager/images/Chapter 2/page-255.png and page-256.png) makes a basis normal at
		// infinity "without disturbing its basis properties everywhere else": the scalings
		// r_i = x^(-k(w_i)) only certify that r_i·w_i is a LOCAL integral basis at infinity,
		// and the one permitted change to the basis is w_i0 -> sum c_i x^(k(w_i0)-k(w_i)) w_i,
		// which is unimodular over K[x]. Replacing w_i by x^m·w_i instead changes the K[x]
		// module: for y² = (2x+5)/x it turned the integral element x·y into x²·y, so the
		// "basis" no longer spanned the integral closure, Hermite reduction left non-simple
		// poles, and the residue polynomial vanished identically (false "Non-elementary"
		// for ∫(2+5/x)^(-5/2) dx). InfinityOrders[i] is therefore the order of Elements[i],
		// as quickInfinityOrders and secondKindInfinityPoleOrders already assume.
		normalized[i] = elem
		adjustments[i] = 0

		if !order.IsInt() {
			hasFractional = true
		}
	}

	if hasFractional {
		if allowReciprocal {
			// Use the proper Trager §2.3 algorithm: compute a local integral
			// basis at infinity and use it to normalize the global basis.
			return normalizeViaLocalBasis(ext, basis)
		}
		return nil, nil, nil, fmt.Errorf("unable to normalize basis at infinity: fractional orders remain")
	}

	return normalized, orders, adjustments, nil
}

// normalizeViaLocalBasis uses Trager's §2.3 algorithm to normalize a global
// integral basis at infinity using a local integral basis at infinity.
func normalizeViaLocalBasis(ext *AlgebraicExtension, globalBasis []*AlgebraicFunction) ([]*AlgebraicFunction, []*big.Rat, []int, error) {
	// 1. Compute local integral basis at infinity via reciprocal trick
	localInf, err := localIntegralBasisAtInfinity(ext)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("failed to compute local basis at infinity: %w", err)
	}

	// 2. Normalize global basis at infinity using §2.3 algorithm. The GLOBAL basis is kept:
	// this is the integral basis every caller of ComputeIntegralBasis works with, and the
	// local scalings r_i would put finite poles into it (for y² = 1/x³ the start ŷ = x²·y
	// came back as x·y, whose square 1/x is not integral).
	normalElems, _, err := normalizeGlobalBasisAtInfinity(ext, localInf, globalBasis)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("NormalizeBasisAtInfinityWithLocal failed: %w", err)
	}

	// 3. Compute orders and adjustments for the normalized basis
	return quickInfinityOrders(ext, normalElems)
}

func valuationAtInfinityFromNorm(f *AlgebraicFunction) (int, error) {
	norm, err := f.Norm()
	if err != nil {
		return 0, fmt.Errorf("norm computation failed: %w", err)
	}
	if norm.IsZero() {
		return math.MinInt, fmt.Errorf("norm is zero for non-zero element")
	}

	baseVar := f.Extension.BaseVar
	num, err := polyMVToPolyOverField(norm.Num, baseVar)
	if err != nil {
		return 0, err
	}
	den, err := polyMVToPolyOverField(norm.Den, baseVar)
	if err != nil {
		return 0, err
	}

	val := polynomial.RationalFuncValuationAtInfinity(num, den)
	if val == math.MinInt {
		return 0, fmt.Errorf("valuation at infinity undefined (denominator zero)")
	}
	return val, nil
}

func baseVarPowerRational(varName string, exp int) *polynomial.RationalFunc {
	if exp == 0 {
		return polynomial.NewRationalOne()
	}
	absExp := exp
	if absExp < 0 {
		absExp = -absExp
	}

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	pow := one
	if absExp > 0 {
		base := polynomial.NewPolyVar(varName)
		pow = base
		for i := 1; i < absExp; i++ {
			pow = pow.Mul(base)
		}
	}

	if exp > 0 {
		return polynomial.NewRationalFunc(pow, one)
	}
	return polynomial.NewRationalFunc(one, pow)
}

// IsIntegral reports whether g belongs to the integral closure captured by the
// given basis. The element is integral iff its coordinates in the (normalized)
// integral basis have polynomial coefficients, i.e. denominators equal to 1.
func IsIntegral(basis *IntegralBasis, g *AlgebraicFunction) (bool, error) {
	if basis == nil {
		return false, fmt.Errorf("nil integral basis")
	}
	coords, err := getCoordinates(g, basis, nil)
	if err != nil {
		return false, err
	}
	// Membership in the K[x]-span: a coordinate denominator free of x (a number, or a
	// parameter of K = Q(params)) is a unit of K[x]. Bases from the idealizer routinely
	// carry such constants (3*x^3*y^2 for y^3 = 1/x^4).
	for _, c := range coords {
		if c == nil || c.IsZero() {
			continue
		}
		c = c.Simplify()
		if !c.Den.IsOne() && polyMVContainsVar(c.Den, basis.Extension.BaseVar) {
			return false, nil
		}
	}
	return true, nil
}

func reciprocalExtension(ext *AlgebraicExtension) (*AlgebraicExtension, error) {
	recVar := ext.BaseVar + "_inv"
	newPoly, err := substitutePolyOverFieldReciprocal(ext.MinimalPoly, ext.BaseVar, recVar)
	if err != nil {
		return nil, err
	}
	cleared, err := clearPolyOverFieldDenominators(newPoly, recVar)
	if err != nil {
		return nil, err
	}
	return NewAlgebraicExtension(cleared, recVar, ext.ExtVar), nil
}

func substitutePolyOverFieldReciprocal(p *polynomial.PolyOverField, fromVar, toVar string) (*polynomial.PolyOverField, error) {
	if p == nil {
		return nil, fmt.Errorf("nil polynomial")
	}

	result := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		coeff, err := substituteRationalFuncReciprocal(p.Const, fromVar, toVar)
		if err != nil {
			return nil, err
		}
		result = result.Add(polynomial.NewPolyOverFieldConst(coeff))
	}

	for term := p.Head; term != nil; term = term.Next {
		coeff, err := substituteRationalFuncReciprocal(term.Coeff, fromVar, toVar)
		if err != nil {
			return nil, err
		}
		mon := polynomial.NewPolyOverFieldMonomial(p.Var, coeff, term.Exp)
		if result.IsZero() {
			result = mon
		} else {
			result = result.Add(mon)
		}
	}
	return result, nil
}

// polyOverFieldCoefficientDenominatorLCM returns the LCM of the coefficient denominators of p,
// i.e. the smallest polynomial that clears p when multiplied through. nil means p is already
// denominator-free.
//
// Exposed separately from clearPolyOverFieldDenominators so a caller building a FAMILY of
// polynomials can clear every member by the SAME factor. Clearing each member with its own LCM
// scales them differently, which silently corrupts any computation that compares or interpolates
// across the family (see computeResiduePolynomialAtInfinity).
func polyOverFieldCoefficientDenominatorLCM(p *polynomial.PolyOverField, baseVar string) (*polynomial.PolyOverField, error) {
	if p == nil {
		return nil, nil
	}
	var dens []*polynomial.PolyOverField
	if p.Const != nil && !p.Const.IsZero() && !p.Const.Den.IsOne() {
		denPoly, err := polyMVToPolyOverField(p.Const.Den, baseVar)
		if err != nil {
			return nil, err
		}
		dens = append(dens, denPoly)
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff.Den.IsOne() {
			continue
		}
		denPoly, err := polyMVToPolyOverField(term.Coeff.Den, baseVar)
		if err != nil {
			return nil, err
		}
		dens = append(dens, denPoly)
	}
	lcm, _ := polynomial.PolyLCMList(dens)
	return lcm, nil
}

// scalePolyOverFieldCoefficients multiplies every coefficient of p by s.
func scalePolyOverFieldCoefficients(p *polynomial.PolyOverField, s *polynomial.RationalFunc) *polynomial.PolyOverField {
	if p == nil || s == nil {
		return p
	}
	result := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		result = result.Add(polynomial.NewPolyOverFieldConst(p.Const.Mul(s)))
	}
	for term := p.Head; term != nil; term = term.Next {
		mon := polynomial.NewPolyOverFieldMonomial(p.Var, term.Coeff.Mul(s), term.Exp)
		if result.IsZero() {
			result = mon
		} else {
			result = result.Add(mon)
		}
	}
	return result
}

func clearPolyOverFieldDenominators(p *polynomial.PolyOverField, baseVar string) (*polynomial.PolyOverField, error) {
	lcm, err := polyOverFieldCoefficientDenominatorLCM(p, baseVar)
	if err != nil {
		return nil, err
	}
	if lcm == nil {
		return p, nil
	}
	lcmRat, err := polynomial.PolyOverFieldToRationalFuncMultivariate(lcm)
	if err != nil {
		return nil, err
	}
	if lcmRat == nil {
		lcmRat = polynomial.NewRationalOne()
	}
	return scalePolyOverFieldCoefficients(p, lcmRat), nil
}

func substituteFunctionReciprocal(f *AlgebraicFunction, fromVar, toVar string, target *AlgebraicExtension) (*AlgebraicFunction, error) {
	if f == nil {
		return nil, fmt.Errorf("nil algebraic function")
	}

	rep := polynomial.NewPolyOverFieldZero()
	if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
		coeff, err := substituteRationalFuncReciprocal(f.Rep.Const, fromVar, toVar)
		if err != nil {
			return nil, err
		}
		rep = rep.Add(polynomial.NewPolyOverFieldConst(coeff))
	}

	for term := f.Rep.Head; term != nil; term = term.Next {
		coeff, err := substituteRationalFuncReciprocal(term.Coeff, fromVar, toVar)
		if err != nil {
			return nil, err
		}
		mon := polynomial.NewPolyOverFieldMonomial(target.ExtVar, coeff, term.Exp)
		if rep.IsZero() {
			rep = mon
		} else {
			rep = rep.Add(mon)
		}
	}

	return NewAlgebraicFunction(rep, target), nil
}

func substituteRationalFuncReciprocal(r *polynomial.RationalFunc, fromVar, toVar string) (*polynomial.RationalFunc, error) {
	if r == nil || r.IsZero() {
		return polynomial.NewRationalZero(), nil
	}

	num, numShift, err := substitutePolyMVReciprocal(r.Num, fromVar, toVar)
	if err != nil {
		return nil, err
	}
	den, denShift, err := substitutePolyMVReciprocal(r.Den, fromVar, toVar)
	if err != nil {
		return nil, err
	}

	shift := denShift - numShift
	if shift > 0 {
		factor := polyMVVarPower(toVar, shift)
		num = num.Mul(factor)
	} else if shift < 0 {
		factor := polyMVVarPower(toVar, -shift)
		den = den.Mul(factor)
	}

	return polynomial.NewRationalFunc(num, den), nil
}

// substitutePolyMVReciprocal returns (t^d * p|_{fromVar -> 1/t}, d) where t is toVar
// and d = deg_{fromVar}(p).
//
// PolyMV is a RECURSIVE sparse representation whose main variable p.Var is chosen by
// the canonical variable ordering, not by the caller. For any polynomial carrying a
// symbolic parameter (e.g. x-a, whose main variable is "a"), fromVar is buried in the
// coefficients. Descending only when p.Var == fromVar therefore skipped the substitution
// entirely and returned p unchanged with shift 0 -- a SILENT wrong answer that corrupted
// every consumer of the reciprocal model (integral basis normalization at infinity,
// places, Puiseux certificates, log-part) on parametric curves. Recurse instead.
func substitutePolyMVReciprocal(p *polynomial.PolyMV, fromVar, toVar string) (*polynomial.PolyMV, int, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyZero(), 0, nil
	}
	if fromVar == toVar || p.Var == "" {
		// A constant in fromVar: t^0 * p = p.
		return p, 0, nil
	}

	if p.Var != fromVar {
		// fromVar, if present at all, lives inside the coefficients of p.Var. Reciprocate
		// each coefficient, then re-balance every term to the common power d = deg_fromVar(p):
		//   t^d * p(1/t) = sum_i t^{d-d_i} * (t^{d_i} c_i(1/t)) * Var^{e_i} + Const * t^d.
		type recTerm struct {
			poly *polynomial.PolyMV
			deg  int
			exp  int
		}
		var terms []recTerm
		deg := 0
		for term := p.Head; term != nil; term = term.Next {
			sub, d, err := substitutePolyMVReciprocal(term.Coeff, fromVar, toVar)
			if err != nil {
				return nil, 0, err
			}
			terms = append(terms, recTerm{poly: sub, deg: d, exp: term.Exp})
			if d > deg {
				deg = d
			}
		}
		// The rational constant term contributes degree 0 in fromVar.

		result := polynomial.NewPolyZero()
		for _, rt := range terms {
			mon := rt.poly
			if pad := deg - rt.deg; pad > 0 {
				mon = mon.Mul(polyMVVarPower(toVar, pad))
			}
			if rt.exp > 0 {
				mon = mon.Mul(polyMVVarPower(p.Var, rt.exp))
			}
			result = result.Add(mon)
		}
		if p.Const != nil {
			constTerm := polynomial.NewPolyConst(p.Const)
			if deg > 0 {
				constTerm = constTerm.Mul(polyMVVarPower(toVar, deg))
			}
			result = result.Add(constTerm)
		}
		return result, deg, nil
	}

	deg := 0
	if p.Head != nil {
		deg = p.Head.Exp
	}

	result := polynomial.NewPolyZero()

	for term := p.Head; term != nil; term = term.Next {
		newExp := deg - term.Exp
		if newExp < 0 {
			return nil, 0, fmt.Errorf("negative exponent encountered during reciprocal substitution")
		}
		mon := term.Coeff
		if newExp > 0 {
			pow := polyMVVarPower(toVar, newExp)
			mon = mon.Mul(pow)
		}
		result = result.Add(mon)
	}

	if p.Const != nil {
		constTerm := polynomial.NewPolyConst(p.Const)
		if deg > 0 {
			pow := polyMVVarPower(toVar, deg)
			constTerm = constTerm.Mul(pow)
		}
		result = result.Add(constTerm)
	}

	return result, deg, nil
}

func polyMVVarPower(varName string, exp int) *polynomial.PolyMV {
	if exp == 0 {
		return polynomial.NewPolyConst(big.NewRat(1, 1))
	}
	if exp < 0 {
		panic("polyMVVarPower: negative exponent")
	}
	base := polynomial.NewPolyVar(varName)
	res := base
	for i := 1; i < exp; i++ {
		res = res.Mul(base)
	}
	return res
}

func rationalDiscToPoly(r *polynomial.RationalFunc, baseVar string) (*polynomial.PolyOverField, error) {
	num, err := polyMVToPolyOverField(r.Num, baseVar)
	if err != nil {
		return nil, err
	}
	if r.Den.IsOne() {
		return num, nil
	}
	den, err := polyMVToPolyOverField(r.Den, baseVar)
	if err != nil {
		return nil, err
	}
	if !den.IsZero() {
		if g, err := polynomial.PolyGCD(num, den); err == nil {
			if !g.IsZero() && !(g.Degree() == 0 && isPolyOverFieldConstOne(g)) {
				if q, _, err := polynomial.PolyDivide(num, g); err == nil {
					num = q
				}
				if q, _, err := polynomial.PolyDivide(den, g); err == nil {
					den = q
				}
			}
		}
	}
	return num.Mul(den), nil
}

func isPolyOverFieldConstOne(p *polynomial.PolyOverField) bool {
	if p == nil || p.Head != nil || p.Const == nil {
		return false
	}
	return p.Const.Num.IsOne() && p.Const.Den.IsOne()
}

// polyMVMentionsVar reports whether varName occurs anywhere in p, including nested inside
// coefficients. PolyMV chooses its own main variable, so p.Var alone never answers this.
func polyMVMentionsVar(p *polynomial.PolyMV, varName string) bool {
	if p == nil || p.IsZero() || varName == "" {
		return false
	}
	if p.Var == varName {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if polyMVMentionsVar(t.Coeff, varName) {
			return true
		}
	}
	return false
}
