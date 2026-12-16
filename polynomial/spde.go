package polynomial

import (
	"fmt"
)

// SPDEResult holds the result of the SPDE algorithm.
// For an equation aDq + bq = c with deg(q) ≤ n, any solution q has the form:
// q = α*h + β where h ∈ k[t] with deg(h) ≤ m and Dh + b̄*h = c̄.
type SPDEResult struct {
	BBar        *PolyOverField // b̄ in the reduced equation
	CBar        *PolyOverField // c̄ in the reduced equation
	M           int            // degree bound for h (ignored if IsInfinite is true)
	IsInfinite  bool           // true if degree bound is infinite (per Bronstein p.237)
	Alpha       *PolyOverField // multiplier for h
	Beta        *PolyOverField // additive term
	HasSolution bool           // false if "no solution" was determined

	// Certificate says which test of the box (p.203) proved "no solution" (Theorem 6.4.1,
	// p.202); set exactly when HasSolution is false. It is data: the decision is HasSolution.
	Certificate *NoSolutionCertificate
}

// SPDE implements Rothstein's SPDE algorithm from Bronstein page 203.
//
// Given a derivation D on k[t], an integer n, and a, b, c ∈ k[t] with a ≠ 0,
// returns either "no solution" (in which case the equation aDq + bq = c has no
// solution of degree at most n in k[t]), or the tuple (b̄, c̄, m, α, β) such that:
//   - Any solution q ∈ k[t] of aDq + bq = c of degree at most n has the form
//     q = α*h + β where h ∈ k[t], deg(h) ≤ m, and Dh + b̄*h = c̄.
//
// The algorithm reduces the problem to one with a = 1, enabling direct solution
// via the non-cancellation or cancellation algorithms.
func SPDE(a, b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*SPDEResult, error) {
	// NOTE: the wrapper hardcodes a nil field.
	return SPDEWithField(a, b, c, D, fieldVar, n, nil)
}

// SPDEWithField is Rothstein's SPDE reduction over the exact represented coefficient field.
// In particular, its gcd/division/congruence steps apply relative algebraic-constant relations
// after every operation instead of treating their generators as independent parameters.
func SPDEWithField(
	a, b, c *PolyOverField,
	D *DiffOperator,
	fieldVar string,
	n int,
	field *DifferentialField,
) (*SPDEResult, error) {
	return spdeWithFieldWeightBudget(a, b, c, D, fieldVar, n, field, 0)
}

// spdeInputWeightExceeds reports whether the coefficient weight of (a, b, c) is above limit.
func spdeInputWeightExceeds(a, b, c *PolyOverField, limit int) bool {
	total := 0
	for _, p := range []*PolyOverField{a, b, c} {
		total += polyOverFieldCoefficientWeight(p, limit)
		if total > limit {
			return true
		}
	}
	return false
}

// spdeWithFieldWeightBudget is SPDEWithField with a deterministic bound on the size of the
// equations of the recursion: with weightLimit > 0, an equation a*Dq + b*q = c whose coefficients
// together have more than weightLimit terms (polyOverFieldCoefficientWeight) ends the reduction
// with an error wrapping ErrRischDEUndecided and errPolynomialCoefficientWorkBudget. That error is
// "not decided here" and never "no solution". weightLimit <= 0 is the unbounded SPDE of p.203.
func spdeWithFieldWeightBudget(
	a, b, c *PolyOverField,
	D *DiffOperator,
	fieldVar string,
	n int,
	field *DifferentialField,
	weightLimit int,
) (*SPDEResult, error) {
	if weightLimit > 0 && spdeInputWeightExceeds(a, b, c, weightLimit) {
		return nil, fmt.Errorf("%w: SPDE: equation coefficient weight exceeds %d at degree bound %d: %w",
			ErrRischDEUndecided, weightLimit, n, errPolynomialCoefficientWorkBudget)
	}
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)
	var err error
	if field != nil && field.HasAlgebraicConstants() {
		a, err = reducePolyOverFieldForExactArithmetic(a, field)
		if err != nil {
			return nil, err
		}
		b, err = reducePolyOverFieldForExactArithmetic(b, field)
		if err != nil {
			return nil, err
		}
		c, err = reducePolyOverFieldForExactArithmetic(c, field)
		if err != nil {
			return nil, err
		}
	}
	divide := func(dividend, divisor *PolyOverField) (*PolyOverField, *PolyOverField, error) {
		if field != nil && field.HasAlgebraicConstants() {
			return PolyDivideModuloField(dividend, divisor, field)
		}
		return PolyDivide(dividend, divisor)
	}
	reduce := func(p *PolyOverField) (*PolyOverField, error) {
		if field != nil && field.HasAlgebraicConstants() {
			return reducePolyOverFieldForExactArithmetic(p, field)
		}
		return p, nil
	}

	// Base case: n < 0 means no solution of non-negative degree
	if n < 0 {
		if c.IsZero() {
			// c = 0 with n < 0: the zero polynomial is a solution
			return &SPDEResult{
				BBar:        b,
				CBar:        NewPolyOverFieldZero(),
				M:           n,
				Alpha:       NewPolyOverFieldConst(rationalOne),
				Beta:        NewPolyOverFieldZero(),
				HasSolution: true,
			}, nil
		}
		// c ≠ 0 and n < 0: no solution
		return &SPDEResult{HasSolution: false, Certificate: newNoSolution("SPDE (Bronstein p.203)", "Theorem 6.4.1, p.202",
			"the degree bound is n = %d < 0 and c = %s != 0", n, certValue(c))}, nil
	}

	// Check if a is zero
	if a.IsZero() {
		return nil, fmt.Errorf("SPDE: coefficient a must be nonzero")
	}

	// Step 1: g = gcd(a, b)
	var g *PolyOverField
	if field != nil && field.HasAlgebraicConstants() {
		g, err = PolyGCDModuloField(a, b, field)
	} else {
		g, err = PolyGCD(a, b)
	}
	if err != nil {
		return nil, fmt.Errorf("SPDE: error computing gcd: %w", err)
	}

	// Step 2: Check if g divides c
	if !g.IsZero() && g.Degree() > 0 {
		_, rem, err := divide(c, g)
		if err != nil {
			return nil, fmt.Errorf("SPDE: error dividing c by g: %w", err)
		}
		if !rem.IsZero() {
			// g does not divide c, so no solution
			return &SPDEResult{HasSolution: false, Certificate: newNoSolution("SPDE (Bronstein p.203)", "Theorem 6.4.1, p.202",
				"g = gcd(a, b) = %s does not divide c = %s", certValue(g), certValue(c))}, nil
		}
	}

	// Step 3: Reduce a, b, c by g
	if !g.IsZero() && g.Degree() > 0 {
		aNew, _, err := divide(a, g)
		if err != nil {
			return nil, err
		}
		bNew, _, err := divide(b, g)
		if err != nil {
			return nil, err
		}
		cNew, _, err := divide(c, g)
		if err != nil {
			return nil, err
		}
		a, b, c = aNew, bNew, cNew
	}

	// Step 4: If deg(a) = 0, we have a constant a, so the equation becomes
	// Dq + (b/a)q = c/a, which is already in the desired form
	if a.Degree() == 0 {
		// a is a constant
		aConst := a.LeadingCoeff()
		if aConst.IsZero() {
			return nil, fmt.Errorf("SPDE: a became zero after reduction")
		}
		aInv := aConst.Inv()
		if field != nil && field.HasAlgebraicConstants() {
			aInv, err = CanonicalizeRationalFuncInConstantField(aInv, field)
			if err != nil {
				return nil, err
			}
		}
		aInvPoly := NewPolyOverFieldConst(aInv)

		bBar := b.Mul(aInvPoly)
		cBar := c.Mul(aInvPoly)
		bBar, err = reduce(bBar)
		if err != nil {
			return nil, err
		}
		cBar, err = reduce(cBar)
		if err != nil {
			return nil, err
		}

		// Per Bronstein p.237: When deg(a)=0 and δ>0, the degree bound is infinite.
		// δ = deg(Dt) - 1 for the monomial type.
		// For hyperexponential (Dt = η·t), δ = 1.
		// For primitive (Dt = η ∈ k), δ = 0 or -∞.
		// For hypertangent (Dt = η·(t²+1)), δ = 2.
		isInfinite := false
		info, err := AnalyzeMonomial(D, fieldVar)
		if err == nil && info.Delta > 0 {
			isInfinite = true
		}

		return &SPDEResult{
			BBar:        bBar,
			CBar:        cBar,
			M:           n,
			IsInfinite:  isInfinite,
			Alpha:       NewPolyOverFieldConst(rationalOne),
			Beta:        NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	// Step 5: Extended Euclidean algorithm
	// Find r, z such that b*r + a*z = c with deg(r) < deg(a)
	// gcd(a, b) = 1 here, so b*r + a*z = c always has a solution; a failure is internal and
	// proves nothing about the equation (CLAUDE.md: declining is not a proof).
	r, z, err := ExtendedEuclideanWithField(b, a, c, field)
	if err != nil {
		return nil, fmt.Errorf("%w: SPDE: ExtendedEuclidean(b, a, c) failed: %v", ErrRischDEUndecided, err)
	}

	// Step 6: Compute Da (derivative of a)
	Da, err := D.DerivPolyOverField(a)
	if err != nil {
		return nil, fmt.Errorf("SPDE: error computing Da: %w", err)
	}

	// Step 7: Compute Dr (derivative of r)
	Dr, err := D.DerivPolyOverField(r)
	if err != nil {
		return nil, fmt.Errorf("SPDE: error computing Dr: %w", err)
	}

	// Step 8: Recursive call with reduced parameters
	// New equation: a*Dh + (b + Da)*h = z - Dr
	// with degree bound n - deg(a)
	bPlusDa := b.Add(Da)
	zMinusDr := z.Sub(Dr)
	bPlusDa, err = reduce(bPlusDa)
	if err != nil {
		return nil, err
	}
	zMinusDr, err = reduce(zMinusDr)
	if err != nil {
		return nil, err
	}
	newN := n - a.Degree()

	u, err := spdeWithFieldWeightBudget(a, bPlusDa, zMinusDr, D, fieldVar, newN, field, weightLimit)
	if err != nil {
		return nil, err
	}

	if !u.HasSolution {
		return &SPDEResult{HasSolution: false, Certificate: u.Certificate}, nil
	}

	// Step 9: Construct the result
	// q = α*h + β where the new α = a * u.Alpha and β = a * u.Beta + r
	newAlpha := a.Mul(u.Alpha)
	newBeta := a.Mul(u.Beta).Add(r)
	newAlpha, err = reduce(newAlpha)
	if err != nil {
		return nil, err
	}
	newBeta, err = reduce(newBeta)
	if err != nil {
		return nil, err
	}

	return &SPDEResult{
		BBar:        u.BBar,
		CBar:        u.CBar,
		M:           u.M,
		Alpha:       newAlpha,
		Beta:        newBeta,
		HasSolution: true,
	}, nil
}

// SPDENoCancel solves Dq + b*q = c directly when the non-cancellation case applies.
// This is used after SPDE has reduced the equation to a = 1.
// Returns the solution q if it exists, or nil if no solution.
func SPDENoCancel(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyOverField, error) {
	return SPDENoCancelWithField(b, c, D, fieldVar, n, nil)
}

// SPDENoCancelWithField is the field-aware variant of SPDENoCancel.
func SPDENoCancelWithField(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	// Special case: b = 0 means Dq = c, which is a pure integration problem
	if b.IsZero() {
		if c.IsZero() {
			return NewPolyOverFieldZero(), nil
		}
		// Integrate c to get q
		integral, err := integratePolynomialDE(c, D, fieldVar)
		if err != nil {
			return nil, fmt.Errorf("SPDENoCancel: integration (b=0 case) failed: %w", err)
		}
		return integral, nil
	}

	// PolyRischDENoCancelWithField selects NoCancel1, NoCancel2 or NoCancel3 (Lemma 6.5.1) and
	// finishes their continuation tuples: NoCancel2's (h, b0, c0) by the Risch DE in k (p.209),
	// NoCancel3's (h, m, c̄) by the §6.6 cancellation algorithm with bound m (p.210/p.215). An
	// undecided sub-problem is returned as an error wrapping ErrRischDEUndecided, never as
	// "no solution" (Ferratica-rjcsr.1).
	result, err := PolyRischDENoCancelWithField(b, c, D, fieldVar, n, field)
	if err != nil {
		return nil, err
	}
	if !result.HasSolution {
		return nil, nil
	}
	return result.Q, nil
}

// SPDESolve combines SPDE reduction with solving the reduced equation.
// This is the main entry point for solving aDq + bq = c.
func SPDESolve(a, b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyOverField, error) {
	return SPDESolveWithField(a, b, c, D, fieldVar, n, nil)
}

// SPDESolveWithField is the field-aware variant of SPDESolve.
func SPDESolveWithField(a, b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, error) {
	// First, apply SPDE to reduce to a = 1
	result, err := SPDEWithField(a, b, c, D, fieldVar, n, field)
	if err != nil {
		return nil, err
	}

	if !result.HasSolution {
		return nil, nil // No solution
	}

	// Now solve Dh + b̄*h = c̄ with deg(h) ≤ m
	h, err := SPDENoCancelWithField(result.BBar, result.CBar, D, fieldVar, result.M, field)
	if err != nil {
		return nil, err
	}

	if h == nil {
		return nil, nil // No solution
	}

	// q = α*h + β
	q := result.Alpha.Mul(h).Add(result.Beta)
	return q, nil
}

// WeakNormalizer is Bronstein's WeakNormalizer(f, D) (Symbolic Integration I, p.183,
// Bronstein/Images/Chapter 6/page_199.png): it returns q in k[t] such that f - Dq/q is weakly
// normalized with respect to t, i.e. residue_p(f - Dq/q) is not a positive integer for any normal
// irreducible p (Definition 6.1.1). By Theorem 6.1.1, Dy + fy = g iff Dz + (f - Dq/q)z = qg with
// z = qy.
//
//	(d_n, d_s) <- SplitFactor(denominator(f), D); d1 <- the squarefree factor of d_n of
//	multiplicity one; (a, b) <- ExtendedEuclidean(denominator(f)/d1, d1, numerator(f));
//	r <- resultant_t(a - z*Dd1, d1); return prod gcd(a - n_i*Dd1, d1)^(n_i) over the positive
//	integer roots n_i of r.
//
// Before Ferratica-rjcsr.3 this function took den(f) alone and returned the product of
// the SPECIAL irreducible factors of it, which is not a weak normalizer (finding D3); the Risch DE
// driver discarded its result. When the positive integer roots of r cannot be determined (more
// than one algebraic constant or an algebraic function generator among the coefficients, an
// uncertified factorization), the result is an error wrapping ErrRischDEUndecided.
func WeakNormalizer(f *RationalFunc, D *DiffOperator, fieldVar string) (*PolyOverField, error) {
	return WeakNormalizerWithField(f, D, fieldVar, nil)
}

// WeakNormalizerWithField is WeakNormalizer with the tower of the coefficient field.
func WeakNormalizerWithField(f *RationalFunc, D *DiffOperator, fieldVar string, field *DifferentialField) (*PolyOverField, error) {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldConst(rationalOne), nil
	}
	if D == nil {
		return nil, fmt.Errorf("WeakNormalizer: DiffOperator must not be nil")
	}
	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, fieldVar, field)
	} else {
		info, err = AnalyzeMonomial(D, fieldVar)
	}
	if err != nil {
		return nil, err
	}
	k, _, err := newRDECoeffField(D, field, fieldVar, 0)
	if err != nil {
		return nil, err
	}
	d := &rdeDriver{D: D, field: field, t: fieldVar, info: info, k: k}
	q, err := d.weakNormalizer(f.Simplify())
	if err != nil {
		return nil, err
	}
	if !d.decided() {
		return nil, rdeUndecidedError("WeakNormalizer: %s", d.reason())
	}
	return q, nil
}

// SpecialPolynomialWithField is SpecialPolynomial with the coefficient field available, so that
// gcd(p, Dp) can be taken in K[x] rather than over a rational FUNCTION field in the algebraic
// constant.
//
// Why this matters (Ferratica-a69e). int(x/((x+sqrt(3))*sqrt(x^4+x+1)), x) produced no
// output at all. SpecialPolynomial is reached exactly once, with a degree-13 p over K = Q(c1),
// c1 = sqrt(3), and its degree-12 derivative — trivial work for a gcd over a quadratic number
// field. The field-less PolyGCD cannot reduce coefficients modulo c1^2-3, so it runs Euclid with
// c1 treated as a free variable: every division step compounds the coefficient degree in c1 and
// the computation does not finish. Measured on those exact operands: PolyGCDInNumberField 0.06s
// versus PolyGCD still running after 20s. This is the swell that
// DifferentialField.CanonicalConstantArithmetic already warns about — "Without canonical
// arithmetic that path's resultant PRS swells on formal quotients and does not finish."
//
// It is a correctness fix as well as a termination one: on those operands the K[x] gcd is x + c1,
// degree 1, so p is NOT special-free and the weak normalizer's verdict depends on getting this
// right.
//
// Behaviour is unchanged whenever there is no algebraic constant to reduce by: without a usable
// one this calls PolyGCD directly, and PolyGCDInNumberField itself falls back to PolyGCD when
// neither operand mentions the constant.
func SpecialPolynomialWithField(p *PolyOverField, D *DiffOperator, field *DifferentialField) (bool, error) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() || p.Degree() <= 0 {
		return false, nil
	}

	Dp, err := D.DerivPolyOverField(p)
	if err != nil {
		return false, err
	}

	// PolyGCDModuloField self-guards: with no field or no algebraic constants it IS PolyGCD, so
	// every existing coefficient field keeps its current path byte for byte. This is the same
	// primitive SPDEWithField already uses for its own gcd step.
	g, err := PolyGCDModuloField(p, Dp, field)
	if err != nil {
		return false, err
	}

	// Special if gcd has degree > 0
	return g.Degree() > 0, nil
}
