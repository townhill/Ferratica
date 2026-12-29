package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

var (
	// ErrNotPrimitive indicates the extension is not primitive.
	ErrNotPrimitive = errors.New("t is not primitive over k")
	// ErrNoPolynomialSolution indicates a differential equation lacks a polynomial solution.
	ErrNoPolynomialSolution = errors.New("no polynomial solution exists")
	// ErrNoElementaryIntegral indicates the function has no elementary integral.
	ErrNoElementaryIntegral = errors.New("no elementary integral")
)

// Content computes the greatest common divisor (GCD) of all the coefficients
// of a polynomial A. It uses PolyMVGCD to handle both symbolic and constant
// coefficients correctly.
func (p *PolyOverField) Content() *RationalFunc {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return rationalZero
	}

	// Collect all non-zero coefficients
	var coeffs []*RationalFunc
	if p.Const != nil && !p.Const.IsZero() {
		coeffs = append(coeffs, p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			coeffs = append(coeffs, t.Coeff)
		}
	}

	if len(coeffs) == 0 {
		return rationalZero
	}

	// REMOVED: The check for allConstant.
	// We now rely on rationalGCD/PolyMVGCD to handle symbolic coefficients.

	// Iteratively compute the GCD of all coefficients
	g := coeffs[0]
	for i := 1; i < len(coeffs); i++ {
		g = rationalGCD(g, coeffs[i])
	}

	// Return the simplified result (ensure canonical form)
	return g.Simplify()
}

// rationalGCD computes the GCD of two rational functions for content computation.
//
// In a field k(x), every non-zero element is a unit (invertible), so the traditional
// notion of GCD is degenerate. For the purpose of computing Content (extracting a
// common factor from polynomial coefficients), we only consider the GCD of the
// numerators, since denominators are units in the field.
//
// This ensures that Content/PrimitivePart work correctly:
// - If numerators share a common polynomial factor, it is extracted
// - If numerators are coprime, the result is 1 (the identity element)
// - Denominators don't inflate the result with unrelated factors
func rationalGCD(a, b *RationalFunc) *RationalFunc {
	if a == nil || a.IsZero() {
		if b == nil {
			return rationalZero
		}
		return b
	}
	if b == nil || b.IsZero() {
		return a
	}

	// For content computation in k(x), we only compute GCD of numerators.
	// Denominators are units in the field, so they don't contribute to divisibility.
	gNum := PolyMVGCD(a.Num, b.Num)

	// Return gcd(n1, n2) / 1
	// This is the largest polynomial that divides both numerators.
	return &RationalFunc{Num: gNum, Den: polyOne}
}

// PrimitivePart returns the polynomial A divided by its content.
// The resulting polynomial is primitive (its content is 1).
func (p *PolyOverField) PrimitivePart() (*PolyOverField, error) {
	content := p.Content()
	if content.IsZero() {
		// This should only happen if p is the zero polynomial.
		return NewPolyOverFieldZero(), nil
	}
	if content.IsOne() {
		return p, nil
	}

	// We need to divide the polynomial p by the coefficient `content`.
	return p.DivByCoeff(content)
}

// DivByCoeff divides a polynomial by a single rational function coefficient.
func (p *PolyOverField) DivByCoeff(c *RationalFunc) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if c == nil || c.IsZero() {
		return nil, errors.New("division by zero coefficient")
	}
	if c.IsOne() {
		return p, nil
	}
	if p.IsZero() {
		return p, nil
	}

	invCoeff := c.Inv()

	pDense := p.toDense()
	invDense := rationalFuncToDense(invCoeff)

	scaledDense := fieldPolyScale(pDense, invDense)

	res, err := scaledDense.toPolyOverField(p.Var)
	if err != nil {
		return nil, err
	}
	return res, nil
}

// gcdRat computes the GCD of two rational numbers.
func gcdRat(a, b *big.Rat) *big.Rat {
	// gcd(n1/d1, n2/d2) = gcd(n1,n2) / lcm(d1,d2)
	n1 := a.Num()
	d1 := a.Denom()
	n2 := b.Num()
	d2 := b.Denom()

	gcdNum := new(big.Int).GCD(nil, nil, n1, n2)

	lcmDen := new(big.Int)
	if d1.Sign() == 0 || d2.Sign() == 0 {
		lcmDen.SetInt64(1)
	} else {
		mul := new(big.Int).Mul(d1, d2)
		mul.Abs(mul)
		gcdDen := new(big.Int).GCD(nil, nil, d1, d2)
		lcmDen.Quo(mul, gcdDen)
	}

	return new(big.Rat).SetFrac(gcdNum, lcmDen)
}

// IntegratePrimitivePolynomialResult holds the result of integrating a polynomial
// in a primitive extension.
type IntegratePrimitivePolynomialResult struct {
	// Q is the integral polynomial such that p - Dq ∈ k
	Q *PolyOverField
	// Elementary is true if the integral exists, false if p has no elementary integral
	Elementary bool
	// Residual is the remaining element in k (constant in the primitive variable).
	Residual *PolyOverField
	// NonElementaryReason states the proof when Elementary is false because the limited
	// integration (5.13) of the leading coefficient was DECIDED to have no solution (the residue
	// obstruction over an algebraic coefficient field, Ferratica-3x01z). Empty for every
	// other negative, which the service classifies as undecided.
	NonElementaryReason string
	Certificate         *NoSolutionCertificate
}

type primitiveIntegrationGuard struct {
	maxCalls int
	calls    int
	active   map[string]int
}

func newPrimitiveIntegrationGuard(p *PolyOverField, field *DifferentialField) *primitiveIntegrationGuard {
	deg := 0
	if p != nil {
		deg = p.Degree()
		if deg < 0 {
			deg = 0
		}
	}
	maxCalls := 256 + 16*(deg+1)
	if field != nil {
		maxCalls += 64 * len(field.Extensions)
	}
	return &primitiveIntegrationGuard{
		maxCalls: maxCalls,
		active:   make(map[string]int),
	}
}

func primitivePolySignature(p *PolyOverField, varName string) string {
	p = normalizePolyOverFieldInput(p)
	return fmt.Sprintf("%s|%s", varName, p.String())
}

func (g *primitiveIntegrationGuard) enter(sig string) error {
	if g == nil {
		return nil
	}
	g.calls++
	if g.calls > g.maxCalls {
		return fmt.Errorf("primitive integration guard: exceeded max recursive calls (%d)", g.maxCalls)
	}
	if g.active[sig] > 0 {
		return fmt.Errorf("primitive integration guard: detected recursive cycle at state %s", sig)
	}
	g.active[sig]++
	return nil
}

func (g *primitiveIntegrationGuard) leave(sig string) {
	if g == nil {
		return
	}
	if g.active[sig] <= 1 {
		delete(g.active, sig)
		return
	}
	g.active[sig]--
}

// IntegratePrimitivePolynomial integrates a polynomial p ∈ k[t] where t is a
// primitive monomial over k.
//
// Given p ∈ k[t] and a derivation D, this function returns q ∈ k[t] and a boolean β
// such that:
//   - If β = true: p - Dq ∈ k (the polynomial part integrates)
//   - If β = false: p has no elementary integral over k(t)
//
// This implements the algorithm from Bronstein Section 5.8 (page 160).
//
// The algorithm requires LimitedIntegrate to solve a = Db + c*Dt for the leading
// coefficient, where b ∈ k and c ∈ Const(k). This implementation solves that
// limited integration subproblem for primitive monomials and then reduces the
// degree recursively.
func IntegratePrimitivePolynomial(p *PolyOverField, D *DiffOperator) (*IntegratePrimitivePolynomialResult, error) {
	return IntegratePrimitivePolynomialWithField(p, D, nil, "")
}

// IntegratePrimitivePolynomialWithField integrates a polynomial in a primitive extension
// using a field-aware constant checker when available.
// extVar is the name of the primitive extension variable (t).
func IntegratePrimitivePolynomialWithField(p *PolyOverField, D *DiffOperator, field *DifferentialField, extVar string) (*IntegratePrimitivePolynomialResult, error) {
	guard := newPrimitiveIntegrationGuard(p, field)
	return integratePrimitivePolynomialWithFieldGuarded(p, D, field, extVar, guard)
}

func integratePrimitivePolynomialWithFieldGuarded(p *PolyOverField, D *DiffOperator, field *DifferentialField, extVar string, guard *primitiveIntegrationGuard) (*IntegratePrimitivePolynomialResult, error) {
	if D == nil {
		return nil, fmt.Errorf("IntegratePrimitivePolynomial: DiffOperator must not be nil")
	}

	p = normalizePolyOverFieldInput(p)

	// Base case: zero integrand
	if p.IsZero() {
		return &IntegratePrimitivePolynomialResult{
			Q:          NewPolyOverFieldZero(),
			Elementary: true,
			Residual:   NewPolyOverFieldZero(),
		}, nil
	}

	varName := extVar
	if varName == "" {
		varName = p.Var
	}
	if varName == "" {
		// Heuristic: pick a variable whose derivative is non-constant to serve as t.
		for _, v := range sortedDerivationVars(D) {
			dv := D.VarDeriv[v]
			if dv != nil && !dv.IsZero() && !dv.IsOne() {
				varName = v
				break
			}
		}
		// Fallback to any variable if none matched
		if varName == "" {
			vars := sortedDerivationVars(D)
			if len(vars) > 0 {
				varName = vars[0]
			}
		}
	}
	if varName == "" {
		return nil, fmt.Errorf("IntegratePrimitivePolynomial: unable to determine primitive variable")
	}
	stateSig := primitivePolySignature(p, varName)
	if err := guard.enter(stateSig); err != nil {
		return nil, fmt.Errorf("IntegratePrimitivePolynomial: %w", err)
	}
	defer guard.leave(stateSig)

	// Get Dt
	tPoly := NewPolyOverFieldVar(varName)
	Dt, err := D.DerivPolyOverField(tPoly)
	if err != nil {
		return nil, fmt.Errorf("IntegratePrimitivePolynomial: D(t) failed: %w", err)
	}

	// For a primitive monomial, Dt should be in k (not involving t)
	// i.e., Dt is a constant polynomial in t
	if Dt.Degree() > 0 {
		return nil, fmt.Errorf("IntegratePrimitivePolynomial: %w (Dt has degree %d)", ErrNotPrimitive, Dt.Degree())
	}

	// a = lc(p) - the leading coefficient
	a := p.LeadingCoeff()

	// Bronstein's IntegratePrimitivePolynomial (printed p.158) returns (0, 1) when p ∈ k and
	// otherwise takes a = lc(p) ≠ 0 in k (Thm 5.8.1: deg(p) = m > 0). Over an algebraic k the
	// coefficients are not canonical: y^2 - S can survive unreduced, as in lc = b*(2*y^2*x*d - 2*x*d^2 -
	// 2*x^3*e*d)/(...) for y^2 = d + e*x^2 from x^3*arctan(c*x)/(d+e*x^2)^(3/2). Such a term is
	// zero in k[t], so dropping it leaves the same element with a lower degree. Limited
	// integration of a = 0 returns b = c = 0, which used to end in "not decided" below.
	if p.Degree() > 0 && fieldHasAlgebraicExtension(field) && IsZeroInField(a, field) {
		lower := normalizePolyOverFieldInput(p.Sub(NewPolyOverFieldMonomial(varName, a, p.Degree())))
		if lower.Degree() == 0 {
			// p lies in k: its integral belongs to the subfield integrator, as for r0 below.
			return &IntegratePrimitivePolynomialResult{
				Q:          NewPolyOverFieldZero(),
				Elementary: true,
				Residual:   lower,
			}, nil
		}
		return integratePrimitivePolynomialWithFieldGuarded(lower, D, field, varName, guard)
	}

	// Get the constant value of Dt
	DtConst := Dt.Const
	if DtConst == nil || DtConst.IsZero() {
		// Dt = 0 means t is a constant, which shouldn't happen for a primitive monomial
		return nil, fmt.Errorf("IntegratePrimitivePolynomial: Dt is zero")
	}

	var bCoeff *RationalFunc
	var cCoeff *RationalFunc
	bCoeff, cCoeff, ok, obstruction, err := limitedIntegratePrimitiveLeadingCoeffWithFieldReason(a, DtConst, D, varName, field)
	if err != nil {
		return nil, fmt.Errorf("IntegratePrimitivePolynomial: limited integration failed: %w", err)
	}
	if !ok {
		if p.Degree() == 0 {
			return &IntegratePrimitivePolynomialResult{
				Q:          NewPolyOverFieldZero(),
				Elementary: true,
				Residual:   p,
			}, nil
		}
		// Bronstein (5.13), printed p.158. Only a decided obstruction
		// produces evidence; an unlabelled decline cannot select a fallback.
		out := &IntegratePrimitivePolynomialResult{Q: NewPolyOverFieldZero(), Residual: NewPolyOverFieldZero()}
		if obstruction != nil {
			out.NonElementaryReason = obstruction.reason
			out.Certificate = obstruction.certificate
		}
		return out, nil
	}

	// Build q0 = b*t^m + contribution from c
	m := p.Degree()

	q0 := NewPolyOverFieldZero()
	if bCoeff != nil && !bCoeff.IsZero() {
		q0 = q0.Add(NewPolyOverFieldMonomial(varName, bCoeff, m))
	}

	// Handle the c term: c*Dt contributes c*t to the integral.
	// Bronstein (5.13), printed p.158: c ∈ Const(k), so q0 = c*t^(m+1)/(m+1) + b*t^m. The limited
	// integration above returns only pairs it verified with Dc = 0
	// (limitedIntegratePrimitiveLeadingCoeffWithField), so c is t-free here. A non-constant c used
	// to be integrated "recursively" as c*t, which is not part of the algorithm and cycled on
	// (1/x + 1/(x*(log(x)+1)))*log(log(x)+1) (Ferratica-328du, review finding P3).
	if cCoeff != nil && !cCoeff.IsZero() {
		if polyMVContainsVar(cCoeff.Num, varName) || polyMVContainsVar(cCoeff.Den, varName) {
			return nil, rdeUndecidedError("IntegratePrimitivePolynomial: limited integration returned c = %v, which involves %s", cCoeff, varName)
		}
		mPlus1 := big.NewRat(int64(m+1), 1)
		cOverMPlus1 := cCoeff.Div(NewRationalConst(mPlus1))
		q0 = q0.Add(NewPolyOverFieldMonomial(varName, cOverMPlus1, m+1))
	}

	if q0.IsZero() {
		// b = c = 0 verified means a = lc(p) is zero in the field: p is not normalized, and
		// p - Dq0 = p would not lower the degree. Not a proof of anything.
		return nil, rdeUndecidedError("IntegratePrimitivePolynomial: the leading coefficient %v of %s is zero in the field", a, p)
	}

	// Compute Dq0
	Dq0, err := D.DerivPolyOverField(q0)
	if err != nil {
		return nil, fmt.Errorf("IntegratePrimitivePolynomial: D(q0) failed: %w", err)
	}

	// r0 = p - Dq0
	r0 := p.Sub(Dq0)

	// Degree may temporarily increase in nested subfield steps. Termination and
	// cycle safety are enforced by primitiveIntegrationGuard.

	// Special case: if r0 = k*Dt for some constant k, then ∫r0 = k*t
	// This handles residuals like 1/(4*y1) = (1/4)*(1/y1) = (1/4)*Dt
	// Note: k must be a TRUE constant (no variables), not just degree-0 in t
	if r0.Degree() == 0 && r0.Const != nil && !r0.Const.IsZero() {
		// r0 is a constant (in t), check if it's a multiple of Dt
		DtRat := Dt.Const
		if DtRat != nil && !DtRat.IsZero() {
			// Simplify r0.Const in the algebraic field if we have one
			// For quadratic extension y² = S, substitute y² → S in the numerator
			r0Reduced := r0.Const
			if field != nil {
				for _, ext := range field.Extensions {
					if ext.Type == ExtensionAlgebraic && ext.MinimalPoly != nil && ext.MinimalPoly.Degree() == 2 {
						S := extractQuadraticRadicand(ext.MinimalPoly, ext.Var)
						if S != nil {
							// Substitute y² → S in numerator: -x² - y² + 2 → -x² - (1-x²) + 2 = 1
							r0Reduced = reducePolyByQuadratic(r0.Const, ext.Var, S)
						}
						break
					}
				}
			}

			// k = r0 / Dt
			k := r0Reduced.Div(DtRat)
			if k != nil {
				k = k.Simplify()
				// Check if k is a true constant (no variables)
				// A true constant has trivial numerator and denominator (only constant terms)
				kIsConst := k.Num.IsConstant() && k.Den.IsConstant()
				if kIsConst {
					// Verify: k*Dt = r0 (in the algebraic field)
					residual := r0Reduced.Sub(k.Mul(DtRat)).Simplify()
					if residual.IsZero() || IsZeroConstant(residual) {
						// r0 = k*Dt, so ∫r0 = k*t
						kPolyT := NewPolyOverFieldMonomial(varName, k, 1)
						q := q0.Add(kPolyT)
						return &IntegratePrimitivePolynomialResult{
							Q:          q,
							Elementary: true,
							Residual:   NewPolyOverFieldZero(),
						}, nil
					}
				}
			}
		}
	}

	// Once the residual is degree 0 in the primitive generator, it already lies in the
	// coefficient field k. At that point the primitive-polynomial reduction is complete:
	// the remaining work belongs to the subfield integrator, not to another round of
	// limited integration in k(t). Recursing here can force k-valued residuals like
	// -x*Dt back through the parametric-RDE solver and cause unnecessary blow-ups in
	// mixed algebraic/hyperexponential towers.
	if r0.Degree() == 0 {
		return &IntegratePrimitivePolynomialResult{
			Q:          q0,
			Elementary: true,
			Residual:   r0,
		}, nil
	}

	// Recursively integrate r0
	result, err := integratePrimitivePolynomialWithFieldGuarded(r0, D, field, varName, guard)
	if err != nil {
		return nil, err
	}

	if !result.Elementary {
		return &IntegratePrimitivePolynomialResult{
			Q:                   NewPolyOverFieldZero(),
			Elementary:          false,
			Residual:            NewPolyOverFieldZero(),
			NonElementaryReason: result.NonElementaryReason,
			Certificate:         result.Certificate,
		}, nil
	}

	// q = q0 + result.Q
	q := q0.Add(result.Q)

	return &IntegratePrimitivePolynomialResult{
		Q:          q,
		Elementary: true,
		Residual:   result.Residual,
	}, nil
}

// limitedIntegratePrimitiveLeadingCoeffWithField solves Bronstein's limited integration problem
// (5.13), printed p.158 (Bronstein/Images/Chapter 5/page_174.png): a = Db + c*Dt with b ∈ k and
// c ∈ Const(k). Its three outcomes are
//   - (b, c, true, nil): verified HERE exactly, a = Db + c*Dt and Dc = 0, whatever strategy
//     produced it. A pair with Dc ≠ 0 is not a solution of (5.13): IntegratePrimitivePolynomial
//     then builds q0 = c*t^(m+1)/(m+1) whose derivative is not (m+1)c*Dt*t^m, and the reduction
//     cycles (Ferratica-328du, review finding P3);
//   - (nil, nil, false, nil): (5.13) was DECIDED to have no solution, so p has no elementary
//     integral over k(t) (p.158);
//   - an error: not decided. ErrRischDEUndecided is wrapped when that is the cause, and the caller
//     declines; it is never read as "no solution" (Ferratica-no1e4, review finding H3).
//
// When a strategy returns a pair that fails the check, the problem goes to the Chapter 7 limited
// integration in the coefficient field (limitedIntegrateInCoefficientField, Bronstein p.245),
// whose "no" is a proof; if that does not decide either, the call declines.
func limitedIntegratePrimitiveLeadingCoeffWithField(a, Dt *RationalFunc, D *DiffOperator, primVar string, field *DifferentialField) (*RationalFunc, *RationalFunc, bool, error) {
	b, c, ok, _, err := limitedIntegratePrimitiveLeadingCoeffWithFieldReason(a, Dt, D, primVar, field)
	return b, c, ok, err
}

// limitedIntegrateDecidedNoSolution carries the proof of a DECIDED negative out of the strategies
// (the residue obstruction over an algebraic coefficient field, Ferratica-3x01z). It is
// translated by limitedIntegratePrimitiveLeadingCoeffWithFieldReason into (ok = false, err = nil,
// reason) and never escapes as an error.
type limitedIntegrateDecidedNoSolution struct {
	reason      string
	certificate *NoSolutionCertificate
}

func (e *limitedIntegrateDecidedNoSolution) Error() string {
	if e.certificate != nil {
		return e.certificate.String()
	}
	return "limited integration has no solution: " + e.reason
}

const primitiveLimitedIntegrationStep = "IntegratePrimitivePolynomial"

// limitedIntegrationObstruction records that the complete Chapter 7 solution space of
// Db = c0*a - c1*Dt has c0 = 0 throughout. Thus it contains no solution
// with c0 = 1, exactly the obstruction in Bronstein (5.13), printed p.158.
func limitedIntegrationObstruction(t string, a, dt *RationalFunc) *limitedIntegrateDecidedNoSolution {
	return &limitedIntegrateDecidedNoSolution{certificate: newNoSolution(primitiveLimitedIntegrationStep, "Theorem 5.8.1, p.158",
		"no vector in the complete parameter solution space of Db = c0*(%s) - c1*(%s) in the coefficient field of %s has c0 = 1", a, dt, t)}
}

// Retain the evidence for a decided negative separately from failure to decide.
func limitedIntegratePrimitiveLeadingCoeffWithFieldReason(a, Dt *RationalFunc, D *DiffOperator, primVar string, field *DifferentialField) (*RationalFunc, *RationalFunc, bool, *limitedIntegrateDecidedNoSolution, error) {
	b, c, ok, err := limitedIntegratePrimitiveLeadingCoeffStrategies(a, Dt, D, primVar, field)
	var decided *limitedIntegrateDecidedNoSolution
	if errors.As(err, &decided) {
		return nil, nil, false, decided, nil
	}
	if err != nil || !ok {
		return b, c, ok, nil, err
	}
	if limitedIntegrateSolutionHolds(a, Dt, b, c, D, field) {
		return b, c, true, nil, nil
	}
	b2, c2, dec, why := limitedIntegrateInCoefficientField(a, Dt, D, field, primVar)
	switch dec {
	case rdeSolved:
		// limitedIntegrateInCoefficientField verified Dc = 0 and a = Db + c*Dt itself, with the
		// zero test of its coefficient field.
		return b2, c2, true, nil, nil
	case rdeDecidedNoSolution:
		return nil, nil, false, limitedIntegrationObstruction(primVar, a, Dt), nil
	}
	// Over an algebraic coefficient field the residues can still decide the negative
	// (Ferratica-3x01z).
	if algField, algExt := topAlgebraicCoefficientFieldForPrimitive(field, primVar, a, Dt); algField != nil && algExt != nil {
		if obstructed, reason := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D, algField, algExt, findBaseVar(D)); obstructed {
			return nil, nil, false, &limitedIntegrateDecidedNoSolution{reason: reason}, nil
		}
	}
	return nil, nil, false, nil, rdeUndecidedError("limited integration of %v w.r.t. %v: a strategy returned (b, c) = (%v, %v), which does not satisfy a = Db + c*Dt with Dc = 0 (Bronstein (5.13), p.158), and the coefficient-field limited integration did not decide: %s",
		a, Dt, b, c, why)
}

// limitedIntegrateSolutionHolds checks a candidate of (5.13) exactly: Dc = 0 and a = Db + c*Dt.
func limitedIntegrateSolutionHolds(a, Dt, b, c *RationalFunc, D *DiffOperator, field *DifferentialField) bool {
	if D == nil || Dt == nil || b == nil || c == nil {
		return false
	}
	if a == nil {
		a = rationalZero
	}
	isZero := func(r *RationalFunc) bool {
		if r == nil {
			return false
		}
		r = SimplifyConstants(r)
		if field != nil {
			return IsZeroInField(r, field)
		}
		return r.IsZero() || IsZeroConstant(r)
	}
	if !isZero(D.DerivRationalFunc(c)) {
		return false
	}
	Db := D.DerivRationalFunc(b)
	if Db == nil {
		return false
	}
	return isZero(Db.Add(c.Mul(Dt)).Sub(a))
}

// limitedIntegratePrimitiveLeadingCoeffStrategies runs the strategies for (5.13). A "false" with
// no error is returned only for a decided negative; a strategy that gives up returns an error.
func limitedIntegratePrimitiveLeadingCoeffStrategies(a, Dt *RationalFunc, D *DiffOperator, primVar string, field *DifferentialField) (*RationalFunc, *RationalFunc, bool, error) {
	if D == nil {
		return nil, nil, false, fmt.Errorf("nil DiffOperator")
	}
	if Dt == nil || Dt.IsZero() {
		return nil, nil, false, fmt.Errorf("Dt must be non-zero")
	}
	isZero := func(r *RationalFunc) bool {
		if r == nil {
			return true
		}
		if field != nil {
			return IsZeroInField(r, field)
		}
		return r.IsZero() || IsZeroConstant(r)
	}

	if a == nil {
		a = rationalZero
	}
	if isZero(a) {
		return rationalZero, rationalZero, true, nil
	}

	baseVar := findBaseVar(D)
	if baseVar != "" && baseVar != primVar {
		isConst := false
		if field != nil {
			isConst = IsConstantInField(a, field)
		} else {
			isConst = IsConstantWithDerivation(a, D)
		}
		if isConst {
			b := a.Mul(NewRationalFunc(NewPolyVar(baseVar), polyOne)).Simplify()
			Db := D.DerivRationalFunc(b)
			if Db != nil {
				residual := Db.Sub(a)
				if residual != nil {
					residual = SimplifyConstants(residual)
				}
				if isZero(residual) {
					return b, rationalZero, true, nil
				}
			}
		}
	}

	// Check for algebraic extension context FIRST - route to algebraic RDE solver
	// This must come before Hermite reduction which doesn't handle algebraic fields
	if field != nil {
		// The algebraic limited-integration solver is only valid for the top
		// algebraic extension of the current coefficient field. Feeding it an
		// arbitrary lower radical from a mixed primitive/log/algebraic tower can
		// route the problem into the wrong coefficient field and trigger explosive
		// algebraic RDE recursion.
		if algField, algExt := topAlgebraicCoefficientFieldForPrimitive(field, primVar, a, Dt); algField != nil && algExt != nil {
			b, c, ok, err := limitedIntegrateAlgebraic(a, Dt, D, algField, algExt, baseVar)
			if err == nil && ok {
				return b, c, true, nil
			}
			// limitedIntegrateAlgebraic is a search: its "false" is not a proof. Only the Chapter 7
			// limited integration may decide; otherwise decline (Ferratica-no1e4).
			b, c, dec, why := limitedIntegrateInCoefficientField(a, Dt, D, field, primVar)
			switch dec {
			case rdeSolved:
				return b, c, true, nil
			case rdeDecidedNoSolution:
				// The public verdict is read from the residue reason, not from this certificate
				// (subfieldResidualCertificate), so carry both when the residues prove it too.
				decided := limitedIntegrationObstruction(primVar, a, Dt)
				if obstructed, reason := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D, algField, algExt, baseVar); obstructed {
					decided.reason = reason
				}
				return nil, nil, false, decided
			}
			// The Chapter 7 parametric RDE refuses an algebraic coefficient field ("needs a
			// monomial"). The residues of a and Dt at the finite places of K(x)(y) can still
			// PROVE that (5.13) has no solution (Ferratica-3x01z): a derivative has zero
			// residue everywhere (Trager Ch.4, printed p.269). The proof travels as
			// limitedIntegrateDecidedNoSolution and is translated by the caller.
			if obstructed, reason := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D, algField, algExt, baseVar); obstructed {
				return nil, nil, false, &limitedIntegrateDecidedNoSolution{reason: reason}
			}
			if err != nil {
				return nil, nil, false, fmt.Errorf("%w: limited integration in the algebraic coefficient field %s: %w (coefficient-field limited integration: %s)", ErrRischDEUndecided, algExt.Var, err, why)
			}
			return nil, nil, false, rdeUndecidedError("limited integration in the algebraic coefficient field %s found no (b, c) and did not prove there is none (coefficient-field limited integration: %s)", algExt.Var, why)
		}

		// RECURSIVE SUBFIELD INTEGRATION for nested logarithmic towers.
		// For nested log fields like K = Q(x, t1=log(x), t2=log(t1), t3=log(t2)), when
		// integrating a polynomial in t3 with coefficient a ∈ k = Q(x, t1, t2), we need
		// to solve: a = D(b) + c*Dt where Dt = D(t3) and b ∈ k, c ∈ Const(k).
		//
		// The solution is to recursively integrate 'a' in the subfield k. If the integral
		// exists (elementary) and produces b with no log parts, then a = D(b) and c = 0.
		//
		// This enables integrals like:
		//   ∫ log(log(x))/x dx = log(x)*log(log(x)) - log(x)
		//   ∫ log(log(log(x)))/x dx = ... (arbitrarily deep nesting)
		if len(field.Extensions) >= 1 && field.Extensions[len(field.Extensions)-1].Var == primVar {
			// Build subfield: all extensions except the top one (primVar)
			subfield := NewDifferentialField(field.BaseVar)
			for i := 0; i < len(field.Extensions)-1; i++ {
				ext := field.Extensions[i]
				subfield.Extensions = append(subfield.Extensions, ext)
				// Register the extension variable in the derivation
				if ext.Deriv != nil {
					subfield.DerivOp.VarDeriv[ext.Var] = ext.Deriv
				}
			}

			// Only proceed if subfield has log extensions (otherwise base case)
			hasLogInSubfield := false
			for _, ext := range subfield.Extensions {
				if ext.Type == ExtensionLog {
					hasLogInSubfield = true
					break
				}
			}

			// Base case: no log extensions in subfield -- check if a is a constant
			// whose antiderivative is simply a*baseVar.
			if !hasLogInSubfield && len(subfield.Extensions) == 0 && baseVar != "" {
				if a.Den.IsOne() && a.Num.Degree() == 0 {
					b := a.Mul(NewRationalFunc(NewPolyVar(baseVar), polyOne))
					Db := D.DerivRationalFunc(b)
					if Db != nil {
						residual := Db.Sub(a).Simplify()
						if residual.IsZero() || IsZeroConstant(residual) {
							return b, rationalZero, true, nil
						}
					}
				}
			}

			if hasLogInSubfield || len(subfield.Extensions) > 0 {
				// Find the top variable in the subfield for integration
				subfieldTopVar := ""
				if len(subfield.Extensions) > 0 {
					subfieldTopVar = subfield.Extensions[len(subfield.Extensions)-1].Var
				}
				if subfieldTopVar == "" {
					subfieldTopVar = baseVar
				}

				// Convert 'a' to PolyOverField in the subfield's top variable
				aNum, err := polyMVToPolyOverFieldByVar(a.Num, subfieldTopVar)
				if err == nil {
					aDen, err := polyMVToPolyOverFieldByVar(a.Den, subfieldTopVar)
					if err == nil && !aDen.IsZero() {
						// Recursively integrate in the subfield
						subResult, err := IntegratePrimitiveWithField(aNum, aDen, subfield.DerivOp, subfield)
						if err != nil {
							// This recursive attempt is an optional detection path for a = D(b) in the
							// subfield. Some errors here are expected "not applicable/no solution"
							// conditions (e.g., subfield top variable not primitive) and should not
							// abort the main limited-integration algorithm.
							if !isRecoverableSubfieldPrimitiveError(err) {
								return nil, nil, false, fmt.Errorf("limitedIntegratePrimitiveLeadingCoeffWithField: recursive subfield integration failed: %w", err)
							}
						} else if subResult != nil && subResult.Elementary {
							// Check: result should have no log parts (we want a = D(b) exactly)
							if len(subResult.LogParts) == 0 {
								// Convert result back to RationalFunc
								b, err := polyOverFieldFracToRationalFuncMultivariate(subResult.GNum, subResult.GDen)
								if err == nil && b != nil {
									// Verify: D(b) = a
									Db := D.DerivRationalFunc(b)
									if Db != nil {
										residual := Db.Sub(a).Simplify()
										if residual.IsZero() || IsZeroConstant(residual) {
											return b, rationalZero, true, nil
										}
									}
								}
							}
						}
					}
				}
			}
		}
	}

	// When the Hermite strategy below does not produce a verified (b, c): the limited integration
	// problem as a parametric Risch DE in the coefficient field k of primVar (Bronstein p.245,
	// §7.1; Ferratica-vut4j). It is decided over constant fields, Q(params)(x) and the
	// monomial towers the Chapter 7 driver treats; its "no" is a proof. When it is not decided the
	// historic RDE strategies run; they read the coefficients as polynomials in the base variable,
	// which is not a field of the problem when k has a generator whose derivative mentions it, and
	// the parametric Risch DE then declines (ErrRischDEUndecided) instead of answering "no".
	rdeFallback := func() (*RationalFunc, *RationalFunc, bool, error) {
		if b, c, dec, _ := limitedIntegrateInCoefficientField(a, Dt, D, field, primVar); dec == rdeSolved {
			return b, c, true, nil
		} else if dec == rdeDecidedNoSolution {
			return nil, nil, false, limitedIntegrationObstruction(primVar, a, Dt)
		}
		return limitedIntegratePrimitiveLeadingCoeffByRDE(a, Dt, D, field)
	}

	// We need a base variable to run Hermite reduction in. Prefer x where D(x)=1.
	if baseVar == primVar {
		// The primitive variable cannot be used as the base for solving in k.
		// If there's no other base variable, we fall back to the direct constant-field check below.
		baseVar = ""
	}
	if baseVar == "" {
		// Fall back to any variable not equal to the primitive variable.
		for _, v := range sortedDerivationVars(D) {
			if v != primVar {
				baseVar = v
				break
			}
		}
	}
	if baseVar == "" {
		// Coefficient field k appears to have no explicit base variable. In that case b ∈ k
		// must be constant w.r.t. D, so the only possible solutions have b = 0 and a = c*Dt.
		c := a.Div(Dt)
		if c != nil && isZero(a.Sub(c.Mul(Dt))) {
			if field != nil {
				if IsConstantInField(c, field) {
					return rationalZero, c, true, nil
				}
			} else if dc := D.DerivRationalFunc(c); dc == nil || dc.IsZero() {
				return rationalZero, c, true, nil
			}
		}
		return nil, nil, false, nil
	}

	// Convert a and Dt to polynomials in baseVar for Hermite reduction.
	aNum, err := polyMVToPolyOverFieldByVar(a.Num, baseVar)
	if err != nil {
		return nil, nil, false, err
	}
	aDen, err := polyMVToPolyOverFieldByVar(a.Den, baseVar)
	if err != nil {
		return nil, nil, false, err
	}
	dtNum, err := polyMVToPolyOverFieldByVar(Dt.Num, baseVar)
	if err != nil {
		return nil, nil, false, err
	}
	dtDen, err := polyMVToPolyOverFieldByVar(Dt.Den, baseVar)
	if err != nil {
		return nil, nil, false, err
	}

	gNumA, gDenA, hNumA, hDenA, err := hermiteReduceWithPolynomialPart(aNum, aDen, D, baseVar)
	if err != nil {
		return nil, nil, false, err
	}
	gNumW, gDenW, hNumW, hDenW, err := hermiteReduceWithPolynomialPart(dtNum, dtDen, D, baseVar)
	if err != nil {
		return nil, nil, false, err
	}

	// Condition: h_a = c * h_w where h_a = hNumA/hDenA and h_w = hNumW/hDenW.
	// Cross-multiply into polynomial identity in baseVar:
	//   hNumA*hDenW = c * hNumW*hDenA
	left := hNumA.Mul(hDenW)
	right := hNumW.Mul(hDenA)

	c, ok, err := constantMultiplePolyOverFieldWithField(left, right, D, field)
	if err != nil || !ok {
		return rdeFallback()
	}

	// b = g_a - c*g_w
	gA, err := polyOverFieldFracToRationalFuncMultivariate(gNumA, gDenA)
	if err != nil {
		return nil, nil, false, err
	}
	gW, err := polyOverFieldFracToRationalFuncMultivariate(gNumW, gDenW)
	if err != nil {
		return nil, nil, false, err
	}

	b := gA.Sub(c.Mul(gW))

	// Verify: D(b) + c*Dt == a.
	// DerivRationalFunc should not return nil for valid inputs, but guard defensively
	// to avoid nil-as-zero masking or panics from malformed intermediate objects.
	Db := D.DerivRationalFunc(b)
	if Db == nil {
		return rdeFallback()
	}
	residual := Db.Add(c.Mul(Dt)).Sub(a)
	// The limited-integrate subsolver is intentionally conservative: if a candidate
	// (b,c) does not verify exactly (after simplification), treat it as "no solution"
	// rather than aborting the whole integration.
	if residual != nil {
		residual = SimplifyConstants(residual)
	}
	if !isZero(residual) {
		return rdeFallback()
	}

	return b, c, true, nil
}

func isRecoverableSubfieldPrimitiveError(err error) bool {
	if err == nil {
		return false
	}
	return errors.Is(err, ErrNotPrimitive) ||
		errors.Is(err, ErrNoPolynomialSolution) ||
		errors.Is(err, ErrNoElementaryIntegral) ||
		// An undecided step inside this optional a = D(b) detection is a decline of the detection
		// only; the strategies below still run (Ferratica-no1e4).
		errors.Is(err, ErrRischDEUndecided)
}

// limitedIntegratePrimitiveLeadingCoeffByRDE solves a = D(b) + c*Dt using a parametric RDE
// fallback when the Hermite-based shortcut fails. This handles coefficients that live
// in algebraic extensions where the polynomial-content shortcut is insufficient.
func limitedIntegratePrimitiveLeadingCoeffByRDE(a, Dt *RationalFunc, D *DiffOperator, field *DifferentialField) (*RationalFunc, *RationalFunc, bool, error) {
	if D == nil {
		return nil, nil, false, fmt.Errorf("nil DiffOperator")
	}
	if Dt == nil || Dt.IsZero() {
		return nil, nil, false, fmt.Errorf("Dt must be non-zero")
	}
	if a == nil {
		a = rationalZero
	}

	baseVar := findBaseVar(D)
	if baseVar == "" {
		return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: no base variable")
	}

	// Try algebraic limited integration only on the actual top algebraic
	// extension of the coefficient field for the current primitive problem.
	// Using lower algebraic extensions from the full mixed tower can hand the
	// quadratic solver the wrong subfield and cause non-descending recursion.
	if field != nil {
		if algField, algExt := topAlgebraicCoefficientFieldForPrimitive(field, field.GetTopVariable(), a, Dt); algField != nil && algExt != nil {
			if bAlg, cAlg, okAlg, errAlg := limitedIntegrateAlgebraic(a, Dt, D, algField, algExt, baseVar); errAlg == nil && okAlg {
				return bAlg, cAlg, true, nil
			}
		}
	}

	// SPECIAL CASE: Quadratic extension y^2 = S(x) with Dt = 1/y (arcsin/arccos case)
	// Check if 1/Dt^2 is a polynomial S(x)
	dtSq := Dt.Mul(Dt)
	dtSqInv := dtSq.Inv().Simplify()

	if dtSqInv.Den.IsOne() {
		// S = 1/Dt^2 is a polynomial
		S := dtSqInv.Num // PolyMV

		// Check if a/Dt is a polynomial R(x)
		// a = R * Dt => R = a/Dt
		RRat := a.Div(Dt).Simplify()

		if RRat.Den.IsOne() {
			R := RRat.Num // PolyMV

			// We need to solve: 2*S*Q' + S'*Q + 2*c = 2*R
			// for polynomial Q and constant c.

			// Convert S and R to univariate polynomials in baseVar
			SPoly, err1 := polyMVToPolyOverFieldByVar(S, baseVar)
			RPoly, err2 := polyMVToPolyOverFieldByVar(R, baseVar)

			if err1 == nil && err2 == nil && SPoly.Degree() > 0 {
				// Solve the polynomial DE
				QPoly, cVal, solved := solveQuadraticDE(SPoly, RPoly, D, baseVar)
				if solved {
					// Reconstruct b = Q * y = Q * (1/Dt) = Q / Dt
					// Q is PolyOverField (rational coeffs). Convert to RationalFunc.
					QRF, err := polyOverFieldFracToRationalFuncMultivariate(QPoly, NewPolyOverFieldConst(rationalOne))
					if err == nil {
						b := QRF.Div(Dt)
						c := cVal

						// Verify solution before returning
						verified := true
						if field != nil {
							bCheck, err := ReduceRationalFuncModuloField(b, field)
							if err == nil {
								b = bCheck
							} else {
								verified = false
							}
						}
						// Bronstein (5.13), p.158: c must lie in Const(k). solveQuadraticDE reads S and R
						// as polynomials in the base variable; when a coefficient is another monomial
						// of k, c can come out non-constant and the pair is no solution
						// (Ferratica-328du).
						if verified {
							if field != nil {
								verified = IsConstantInField(c, field)
							} else {
								verified = IsConstantWithDerivation(c, D)
							}
						}
						if verified {
							Db := D.DerivRationalFunc(b)
							if Db == nil {
								verified = false
							}
							var residual *RationalFunc
							if verified {
								residual = Db.Add(c.Mul(Dt)).Sub(a)
							}
							if residual != nil {
								residual = residual.Simplify()
							}
							if field != nil {
								if !IsZeroInField(residual, field) {
									verified = false
								}
							} else if residual != nil && !residual.IsZero() {
								verified = false
							}
						}

						if verified {
							return b, c, true, nil
						}
						// If verification failed, fall through to general logic
					}
				}
			}
		}
	}

	return solveLimitedIntegratePrimitiveByParametricRDE(a, Dt, D, field, baseVar)
}

func topAlgebraicCoefficientFieldForPrimitive(field *DifferentialField, primVar string, a, Dt *RationalFunc) (*DifferentialField, *Extension) {
	if field == nil {
		return nil, nil
	}

	coeffField := field
	if top := field.GetTopExtension(); top != nil && top.Var == primVar {
		coeffField = field.GetSubField()
	}
	if coeffField == nil {
		return nil, nil
	}

	ext := coeffField.GetTopExtension()
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
		return nil, nil
	}

	// Only use the algebraic solver when the coefficient problem actually lives
	// in this top algebraic layer.
	dependsOnAlg := (a != nil && rationalFuncDependsOnVar(a, ext.Var)) || (Dt != nil && rationalFuncDependsOnVar(Dt, ext.Var))
	if !dependsOnAlg {
		return nil, nil
	}
	return coeffField, ext
}

func solveLimitedIntegratePrimitiveByParametricRDE(a, Dt *RationalFunc, D *DiffOperator, field *DifferentialField, baseVar string) (*RationalFunc, *RationalFunc, bool, error) {
	a = a.Simplify()
	Dt = Dt.Simplify()

	aNum, err := polyMVToPolyOverFieldByVar(a.Num, baseVar)
	if err != nil {
		return nil, nil, false, err
	}
	aDen, err := polyMVToPolyOverFieldByVar(a.Den, baseVar)
	if err != nil {
		return nil, nil, false, err
	}
	dtNum, err := polyMVToPolyOverFieldByVar(Dt.Num, baseVar)
	if err != nil {
		return nil, nil, false, err
	}
	dtDen, err := polyMVToPolyOverFieldByVar(Dt.Den, baseVar)
	if err != nil {
		return nil, nil, false, err
	}
	if aDen.IsZero() || dtDen.IsZero() {
		return nil, nil, false, fmt.Errorf("zero denominator in limited integration inputs")
	}

	q, err := PolyLCM(aDen, dtDen)
	if err != nil || q.IsZero() {
		q = aDen.Mul(dtDen)
	}

	qOverADen, rem, err := PolyDivide(q, aDen)
	if err != nil || !rem.IsZero() {
		q = aDen.Mul(dtDen)
		qOverADen, rem, err = PolyDivide(q, aDen)
		if err != nil || !rem.IsZero() {
			return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: no common denominator")
		}
	}
	qOverDtDen, rem, err := PolyDivide(q, dtDen)
	if err != nil || !rem.IsZero() {
		q = q.Mul(dtDen)
		qOverDtDen, rem, err = PolyDivide(q, dtDen)
		if err != nil || !rem.IsZero() {
			return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: no common denominator")
		}
	}

	A := aNum.Mul(qOverADen)
	W := dtNum.Mul(qOverDtDen)

	Dq, err := D.DerivPolyOverField(q)
	if err != nil {
		return nil, nil, false, err
	}

	aPoly := q
	bPoly := Dq.Neg()
	gPoly := A.Mul(q)
	wPoly := W.Mul(q).Neg()

	// RischDEParametric's "no solution" is relative to the degree bound it is given, so the bound
	// must be a proved one: ParamRdeBoundDegreeProper (Bronstein pp.227-230) returns an error
	// wrapping ErrRischDEUndecided when a cancellation test is not decided. The historic fallback
	// to max(deg g, deg w) + 5 turned an unproved bound into a "no" that IntegratePrimitivePolynomial
	// reports as non-elementary (Ferratica-vut4j; P2 is Ferratica-kqr1p).
	bound, boundErr := ParamRdeBoundDegreeProper(aPoly, bPoly, []*PolyOverField{gPoly, wPoly}, D, baseVar)
	if boundErr != nil {
		return nil, nil, false, fmt.Errorf("limited integration by the parametric Risch DE: degree bound: %w", boundErr)
	}

	p, coeffs, hasSol, err := RischDEParametric(aPoly, bPoly, gPoly, []*PolyOverField{wPoly}, D, baseVar, bound, nil)
	if err != nil {
		return nil, nil, false, err
	}
	if !hasSol {
		// RischDEParametric returns false only for a decided negative under a proved bound.
		// Bound and linear algebra are taken without the field, so over an algebraic function generator, read
		// there as a free symbol, the negative proves nothing.
		if gen := functionGeneratorReachable(D, field, a, Dt); gen != "" {
			return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: the relation of %s is not applied", gen)
		}
		return nil, nil, false, nil
	}
	if p == nil {
		return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: a solution without a polynomial")
	}

	c := rationalZero
	if len(coeffs) > 0 && coeffs[0] != nil {
		c = coeffs[0]
	}
	if field != nil {
		c, err = ReduceRationalFuncModuloField(c, field)
		if err != nil {
			return nil, nil, false, err
		}
		if !IsConstantInField(c, field) {
			return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: c = %v is not a constant", c)
		}
	} else if !IsConstantWithDerivation(c, D) {
		return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: c = %v is not a constant", c)
	}

	b, err := polyOverFieldFracToRationalFuncMultivariate(p, q)
	if err != nil {
		return nil, nil, false, err
	}
	if field != nil {
		b, err = ReduceRationalFuncModuloField(b, field)
		if err != nil {
			return nil, nil, false, err
		}
	}

	Db := D.DerivRationalFunc(b)
	if Db == nil {
		return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: D(b) not computable")
	}
	residual := Db.Add(c.Mul(Dt)).Sub(a)
	if residual != nil {
		residual = residual.Simplify()
	}

	if field != nil {
		if !IsZeroInField(residual, field) {
			return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: (b, c) does not verify")
		}
	} else if residual != nil && !residual.IsZero() {
		return nil, nil, false, rdeUndecidedError("limited integration by the parametric Risch DE: (b, c) does not verify")
	}

	return b, c, true, nil
}

// hermiteReduceWithPolynomialPart mirrors integrateBaseCase's split of an improper fraction
// into a polynomial part plus a proper fraction, then runs Hermite reduction on the proper
// fraction. Returns g,h such that num/den = D(g) + h.
func hermiteReduceWithPolynomialPart(num, den *PolyOverField, D *DiffOperator, baseVar string) (*PolyOverField, *PolyOverField, *PolyOverField, *PolyOverField, error) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if den.IsZero() {
		return nil, nil, nil, nil, fmt.Errorf("zero denominator")
	}

	// Accumulate g as a rational function gNum/gDen.
	gNum := NewPolyOverFieldZero()
	gDen := NewPolyOverFieldConst(rationalOne)

	if num.Degree() >= den.Degree() {
		quot, rem, err := PolyDivide(num, den)
		if err == nil && !quot.IsZero() {
			polyInt, ierr := integratePolynomial(quot, baseVar, D)
			if ierr != nil {
				return nil, nil, nil, nil, ierr
			}
			// g += integral(quotient)
			gNum = polyInt.RationalPartNum
			gDen = polyInt.RationalPartDen
		}
		if err == nil {
			num = rem
		}
	}

	// If the remaining fraction is zero, h=0 and we're done.
	if num.IsZero() {
		return gNum, gDen, NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}

	// Hermite reduction on the proper fraction.
	hgNum, hgDen, hNum, hDen, err := HermiteReduce(num, den, D)
	if err != nil {
		return nil, nil, nil, nil, err
	}

	// g = g + hg
	if gNum.IsZero() {
		return hgNum, hgDen, hNum, hDen, nil
	}
	if hgNum.IsZero() {
		return gNum, gDen, hNum, hDen, nil
	}
	gNumCombined := gNum.Mul(hgDen).Add(hgNum.Mul(gDen))
	gDenCombined := gDen.Mul(hgDen)

	return gNumCombined, gDenCombined, hNum, hDen, nil
}

func constantMultiplePolyOverFieldWithField(left, right *PolyOverField, D *DiffOperator, field *DifferentialField) (*RationalFunc, bool, error) {
	left = normalizePolyOverFieldInput(left)
	right = normalizePolyOverFieldInput(right)

	if left.IsZero() {
		// 0 = c*right is solved by c=0 for any right.
		return rationalZero, true, nil
	}
	if right.IsZero() {
		return nil, false, nil
	}
	if left.Degree() != right.Degree() {
		return nil, false, nil
	}

	lcL := left.LeadingCoeff()
	lcR := right.LeadingCoeff()
	if lcR == nil || lcR.IsZero() {
		return nil, false, nil
	}
	c := lcL.Div(lcR)
	if field != nil {
		if !IsConstantInField(c, field) {
			return nil, false, nil
		}
	} else if D != nil {
		if dc := D.DerivRationalFunc(c); dc != nil && !dc.IsZero() {
			return nil, false, nil
		}
	}

	deg := left.Degree()
	for exp := 0; exp <= deg; exp++ {
		lc := coeffAtPolyOverField(left, exp)
		rc := coeffAtPolyOverField(right, exp)
		diff := lc.Sub(c.Mul(rc)).Simplify()
		if field != nil {
			if IsZeroInField(diff, field) {
				continue
			}
		} else if diff.IsZero() {
			continue
		}
		return nil, false, nil
	}
	return c, true, nil
}

func coeffAtPolyOverField(p *PolyOverField, exp int) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}
	if exp == 0 {
		if p.Const == nil {
			return rationalZero
		}
		return p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == exp {
			if t.Coeff == nil {
				return rationalZero
			}
			return t.Coeff
		}
	}
	return rationalZero
}

// PolyMVToPolyOverFieldByVar is an exported wrapper around polyMVToPolyOverFieldByVar.
func PolyMVToPolyOverFieldByVar(p *PolyMV, mainVar string) (*PolyOverField, error) {
	return polyMVToPolyOverFieldByVar(p, mainVar)
}

func polyOverFieldFracToRationalFuncMultivariate(num, den *PolyOverField) (*RationalFunc, error) {
	numRF, err := polyOverFieldToRationalFuncMultivariate(num)
	if err != nil {
		return nil, err
	}
	denRF, err := polyOverFieldToRationalFuncMultivariate(den)
	if err != nil {
		return nil, err
	}
	if denRF == nil || denRF.IsZero() {
		return nil, fmt.Errorf("division by zero")
	}
	combinedNum := numRF.Num.Mul(denRF.Den)
	combinedDen := numRF.Den.Mul(denRF.Num)
	if combinedDen == nil || combinedDen.IsZero() {
		return nil, fmt.Errorf("division by zero")
	}
	if combinedNum == nil || combinedNum.IsZero() {
		return rationalZero, nil
	}
	return &RationalFunc{Num: combinedNum, Den: combinedDen}, nil
}

// polyOverFieldToRationalFuncMultivariate converts a PolyOverField polynomial
// (with RationalFunc coefficients) into a single RationalFunc in PolyMV by
// clearing coefficient denominators.
func polyOverFieldToRationalFuncMultivariate(p *PolyOverField) (*RationalFunc, error) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return rationalZero, nil
	}
	if p.Head == nil {
		if p.Const == nil {
			return rationalZero, nil
		}
		return p.Const, nil
	}
	if p.Var == "" {
		// Defensive: non-zero polynomial should have Var set when Head != nil.
		return nil, fmt.Errorf("invalid PolyOverField: missing variable")
	}

	type term struct {
		exp   int
		coeff *RationalFunc
	}

	terms := make([]term, 0, 1+1)
	if p.Const != nil && !p.Const.IsZero() {
		terms = append(terms, term{exp: 0, coeff: p.Const})
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		terms = append(terms, term{exp: t.Exp, coeff: t.Coeff})
	}
	if len(terms) == 0 {
		return rationalZero, nil
	}

	// Common denominator = LCM of coefficient denominators.
	dens := make([]*PolyMV, 0, len(terms))
	for _, tm := range terms {
		den := tm.coeff.Den
		if den == nil || den.IsZero() {
			return nil, fmt.Errorf("invalid coefficient denominator")
		}
		dens = append(dens, den)
	}

	commonDen := polyOne
	for _, den := range dens {
		if den == nil || den.IsZero() {
			return nil, fmt.Errorf("invalid coefficient denominator")
		}
		commonDen = polyMVLCM(commonDen, den)
	}

	// Bound the exact-division cofactor pass with an operation-local structural budget. The
	// public PolyMVExactDiv has no work context, so a pathological algebraic
	// integrand — e.g. ∫(4−5·sec²x)^(3/2)dx, whose exact core reaches here with denominators
	// that make the recursive coefficient division swell without bound — hangs the whole
	// integrator (Ferratica). When the budget is exceeded the exact quotient is
	// abandoned and the correctness-preserving product-clearing fallback (which needs no
	// exact division) is used instead, so the result is unchanged and the pipeline never
	// hangs. A true exact quotient of reasonable size finishes far inside the budget.
	divCtx := newPolyMVGCDContext()
	numAll := polyZero
	for i, tm := range terms {
		multiplier, err := polyMVExactDivWithGCDContext(divCtx, commonDen, dens[i])
		if err != nil {
			// Defensive fallback: preserve correctness if exact quotient unexpectedly fails
			// or the structural budget is exceeded on a swelling division.
			// (Should not happen when commonDen is a true multiple of every dens[i].)
			return polyOverFieldToRationalFuncMultivariateProductClear(p)
		}
		termNum := tm.coeff.Num.Mul(multiplier)
		if tm.exp > 0 {
			termNum = termNum.Mul(NewPolyMVTerm(p.Var, tm.exp))
		}
		numAll = numAll.Add(termNum)
	}

	if numAll == nil || numAll.IsZero() {
		return rationalZero, nil
	}
	return &RationalFunc{Num: numAll, Den: commonDen}, nil
}

// polyOverFieldToRationalFuncMultivariateProductClear is a compatibility fallback that
// clears denominators by full product when exact LCM quotienting fails unexpectedly.
func polyOverFieldToRationalFuncMultivariateProductClear(p *PolyOverField) (*RationalFunc, error) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return rationalZero, nil
	}
	type term struct {
		exp   int
		coeff *RationalFunc
	}
	terms := make([]term, 0, 1+1)
	if p.Const != nil && !p.Const.IsZero() {
		terms = append(terms, term{exp: 0, coeff: p.Const})
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		terms = append(terms, term{exp: t.Exp, coeff: t.Coeff})
	}
	if len(terms) == 0 {
		return rationalZero, nil
	}

	dens := make([]*PolyMV, len(terms))
	for i, tm := range terms {
		den := tm.coeff.Den
		if den == nil || den.IsZero() {
			return nil, fmt.Errorf("invalid coefficient denominator")
		}
		dens[i] = den
	}

	prefix := make([]*PolyMV, len(dens)+1)
	suffix := make([]*PolyMV, len(dens)+1)
	prefix[0] = polyOne
	for i := 0; i < len(dens); i++ {
		prefix[i+1] = prefix[i].Mul(dens[i])
	}
	suffix[len(dens)] = polyOne
	for i := len(dens) - 1; i >= 0; i-- {
		suffix[i] = dens[i].Mul(suffix[i+1])
	}
	commonDen := prefix[len(dens)]

	numAll := polyZero
	for i, tm := range terms {
		multiplier := prefix[i].Mul(suffix[i+1])
		termNum := tm.coeff.Num.Mul(multiplier)
		if tm.exp > 0 {
			termNum = termNum.Mul(NewPolyMVTerm(p.Var, tm.exp))
		}
		numAll = numAll.Add(termNum)
	}
	if numAll == nil || numAll.IsZero() {
		return rationalZero, nil
	}
	return &RationalFunc{Num: numAll, Den: commonDen}, nil
}

// limitedIntegrateAlgebraic solves a = D(b) + c*Dt in an algebraic extension context
// using algebraic RDE + residual constant recovery in the coefficient field.
//
// For x*arcsin(x): a=x, Dt=1/y where y^2 = 1-x^2
// We solve D(b) = a, i.e., find b such that D(b) = x in the algebraic extension.
func limitedIntegrateAlgebraic(a, Dt *RationalFunc, D *DiffOperator, field *DifferentialField, ext *Extension, baseVar string) (*RationalFunc, *RationalFunc, bool, error) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, nil, false, nil
	}
	if D == nil {
		return nil, nil, false, fmt.Errorf("limitedIntegrateAlgebraic: DiffOperator must not be nil")
	}
	if a == nil {
		a = rationalZero
	}

	fieldVar := ext.Var
	if fieldVar == "" {
		return nil, nil, false, fmt.Errorf("limitedIntegrateAlgebraic: algebraic field variable must not be empty")
	}
	minPoly := ext.MinimalPoly
	deriveInExt := func(r *RationalFunc) *RationalFunc {
		if r == nil {
			return nil
		}
		if minPoly != nil && minPoly.Degree() == 2 {
			if S := extractQuadraticRadicand(minPoly, fieldVar); S != nil {
				radExt := &RadicalExtension{
					Var:      fieldVar,
					Degree:   2,
					Radicand: S,
				}
				return derivRational(r, D, radExt)
			}
		}
		return D.DerivRationalFunc(r)
	}
	verifyCandidate := func(b, c *RationalFunc) bool {
		if b == nil || Dt == nil || D == nil {
			return false
		}
		if c == nil {
			c = rationalZero
		}
		if field != nil {
			if !IsConstantInField(c, field) {
				return false
			}
		} else if !IsConstantWithDerivation(c, D) {
			return false
		}
		Db := deriveInExt(b)
		if Db == nil {
			return false
		}
		residual := Db.Add(c.Mul(Dt)).Sub(a)
		if residual != nil {
			residual = residual.Simplify()
		}
		if field != nil {
			return IsZeroInField(residual, field)
		}
		if residual == nil {
			return false
		}
		return residual.IsZero() || IsZeroConstant(residual)
	}
	constantMultipleOfOneOverY := func() (*RationalFunc, bool) {
		if Dt == nil || Dt.IsZero() || fieldVar == "" {
			return nil, false
		}
		if polyMVContainsVar(Dt.Num, fieldVar) {
			return nil, false
		}
		denPoly := RationalFuncToPolyOverField(NewRationalFunc(Dt.Den, polyOne), fieldVar)
		if denPoly == nil || denPoly.Degree() != 1 {
			return nil, false
		}
		if denPoly.Const != nil && !denPoly.Const.IsZero() {
			return nil, false
		}
		denCoeff := denPoly.LeadingCoeff()
		if denCoeff == nil || denCoeff.IsZero() {
			return nil, false
		}
		k := NewRationalFunc(Dt.Num, polyOne).Div(denCoeff).Simplify()
		if k == nil {
			return nil, false
		}
		if field != nil {
			if !IsConstantInField(k, field) {
				return nil, false
			}
		} else if D != nil {
			if !IsConstantWithDerivation(k, D) {
				return nil, false
			}
		} else if !k.IsConstant() {
			return nil, false
		}
		return k, true
	}

	if b, c, ok := tryLimitedIntegrateAlgebraicDirectConstantMultiple(a, Dt, D, field, verifyCandidate); ok {
		return b, c, true, nil
	}

	if b, ok := tryLimitedIntegrateAlgebraicBaseFieldHermite(a, fieldVar, baseVar, D, deriveInExt); ok {
		return b, rationalZero, true, nil
	}

	if b, c, ok := tryLimitedIntegrateAlgebraicThetaDerivativeMultiple(a, ext, fieldVar, field, verifyCandidate); ok {
		return b, c, true, nil
	}

	if b, c, ok := tryLimitedIntegrateAlgebraicQuadraticPath(a, minPoly, fieldVar, D, baseVar, field, verifyCandidate, constantMultipleOfOneOverY); ok {
		return b, c, true, nil
	}

	if _, ok := constantMultipleOfOneOverY(); ok && !rationalFuncDependsOnVar(a, fieldVar) && field != nil {
		if subField := field.GetSubField(); subField != nil {
			if bSub, ok := tryIntegrateElementaryInExistingField(a, subField); ok && verifyCandidate(bSub, rationalZero) {
				return bSub, rationalZero, true, nil
			}
			return nil, nil, false, nil
		}
	}

	// Fallback: Solve D(b) + 0·b = a (i.e., D(b) = a)
	// RischDEAlgebraic solves Dy + f·y = g, so set f=0, g=a
	aForRDE := a
	if minPoly.Degree() == 2 {
		if S := extractQuadraticRadicand(minPoly, fieldVar); S != nil {
			radExt := &RadicalExtension{
				Var:      fieldVar,
				Degree:   2,
				Radicand: S,
			}
			if normalized, err := NormalizeRadicalElement(a, radExt); err == nil && normalized != nil {
				aForRDE = normalized
			}
		}
	}
	aPoly := RationalFuncToPolyOverField(aForRDE, fieldVar)
	if aPoly == nil {
		aPoly = NewPolyOverFieldConst(aForRDE)
	}
	result, err := RischDEAlgebraic(NewPolyOverFieldZero(), aPoly, minPoly, fieldVar, D, field)
	if err != nil || result == nil || !result.HasSolution {
		return nil, nil, false, nil
	}

	// Extract b from result
	b, convErr := polyOverFieldFracToRationalFuncMultivariate(result.Y, NewPolyOverFieldConst(rationalOne))
	if convErr != nil {
		return nil, nil, false, nil
	}

	// First try the non-parametric solution c = 0.
	if verifyCandidate(b, rationalZero) {
		return b, rationalZero, true, nil
	}

	// Then try to recover a constant c from the residual:
	// c*Dt = a - D(b), so c = (a - D(b))/Dt.
	Db := deriveInExt(b)
	if Db != nil {
		cCandidate := a.Sub(Db).Div(Dt).Simplify()
		if cCandidate != nil {
			if field != nil {
				if IsConstantInField(cCandidate, field) && verifyCandidate(b, cCandidate) {
					return b, cCandidate, true, nil
				}
			} else if IsConstantWithDerivation(cCandidate, D) && verifyCandidate(b, cCandidate) {
				return b, cCandidate, true, nil
			}
		}
	}

	return nil, nil, false, nil
}

func tryIntegrateElementaryInExistingField(a *RationalFunc, field *DifferentialField) (*RationalFunc, bool) {
	if a == nil || field == nil {
		return nil, false
	}

	topVar := field.BaseVar
	if top := field.GetTopVariable(); top != "" {
		topVar = top
	}
	if topVar == "" {
		return nil, false
	}

	aNum, err := polyMVToPolyOverFieldByVar(a.Num, topVar)
	if err != nil {
		return nil, false
	}
	aDen, err := polyMVToPolyOverFieldByVar(a.Den, topVar)
	if err != nil || aDen == nil || aDen.IsZero() {
		return nil, false
	}

	result, err := Integrate(aNum, aDen, field)
	if err != nil || result == nil || !result.IsElementary {
		return nil, false
	}
	if len(result.LogParts) != 0 || len(result.ExpLogParts) != 0 || len(result.RealLogParts) != 0 || len(result.ArctanParts) != 0 || result.NonElementaryPart != nil {
		return nil, false
	}

	b, err := polyOverFieldFracToRationalFuncMultivariate(result.RationalPartNum, result.RationalPartDen)
	if err != nil || b == nil {
		return nil, false
	}
	return b.Simplify(), true
}

type limitedAlgVerifyFn func(b, c *RationalFunc) bool
type limitedAlgDeriveFn func(r *RationalFunc) *RationalFunc
type limitedAlgOneOverYFn func() (*RationalFunc, bool)

func tryLimitedIntegrateAlgebraicDirectConstantMultiple(a, Dt *RationalFunc, D *DiffOperator, field *DifferentialField, verify limitedAlgVerifyFn) (*RationalFunc, *RationalFunc, bool) {
	if Dt == nil || Dt.IsZero() {
		return nil, nil, false
	}
	cDirect := a.Div(Dt).Simplify()
	if cDirect == nil {
		return nil, nil, false
	}
	if field != nil {
		if IsConstantInField(cDirect, field) && verify(rationalZero, cDirect) {
			return rationalZero, cDirect, true
		}
		return nil, nil, false
	}
	if D != nil && IsConstantWithDerivation(cDirect, D) && verify(rationalZero, cDirect) {
		return rationalZero, cDirect, true
	}
	return nil, nil, false
}

func tryLimitedIntegrateAlgebraicBaseFieldHermite(a *RationalFunc, fieldVar, baseVar string, D *DiffOperator, derive limitedAlgDeriveFn) (*RationalFunc, bool) {
	if a == nil || a.Num == nil || a.Den == nil || D == nil || derive == nil {
		return nil, false
	}
	aContainsAlgVar := polyMVContainsVar(a.Num, fieldVar) || polyMVContainsVar(a.Den, fieldVar)
	if aContainsAlgVar {
		return nil, false
	}
	aNum, err := polyMVToPolyOverFieldByVar(a.Num, baseVar)
	if err != nil {
		return nil, false
	}
	aDen, err := polyMVToPolyOverFieldByVar(a.Den, baseVar)
	if err != nil {
		return nil, false
	}
	gNum, gDen, hNum, _, err := hermiteReduceWithPolynomialPart(aNum, aDen, D, baseVar)
	if err != nil || (!hNum.IsZero() && hNum.Degree() != 0) {
		return nil, false
	}
	b, err := polyOverFieldFracToRationalFuncMultivariate(gNum, gDen)
	if err != nil {
		return nil, false
	}
	Db := derive(b)
	if Db == nil {
		return nil, false
	}
	residual := Db.Sub(a).Simplify()
	if residual.IsZero() || IsZeroConstant(residual) {
		return b, true
	}
	return nil, false
}

func tryLimitedIntegrateAlgebraicThetaDerivativeMultiple(a *RationalFunc, ext *Extension, fieldVar string, field *DifferentialField, verify limitedAlgVerifyFn) (*RationalFunc, *RationalFunc, bool) {
	if a == nil || ext == nil || ext.Deriv == nil || ext.Deriv.IsZero() || fieldVar == "" || verify == nil {
		return nil, nil, false
	}
	div := a.Div(ext.Deriv)
	if div == nil {
		return nil, nil, false
	}
	k := div.Simplify()
	if k == nil {
		return nil, nil, false
	}
	if field != nil {
		if !IsConstantInField(k, field) {
			return nil, nil, false
		}
	} else if !k.IsConstant() {
		return nil, nil, false
	}
	theta := NewRationalFunc(NewPolyVar(fieldVar), polyOne)
	b := k.Mul(theta)
	if verify(b, rationalZero) {
		return b, rationalZero, true
	}
	return nil, nil, false
}

func tryLimitedIntegrateAlgebraicQuadraticPath(a *RationalFunc, minPoly *PolyOverField, fieldVar string, D *DiffOperator, baseVar string, field *DifferentialField, verify limitedAlgVerifyFn, oneOverY limitedAlgOneOverYFn) (*RationalFunc, *RationalFunc, bool) {
	if minPoly == nil || minPoly.Degree() != 2 {
		return nil, nil, false
	}
	S := extractQuadraticRadicand(minPoly, fieldVar)
	if S == nil {
		return nil, nil, false
	}

	if k, ok := oneOverY(); ok {
		bQuad, cQuad := tryQuadraticDecompositionIntegration(a, fieldVar, S, D, baseVar, field)
		if bQuad != nil {
			if cQuad == nil {
				cQuad = rationalZero
			}
			if k != nil && !k.IsZero() {
				cQuad = cQuad.Div(k)
			}
			if verify(bQuad, cQuad) {
				return bQuad, cQuad, true
			}
		}

		if !rationalFuncDependsOnVar(a, fieldVar) && field != nil {
			if subField := field.GetSubField(); subField != nil {
				// For quadratic y^2 = S with Dt = k/y, any Db + c*Dt splits into a
				// fieldVar-free derivative part D(u) in the lower subfield and a
				// fieldVar-odd part. If a itself is fieldVar-free, the quadratic layer
				// can only help after the lower-subfield derivative part has been found.
				if bSub, ok := tryIntegrateElementaryInExistingField(a, subField); ok {
					if verify(bSub, rationalZero) {
						return bSub, rationalZero, true
					}
				}
				return nil, nil, false
			}
		}
	}

	radExt := &RadicalExtension{
		Var:      fieldVar,
		Degree:   2,
		Radicand: S,
	}
	radResult, radErr := IntegrateRadicalWithField(a, D, radExt, baseVar, field)
	if radErr == nil && radResult != nil && radResult.Elementary {
		if verify(radResult.Integral, rationalZero) {
			return radResult.Integral, rationalZero, true
		}
	}
	return nil, nil, false
}

// extractQuadraticRadicand extracts S from minimal polynomial y² - S = 0
// For minPoly = y² + x² - 1 (i.e., y² = 1 - x²), returns S = 1 - x²
func extractQuadraticRadicand(minPoly *PolyOverField, fieldVar string) *RationalFunc {
	// minPoly is in form y² + c₀ = 0 where c₀ is the constant term
	// So y² = -c₀
	if minPoly == nil || minPoly.Degree() != 2 {
		return nil
	}

	// Get the constant term (degree 0 in fieldVar)
	constTerm := minPoly.Const
	if constTerm == nil {
		return nil
	}

	// S = -constTerm (since y² + constTerm = 0 means y² = -constTerm)
	return constTerm.Neg()
}

// integrateXnY computes ∫ xⁿ*√(1-x²) dx using the reduction formula:
// ∫ xⁿ*√(1-x²) dx = -xⁿ⁻¹*(1-x²)^(3/2)/(n+2) + (n-1)/(n+2) * ∫ xⁿ⁻²*√(1-x²) dx
// Returns (b, c) where the integral = b + c*arcsin(x)
// y = √(1-x²), S = 1-x², so y³ = y*S
func integrateXnY(n int, xRat, yRat, S *RationalFunc, baseVar string) (*RationalFunc, *RationalFunc) {
	if n < 0 {
		return nil, nil
	}

	// Base cases
	if n == 0 {
		// ∫ √(1-x²) dx = (x/2)*√(1-x²) + (1/2)*arcsin(x)
		b := xRat.Div(NewRationalConst(big.NewRat(2, 1))).Mul(yRat)
		c := NewRationalConst(big.NewRat(1, 2))
		return b, c
	}
	if n == 1 {
		// ∫ x*√(1-x²) dx = -(1/3)*(1-x²)^(3/2) = -(1/3)*y³ = -(1/3)*y*S
		ySRat := yRat.Mul(S)
		b := ySRat.Neg().Div(NewRationalConst(big.NewRat(3, 1)))
		c := rationalZero
		return b, c
	}

	// Reduction formula for n >= 2:
	// ∫ xⁿ*√(1-x²) dx = -xⁿ⁻¹*(1-x²)^(3/2)/(n+2) + (n-1)/(n+2) * ∫ xⁿ⁻²*√(1-x²) dx

	nPlus2 := big.NewRat(int64(n+2), 1)
	nMinus1 := big.NewRat(int64(n-1), 1)

	// Build x^(n-1)
	xPowNm1 := rationalOne
	for i := 0; i < n-1; i++ {
		xPowNm1 = xPowNm1.Mul(xRat)
	}

	// (1-x²)^(3/2) = y³ = y*S (since y²=S)
	yCubed := yRat.Mul(S)

	// First term: -x^(n-1) * y³ / (n+2)
	firstTerm := xPowNm1.Mul(yCubed).Neg().Div(NewRationalConst(nPlus2))

	// Recursive call for ∫ x^(n-2) * y dx
	bRec, cRec := integrateXnY(n-2, xRat, yRat, S, baseVar)
	if bRec == nil {
		return nil, nil
	}

	// Multiply recursive result by (n-1)/(n+2)
	coeff := NewRationalConst(new(big.Rat).Quo(nMinus1, nPlus2))
	bRecScaled := bRec.Mul(coeff)
	cRecScaled := cRec.Mul(coeff)

	// Combine: b = firstTerm + bRecScaled, c = cRecScaled
	b := firstTerm.Add(bRecScaled)
	c := cRecScaled

	return b, c
}

// integrateXnOverY computes ∫ xⁿ/√(1-x²) dx using the reduction formula:
// ∫ xⁿ/√(1-x²) dx = -xⁿ⁻¹*√(1-x²)/(n) + (n-1)/n * ∫ xⁿ⁻²/√(1-x²) dx  for n >= 2
// Returns (b, c) where the integral = b + c*arcsin(x)
func integrateXnOverY(n int, xRat, yRat, S *RationalFunc, baseVar string) (*RationalFunc, *RationalFunc) {
	if n < 0 {
		return nil, nil
	}

	// Base cases
	if n == 0 {
		// ∫ 1/√(1-x²) dx = arcsin(x)
		b := rationalZero
		c := rationalOne
		return b, c
	}
	if n == 1 {
		// ∫ x/√(1-x²) dx = -√(1-x²) = -y
		b := yRat.Neg()
		c := rationalZero
		return b, c
	}

	// Reduction formula for n >= 2:
	// ∫ xⁿ/√(1-x²) dx = -xⁿ⁻¹*√(1-x²)/n + (n-1)/n * ∫ xⁿ⁻²/√(1-x²) dx

	nRat := big.NewRat(int64(n), 1)
	nMinus1 := big.NewRat(int64(n-1), 1)

	// Build x^(n-1)
	xPowNm1 := rationalOne
	for i := 0; i < n-1; i++ {
		xPowNm1 = xPowNm1.Mul(xRat)
	}

	// First term: -x^(n-1) * y / n
	firstTerm := xPowNm1.Mul(yRat).Neg().Div(NewRationalConst(nRat))

	// Recursive call for ∫ x^(n-2) / y dx
	bRec, cRec := integrateXnOverY(n-2, xRat, yRat, S, baseVar)
	if bRec == nil {
		return nil, nil
	}

	// Multiply recursive result by (n-1)/n
	coeff := NewRationalConst(new(big.Rat).Quo(nMinus1, nRat))
	bRecScaled := bRec.Mul(coeff)
	cRecScaled := cRec.Mul(coeff)

	// Combine: b = firstTerm + bRecScaled, c = cRecScaled
	b := firstTerm.Add(bRecScaled)
	c := cRecScaled

	return b, c
}

// tryQuadraticDecompositionIntegration integrates f(x)/y where y² = S(x)
// Using the decomposition: if num = A(x) and den = k*y, then:
// A(x)/(k*y) can be rewritten using y² = S as polynomial + 1/y terms
// For -x²/(2y) where y² = 1-x²: -x² = y² - 1, so -x²/(2y) = (y² - 1)/(2y) = y/2 - 1/(2y)
// ∫(y/2) dx = ∫√(1-x²)/2 dx = (1/4)(x·√(1-x²) + arcsin(x))
// ∫(-1/(2y)) dx = (-1/2)·arcsin(x)
// Total: (1/4)·x·√(1-x²) + (1/4 - 1/2)·arcsin(x) = (1/4)·x·y - (1/4)·arcsin(x)
// Returns (b, c) where a = D(b) + c*Dt, with Dt = 1/y
func tryQuadraticDecompositionIntegration(a *RationalFunc, fieldVar string, S *RationalFunc, D *DiffOperator, baseVar string, field *DifferentialField) (*RationalFunc, *RationalFunc) {
	// Check if a has form A(x)/(k*y) where y is the algebraic variable
	// a.Num should be in ℚ(x), a.Den should be k*y for some k ∈ ℚ(x)

	if !polyMVContainsVar(a.Den, fieldVar) {
		// Denominator doesn't contain y, not our expected form
		return nil, nil
	}

	// Check if denominator is linear in y: den = c(x)*y for some c(x)
	// Parse denominator as polynomial in y
	denPoly := RationalFuncToPolyOverField(NewRationalFunc(a.Den, polyOne), fieldVar)
	if denPoly == nil || denPoly.Degree() != 1 {
		return nil, nil
	}

	// den = coeff*y where coeff is the leading coefficient
	denCoeff := denPoly.LeadingCoeff() // c(x) where den = c(x)*y
	if denCoeff == nil || denCoeff.IsZero() {
		return nil, nil
	}

	// Now a = num / (denCoeff * y)
	numRat := NewRationalFunc(a.Num, polyOne)

	// A = num/denCoeff (the equivalent numerator after factoring out denCoeff)
	A := numRat.Div(denCoeff).Simplify()

	// Reduce A using y1² → S to simplify expressions like (-1/4)*x² + (-1/4)*y1² + 1/2 → 1/4
	A = reducePolyByQuadratic(A, fieldVar, S)

	// Decompose: A = Q*S + R where y² = S
	// Then A/y = (Q*S + R)/y = Q*y + R/y (using S/y = y)
	Q, R := polynomialDivideByQuadratic(A, S, baseVar)

	if Q == nil {
		return nil, nil
	}

	yRat := NewRationalFunc(NewPolyVar(fieldVar), polyOne) // y as RationalFunc

	// Now a = Q*y + R/y
	// We need a = D(b) + c*Dt where Dt = 1/y
	// So a = D(b) + c/y, meaning:
	// - D(b) = Q*y  (the polynomial-in-y part)
	// - c = R       (the coefficient of 1/y)

	// For D(b) = Q*y, we need b such that its derivative is Q*y
	// For y = √(1-x²), D(y) = -x/y, so:
	// D(x*y) = y + x*D(y) = y + x*(-x/y) = y - x²/y = (y² - x²)/y = (S - x²)/y
	// For S = 1-x²: D(x*y) = (1-x² - x²)/y = (1-2x²)/y  ≠ y
	//
	// Let's try: b = c₁*x*y + c₂ such that D(b) = Q*y
	// D(c₁*x*y) = c₁*(y + x*D(y)) = c₁*(y - x²/y) = c₁*(S-x²+S)/y = c₁*(2S-x²-S)/y... complex
	//
	// Actually, for limited integration, the b we return just needs to satisfy
	// a = D(b) + c*Dt approximately, and the algorithm will refine recursively.
	//
	// The key insight: Q*y integrates to (Q/2)*(x*y + arcsin), but the arcsin part
	// is a *primitive* extension, not in the coefficient field.
	// For limited integration, we return b in the coefficient field and c as the
	// coefficient of the primitive extension (Dt = 1/y).
	//
	// So the correct decomposition is:
	// - b = integral of Q*y in base field ≈ (Q/2)*x*y (the algebraic part)
	// - c = R (coefficient of 1/y)
	//
	// But actually for limited integration: a = D(b) + c*Dt
	// With a = Q*y + R/y and Dt = 1/y:
	// We want D(b) = Q*y and c*Dt = R/y, so c = R

	// For D(b) = Q*y, we need to integrate Q*y in ℚ(x, y)
	// Case 1: Q is constant → b = (Q/2)*x*y + (Q/2)*arcsin(x)
	//         But arcsin is the primitive, so b_coeff = (Q/2)*x*y, c += Q/2
	// Case 2: Q is polynomial → need algebraic integration
	//
	// For quadratic extension y² = S = 1-x²:
	// - ∫ y dx = (1/2)*x*y + (1/2)*arcsin(x)
	// - ∫ x*y dx = -(1/3)*y³ = -(1/3)*y*S (since y³ = y*y² = y*S)
	// - ∫ x²*y dx = integration by parts... complex
	//
	// For polynomial Q = q₀ + q₁*x + q₂*x² + ..., we need term-by-term:
	// ∫ qₖ*x^k*y dx

	// Extract Q as polynomial in baseVar
	QPoly := RationalFuncToPolyOverField(Q, baseVar)
	if QPoly == nil {
		return nil, nil
	}

	xRat := NewRationalFunc(NewPolyVar(baseVar), polyOne)

	// Integrate each term of Q*y
	bResult := rationalZero
	cResult := rationalZero // Start with zero, will add R contribution after checking integrability

	// Handle constant term of Q: q₀*y → (q₀/2)*x*y, with q₀/2 added to c
	if QPoly.Const != nil && !QPoly.Const.IsZero() {
		q0 := QPoly.Const
		// ∫ q₀*y dx has elementary part (q₀/2)*x*y
		bPart := q0.Div(NewRationalConst(big.NewRat(2, 1))).Mul(xRat).Mul(yRat)
		bResult = bResult.Add(bPart)
		// And logarithmic part q₀/2 * arcsin
		cAdd := q0.Div(NewRationalConst(big.NewRat(2, 1)))
		cResult = cResult.Add(cAdd)
	}

	// Handle higher-degree terms of Q using recursive reduction formulas
	for t := QPoly.Head; t != nil; t = t.Next {
		n := t.Exp
		qn := t.Coeff

		// ∫ qₙ*xⁿ*y dx = qₙ * ∫ xⁿ*y dx
		bPart, cPart := integrateXnY(n, xRat, yRat, S, baseVar)
		if bPart == nil {
			return nil, nil
		}

		// Scale by coefficient qₙ
		bResult = bResult.Add(bPart.Mul(qn))
		cResult = cResult.Add(cPart.Mul(qn))
	}

	// Handle R/y term: this is the remainder from A = Q*S + R
	// R/y might be algebraically integrable or might contribute to c
	//
	// For R/y = R * y / (y*y) = R * y / S, we can use:
	// ∫ R/y dx = ∫ R/√S dx (for y = √S)
	//
	// Try to integrate R/y recursively by checking if it's a simple integrable form
	if R != nil && !R.IsZero() {
		// R/y = R/√(1-x²) - check if this is integrable
		// Common case: R = c₀ + c₁*x + c₂*x² + ...
		// ∫ x^n/√(1-x²) dx has algebraic answers for certain patterns:
		// - ∫ 1/√(1-x²) dx = arcsin(x) → contributes to c
		// - ∫ x/√(1-x²) dx = -√(1-x²) → algebraic, contributes to b
		// - ∫ x²/√(1-x²) dx = (-x/2)√(1-x²) + (1/2)*arcsin(x) → both b and c

		RPoly := RationalFuncToPolyOverField(R, baseVar)
		if RPoly != nil {
			// Process R term by term using integrateXnOverY
			// Constant term of R: n=0
			if RPoly.Const != nil && !RPoly.Const.IsZero() {
				bPart, cPart := integrateXnOverY(0, xRat, yRat, S, baseVar)
				if bPart != nil {
					bResult = bResult.Add(bPart.Mul(RPoly.Const))
					cResult = cResult.Add(cPart.Mul(RPoly.Const))
				}
			}

			// Higher-degree terms of R: x^k/y
			for rt := RPoly.Head; rt != nil; rt = rt.Next {
				rCoeff := rt.Coeff
				rExp := rt.Exp

				// ∫ rₙ*xⁿ/y dx = rₙ * ∫ xⁿ/y dx
				bPart, cPart := integrateXnOverY(rExp, xRat, yRat, S, baseVar)
				if bPart == nil {
					return nil, nil
				}

				// Scale by coefficient rₙ
				bResult = bResult.Add(bPart.Mul(rCoeff))
				cResult = cResult.Add(cPart.Mul(rCoeff))
			}
		} else {
			// Can't parse R as polynomial, fallback to c = R
			cResult = cResult.Add(R)
		}
	}

	return bResult, cResult

}

// polynomialDivideByQuadratic divides A by S to get A = Q*S + R
// where A, S, Q, R ∈ ℚ(x)
// Returns (Q, R) where A = Q*S + R using Euclidean polynomial division
func polynomialDivideByQuadratic(A, S *RationalFunc, baseVar string) (*RationalFunc, *RationalFunc) {
	if A == nil || S == nil {
		return nil, nil
	}

	aPoly := RationalFuncToPolyOverField(A, baseVar)
	sPoly := RationalFuncToPolyOverField(S, baseVar)

	if aPoly == nil || sPoly == nil {
		return nil, nil
	}

	// If A is lower degree than S, then Q = 0, R = A
	if aPoly.Degree() < sPoly.Degree() {
		return rationalZero, A
	}

	// Helper to get coefficient of specific degree
	getCoeff := func(p *PolyOverField, deg int) *RationalFunc {
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp == deg {
				return t.Coeff
			}
		}
		if deg == 0 && p.Const != nil {
			return p.Const
		}
		return nil
	}

	// Leading coefficient of S
	sLeadCoeff := getCoeff(sPoly, sPoly.Degree())
	if sLeadCoeff == nil || sLeadCoeff.IsZero() {
		return nil, nil
	}
	sDeg := sPoly.Degree()

	// Iterative Euclidean division
	Q := rationalZero
	R := A

	for {
		rPoly := RationalFuncToPolyOverField(R, baseVar)
		if rPoly == nil {
			break
		}

		rDeg := rPoly.Degree()
		if rDeg < sDeg {
			break
		}

		// Get leading coefficient of R
		rLeadCoeff := getCoeff(rPoly, rDeg)
		if rLeadCoeff == nil || rLeadCoeff.IsZero() {
			break
		}

		// q = (leadCoeff(R) / leadCoeff(S)) * x^(deg(R) - deg(S))
		qCoeff := rLeadCoeff.Div(sLeadCoeff).Simplify()
		degDiff := rDeg - sDeg

		// qTerm = qCoeff * x^degDiff
		var qTerm *RationalFunc
		if degDiff == 0 {
			qTerm = qCoeff
		} else {
			xPow := NewPolyVar(baseVar)
			for i := 1; i < degDiff; i++ {
				xPow = xPow.Mul(NewPolyVar(baseVar))
			}
			qTerm = qCoeff.Mul(NewRationalFunc(xPow, polyOne))
		}

		// Q += qTerm
		Q = Q.Add(qTerm).Simplify()

		// R = R - qTerm * S
		qsProduct := qTerm.Mul(S).Simplify()
		R = R.Sub(qsProduct).Simplify()
	}

	return Q, R
}

// reducePolyByQuadratic reduces a RationalFunc by substituting y² → S
// where y is the algebraic variable with minimal poly y² = S(x)
// This simplifies expressions like (-x² - y² + 2)/(4*y) to 1/(4*y) when y²=1-x²
func reducePolyByQuadratic(r *RationalFunc, yVar string, S *RationalFunc) *RationalFunc {
	if r == nil {
		return nil
	}

	// Create substitution: y² → S
	// For the numerator and denominator, replace instances of y² with S
	// This is done by iterating through terms and reducing high powers of y

	// For simplicity, create a PolyOverField view and reduce modulo minPoly
	// A simpler approach: for quadratic extension, any rational can be written as (a + b*y)/(c + d*y)
	// where a, b, c, d ∈ ℚ(x)

	numReduced := reducePolyMVByQuadraticRF(r.Num, yVar, S)
	denReduced := reducePolyMVByQuadraticRF(r.Den, yVar, S)

	if numReduced == nil || denReduced == nil || denReduced.IsZero() {
		return r
	}

	return numReduced.Div(denReduced).Simplify()
}

// reducePolyMVByQuadraticRF substitutes y² → S in p and returns the exact RationalFunc result.
func reducePolyMVByQuadraticRF(p *PolyMV, yVar string, S *RationalFunc) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}
	if S == nil || S.IsZero() || S.Den == nil || S.Den.IsZero() {
		return nil
	}
	// If p doesn't contain yVar, it is constant under this substitution.
	if !polyMVContainsVar(p, yVar) {
		return NewRationalFunc(p, polyOne)
	}

	result := rationalZero
	if p.Const != nil && p.Const.Sign() != 0 {
		result = result.Add(NewRationalConst(new(big.Rat).Set(p.Const)))
	}

	if p.Var == yVar {
		yRF := NewRationalFunc(NewPolyVar(yVar), polyOne)
		for t := p.Head; t != nil; t = t.Next {
			if t == nil {
				continue
			}
			coeffRF := reducePolyMVByQuadraticRF(t.Coeff, yVar, S)
			if coeffRF == nil || coeffRF.IsZero() {
				continue
			}
			termRF := coeffRF
			if t.Exp >= 2 {
				termRF = termRF.Mul(powRationalFunc(S, t.Exp/2))
				if t.Exp%2 == 1 {
					termRF = termRF.Mul(yRF)
				}
			} else if t.Exp == 1 {
				termRF = termRF.Mul(yRF)
			}
			result = result.Add(termRF)
		}
		return result.Simplify()
	}

	// p is in another variable: preserve powers of that variable with reduced coefficients.
	for t := p.Head; t != nil; t = t.Next {
		if t == nil {
			continue
		}
		coeffRF := reducePolyMVByQuadraticRF(t.Coeff, yVar, S)
		if coeffRF == nil || coeffRF.IsZero() {
			continue
		}
		varPow := NewPolyConst(big.NewRat(1, 1))
		for i := 0; i < t.Exp; i++ {
			varPow = varPow.Mul(NewPolyVar(p.Var))
		}
		termRF := coeffRF.Mul(NewRationalFunc(varPow, polyOne))
		result = result.Add(termRF)
	}
	return result.Simplify()
}

// solveQuadraticDE solves 2*S*Q' + S'*Q + 2*c = 2*R for polynomial Q and constant c.
// This is used for limited integration in quadratic extensions like arcsin/arccos.
//
// The ansatz differentiates Q = Σ q_j x^j as d/dx with CONSTANT q_j, and Bronstein's (5.13)
// (printed p.158) needs c ∈ Const(k). Both hold only when every coefficient of S and R is a
// constant of D, so the solver declines otherwise: a coefficient carrying another monomial of the
// tower (S = x^2*(log(x)+1)^2 for Dt = 1/(x*(log(x)+1))) made c non-constant and sent
// IntegratePrimitivePolynomial into a cycle (Ferratica-328du, review finding P3).
func solveQuadraticDE(S, R *PolyOverField, D *DiffOperator, baseVar string) (*PolyOverField, *RationalFunc, bool) {
	for _, P := range []*PolyOverField{S, R} {
		for i := 0; i <= P.Degree(); i++ {
			if coef := coeffAtPolyOverField(P, i); coef != nil && !IsConstantWithDerivation(coef, D) {
				return nil, nil, false
			}
		}
	}
	// Let deg(S) = s, deg(R) = r, deg(Q) = q
	// LHS degree is max(s+q-1, s-1+q) = s+q-1 (assuming Q' reduces degree by 1)
	// RHS degree is r
	// So q = r - s + 1

	s := S.Degree()
	r := R.Degree()
	qDeg := r - s + 1

	if qDeg < 0 {
		// Possibly q=0? If so s-1 = r.
		// Or if c term balances degree?
		// c is degree 0.
		// If r=0, s=2 -> qDeg=-1. 2c = 2R might be possible if LHS(Q terms)=0.
		qDeg = 0
	}

	// We'll solve by undetermined coefficients
	// Q = sum(q_i * x^i) for i=0 to qDeg
	// c is another unknown

	// Total unknowns: qDeg + 1 (for Q) + 1 (for c) = qDeg + 2
	numUnknowns := qDeg + 2

	// Equation: 2*S*Q' + S'*Q = 2*R - 2*c
	// Note: We move c to RHS for the system set up or keep it on LHS.
	// Let's rewrite as linear system for [q_0, ..., q_n, c]

	// Max degree of the equation: max(s+qDeg-1, r, 0)
	// Actually we know s+qDeg-1 = r. So degree is r.
	// We need to check coeffs up to degree r.
	// Number of equations = r + 1.

	maxEqDeg := r
	if s+qDeg-1 > maxEqDeg {
		maxEqDeg = s + qDeg - 1
	}

	// Build system
	// Using RFMatrix to handle RationalFunc coefficients (not just big.Rat).
	// This allows R to have polynomial coefficients (e.g. R=x for x*arcsin(x)).

	rows := maxEqDeg + 1
	cols := numUnknowns

	mat := NewRFMatrix(rows, cols)
	rhs := make([]*RationalFunc, rows)
	for i := range rhs {
		rhs[i] = rationalZero
	}

	// Helper constant 2
	two := NewRationalConst(big.NewRat(2, 1))

	// Fill RHS 2*R
	for i := 0; i <= r; i++ {
		rc := coeffAtPolyOverField(R, i)
		if rc != nil && !rc.IsZero() {
			rhs[i] = rc.Mul(two)
		}
	}

	// Fill LHS Q terms
	// Q = sum q_j x^j
	// Q' = sum j*q_j x^(j-1)
	// Term: 2*S*Q'
	// Coeff of x^k in 2*S*Q' comes from sum_j (2 * S_{k-(j-1)} * j * q_j)
	//
	// Term: S'*Q = (sum i*s_i x^(i-1)) * (sum q_j x^j)
	// Coeff of x^k in S'*Q comes from sum_j ( (S')_{k-j} * q_j )
	// S'_{m} = (m+1)*s_{m+1}

	for k := 0; k <= maxEqDeg; k++ {
		// For each unknown q_j (0 <= j <= qDeg)
		for j := 0; j <= qDeg; j++ {
			// Contribution from 2*S*Q'
			// Q' term has power j-1. Need S term with power k-(j-1) = k-j+1.
			if j > 0 {
				sidx := k - j + 1
				if sidx >= 0 && sidx <= s {
					sc := coeffAtPolyOverField(S, sidx)
					if sc != nil && !sc.IsZero() {
						// 2 * sc * j
						// factor = 2*j
						factor := NewRationalConst(big.NewRat(int64(2*j), 1))
						term := sc.Mul(factor)

						current := mat.Get(k, j)
						mat.Set(k, j, current.Add(term))
					}
				}
			}

			// Contribution from S'*Q
			// Q term j. Need S' term k-j.
			// S' term m coeff is (m+1)*s_{m+1}
			sprodIdx := k - j
			if sprodIdx >= 0 && sprodIdx < s { // degree of S' is s-1
				sc := coeffAtPolyOverField(S, sprodIdx+1)
				if sc != nil && !sc.IsZero() {
					// (sprodIdx+1) * sc
					factor := NewRationalConst(big.NewRat(int64(sprodIdx+1), 1))
					term := sc.Mul(factor)

					current := mat.Get(k, j)
					mat.Set(k, j, current.Add(term))
				}
			}
		}

		// Coeff of c (last column)
		// Term 2*c contributes to x^0 equation only
		if k == 0 {
			mat.Set(0, cols-1, two)
		}
	}

	// Solve linear system
	solution, err := SolveLinearSystem(mat, rhs)
	if err != nil {
		return nil, nil, false
	}

	// Reconstruct Q
	Q := NewPolyOverFieldZero()
	for j := 0; j <= qDeg; j++ {
		val := solution[j]
		if !val.IsZero() {
			Q = Q.Add(NewPolyOverFieldMonomial(baseVar, val, j))
		}
	}

	// Extract c
	cVal := solution[cols-1]
	if !IsConstantWithDerivation(cVal, D) {
		return nil, nil, false
	}

	return Q, cVal, true
}
