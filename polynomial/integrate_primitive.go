package polynomial

import (
	"errors"
	"fmt"
)

// IntegratePrimitiveResult holds the result of integrating a function in a
// primitive extension.
type IntegratePrimitiveResult struct {
	// G is the integral: f - D(G) ∈ k if Elementary is true
	// G is represented as (GNum, GDen) where G = GNum/GDen
	GNum *PolyOverField
	GDen *PolyOverField

	// Elementary is true if f has an elementary integral over k(t),
	// false if f does not have an elementary integral
	Elementary bool

	// LogParts contains the logarithmic part of the integral from ResidueReduce
	LogParts []LogPart

	// BaseResult holds any integrated residue that lies in the subfield k.
	// This is lifted as a constant when forming the final result.
	BaseResult *IntegrationResult

	// NonElementaryReason carries the proof of a DECIDED negative from
	// IntegratePrimitivePolynomialResult (Ferratica-3x01z); empty otherwise.
	NonElementaryReason string

	// Certificate, set when Elementary is false because ResidueReduce found r_n not constant, is
	// the proof (Theorem 5.6.1(ii), p.149). Steps mode reads it (Ferratica-2tlmv); the
	// shipped classification reads it only through residueCriterionFailed.
	Certificate *NoSolutionCertificate

	// residueCriterionFailed reports that Certificate is THIS call's residue criterion (step 3 of
	// the box, p.160) and not a certificate passed up from the polynomial part or from the
	// subfield integration of its residual, which prove a statement about another integrand.
	residueCriterionFailed bool

	// coefficientFieldProof is the verdict proved for the remainder p - Dq in k
	// (coefficient_field_proof.go).
	coefficientFieldProof string
}

// IntegratePrimitive integrates an element f ∈ k(t) where t is a primitive
// monomial over k.
//
// Given f = fNum/fDen ∈ k(t) and a derivation D, this function returns:
//   - If Elementary = true: g such that f - Dg ∈ k
//   - If Elementary = false: f does not have an elementary integral over k(t)
//
// This implements the algorithm from Bronstein Section 5.8 (page 160):
//
//	IntegratePrimitive(f, D)
//	  (g_1, h, r) <- HermiteReduce(f, D)
//	  (g_2, β) <- ResidueReduce(h, D)
//	  if β = 0 then return (g_1 + g_2, 0)
//	  (q, β) <- IntegratePrimitivePolynomial(h - Dg_2 + r, D)
//	  return (g_1 + g_2 + q, β)
//
// Note: The algorithm assumes that the problem of limited integration w.r.t. Dt
// for elements of k is decidable, and that Dt is not the derivative of an element
// of k (i.e., t is truly primitive).
func IntegratePrimitive(fNum, fDen *PolyOverField, D *DiffOperator) (*IntegratePrimitiveResult, error) {
	return IntegratePrimitiveWithField(fNum, fDen, D, nil)
}

// IntegratePrimitiveWithField integrates in a primitive extension using a field-aware
// constant checker when available.
func IntegratePrimitiveWithField(fNum, fDen *PolyOverField, D *DiffOperator, field *DifferentialField) (*IntegratePrimitiveResult, error) {
	if D == nil {
		return nil, fmt.Errorf("IntegratePrimitive: DiffOperator must not be nil")
	}

	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)

	if fDen.IsZero() {
		return nil, fmt.Errorf("IntegratePrimitive: denominator cannot be zero")
	}

	// Split off the polynomial quotient so Hermite reduction works on the proper fraction
	// (remainder / fDen). This prevents double-counting the polynomial part later.
	quotient := NewPolyOverFieldZero()
	remainder := fNum
	if q, rem, err := PolyDivide(fNum, fDen); err == nil {
		quotient = q
		remainder = rem
	}

	// Step 1: (g_1, h, r) <- HermiteReduce(f, D)
	// HermiteReduce returns (g_num, g_den, h_num, h_den) where:
	// - g = g_num/g_den is the rational part
	// - h = h_num/h_den is the reduced part with square-free denominator
	// The polynomial part r comes from polynomial division of fNum by fDen
	rec := field.recorder() // steps mode: nil outside a derivation run (steps_cases.go)
	hermiteStep := beginPrimitiveHermite(rec, remainder, fDen, quotient)
	g1Num, g1Den, hNum, hDen, err := hermiteReduceStep(remainder, fDen, D, hermiteStep)
	if err != nil {
		rec.End(hermiteStep)
		return nil, fmt.Errorf("IntegratePrimitive: HermiteReduce failed: %w", err)
	}
	endPrimitiveHermite(rec, hermiteStep, g1Num, g1Den, hNum, hDen, quotient)

	// Compute the polynomial part r = fNum div fDen (quotient of polynomial division)
	r := quotient

	// Step 2: Check for the special case h = c·Dt/t before calling ResidueReduce.
	// If h = (c·Dt)/t for some constant c in k, then ∫h dt = c·ln(t).
	// This avoids ResidueReduce which can fail when coefficients are in k(x).
	var logParts []LogPart
	var isElementary bool
	var residueCert *NoSolutionCertificate
	residueDecided := false // by functionResidueReduce
	if logPart, ok := tryLogarithmicDerivative(hNum, hDen, D); ok {
		// We still must integrate the polynomial quotient r (from the original division),
		// e.g. (t+1)/(x*t) = 1/x + 1/(x*t) where 1/x integrates to t in the log tower.
		logParts = splitLogPartContent([]LogPart{logPart}, D)
		isElementary = true
		recordPrimitiveLogDerivativeShortcut(rec, logPart)
	} else if exact := residueReduceAtPoints(hNum, hDen, D, field, hDen.Var); exact != nil {
		logParts, isElementary, residueCert = exact.parts, exact.elementary, exact.cert
		hNum, hDen = exact.num, exact.den
		g1Num, g1Den = exact.rationalPart(g1Num, g1Den, hDen.Var)
		residueDecided = true
	} else {
		// Step 2 (continued): (g_2, β) <- ResidueReduce(h, D)
		// ResidueReduce returns logarithmic parts and a boolean indicating if elementary. The
		// field is passed only in a derivation run, so that ResidueReduce records its step; the
		// shipped run keeps passing none.
		var err error
		logParts, isElementary, residueCert, err = residueReduceCertified(hNum, hDen, D, recordingField(field))
		if err != nil {
			if errors.Is(err, errPolynomialCoefficientWorkBudget) {
				// The residue box stopped at its coefficient-work guard: a decline, never a
				// verdict (as in the hyperexponential case, Ferratica-uyrl1).
				return nil, fmt.Errorf("IntegratePrimitive: ResidueReduce was not decided within its work budget: %w: %w", ErrRischDEUndecided, err)
			}
			return nil, fmt.Errorf("IntegratePrimitive: ResidueReduce failed: %w", err)
		}
		if !isElementary {
			if exact := functionResidueReduce(hNum, hDen, D, field, hDen.Var); exact != nil {
				// Over a k with an algebraic function generator only the exact reduction decides.
				logParts, isElementary, residueCert = exact.parts, exact.elementary, exact.cert
				hNum, hDen = exact.num, exact.den
				g1Num, g1Den = exact.rationalPart(g1Num, g1Den, hDen.Var)
				residueDecided = true
			}
		}
		if !isElementary && !residueDecided {
			hNum, logParts, isElementary, residueCert, err = confirmResidueCriterionInField(hNum, hDen, D, field, logParts, residueCert)
			if err != nil {
				return nil, fmt.Errorf("IntegratePrimitive: ResidueReduce failed: %w", err)
			}
			if isElementary {
				g1Num, g1Den = reduceHermitePartModuloField(g1Num, g1Den, field)
			}
		}
	}

	// Step 3: if β = 0 then return (g_1 + g_2, 0)
	if !isElementary {
		// The integral is not elementary: the residue criterion fails (Theorem 5.6.1(ii)). Without a
		// certificate the failure is only a decline.
		if !residueDecided {
			residueCert = residueCertificateInField(residueCert, hNum, hDen, D, field)
		}
		return &IntegratePrimitiveResult{
			GNum:                   g1Num,
			GDen:                   g1Den,
			Elementary:             false,
			LogParts:               logParts,
			Certificate:            residueCert,
			residueCriterionFailed: residueCert != nil,
		}, nil
	}

	// Step 4: (q, β) <- IntegratePrimitivePolynomial(h - Dg_2 + r, D)
	//
	// Compute the polynomial projection of h - Dg₂ + r explicitly. By Theorem 5.6.1 the proper
	// part of Dg₂ cancels h, so h - Dg₂ = (polynomial part of h) - (polynomial part of Dg₂).
	// For a primitive t the polynomial part of D(S)/S is D(lc_t S)/lc_t S ∈ k, which is NONZERO
	// whenever a log argument S is not monic (Bronstein Example 5.6.3, printed pp.153-154, makes
	// S monic optional). It must be subtracted and integrated, never skipped
	// (Ferratica-pqu2o, review finding P1).
	polyPart := NewPolyOverFieldZero()
	if hQuot, _, divErr := PolyDivide(hNum, hDen); divErr == nil && hQuot != nil {
		polyPart = polyPart.Add(hQuot)
	}

	// Subtract the polynomial part of Dg₂, computed exactly as a trace over each residue
	// algebra k[z]/(s(z)) (logPartsDerivativePolynomialPart). If it cannot be formed exactly the
	// remainder is unknown, so decline rather than integrate a wrong remainder.
	extTVar := hDen.Var
	if field != nil {
		if topExt := field.GetTopExtension(); topExt != nil && topExt.Var != "" {
			extTVar = topExt.Var
		}
	}
	dg2Poly, dg2Err := logPartsDerivativePolynomialPart(logParts, D, extTVar)
	if dg2Err != nil {
		return nil, fmt.Errorf("IntegratePrimitive: polynomial part of Dg2 (h - Dg2 + r) not computable: %w", dg2Err)
	}
	polyPart = polyPart.Sub(dg2Poly)

	// Add the polynomial quotient from the original integrand.
	polyPart = polyPart.Add(r)

	// 1. Integrate the polynomial part
	// Note: We need to pass the primitive variable name (topExt.Var) explicitly
	// to prevent recursion from switching variables when the polynomial degree
	// drops to zero.
	extVar := ""
	if field != nil {
		if topExt := field.GetTopExtension(); topExt != nil {
			extVar = topExt.Var
		}
	}

	polyResult, err := IntegratePrimitivePolynomialWithField(polyPart, D, field, extVar)
	if err != nil {
		return nil, fmt.Errorf("IntegratePrimitivePolynomial failed: %w", err)
	}

	if !polyResult.Elementary {
		return &IntegratePrimitiveResult{
			GNum:                g1Num,
			GDen:                g1Den,
			Elementary:          false,
			LogParts:            logParts,
			NonElementaryReason: polyResult.NonElementaryReason,
			Certificate:         polyResult.Certificate,
		}, nil
	}

	var baseResult *IntegrationResult
	if polyResult.Residual != nil && !polyResult.Residual.IsZero() {
		if field == nil || len(field.Extensions) == 0 {
			// Without the tower there is no coefficient field to integrate p - Dq ∈ k in. That
			// proves nothing about it: decline (Ferratica-no1e4, review finding H3).
			return nil, rdeUndecidedError("IntegratePrimitive: no coefficient field to integrate the residual %v in", polyResult.Residual)
		}

		var err error
		baseResult, err = integrateInSubfield(polyResult.Residual, NewPolyOverFieldConst(rationalOne), field, NoOpTracer{})
		if err != nil {
			return nil, err
		}
		if baseResult == nil || !baseResult.IsElementary {
			return &IntegratePrimitiveResult{
				GNum:        g1Num,
				GDen:        g1Den,
				Elementary:  false,
				LogParts:    logParts,
				Certificate: subfieldResidualCertificate(field, baseResult),

				coefficientFieldProof: provenInCoefficientField(baseResult),
			}, nil
		}
	}

	// Step 5: return (g_1 + g_2 + q, β)
	// Combine g1 (rational) with q (polynomial)
	// g1 = g1Num/g1Den
	// q = polyResult.Q (polynomial, so denominator is 1)

	// Result = g1Num/g1Den + q = (g1Num + q*g1Den) / g1Den
	qTimesG1Den := polyResult.Q.Mul(g1Den)
	resultNum := g1Num.Add(qTimesG1Den)
	resultDen := g1Den

	return &IntegratePrimitiveResult{
		GNum:       resultNum,
		GDen:       resultDen,
		Elementary: true,
		LogParts:   logParts,
		BaseResult: baseResult,
	}, nil
}

// confirmResidueCriterionInField re-decides a failed residue criterion in k itself
// (Ferratica-vw8l4).
//
// Theorem 5.6.1 (Bronstein, printed p.149, Bronstein/Images/Chapter 5/page_165.png) takes a, d in
// k[t] with gcd(a, d) = 1 and forms r = resultant_t(a - zDd, d) in k[z]; part (ii) concludes "not
// elementary" from r_n not in k. When k has algebraic generators y_i, the shipped run writes the
// elements of k over Q(x, y_1, ...) with the y_i free and calls ResidueReduce without the field, so
// the resultant and its splitting are computed over that free field. An element that vanishes modulo
// the minimal polynomials of the y_i then looks nonzero: the PRS and SplitFactor see a "normal"
// factor, and r_n "not in k" is a statement about the free field, not about k. It proved nothing.
// Example: for 1/((1-c^2*x^2)*(a+b*log((1-c*x)/sqrt(1-c^2*x^2)))^2), an unreduced Dt made Hermite
// reduction leave h = 0 written as a nonzero fraction in y1, and the integral, 1/(b*c*(a+b*t)), was
// "proved" non-elementary.
//
// A positive answer computed over the free field needs no such check: its identities map to k(t)
// under y_i -> y_i and are verified by differentiation afterwards. Only the negative is re-decided:
//   - the numerator of h is reduced modulo the tower (ReducePolyOverFieldModuloField, the quotient
//     field of Trager Ch.1, printed p.245). If it is zero, h = 0: there is no logarithmic part and
//     the criterion holds trivially (the box on printed p.153 returns b = 1 when a = 0);
//   - otherwise ResidueReduce runs again WITH the field, so its subresultant PRS reduces every
//     coefficient modulo the tower, and its verdict replaces the first one.
//
// Without algebraic relations in the tower (fieldHasAlgebraicExtension false) the free field IS k and
// the first verdict stands. In a derivation run the first call already had the field.
//
// Writing η = D(t) modulo the tower in the builder also fixed the example, but the rationalized
// representative made RUBI rows such as log(c*(d+e*x^(1/2))^p)/(f+g*x^2) 10-40x slower, so the
// builder keeps Df/f as computed and the negative is re-decided here instead.
func confirmResidueCriterionInField(
	hNum, hDen *PolyOverField,
	D *DiffOperator,
	field *DifferentialField,
	logParts []LogPart,
	cert *NoSolutionCertificate,
) (*PolyOverField, []LogPart, bool, *NoSolutionCertificate, error) {
	if !fieldHasAlgebraicExtension(field) || recordingField(field) != nil {
		return hNum, logParts, false, cert, nil
	}
	// Either failure below leaves the free-field verdict unconfirmed in k: an undecided decline,
	// never "not elementary" (CLAUDE.md: declining is not a proof).
	reduced, err := ReducePolyOverFieldModuloField(hNum, field)
	if err != nil || reduced == nil {
		return nil, nil, false, nil, fmt.Errorf("%w: the residue criterion failed over the free field and h could not be reduced modulo the tower: %w",
			ErrRischDEUndecided, errOrNilResult(err))
	}
	if reduced.IsZero() {
		return reduced, nil, true, nil, nil
	}
	parts, elementary, fieldCert, err := residueReduceCertified(reduced, hDen, D, field)
	if err != nil {
		return nil, nil, false, nil, fmt.Errorf("%w: the residue criterion failed over the free field and could not be re-decided in k: %w",
			ErrRischDEUndecided, err)
	}
	return reduced, parts, elementary, fieldCert, nil
}

// reduceHermitePartModuloField writes the Hermite part g = gNum/gDen with every coefficient reduced
// modulo the minimal polynomials of the tower (Ferratica-vw8l4). It runs only where
// confirmResidueCriterionInField overturned the free-field verdict: there g was formed from the same
// representatives that hid a zero, e.g. y1^2 in place of 1 - c^2*x^2, and printed that way it is too
// large for the verifier. Each coefficient is replaced by an equal element of k, so g is unchanged as
// an element of k(t). A reduction that fails, or a denominator that reduces to zero, keeps g as it was.
func reduceHermitePartModuloField(gNum, gDen *PolyOverField, field *DifferentialField) (*PolyOverField, *PolyOverField) {
	if gNum == nil || gDen == nil || gNum.IsZero() {
		return gNum, gDen
	}
	num, err := ReducePolyOverFieldModuloField(gNum, field)
	if err != nil || num == nil {
		return gNum, gDen
	}
	den, err := ReducePolyOverFieldModuloField(gDen, field)
	if err != nil || den == nil || den.IsZero() {
		return gNum, gDen
	}
	return num, den
}

// errReductionReturnedNil reports a tower reduction that returned neither a result nor an error.
var errReductionReturnedNil = errors.New("tower reduction returned no result")

// errOrNilResult is err, or errReductionReturnedNil when err is nil, so that a wrapping %w always
// has a cause.
func errOrNilResult(err error) error {
	if err == nil {
		return errReductionReturnedNil
	}
	return err
}

// subfieldResidualCertificate returns the proof that the residual p - Dq ∈ k left by
// IntegratePrimitivePolynomial has no elementary integral over k(t), or nil when there is none
// (Ferratica-91se7).
//
// Bronstein, printed p.136 (Bronstein/Images/Chapter 5/page_152.png): "If t is elementary over k,
// then having an elementary integral over k(t) is equivalent to having an elementary integral over
// k." The box on p.160 leaves f - Dg ∈ k with g elementary over k(t), so ∫f is elementary over k(t)
// iff ∫(f - Dg) is elementary over k, and a decided negative of the subfield integrator for f - Dg
// is a negative for f. It is the same step the hyperexponential case takes for its degree-0 term
// (fallbackCoupledIntegrate, "the coefficient-field integrator answered this very question").
//
// Two limits. First, the equivalence needs t elementary over k: a logarithm (Definition 5.1.3,
// p.133: Dt = Db/b with b ∈ k*). For a nonelementary primitive (erf, Ei, Li_2, ...) p.136 adds
// that the reduction "cannot however always provide a proof", so nothing is carried. Second, only
// the structured certificate of a decided negative is carried, never a bare "not elementary"
// (a failure to decide, which the hypertangent case refuses to launder in the same way,
// integrate_hypertan.go) and never NonElementaryReason. The certificate does not change how an
// outcome is classified or printed; it lets the service see the Theorem 5.8.1 obstruction
// (hasPrimitiveLimitedIntegrationObstruction), run the polylogarithm route first and skip the
// elementary-only searches. Without it RUBI 3.3's x^3*(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))
// spent 90 of its 100 s in three parallel-Risch solves that a proof had already ruled out.
func subfieldResidualCertificate(field *DifferentialField, base *IntegrationResult) *NoSolutionCertificate {
	if field == nil || base == nil || base.IsElementary || base.NonElementaryCertificate == nil {
		return nil
	}
	top := field.GetTopExtension()
	if top == nil || top.Type != ExtensionLog {
		return nil
	}
	return base.NonElementaryCertificate
}

// tryLogarithmicDerivative checks if hNum/hDen = c·Dt/t for some constant c in k.
// If so, returns LogPart{c, t} representing the integral c·ln(t).
//
// This handles the common case ∫ 1/(x·ln(x)) dx = ln(ln(x)) where:
// - t = ln(x), so Dt = 1/x
// - The integrand is 1/(x·t) = (1/x)/t = Dt/t
// - The integral is ln(t) = ln(ln(x))
func tryLogarithmicDerivative(hNum, hDen *PolyOverField, D *DiffOperator) (LogPart, bool) {
	// hDen must be a first-degree polynomial in t (i.e., just "t" or "c*t" for constant c)
	if hDen.Degree() != 1 {
		return LogPart{}, false
	}

	// Get the field variable (main variable of hDen)
	fieldVar := hDen.Var
	if fieldVar == "" {
		return LogPart{}, false
	}

	// Check that hDen = t (monic, no constant term)
	// hDen should be of the form: a*t + b where we want a=1 (or constant), b=0
	lcDen := hDen.LeadingCoeff()
	constDen := hDen.Const
	if constDen != nil && !constDen.IsZero() {
		// Denominator has a constant term like (t + c), not just t
		// We could potentially handle this case but for now, skip it
		return LogPart{}, false
	}

	// Compute Dt
	tVar := NewPolyOverFieldVar(fieldVar)
	Dt, err := D.DerivPolyOverField(tVar)
	if err != nil || Dt.IsZero() {
		return LogPart{}, false
	}

	// We need hNum = c * Dt * lcDen for some constant c
	// Since hDen has leading coefficient lcDen, and hDen = lcDen * t,
	// we have hNum/hDen = hNum/(lcDen*t), and we want this to equal c*Dt/t,
	// so hNum = c * Dt * lcDen

	// For the common case where lcDen = 1 (monic), hNum should equal c * Dt

	// Check if hNum is a scalar multiple of Dt
	// This is true if hNum.Degree() == Dt.Degree() and the ratio of coefficients is constant

	if hNum.Degree() != Dt.Degree() {
		return LogPart{}, false
	}

	// For both to be constants (degree 0), the ratio is just the constant values
	if hNum.Degree() == 0 && Dt.Degree() == 0 {
		// hNum = c, Dt = d, check if hNum/lcDen = c * Dt, i.e., c = ratio * d * lcDen
		// Actually we want hNum = c * Dt * lcDen
		// So c = hNum / (Dt * lcDen)
		DtCoeff := Dt.Const
		hNumCoeff := hNum.Const
		if DtCoeff == nil || DtCoeff.IsZero() {
			return LogPart{}, false
		}

		// c = hNumCoeff / (DtCoeff * lcDen)
		denominator := DtCoeff.Mul(lcDen)
		if denominator.IsZero() {
			return LogPart{}, false
		}

		c := hNumCoeff.Div(denominator)
		// c must be constant in k (D(c) = 0). Otherwise this is not a logarithmic derivative.
		if dC := D.DerivRationalFunc(c); dC != nil && !dC.IsZero() && !IsZeroConstant(dC) {
			return LogPart{}, false
		}

		// Create the LogPart: c * ln(t)
		// The polynomial representing c is just the constant c
		cPoly := NewPolyOverFieldConst(c)

		// IMPORTANT: the argument must be the monic tower variable t (not lcDen*t).
		//
		// Even if hDen is a scalar multiple of t (e.g., x*t), ln(lcDen*t) adds ln(lcDen),
		// which is NOT an additive constant when lcDen depends on the base variable.
		// Returning t ensures D(c*ln(t)) = c*Dt/t matches hNum/hDen exactly.
		return LogPart{
			CoeffPoly: cPoly,
			ArgPoly:   tVar,
		}, true
	}

	// For non-constant cases, we'd need more sophisticated comparison
	// For now, only handle the constant case which covers ∫ 1/(x·t) dx
	return LogPart{}, false
}
