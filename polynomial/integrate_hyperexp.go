package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// residueReduceHyperexpFn is the residue box of the hyperexponential case and a test seam. It
// returns the residue criterion's certificate (Theorem 5.6.1(ii), p.149) in shipped runs too, so
// that the proof reaches the request boundary (Ferratica-5dyme).
var residueReduceHyperexpFn = func(a, d *PolyOverField, D *DiffOperator, tracers ...Tracer) ([]LogPart, bool, *NoSolutionCertificate, error) {
	return residueReduceCertified(a, d, D, nil, tracers...)
}

// rischDEGeneralFn is RischDEGeneral as called by the hyperexponential polynomial and coupled
// integrators and by rischDEWithObstruction. It is a variable only so tests can make the coefficient
// Risch DE undecided and check that no caller turns that into a non-elementary verdict
// (Ferratica-no1e4).
var rischDEGeneralFn = RischDEGeneral

// IntegrateHyperexponentialResult holds the result of hyperexponential integration.
type IntegrateHyperexponentialResult struct {
	PolyPart     *PolyOverField // Polynomial part of the integral (from integrating polynomial part of integrand)
	GNum         *PolyOverField // Numerator of the rational part
	GDen         *PolyOverField // Denominator of the rational part
	LogParts     []LogPart      // Logarithmic parts: sum of c_i * log(v_i)
	ExpLogParts  []ExpLogPart   // Exponential-logarithmic parts: sum of log_i * exp(x)^n
	IsElementary bool           // True if the integral is elementary
	// Certificate (steps mode) says why the integral is not elementary when that was PROVED by a
	// decided Risch differential equation (IntegrateHyperexponentialPolynomial, Bronstein p.162,
	// Theorem 5.9.1). It is data: IsElementary is the verdict. Nil when the integral is elementary
	// and when the non-elementary verdict has no certificate here (a ResidueReduce verdict).
	Certificate *NoSolutionCertificate

	// residueCriterionCert is THIS call's failed residue criterion (ResidueReduce returned b = 0 on
	// the normal part of the Hermite remainder, Theorem 5.6.1(ii), printed p.149), kept apart from
	// Certificate, which may be the polynomial part's and proves a statement about another
	// integrand. The shipped verdict reads it only through hyperexpResidueCriterionProofFor
	// (residue_criterion_verdict.go, Ferratica-5dyme).
	residueCriterionCert *NoSolutionCertificate
}

// ExpLogPart represents a term of the form log(...) * exp(x)^n.
// This arises from coupled integration when integrating c·exp(x)^n
// where the integral of c in the subfield contains log terms.
type ExpLogPart struct {
	LogPart  LogPart // The logarithmic part (coefficient * log(argument))
	ExpPower int     // The power of the exponential: exp(x)^n
	ExpVar   string  // The variable name for exp (e.g., "t1" for exp(x))
}

// IntegrateHyperexponential implements the algorithm from Bronstein Chapter 5
// for integrating rational functions over a hyperexponential monomial.
//
// Given f = fNum/fDen ∈ k(t) where t is a hyperexponential monomial over k
// (i.e., Dt/t = η ∈ k), returns the integral ∫f dt if it is elementary.
//
// The algorithm:
// 0. Euclidean division: fNum/fDen = P + A/B where deg(A) < deg(B)
// 1. Integrate polynomial part P using IntegrateHyperexponentialPolynomial
// 2. Apply Hermite reduction to A/B to get g + h where h has square-free denominator
// 3. Apply residue reduction to handle the logarithmic part of h
func IntegrateHyperexponential(fNum, fDen *PolyOverField, field *DifferentialField, fieldVar string) (*IntegrateHyperexponentialResult, error) {
	return integrateHyperexponentialWithResidualAfterLogs(fNum, fDen, field, fieldVar, hyperexpResidualAfterLogs)
}

func integrateHyperexponentialWithResidualAfterLogs(
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	fieldVar string,
	residualAfterLogs func(hNum, hDen, dg2Num, dg2Den *PolyOverField) (*PolyOverField, *PolyOverField),
) (*IntegrateHyperexponentialResult, error) {
	if residualAfterLogs == nil {
		residualAfterLogs = hyperexpResidualAfterLogs
	}
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)

	if fDen.IsZero() {
		return nil, fmt.Errorf("IntegrateHyperexponential: zero denominator")
	}

	// Extract the derivation operator from the field
	D := field.DerivOp

	// Quick check: Is the integrand exactly D(t) (i.e., t * η where η = D(arg) for t = exp(arg))?
	// This handles cases like ∫ x^x * (1 + log(x)) dx = x^x
	// where t = exp(x*log(x)) and D(t) = t * (1 + log(x))
	if topExt := field.GetTopExtension(); topExt != nil && topExt.Type == ExtensionExp && topExt.Deriv != nil {
		// D(t) = D(arg) * t for t = exp(arg)
		// So D(t)/t = D(arg) = η
		// If integrand = t * η, then ∫ t*η dx = t
		Dt := topExt.Deriv
		// Convert integrand to RationalFunc for comparison
		if integrandRat, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen); err == nil {
			DtSimplified := Dt.Simplify()

			// Check if integrand equals D(t)
			diff := integrandRat.Sub(DtSimplified).Simplify()
			if diff.IsZero() {
				// The integrand is exactly D(t), so integral is t
				tPoly := NewPolyOverFieldVar(fieldVar)
				return &IntegrateHyperexponentialResult{
					PolyPart:     tPoly,
					GNum:         NewPolyOverFieldZero(),
					GDen:         NewPolyOverFieldConst(NewRationalOne()),
					IsElementary: true,
				}, nil
			}
		}
	}

	// Special-case: exp(sqrt(a*x+b))^n with constant a. Not the book's algorithm: skipped in a
	// faithful (steps-mode) run.
	if field.isFaithful() {
		// the book's IntegrateHyperexponential below
	} else if special, ok, err := tryIntegrateExpOfAffineSqrtMonomial(fNum, fDen, field, fieldVar); err != nil {
		return nil, err
	} else if ok {
		return special, nil
	}

	// Keith Chapter 22 (Algorithms 22.14/22.19): exact hyperexponential-over-rational
	// solver. This path applies when the tower is Q(x) -> Q(x)(exp(...)) and the
	// entire integrand is a single hyperexponential element. Not the book's algorithm: skipped
	// in a faithful (steps-mode) run.
	if field.isFaithful() {
		// the book's IntegrateHyperexponential below
	} else if azResult, ok, err := tryIntegrateHyperexponentialAZ(fNum, fDen, field, fieldVar); err != nil {
		return nil, err
	} else if ok {
		return azResult, nil
	}

	// Fast path: Laurent polynomial in the hyperexponential monomial.
	// This handles cases where fDen is a single monomial c*t^m (e.g., sinh(x)^n after
	// rewriting in terms of E = exp(x)), so fNum/fDen expands as Σ c_k * t^k with k∈ℤ.
	if fast, ok, err := tryIntegrateHyperexponentialLaurent(fNum, fDen, field, fieldVar); err != nil {
		return nil, err
	} else if ok {
		return fast, nil
	}

	// Step 0: Euclidean division to separate polynomial part from proper fraction

	// fNum/fDen = P + A/fDen where deg(A) < deg(fDen)
	P, A, err := PolyDivide(fNum, fDen)
	if err != nil {
		return nil, fmt.Errorf("IntegrateHyperexponential: Euclidean division failed: %w", err)
	}

	// Step 1: Integrate the polynomial part P
	polyPart, polyLogParts, polyExpLogParts, polyRemainderElementary, polyCert, err := integrateHyperexpPolyPart(P, field, fieldVar)
	if err != nil {
		return nil, err
	}

	// If the proper fraction A/fDen is zero, return with polynomial results
	if A.IsZero() {
		return &IntegrateHyperexponentialResult{
			PolyPart:     polyPart,
			GNum:         NewPolyOverFieldZero(),
			GDen:         NewPolyOverFieldConst(NewRationalOne()),
			LogParts:     polyLogParts,
			ExpLogParts:  polyExpLogParts,
			IsElementary: polyRemainderElementary,
			Certificate:  polyCert,
		}, nil
	}

	// Step 1.5: separate the SPECIAL part of the denominator before Hermite reduction.
	//
	// SOURCE. Bronstein Definition 3.4.2: p is special w.r.t. D when gcd(p, Dp) = p, normal when
	// gcd(p, Dp) = 1. For a hyperexponential monomial t we have Dt = a*t, so gcd(t, Dt) = t and t
	// is SPECIAL; Theorem 5.1.2 (Bronstein Ch. 5, printed p.130, Bronstein/Chapter 5/page_146.png)
	// gives S^irr = S_1^irr = {t} exactly.
	//
	// Hermite reduction is only valid on the NORMAL part. Feeding it a denominator carrying t^k
	// makes its Bezout step ask for c in the ideal generated by a factor and its own derivative,
	// which fails -- the reported "extended diophantine failed: c not in ideal generated by a and
	// b" for tanh(x)^5/sech(x)^4, whose denominator is 16*t^4*(t^2+1), and likewise for
	// (cosh^3-sinh^3)/(cosh^3+sinh^3).
	//
	// Splitting A/(pn*ps) = C/pn + B/ps by the Bezout identity for the coprime pair (pn, ps) sends
	// each piece to the routine that is correct for it: the normal part to Hermite below, and the
	// special (Laurent-in-t) part back through this function, where the monomial-denominator fast
	// path handles it.
	if pn, ps, splitErr := SplitFactor(fDen, D); splitErr == nil &&
		pn != nil && ps != nil && pn.Degree() > 0 && ps.Degree() > 0 {
		if C, B, ok := splitProperFractionOverCoprimeDenominators(A, pn, ps); ok {
			normalRes, nerr := integrateHyperexponentialWithResidualAfterLogs(C, pn, field, fieldVar, residualAfterLogs)
			if nerr == nil {
				specialRes, serr := integrateHyperexponentialWithResidualAfterLogs(B, ps, field, fieldVar, residualAfterLogs)
				if serr == nil {
					if combined, cok := combineHyperexponentialResults(polyPart, polyLogParts, polyExpLogParts,
						polyRemainderElementary, normalRes, specialRes); cok {
						return combined, nil
					}
				}
			}
		}
	}

	// Step 1.6: a purely SPECIAL denominator, c*t^m.
	//
	// Bronstein's IntegrateHyperexponential (Ch. 5, printed p. 162) never hands the special part
	// to Hermite reduction: HermiteReduce returns it untouched as the reduced r in k<t> =
	// k[t, 1/t], and IntegrateHyperexponentialPolynomial integrates it term by term. Step 1.5
	// covers a denominator with both parts; when the NORMAL part is trivial, A/fDen is a Laurent
	// polynomial in t with only negative powers and goes straight to the term solver. Before
	// this, a non-constant eta (which the fast path above refuses) reached Hermite with such a
	// denominator and failed: exp(x)*exp(-4*exp(2*x)) = t1/t2^4 over t2 = exp(t1^2)
	// (Ferratica-59pu).
	if pn, _, splitErr := SplitFactor(fDen, D); splitErr == nil && pn != nil && pn.Degree() <= 0 {
		setup, ok, serr := buildHyperexpLaurentSetupGeneral(A, fDen, field, fieldVar)
		if serr != nil {
			return nil, serr
		}
		acc := newHyperexpLaurentAccumulator(fieldVar)
		if !ok || !integrateHyperexpLaurentNumerator(A, setup, acc) {
			// review 2026-10-29: a decline (shape not handled), not an internal failure.
			return nil, rdeUndecidedError("IntegrateHyperexponential: the special (Laurent-in-%s) part %s / %s "+
				"could not be integrated term by term", fieldVar, A.String(), fDen.String())
		}
		logParts := append(append([]LogPart{}, polyLogParts...), acc.logParts...)
		expLogParts := append(append([]ExpLogPart{}, polyExpLogParts...), acc.expLogParts...)
		return &IntegrateHyperexponentialResult{
			PolyPart:     normalizePolyOverFieldInput(polyPart).Add(acc.polyPart),
			GNum:         acc.gNum,
			GDen:         acc.gDen,
			LogParts:     logParts,
			ExpLogParts:  expLogParts,
			IsElementary: polyRemainderElementary && acc.isElementary,
			Certificate:  firstCertificate(polyCert, acc.cert),
		}, nil
	}

	// Step 2: Hermite reduction on the proper fraction A/fDen
	// Split A/fDen into g + h where h has square-free denominator. Steps mode records the box
	// p.139 (steps_cases.go); the step is nil outside a derivation run.
	hermiteStep := beginHyperexpHermite(field.recorder(), A, fDen, P)
	gNum, gDen, hNum, hDen, err := hermiteReduceStep(A, fDen, D, hermiteStep)
	if err != nil {
		field.recorder().End(hermiteStep)
		return nil, fmt.Errorf("IntegrateHyperexponential: Hermite reduction failed: %w", err)
	}
	endHyperexpHermite(field.recorder(), hermiteStep, gNum, gDen, hNum, hDen)

	// Step 3: Residue reduction for the logarithmic part
	// This handles the case where h has a non-trivial logarithmic integral
	var logParts []LogPart
	isElementary := polyRemainderElementary

	// Start with log parts from polynomial remainder (if any)
	if len(polyLogParts) > 0 {
		logParts = append(logParts, polyLogParts...)
	}

	if !hNum.IsZero() {
		residueResult, err := integrateHyperexpResiduePhase(
			hNum, hDen, D, field, fieldVar,
			polyPart, polyLogParts, polyExpLogParts, polyRemainderElementary, polyCert,
			gNum, gDen, residualAfterLogs,
		)
		if err != nil {
			return nil, err
		}
		return residueResult, nil
	}

	return &IntegrateHyperexponentialResult{
		PolyPart:     polyPart,
		GNum:         gNum,
		GDen:         gDen,
		LogParts:     logParts,
		ExpLogParts:  polyExpLogParts,
		IsElementary: isElementary,
		Certificate:  polyCert,
	}, nil
}

// cert is the certificate of the first term proved not elementary (nil when the polynomial part is
// elementary, or when no certificate was available).
func integrateHyperexpPolyPart(P *PolyOverField, field *DifferentialField, fieldVar string) (
	polyPart *PolyOverField, logParts []LogPart, expLogParts []ExpLogPart, isElementary bool, cert *NoSolutionCertificate, err error,
) {
	isElementary = true
	if P.IsZero() {
		return NewPolyOverFieldZero(), nil, nil, true, nil, nil
	}

	polyResult, err := IntegrateHyperexponentialPolynomial(P, field, fieldVar)
	if err != nil {
		return nil, nil, nil, false, nil, fmt.Errorf("IntegrateHyperexponential: polynomial integration failed: %w", err)
	}
	polyPart = polyResult.Q

	if polyResult.Remainder == nil || polyResult.Remainder.IsZero() {
		return polyPart, nil, nil, true, nil, nil
	}

	// Each remainder term c*t^n goes to the coupled integrator. Its IsElementary = false is a
	// verdict only when it is proved: for n != 0 the coefficient Risch DE was DECIDED to have no
	// solution (Bronstein Thm 5.9.1, IntegrateHyperexponentialPolynomial, printed p.162), and for
	// n = 0 it is the coefficient-field integrator's own verdict on c. A failed or undecided term
	// (an error) is a decline, never a non-elementary verdict (Ferratica-no1e4, review
	// finding H3): the whole integration declines with the cause wrapped.
	remainder := polyResult.Remainder
	for term := remainder.Head; term != nil; term = term.Next {
		coupledResult, cErr := coupledIntegrateTermCert(term.Coeff, term.Exp, field, fieldVar, 10,
			polyResult.rdeNoSolution[term.Exp], polyResult.rdeCert[term.Exp], polyResult.rdeUndecided[term.Exp])
		if cErr != nil || coupledResult == nil {
			return nil, nil, nil, false, nil, hyperexpTermDeclined(term.Coeff, term.Exp, fieldVar, cErr)
		}
		if !coupledResult.IsElementary {
			isElementary = false
			cert = firstCertificate(cert, coupledResult.Certificate)
		}
		if coupledResult.PolyPart != nil && !coupledResult.PolyPart.IsZero() {
			polyPart = polyPart.Add(coupledResult.PolyPart)
		}
		logParts = append(logParts, coupledResult.LogParts...)
		expLogParts = append(expLogParts, coupledResult.ExpLogParts...)
	}

	if remainder.Const != nil && !remainder.Const.IsZero() {
		coupledResult, cErr := CoupledIntegrateTerm(remainder.Const, 0, field, fieldVar, 10)
		if cErr != nil || coupledResult == nil {
			return nil, nil, nil, false, nil, hyperexpTermDeclined(remainder.Const, 0, fieldVar, cErr)
		} else {
			if !coupledResult.IsElementary {
				isElementary = false
				cert = firstCertificate(cert, coupledResult.Certificate)
			}
			if coupledResult.PolyPart != nil && !coupledResult.PolyPart.IsZero() {
				polyPart = polyPart.Add(coupledResult.PolyPart)
			}
			logParts = append(logParts, coupledResult.LogParts...)
			expLogParts = append(expLogParts, coupledResult.ExpLogParts...)
		}
	}
	return polyPart, logParts, expLogParts, isElementary, cert, nil
}

// hyperexpTermDeclined is the decline for a coefficient term c*t^n that the coupled integrator
// could not finish. The cause is wrapped (errors.Is reaches ErrRischDEUndecided when the cause has
// it, errCoreTermDeclined otherwise), and a nil cause is reported as undecided: an unfinished term
// is never a proof.
func hyperexpTermDeclined(c *RationalFunc, n int, fieldVar string, cause error) error {
	if cause == nil {
		cause = rdeUndecidedError("the coupled integrator returned no result")
	}
	if !errors.Is(cause, ErrRischDEUndecided) {
		// The coupled integrator's own failures (a subfield it cannot integrate in, a part it cannot represent)
		// leave the term as undecided as an undecided Risch equation does. Without a sentinel the request ended
		// with "integration error" instead of the undecided outcome (casbench H 417, 419). The sentinel is
		// errCoreTermDeclined, not ErrRischDEUndecided: see outermostCoreDeclineResult for why.
		return fmt.Errorf("%w: IntegrateHyperexponential: the term (%s)*%s^%d was not decided: %w", errCoreTermDeclined, c.String(), fieldVar, n, cause)
	}
	return fmt.Errorf("IntegrateHyperexponential: the term (%s)*%s^%d was not decided: %w", c.String(), fieldVar, n, cause)
}

func integrateHyperexpResiduePhase(
	hNum, hDen *PolyOverField,
	D *DiffOperator,
	field *DifferentialField,
	fieldVar string,
	polyPart *PolyOverField,
	polyLogParts []LogPart,
	polyExpLogParts []ExpLogPart,
	polyRemainderElementary bool,
	polyCert *NoSolutionCertificate,
	gNum, gDen *PolyOverField,
	residualAfterLogs func(*PolyOverField, *PolyOverField, *PolyOverField, *PolyOverField) (*PolyOverField, *PolyOverField),
) (*IntegrateHyperexponentialResult, error) {
	hNumForResidue, hDenForResidue := hNum, hDen
	specialRationalNum := NewPolyOverFieldZero()
	specialRationalDen := NewPolyOverFieldConst(NewRationalOne())

	gNum, gDen, hNumForResidue, hDenForResidue, specialRationalNum, specialRationalDen = extractSpecialPoles(
		hNum, hDen, D, fieldVar, gNum, gDen,
	)

	if !specialRationalNum.IsZero() {
		gNum = gNum.Mul(specialRationalDen).Add(specialRationalNum.Mul(gDen))
		gDen = gDen.Mul(specialRationalDen)
	}

	// In a derivation run the box records its step through the field and returns the residue
	// criterion's certificate (Theorem 5.6.1(ii)); the shipped run keeps the test seam exactly as
	// before.
	var rationalLogParts []LogPart
	var isElem bool
	var residueCert *NoSolutionCertificate
	var rrErr error
	atPoints := residueReduceAtPoints(hNumForResidue, hDenForResidue, D, field, fieldVar)
	if atPoints != nil {
		rationalLogParts, isElem, residueCert = atPoints.parts, atPoints.elementary, atPoints.cert
		hNumForResidue, hDenForResidue = atPoints.num, atPoints.den
		gNum, gDen = atPoints.rationalPart(gNum, gDen, fieldVar)
	} else if rf := recordingField(field); rf != nil {
		rationalLogParts, isElem, residueCert, rrErr = residueReduceCertified(hNumForResidue, hDenForResidue, D, rf)
	} else {
		rationalLogParts, isElem, residueCert, rrErr = residueReduceHyperexpFn(hNumForResidue, hDenForResidue, D)
	}
	if rrErr != nil {
		if errors.Is(rrErr, errPolynomialCoefficientWorkBudget) {
			// Both subresultant presentations stopped at the coefficient-work guard
			// (subresultant_integral.go): the residue criterion was not evaluated, which is a
			// decline and never a verdict. Both causes stay in the chain for diagnostics, and the
			// request's top-level call reads ErrRischDEUndecided as UNDECIDED so that the routes
			// after the core still run (Ferratica-uyrl1). Any other failure stays a hard
			// error.
			return nil, fmt.Errorf("IntegrateHyperexponentialWithField: ResidueReduce was not decided within its work budget: %w: %w", ErrRischDEUndecided, rrErr)
		}
		return nil, fmt.Errorf("IntegrateHyperexponentialWithField: ResidueReduce failed: %w", rrErr)
	}

	if !isElem && atPoints == nil {
		// Over a k with an algebraic function generator only the exact reduction decides.
		if exact := functionResidueReduce(hNumForResidue, hDenForResidue, D, field, fieldVar); exact != nil {
			rationalLogParts, isElem, residueCert = exact.parts, exact.elementary, exact.cert
			hNumForResidue, hDenForResidue = exact.num, exact.den
			gNum, gDen = exact.rationalPart(gNum, gDen, fieldVar)
		} else {
			residueCert = residueCertificateInField(residueCert, hNumForResidue, hDenForResidue, D, field)
		}
	}

	logParts := append(polyLogParts, rationalLogParts...)
	isElementary := polyRemainderElementary

	if !isElem {
		return &IntegrateHyperexponentialResult{
			PolyPart: polyPart, GNum: gNum, GDen: gDen,
			LogParts: logParts, IsElementary: false,
			Certificate:          firstCertificate(polyCert, residueCert),
			residueCriterionCert: residueCriterionCertOnNormalPart(residueCert, hDenForResidue),
		}, nil
	}

	var residualCert *NoSolutionCertificate
	if len(rationalLogParts) > 0 {
		var resErr error
		isElementary, residualCert, resErr = integrateHyperexpLogResidual(
			rationalLogParts, hNumForResidue, hDenForResidue, D,
			field, fieldVar, residualAfterLogs,
			&polyPart, &logParts, &polyExpLogParts, isElementary,
		)
		if resErr != nil {
			return nil, resErr
		}
	}

	isElementary = isElementary && polyRemainderElementary

	return &IntegrateHyperexponentialResult{
		PolyPart: polyPart, GNum: gNum, GDen: gDen,
		LogParts: logParts, ExpLogParts: polyExpLogParts,
		IsElementary: isElementary,
		Certificate:  firstCertificate(polyCert, residualCert),
	}, nil
}

// residueCriterionCertOnNormalPart keeps the residue certificate as a proof about the integrand
// only when the fraction ResidueReduce ran on is simple in Bronstein's sense (Theorem 5.6.1,
// p.149: squarefree with a NORMAL denominator). Hermite reduction leaves it squarefree; the only
// special irreducible of a hyperexponential monomial is t (Theorem 5.1.2, p.130), and
// extractSpecialPoles leaves t in the denominator when its split fails. So the denominator must
// have a nonzero constant term in t.
func residueCriterionCertOnNormalPart(cert *NoSolutionCertificate, den *PolyOverField) *NoSolutionCertificate {
	if cert == nil || den == nil {
		return nil
	}
	if c := getCoeffAtDegree(normalizePolyOverFieldInput(den), 0); c == nil || c.Simplify().IsZero() {
		return nil
	}
	return cert
}

func extractSpecialPoles(
	hNum, hDen *PolyOverField,
	D *DiffOperator, fieldVar string,
	gNum, gDen *PolyOverField,
) (*PolyOverField, *PolyOverField, *PolyOverField, *PolyOverField, *PolyOverField, *PolyOverField) {
	hNumForResidue, hDenForResidue := hNum, hDen
	specialRationalNum := NewPolyOverFieldZero()
	specialRationalDen := NewPolyOverFieldConst(NewRationalOne())

	DhDen, dErr := D.DerivPolyOverField(hDen)
	if dErr != nil || DhDen == nil || DhDen.IsZero() {
		return gNum, gDen, hNumForResidue, hDenForResidue, specialRationalNum, specialRationalDen
	}

	specialFactor, gcdErr := PolyGCD(hDen, DhDen)
	if gcdErr != nil || specialFactor == nil || specialFactor.Degree() == 0 {
		return gNum, gDen, hNumForResidue, hDenForResidue, specialRationalNum, specialRationalDen
	}

	lc := specialFactor.LeadingCoeff()
	if lc != nil && !lc.IsZero() && !lc.IsOne() {
		if monicFactor, monicErr := specialFactor.DivByCoeff(lc); monicErr == nil && monicFactor != nil {
			specialFactor = monicFactor
		}
	}

	regularDen, rem, divErr := PolyDivide(hDen, specialFactor)
	if divErr != nil || (rem != nil && !rem.IsZero()) {
		return gNum, gDen, hNumForResidue, hDenForResidue, specialRationalNum, specialRationalDen
	}

	specialPartNum, regularPartNum, decompErr := PolyExtendedDiophantine(regularDen, specialFactor, hNum)
	if decompErr != nil || specialPartNum == nil || regularPartNum == nil {
		return gNum, gDen, hNumForResidue, hDenForResidue, specialRationalNum, specialRationalDen
	}

	specialRes, spErr := integrateRationalSpecialPole(specialPartNum, specialFactor, D, fieldVar)
	if spErr != nil || specialRes == nil {
		return gNum, gDen, hNumForResidue, hDenForResidue, specialRationalNum, specialRationalDen
	}

	return gNum, gDen, regularPartNum, regularDen, specialRes.num, specialRes.den
}

func integrateHyperexpLogResidual(
	rationalLogParts []LogPart,
	hNumForResidue, hDenForResidue *PolyOverField,
	D *DiffOperator,
	field *DifferentialField,
	fieldVar string,
	residualAfterLogs func(*PolyOverField, *PolyOverField, *PolyOverField, *PolyOverField) (*PolyOverField, *PolyOverField),
	polyPart **PolyOverField,
	logParts *[]LogPart,
	expLogParts *[]ExpLogPart,
	isElementary bool,
) (bool, *NoSolutionCertificate, error) {
	// SOURCE. Bronstein, IntegrateHyperexponential (printed p.163, Bronstein/Images/Chapter 5/
	// page_179.png) and Theorem 5.9.2: after ResidueReduce returns beta = 1 the algorithm ALWAYS
	// integrates h - Dg2 + r. By Theorem 5.6.1, h - Dg2 lies in k[t]; for a hyperexponential t
	// with Dt = eta*t and a log argument S of t-degree n,
	//
	//	D(S)/S = n*eta + D(lc_t S)/lc_t S + (proper part),
	//
	// so h - Dg2 = (polynomial part of h) - Σ_α c(α)*(n_α*eta + D(lc S_α)/lc S_α) ∈ k, which is
	// generally NONZERO. Theorem 2.4.1 (the base case over k(x) with D = d/dx) does not apply
	// here, so this remainder must be integrated, never dropped (Ferratica-pqu2o, review
	// finding H1).
	//
	// Fast exact route: when every log argument is free of the RootSum variable (or the residue
	// is rational), Dg2 itself is formed and the residual is checked to be a polynomial. Otherwise
	// only the polynomial part of Dg2 is needed; it is computed exactly as a trace over the
	// residue algebra k[z]/(s(z)) by logPartsDerivativePolynomialPart.
	var residual *PolyOverField
	Dg2Num, Dg2Den, ok := tryComputeDg2ForLogParts(rationalLogParts, D)
	if ok && !logPartsHaveGeneralizedCoefficients(rationalLogParts) {
		if Dg2Den == nil || Dg2Den.IsZero() {
			return false, nil, fmt.Errorf("IntegrateHyperexponential: Dg2 has a zero denominator")
		}
		pNum, pDen := residualAfterLogs(hNumForResidue, hDenForResidue, Dg2Num, Dg2Den)
		if pNum.IsZero() {
			residual = NewPolyOverFieldZero()
		} else {
			pQuot, pRem, divErr := PolyDivide(pNum, pDen)
			if divErr != nil || pRem == nil || !pRem.IsZero() || pQuot == nil {
				// h - Dg2 can be a polynomial only modulo the relations of k.
				if q, inField := polynomialInFunctionField(pNum, pDen, D, field, fieldVar); inField {
					pQuot, pRem, divErr = q, NewPolyOverFieldZero(), nil
				}
			}
			if divErr != nil || pRem == nil || !pRem.IsZero() || pQuot == nil {
				// Theorem 5.6.1 guarantees h - Dg2 ∈ k[t] for the ResidueReduce output. A proper
				// remainder means these log parts are not that output: decline, it proves nothing.
				return false, nil, fmt.Errorf("IntegrateHyperexponential: h - Dg2 is not a polynomial in %s", fieldVar)
			}
			residual = pQuot
		}
	} else {
		dg2Poly, err := logPartsDerivativePolynomialPart(rationalLogParts, D, fieldVar)
		if err != nil {
			return false, nil, fmt.Errorf("IntegrateHyperexponential: polynomial part of Dg2 (h - Dg2 + r) not computable: %w", err)
		}
		hQuot := NewPolyOverFieldZero()
		if q, _, divErr := PolyDivide(hNumForResidue, hDenForResidue); divErr != nil {
			return false, nil, fmt.Errorf("IntegrateHyperexponential: polynomial part of h: %w", divErr)
		} else if q != nil {
			hQuot = q
		}
		residual = normalizePolyOverFieldInput(hQuot.Sub(dg2Poly))
	}

	residual = normalizePolyOverFieldInput(residual)
	if residual.IsZero() {
		return isElementary, nil, nil
	}
	if residual.Degree() > 0 {
		return false, nil, fmt.Errorf("IntegrateHyperexponential: h - Dg2 = %s has positive degree in %s", residual.String(), fieldVar)
	}
	c := residual.Const
	if c == nil || c.IsZero() {
		return isElementary, nil, nil
	}
	coupledResult, cErr := CoupledIntegrateTerm(c, 0, field, fieldVar, 10)
	if cErr != nil {
		// review 2026-10-29: %w keeps the ErrRischDEUndecided chain (was %v).
		return false, nil, fmt.Errorf("IntegrateHyperexponential: integrating h - Dg2 = %s in the coefficient field failed: %w", c.String(), cErr)
	}
	if coupledResult == nil {
		return false, nil, fmt.Errorf("IntegrateHyperexponential: integrating h - Dg2 = %s in the coefficient field failed: no result", c.String())
	}
	if coupledResult.PolyPart != nil && !coupledResult.PolyPart.IsZero() {
		*polyPart = (*polyPart).Add(coupledResult.PolyPart)
	}
	*logParts = append(*logParts, coupledResult.LogParts...)
	*expLogParts = append(*expLogParts, coupledResult.ExpLogParts...)
	if !coupledResult.IsElementary {
		return false, coupledResult.Certificate, nil
	}
	return isElementary, nil, nil
}

// logPartsHaveGeneralizedCoefficients reports whether any log part carries a coefficient that
// tryComputeDg2ForLogParts does not read (a RootSum coefficient polynomial c(z), an algebraic
// constant, or an arctan flag). Such parts must go through logPartsDerivativePolynomialPart.
func logPartsHaveGeneralizedCoefficients(lps []LogPart) bool {
	for _, lp := range lps {
		if lp.IsArctan || lp.HasAlgebraicCoeff() {
			return true
		}
		if lp.RootCoeffPoly != nil && !normalizePolyOverFieldInput(lp.RootCoeffPoly).IsZero() {
			return true
		}
	}
	return false
}

func hyperexpResidualAfterLogs(hNum, hDen, dg2Num, dg2Den *PolyOverField) (*PolyOverField, *PolyOverField) {
	pNum := hNum.Mul(dg2Den).Sub(dg2Num.Mul(hDen))
	pDen := hDen.Mul(dg2Den)
	return pNum, pDen
}

func tryIntegrateHyperexponentialAZ(fNum, fDen *PolyOverField, field *DifferentialField, fieldVar string) (*IntegrateHyperexponentialResult, bool, error) {
	if field == nil || field.DerivOp == nil || len(field.Extensions) != 1 {
		return nil, false, nil
	}
	top := field.GetTopExtension()
	if top == nil || top.Type != ExtensionExp || top.Var != fieldVar {
		return nil, false, nil
	}
	baseVar := field.BaseVar
	if baseVar == "" {
		return nil, false, nil
	}
	if dx, ok := field.DerivOp.VarDeriv[baseVar]; !ok || dx == nil || !dx.Simplify().IsOne() {
		return nil, false, nil
	}

	integrandRF, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || integrandRF == nil || integrandRF.IsZero() {
		return nil, false, nil
	}
	if !rationalFuncDependsOnVar(integrandRF, fieldVar) {
		// Not a hyperexponential element in the top monomial; let regular paths handle it.
		return nil, false, nil
	}

	// Hyperexponential criterion: σ = D(g)/g lies in the coefficient field F(x).
	sigma := field.DerivOp.DerivRationalFunc(integrandRF).Div(integrandRF).Simplify()
	if sigma == nil {
		return nil, false, nil
	}
	if rationalFuncDependsOnVar(sigma, fieldVar) {
		return nil, false, nil
	}

	a := RationalFuncToPolyOverField(NewRationalFunc(sigma.Num, polyOne), baseVar)
	b := RationalFuncToPolyOverField(NewRationalFunc(sigma.Den, polyOne), baseVar)
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if b == nil || b.IsZero() {
		return nil, false, nil
	}
	if !polyOverFieldCoeffsAreConstant(a, field.DerivOp) || !polyOverFieldCoeffsAreConstant(b, field.DerivOp) {
		return nil, false, nil
	}

	solveRes, err := azSolveHyperexponentialRationalPart(a, b)
	if err != nil {
		return nil, false, nil
	}
	if solveRes == nil || !solveRes.HasSolution || solveRes.U == nil || solveRes.V == nil || solveRes.V.IsZero() {
		return nil, false, nil
	}

	uRF, err := PolyOverFieldToRationalFuncMultivariate(solveRes.U)
	if err != nil {
		return nil, false, nil
	}
	vRF, err := PolyOverFieldToRationalFuncMultivariate(solveRes.V)
	if err != nil || vRF == nil || vRF.IsZero() {
		return nil, false, nil
	}

	intNum := fNum.Mul(NewPolyOverFieldConst(uRF))
	intDen := fDen.Mul(NewPolyOverFieldConst(vRF))

	// Safety verification: differentiate candidate and compare to original integrand.
	candRF, err := polyOverFieldFracToRationalFuncMultivariate(intNum, intDen)
	if err != nil {
		return nil, false, nil
	}
	diff := field.DerivOp.DerivRationalFunc(candRF).Sub(integrandRF).Simplify()
	if !diff.IsZero() {
		return nil, false, nil
	}

	return &IntegrateHyperexponentialResult{
		PolyPart:     NewPolyOverFieldZero(),
		GNum:         normalizePolyOverFieldInput(intNum),
		GDen:         normalizePolyOverFieldInput(intDen),
		IsElementary: true,
	}, true, nil
}

func tryIntegrateExpOfAffineSqrtMonomial(fNum, fDen *PolyOverField, field *DifferentialField, fieldVar string) (*IntegrateHyperexponentialResult, bool, error) {
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)
	if field == nil || field.DerivOp == nil {
		return nil, false, nil
	}

	if !fDen.IsOne() || fNum.Var != fieldVar || fNum.Head == nil || fNum.Head.Next != nil {
		return nil, false, nil
	}
	if fNum.Const != nil && !fNum.Const.IsZero() {
		return nil, false, nil
	}
	n := fNum.Head.Exp
	if n <= 0 {
		return nil, false, nil
	}
	termCoeff := fNum.Head.Coeff
	if termCoeff == nil || termCoeff.IsZero() || !IsConstantWithDerivation(termCoeff, field.DerivOp) {
		return nil, false, nil
	}

	topExt := field.GetTopExtension()
	if topExt == nil || topExt.Type != ExtensionExp || topExt.Var != fieldVar || topExt.Operand == nil {
		return nil, false, nil
	}

	operandVar := ""
	if topExt.Operand.Den != nil && topExt.Operand.Den.IsOne() && topExt.Operand.Num != nil {
		operandVar = topExt.Operand.Num.Var
	}
	if operandVar == "" || !operandIsBaseVar(topExt.Operand, operandVar) {
		return nil, false, nil
	}

	algExt := field.GetExtension(operandVar)
	if algExt == nil || algExt.Type != ExtensionAlgebraic || algExt.MinimalPoly == nil {
		return nil, false, nil
	}
	minPoly := normalizePolyOverFieldInput(algExt.MinimalPoly)
	if minPoly.Var != operandVar || minPoly.Degree() != 2 || minPoly.Head == nil || minPoly.Head.Exp != 2 {
		return nil, false, nil
	}

	// Require no linear term: y² + c0 = 0.
	for t := minPoly.Head; t != nil; t = t.Next {
		if t.Exp == 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return nil, false, nil
		}
	}
	if minPoly.Const == nil || minPoly.Const.IsZero() {
		return nil, false, nil
	}

	leading := minPoly.Head.Coeff
	if leading == nil || leading.IsZero() || !IsConstantWithDerivation(leading, field.DerivOp) {
		return nil, false, nil
	}
	radicand := minPoly.Const.Neg().Div(leading).Simplify()
	if radicand == nil || radicand.IsZero() || rationalFuncDependsOnVar(radicand, operandVar) {
		return nil, false, nil
	}

	// Require a = D(radicand) to be constant (so radicand is affine in the integration variable).
	a := field.DerivOp.DerivRationalFunc(radicand).Simplify()
	if a == nil || a.IsZero() || !IsConstantWithDerivation(a, field.DerivOp) {
		return nil, false, nil
	}

	// Integral: (2/(a*n²))*(n*y - 1)*exp(y)^n.
	yRF := NewRationalFunc(NewPolyVar(operandVar), polyOne)
	nRF := NewRationalFuncFromInt(n)
	nSq := nRF.Mul(nRF)
	two := NewRationalConst(big.NewRat(2, 1))
	scale := two.Div(a.Mul(nSq))
	coeff := termCoeff.Mul(scale).Mul(nRF.Mul(yRF).Sub(rationalOne)).Simplify()

	return &IntegrateHyperexponentialResult{
		PolyPart:     NewPolyOverFieldMonomial(fieldVar, coeff, n),
		GNum:         NewPolyOverFieldZero(),
		GDen:         NewPolyOverFieldConst(NewRationalOne()),
		IsElementary: true,
	}, true, nil
}

// tryComputeDg2ForLogParts attempts to compute D(g₂) where g₂ is the sum of log parts:
//
//	g₂ = Σ ( Σ_{α | s(α)=0} α ) * log(u)
//
// under the restriction that u does not depend on the algebraic indeterminate z.
//
// This is sufficient for common hyperexponential cases (e.g., tanh/coth after E=exp(x))
// where ResidueReduce falls back to u = denominator(f), which is z-free.
func tryComputeDg2ForLogParts(logParts []LogPart, D *DiffOperator) (*PolyOverField, *PolyOverField, bool) {
	if len(logParts) == 0 {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), true
	}
	if D == nil {
		return nil, nil, false
	}

	resultNum := NewPolyOverFieldZero()
	resultDen := NewPolyOverFieldConst(rationalOne)

	for _, lp := range logParts {
		if lp.IsArctan {
			return nil, nil, false
		}
		if lp.CoeffPoly == nil || lp.CoeffPoly.IsZero() {
			return nil, nil, false
		}
		if lp.ArgPoly == nil || lp.ArgPoly.IsZero() {
			continue
		}

		// In many hyperexponential cases, the residue polynomial is linear (z-α)
		// and ArgPoly may still carry a symbolic z, even though evaluating at the
		// (constant) root makes it z-free. Allow that by substituting the root.
		arg := lp.ArgPoly
		zVar := lp.CoeffPoly.Var
		if zVar != "" && polyOverFieldCoeffsDependOnVar(arg, zVar) {
			if lp.CoeffPoly.Degree() != 1 {
				return nil, nil, false
			}
			root, err := computeLinearRoot(lp.CoeffPoly)
			if err != nil {
				return nil, nil, false
			}
			arg = substituteZInPolyOverField(arg, zVar, root)
			if arg == nil {
				return nil, nil, false
			}
			// If it still depends on z, we cannot safely proceed.
			if polyOverFieldCoeffsDependOnVar(arg, zVar) {
				return nil, nil, false
			}
		}

		coeff, ok := sumOfRoots(lp.CoeffPoly)
		if !ok || coeff == nil {
			return nil, nil, false
		}

		Dui, err := D.DerivPolyOverField(arg)
		if err != nil || Dui == nil {
			return nil, nil, false
		}

		termNum := Dui.Mul(NewPolyOverFieldConst(coeff))
		// result + termNum/ui
		newNum := resultNum.Mul(arg).Add(termNum.Mul(resultDen))
		newDen := resultDen.Mul(arg)

		resultNum = newNum
		resultDen = newDen
	}

	resultNum = normalizePolyOverFieldInput(resultNum)
	resultDen = normalizePolyOverFieldInput(resultDen)
	if resultDen.IsZero() {
		return nil, nil, false
	}
	return resultNum, resultDen, true
}

func polyOverFieldCoeffsDependOnVar(p *PolyOverField, varName string) bool {
	if p == nil || varName == "" {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if rationalFuncDependsOnVar(t.Coeff, varName) {
			return true
		}
	}
	if p.Const != nil && rationalFuncDependsOnVar(p.Const, varName) {
		return true
	}
	return false
}

// sumOfRoots returns Σ α over all roots α of p(z)=0, i.e. the first power-sum (trace).
// For p(z) = a_d z^d + a_{d-1} z^{d-1} + ... with d>0, Σ α = -a_{d-1}/a_d.
func sumOfRoots(p *PolyOverField) (*RationalFunc, bool) {
	p = normalizePolyOverFieldInput(p)
	d := p.Degree()
	if d <= 0 {
		return nil, false
	}
	if p.Head == nil || p.Head.Exp != d || p.Head.Coeff == nil || p.Head.Coeff.IsZero() {
		return nil, false
	}

	leading := p.Head.Coeff
	second := rationalZero
	if d-1 == 0 {
		if p.Const != nil {
			second = p.Const
		}
	} else {
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp == d-1 {
				second = t.Coeff
				break
			}
			if t.Exp < d-1 {
				break
			}
		}
	}
	return second.Neg().Div(leading).Simplify(), true
}

// specialPoleResult holds the numerator and denominator of the rational antiderivative
// from integrating a rational function over a "special pole" factor.
type specialPoleResult struct {
	num *PolyOverField
	den *PolyOverField
}

// integrateRationalSpecialPole integrates a rational function num/den where den is a
// "special pole" factor (a factor of gcd(hDen, D(hDen))), i.e. a power of the
// hyperexponential monomial t itself.
//
// Source: Bronstein, "Symbolic Integration I", §5.1 and Theorem 5.9.1 (eq. 5.17,
// algorithm IntegrateHyperexponentialPolynomial, p.161). For a hyperexponential
// monomial t over k with η = Dt/t ∈ k, we have the key identity
//
//	D(b·t^m) = (Db + m·η·b)·t^m   for b ∈ k, m ∈ ℤ.
//
// So the antiderivative of the term a_i·t^i (i ≠ 0) is v_i·t^i where v_i ∈ k solves the
// Risch differential equation a_i = Dv_i + i·η·v_i. For a pure special pole den = c·t^n
// the only candidate is the monomial solution v_i = a_i/(i·η); it is valid iff
// D(a_i/(i·η)) = 0. When a_i is not constant under D (e.g. a coefficient involving
// log(x) or 1/x², which yields an exponential-integral / non-elementary obstruction),
// no such v_i exists and the term has no rational antiderivative over the special pole.
//
// This function returns the rational antiderivative as (num, den), or (nil, nil) when
// no rational antiderivative of this monomial form exists (so the caller leaves the term
// for the residue / Risch-DE machinery, which will classify it as non-elementary).
//
// NOTE: the earlier implementation hardcoded η = 1 (i.e. assumed D(t) = t) and skipped
// the solvability check, which produced mathematically wrong primitives — e.g. dropping
// the symbolic scale y in t = exp(x/y) (η = 1/y), and accepting non-constant numerators.
func integrateRationalSpecialPole(num, den *PolyOverField, D *DiffOperator, fieldVar string) (*specialPoleResult, error) {
	if den == nil || den.IsZero() {
		return nil, fmt.Errorf("integrateRationalSpecialPole: zero denominator")
	}
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)

	// Only handle a pure special-pole denominator den = denCoeff·t^n with n > 0.
	if den.Var != fieldVar || den.Head == nil || den.Head.Next != nil ||
		(den.Const != nil && !den.Const.IsZero()) {
		return nil, nil
	}
	n := den.Head.Exp
	denCoeff := den.Head.Coeff
	if n <= 0 || denCoeff == nil || denCoeff.IsZero() {
		return nil, nil
	}

	// η = Dt/t must be a nonzero element of the coefficient field k.
	eta, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, err
	}
	if eta == nil || eta.IsZero() {
		return nil, nil
	}

	if num.IsZero() {
		return &specialPoleResult{
			num: NewPolyOverFieldZero(),
			den: NewPolyOverFieldConst(NewRationalOne()),
		}, nil
	}

	// Build candidate q = Σ_j v_j·t^{j-n} (collected over t^n as qNum/t^n), where
	// v_j = (a_j/denCoeff)/((j-n)·η) is the monomial solution of (5.17) for the term
	// of t^{j-n}. a_j is the coefficient of t^j in num.
	qNum := NewPolyOverFieldZero()
	addCoeff := func(a *RationalFunc, j int) bool {
		if a == nil || a.IsZero() {
			return true
		}
		i := j - n // exponent of t for this term (must be nonzero)
		if i == 0 {
			return false
		}
		iEta := NewRationalFuncFromInt(i).Mul(eta)
		if iEta == nil || iEta.IsZero() {
			return false
		}
		vj := a.Div(denCoeff).Div(iEta).Simplify()
		qNum = qNum.Add(NewPolyOverFieldMonomial(fieldVar, vj, j))
		return true
	}
	if num.Const != nil && !num.Const.IsZero() {
		if !addCoeff(num.Const, 0) {
			return nil, nil
		}
	}
	for term := num.Head; term != nil; term = term.Next {
		if !addCoeff(term.Coeff, term.Exp) {
			return nil, nil
		}
	}

	qNum = normalizePolyOverFieldInput(qNum)
	if qNum.IsZero() {
		return &specialPoleResult{
			num: NewPolyOverFieldZero(),
			den: NewPolyOverFieldConst(NewRationalOne()),
		}, nil
	}
	qDen := NewPolyOverFieldMonomial(fieldVar, NewRationalOne(), n)

	// Rigorously verify D(qNum/qDen) == num/den; bail otherwise. This enforces the
	// solvability condition D(v_j) = 0 of Theorem 5.9.1 (a non-constant a_j gives a
	// nonzero residual, i.e. a genuine non-elementary obstruction).
	ok, vErr := specialPoleAntiderivativeVerifies(qNum, qDen, num, den, D)
	if vErr != nil {
		return nil, vErr
	}
	if !ok {
		return nil, nil
	}

	return &specialPoleResult{num: qNum, den: qDen}, nil
}

// specialPoleAntiderivativeVerifies checks that D(qNum/qDen) == num/den exactly.
func specialPoleAntiderivativeVerifies(qNum, qDen, num, den *PolyOverField, D *DiffOperator) (bool, error) {
	if D == nil {
		return false, fmt.Errorf("specialPoleAntiderivativeVerifies: nil derivation")
	}
	qRF, err := polyOverFieldFracToRationalFuncMultivariate(qNum, qDen)
	if err != nil {
		return false, nil
	}
	integrandRF, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		return false, nil
	}
	diff := D.DerivRationalFunc(qRF).Sub(integrandRF).Simplify()
	return diff != nil && diff.IsZero(), nil
}

func tryIntegrateHyperexponentialLaurent(fNum, fDen *PolyOverField, field *DifferentialField, fieldVar string) (*IntegrateHyperexponentialResult, bool, error) {
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)
	if fNum.IsZero() {
		return &IntegrateHyperexponentialResult{
			PolyPart:     NewPolyOverFieldZero(),
			GNum:         NewPolyOverFieldZero(),
			GDen:         NewPolyOverFieldConst(NewRationalOne()),
			IsElementary: true,
		}, true, nil
	}
	if field == nil || field.DerivOp == nil {
		return nil, false, fmt.Errorf("tryIntegrateHyperexponentialLaurent: nil field/derivation")
	}
	setup, ok, err := buildHyperexpLaurentSetup(fNum, fDen, field, fieldVar)
	if err != nil {
		return nil, false, err
	}
	if !ok {
		return nil, false, nil
	}
	acc := newHyperexpLaurentAccumulator(fieldVar)
	if !integrateHyperexpLaurentNumerator(fNum, setup, acc) {
		return nil, false, nil
	}

	return &IntegrateHyperexponentialResult{
		PolyPart:     acc.polyPart,
		GNum:         acc.gNum,
		GDen:         acc.gDen,
		LogParts:     acc.logParts,
		ExpLogParts:  acc.expLogParts,
		IsElementary: acc.isElementary,
		Certificate:  acc.cert,
	}, true, nil
}

type hyperexpLaurentSetup struct {
	fieldVar  string
	denCoeff  *RationalFunc
	denExp    int
	D         *DiffOperator
	subField  *DifferentialField
	subTopVar string
	eta       *RationalFunc
	// etaConstant records D(eta) = 0, which the constant-coefficient shortcuts require.
	etaConstant bool
	topExpVar   string
}

func buildHyperexpLaurentSetup(fNum, fDen *PolyOverField, field *DifferentialField, fieldVar string) (*hyperexpLaurentSetup, bool, error) {
	setup, ok, err := buildHyperexpLaurentSetupGeneral(fNum, fDen, field, fieldVar)
	if err != nil || !ok {
		return nil, ok, err
	}
	// The fast path keeps its constant-eta restriction: its polynomial terms would otherwise
	// bypass the polynomial route's coupled-integration fallback. A non-constant eta reaches the
	// special-part step in IntegrateHyperexponential instead.
	if !setup.etaConstant {
		return nil, false, nil
	}
	return setup, true, nil
}

// buildHyperexpLaurentSetupGeneral prepares term-by-term integration of fNum/(c*t^m) for any
// hyperexponential t, recording whether eta = Dt/t is a constant.
func buildHyperexpLaurentSetupGeneral(fNum, fDen *PolyOverField, field *DifferentialField, fieldVar string) (*hyperexpLaurentSetup, bool, error) {
	if fieldVar == "" {
		return nil, false, nil
	}
	// Require denominator c*t^m with c in subfield and m>0.
	if fDen.Var != fieldVar || fDen.Head == nil || fDen.Head.Next != nil {
		return nil, false, nil
	}
	if fDen.Const != nil && !fDen.Const.IsZero() {
		return nil, false, nil
	}
	denCoeff := fDen.Head.Coeff
	denExp := fDen.Head.Exp
	if denCoeff == nil || denCoeff.IsZero() || denExp <= 0 {
		return nil, false, nil
	}
	if rationalFuncDependsOnVar(denCoeff, fieldVar) {
		return nil, false, nil
	}
	// Require numerator polynomial in t only.
	if fNum.Var != "" && fNum.Var != fieldVar {
		return nil, false, nil
	}

	subField := field.GetSubField()
	if subField == nil || subField.DerivOp == nil {
		return nil, false, nil
	}
	subTopVar := subField.GetTopVariable()
	if subTopVar == "" {
		return nil, false, nil
	}

	D := field.DerivOp
	eta, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, false, err
	}
	if eta == nil || eta.IsZero() {
		return nil, false, nil
	}
	dEta := subField.DerivOp.DerivRationalFunc(eta)
	if dEta == nil {
		return nil, false, nil
	}
	etaConstant := dEta.Simplify().IsZero()

	topExpVar := ""
	for i := len(subField.Extensions) - 1; i >= 0; i-- {
		if subField.Extensions[i].Type == ExtensionExp {
			topExpVar = subField.Extensions[i].Var
			break
		}
	}

	return &hyperexpLaurentSetup{
		fieldVar:    fieldVar,
		denCoeff:    denCoeff,
		denExp:      denExp,
		D:           D,
		subField:    subField,
		subTopVar:   subTopVar,
		eta:         eta,
		etaConstant: etaConstant,
		topExpVar:   topExpVar,
	}, true, nil
}

type hyperexpLaurentAccumulator struct {
	fieldVar     string
	polyPart     *PolyOverField
	gNum         *PolyOverField
	gDen         *PolyOverField
	logParts     []LogPart
	expLogParts  []ExpLogPart
	isElementary bool
	// cert is the certificate of the first term proved not elementary; lastY is the solution v of
	// the latest term added (steps mode records it).
	cert  *NoSolutionCertificate
	lastY *RationalFunc
}

// nonElementary records a term proved not elementary; the first certificate is kept.
func (a *hyperexpLaurentAccumulator) nonElementary(cert *NoSolutionCertificate) {
	a.isElementary = false
	if a.cert == nil {
		a.cert = cert
	}
}

func newHyperexpLaurentAccumulator(fieldVar string) *hyperexpLaurentAccumulator {
	return &hyperexpLaurentAccumulator{
		fieldVar:     fieldVar,
		polyPart:     NewPolyOverFieldZero(),
		gNum:         NewPolyOverFieldZero(),
		gDen:         NewPolyOverFieldConst(NewRationalOne()),
		isElementary: true,
	}
}

func (a *hyperexpLaurentAccumulator) addTerm(y *RationalFunc, e int) {
	if y == nil || y.IsZero() {
		return
	}
	a.lastY = y
	if e >= 0 {
		a.polyPart = a.polyPart.Add(NewPolyOverFieldMonomial(a.fieldVar, y, e))
		return
	}
	termNum := NewPolyOverFieldConst(y)
	termDen := NewPolyOverFieldMonomial(a.fieldVar, NewRationalOne(), -e)
	a.gNum = a.gNum.Mul(termDen).Add(termNum.Mul(a.gDen))
	a.gDen = a.gDen.Mul(termDen)
}

func integrateHyperexpLaurentNumerator(fNum *PolyOverField, setup *hyperexpLaurentSetup, acc *hyperexpLaurentAccumulator) bool {
	if fNum.Var == setup.fieldVar {
		if fNum.Const != nil && !fNum.Const.IsZero() {
			c0 := fNum.Const.Div(setup.denCoeff)
			if !integrateHyperexpLaurentTerm(c0, -setup.denExp, setup, acc) {
				return false
			}
		}
		for term := fNum.Head; term != nil; term = term.Next {
			if term.Coeff == nil || term.Coeff.IsZero() {
				continue
			}
			e := term.Exp - setup.denExp
			ck := term.Coeff.Div(setup.denCoeff)
			if !integrateHyperexpLaurentTerm(ck, e, setup, acc) {
				return false
			}
		}
		return true
	}

	// Constant numerator in t: (fNum/denCoeff) * t^{-denExp}.
	c0 := rationalFuncFromPolyOverFieldQuotient(fNum, polyOne).Div(setup.denCoeff)
	return integrateHyperexpLaurentTerm(c0, -setup.denExp, setup, acc)
}

func integrateHyperexpLaurentTerm(c *RationalFunc, e int, setup *hyperexpLaurentSetup, acc *hyperexpLaurentAccumulator) bool {
	if c == nil || c.IsZero() {
		return true
	}
	rec := setup.subField.recorder()
	if rec == nil {
		return integrateHyperexpLaurentTermBody(c, e, setup, acc)
	}
	s := rdeBeginExpPower(rec, e, c, expPowerRate(e, setup.eta))
	defer rec.End(s)
	acc.lastY = nil
	wasElementary := acc.isElementary
	ok := integrateHyperexpLaurentTermBody(c, e, setup, acc)
	rdeEndLaurentPower(s, acc, wasElementary, ok)
	return ok
}

func integrateHyperexpLaurentTermBody(c *RationalFunc, e int, setup *hyperexpLaurentSetup, acc *hyperexpLaurentAccumulator) bool {
	if e != 0 && !setup.etaConstant {
		return integrateHyperexpLaurentTermGeneralEta(c, e, setup, acc)
	}
	dc := setup.subField.DerivOp.DerivRationalFunc(c)
	if dc == nil || !dc.IsZero() {
		// Direct monomial-in-exponential coefficient solve:
		// c = k*u, Du/u = const => y = c/(Du/u + e*eta).
		if setup.topExpVar != "" {
			coeff, m, ok := extractLaurentMonomialCoeff(c, setup.topExpVar)
			if ok && coeff != nil && !coeff.IsZero() {
				if dCoeff := setup.subField.DerivOp.DerivRationalFunc(coeff); dCoeff != nil && dCoeff.IsZero() {
					lambdaU, err := LambdaT(setup.subField.DerivOp, setup.topExpVar)
					if err == nil && lambdaU != nil && !lambdaU.IsZero() {
						if dLambda := setup.subField.DerivOp.DerivRationalFunc(lambdaU); dLambda != nil && dLambda.IsZero() {
							mRF := NewRationalFuncFromInt(m)
							lambdaUM := mRF.Mul(lambdaU)
							eEta := NewRationalFuncFromInt(e).Mul(setup.eta)
							den := lambdaUM.Add(eEta)
							if den != nil && !den.IsZero() {
								if dDen := setup.subField.DerivOp.DerivRationalFunc(den); dDen != nil && dDen.IsZero() {
									acc.addTerm(c.Div(den), e)
									return true
								}
							}
						}
					}
				}
			}
		}

		eEta := NewRationalFuncFromInt(e).Mul(setup.eta)
		rdeResult, err := RischDEWithObstruction(eEta, c, setup.subField.DerivOp, setup.subField, setup.subTopVar)
		if err != nil || rdeResult == nil {
			// Bronstein Thm 5.9.1 (eq. 5.16/5.17): the antiderivative of a_e·t^e is
			// v·t^e where v ∈ k solves Dv + e·η·v = a_e. For e ≠ 0 there is no
			// logarithmic-obstruction branch, so when this RDE was DECIDED to have no solution
			// the integral is provably non-elementary over k(t) — an exponential-integral (Ei)
			// obstruction with the symbolic rate η = Dt/t preserved. Consume the term as
			// non-elementary instead of falling through to paths that cannot integrate it.
			// Any other error (ErrRischDEUndecided, a failed obstruction search) proves nothing:
			// the Laurent route declines (Ferratica-no1e4, review finding H3).
			if e != 0 && errors.Is(err, errRischDEDecidedNoSolution) {
				acc.nonElementary(hyperexpPolyCertificate(setup.fieldVar, e, eEta, c, certificateOf(err)))
				return true
			}
			return false
		}
		if !rdeResult.HasSolution && e != 0 && !rdeResult.NoSolutionDecided {
			// A partial rational part plus a log obstruction found while the Risch DE itself was
			// not decided: e·η ≠ 0, so no elementary integral of this shape exists, but "no
			// solution" was never proved either. Decline.
			return false
		}
		if rdeResult.Y != nil && !rdeResult.Y.IsZero() {
			acc.addTerm(rdeResult.Y, e)
		}
		if rdeResult.HasSolution {
			return true
		}
		if !rdeResult.IsElementary {
			acc.isElementary = false
			return true
		}
		if len(rdeResult.LogObstruction) > 0 {
			if e == 0 {
				acc.logParts = append(acc.logParts, rdeResult.LogObstruction...)
			} else {
				for _, lp := range rdeResult.LogObstruction {
					acc.expLogParts = append(acc.expLogParts, ExpLogPart{
						LogPart:  lp,
						ExpPower: e,
						ExpVar:   setup.fieldVar,
					})
				}
				// Proved: NoSolutionDecided holds here (checked above), Thm 5.9.1.
				acc.nonElementary(hyperexpPolyCertificate(setup.fieldVar, e, eEta, c, rdeResult.Certificate))
			}
		}
		return true
	}

	if e == 0 {
		xRF := NewRationalFunc(NewPolyVar(setup.subField.BaseVar), polyOne)
		acc.polyPart = acc.polyPart.Add(NewPolyOverFieldConst(c.Mul(xRF)))
		return true
	}

	eEta := NewRationalFuncFromInt(e).Mul(setup.eta)
	if eEta == nil || eEta.IsZero() {
		return false
	}
	acc.addTerm(c.Div(eEta), e)
	return true
}

// integrateHyperexpLaurentTermGeneralEta integrates c*t^e, e != 0, when eta = Dt/t is not a
// constant. This is one iteration of Bronstein's IntegrateHyperexponentialPolynomial (Ch. 5,
// printed p. 162, Bronstein/Chapter 5/page_178.png):
//
//	v <- RischDE(i*Dt/t, a)       (* a = Dv + i*v*Dt/t *)
//	if v = "no solution" then beta <- 0 else q <- q + v*t^i
//
// There is no logarithmic branch for i != 0, so a proven "no solution" means the term has no
// elementary integral over k(t). A solver ERROR is not a proof: the term is declined and the
// caller reports that, rather than claiming non-elementarity.
func integrateHyperexpLaurentTermGeneralEta(c *RationalFunc, e int, setup *hyperexpLaurentSetup, acc *hyperexpLaurentAccumulator) bool {
	eEta := NewRationalFuncFromInt(e).Mul(setup.eta).Simplify()
	rde, err := rischDEGeneralFn(eEta, c, setup.subField.DerivOp, setup.subField, setup.subTopVar)
	if err != nil || rde == nil {
		return false
	}
	if rde.HasSolution {
		if rde.Y != nil && !rde.Y.IsZero() {
			acc.addTerm(rde.Y, e)
		}
		return true
	}
	acc.nonElementary(hyperexpPolyCertificate(setup.fieldVar, e, eEta, c, rde.Certificate))
	return true
}

// extractLaurentMonomialCoeff checks whether r = c*varName^e for some coefficient c
// independent of varName, returning (c, e, true) if so.
func extractLaurentMonomialCoeff(r *RationalFunc, varName string) (*RationalFunc, int, bool) {
	if r == nil || r.IsZero() {
		return nil, 0, false
	}
	num := convertPolyMVToPolyOverField(r.Num, varName)
	den := convertPolyMVToPolyOverField(r.Den, varName)
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)

	numCoeff, numExp, ok := polyOverFieldSingleMonomial(num)
	if !ok || numCoeff == nil {
		return nil, 0, false
	}
	denCoeff, denExp, ok := polyOverFieldSingleMonomial(den)
	if !ok || denCoeff == nil {
		return nil, 0, false
	}
	coeff := numCoeff.Div(denCoeff)
	exp := numExp - denExp
	if rationalFuncDependsOnVar(coeff, varName) {
		return nil, 0, false
	}
	return coeff, exp, true
}

func polyOverFieldSingleMonomial(p *PolyOverField) (*RationalFunc, int, bool) {
	if p == nil || p.IsZero() {
		return nil, 0, false
	}
	if p.Head == nil {
		return p.Const, 0, p.Const != nil
	}
	if p.Head.Next != nil || (p.Const != nil && !p.Const.IsZero()) {
		return nil, 0, false
	}
	return p.Head.Coeff, p.Head.Exp, true
}

// IntegrateHyperexponentialPolynomialResult holds the result of polynomial integration
// over a hyperexponential monomial.
type IntegrateHyperexponentialPolynomialResult struct {
	Q            *PolyOverField // The polynomial part of the integral
	Remainder    *PolyOverField // Terms that RDE couldn't solve (need log reduction)
	IsElementary bool           // True if the integral is elementary

	// rdeNoSolution marks the exponents n whose coefficient RDE Dy + n*eta*y = c was solved by
	// RischDEGeneral (subfield derivation, subfield, subfield top variable) WITHOUT error and
	// found to have no solution. CoupledIntegrateTerm would otherwise re-run that same call.
	rdeNoSolution map[int]bool
	// rdeCert holds, for those exponents, the Chapter 6 driver's certificate of that "no solution"
	// (steps mode); an entry may be nil.
	rdeCert map[int]*NoSolutionCertificate
	// rdeUndecided holds, for the exponents whose coefficient RDE (same arguments) returned an
	// error wrapping ErrRischDEUndecided, that error. The coupled integrator reuses it instead of
	// re-running the identical call (Ferratica-dw4ii).
	rdeUndecided map[int]error
}

// IntegrateHyperexponentialPolynomial integrates a polynomial p over a
// hyperexponential monomial t (where Dt/t = η ∈ k).
//
// The problem is to find q ∈ k[t] such that Dq = p.
// For hyperexponential t with Dt = η·t:
//
//	D(a·t^n) = D(a)·t^n + a·n·η·t^n
//
// When D(a) = 0 (a is constant): ∫(c·t^n) = (c/(n·η))·t^n for n ≠ 0
//
// When D(a) ≠ 0 (a depends on subfield variables), we must solve the RDE:
//
//	D(y) + n·η·y = c
//
// If a solution y exists in the coefficient field, then ∫c·t^n = y·t^n.
func IntegrateHyperexponentialPolynomial(p *PolyOverField, field *DifferentialField, fieldVar string) (*IntegrateHyperexponentialPolynomialResult, error) {
	p = normalizePolyOverFieldInput(p)

	if p.IsZero() {
		return &IntegrateHyperexponentialPolynomialResult{
			Q:            NewPolyOverFieldZero(),
			Remainder:    NewPolyOverFieldZero(),
			IsElementary: true,
		}, nil
	}

	D := field.DerivOp

	// Get η = Dt/t
	eta, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, err
	}
	if eta == nil {
		return nil, fmt.Errorf("IntegrateHyperexponentialPolynomial: failed to determine hyperexponential rate")
	}

	if eta.IsZero() {
		// η = 0 means Dt = 0, so t is actually a constant, not hyperexponential
		return nil, fmt.Errorf("IntegrateHyperexponentialPolynomial: η = 0, use primitive integration")
	}

	// Build the integral term by term
	q := NewPolyOverFieldZero()         // Successfully integrated terms
	remainder := NewPolyOverFieldZero() // Terms RDE couldn't solve
	var rdeNoSolution map[int]bool
	var rdeCert map[int]*NoSolutionCertificate
	var rdeUndecided map[int]error

	// Get the subfield (field without the top hyperexponential extension)
	subField := field.GetSubField()
	subTopVar := ""
	if subField != nil {
		subTopVar = subField.GetTopVariable()
	}

	etaIsConstant := false
	if subField != nil && subField.DerivOp != nil && eta != nil {
		etaIsConstant = subField.DerivOp.DerivRationalFunc(eta).Simplify().IsZero()
	}

	// Process non-constant terms. In a derivation run each power t^n is one recorded step of the
	// box (p.162); ps is closed when the next power starts.
	rec := field.recorder()
	var ps *DerivationStep
	for term := p.Head; term != nil; term = term.Next {
		rec.End(ps)
		ps = nil
		n := term.Exp
		c := term.Coeff // RationalFunc in the coefficient field

		if n == 0 {
			// This shouldn't happen as constant is stored separately, but handle it
			continue
		}
		if rec != nil {
			ps = rdeBeginExpPower(rec, n, c, expPowerRate(n, eta))
		}

		// Check if the coefficient is constant w.r.t. derivation
		Dc := D.DerivRationalFunc(c)
		if Dc.IsZero() && etaIsConstant {
			// Safe shortcut: when D(c)=0 and D(η)=0 in the subfield, we have
			// ∫ c·t^n = (c/(n·η))·t^n (n ≠ 0).
			nRat := NewRationalFuncFromInt(n)
			denom := nRat.Mul(eta) // n·η
			aCoeff := c.Div(denom) // c/(n·η)
			q = q.Add(NewPolyOverFieldMonomial(fieldVar, aCoeff, n))
			rdeExpPowerSolved(ps, aCoeff)
			continue
		}

		// General case: solve the RDE Dy + n·η·y = c in the subfield.
		if subField == nil || subField.DerivOp == nil || subTopVar == "" {
			// No subfield available: cannot solve the coefficient RDE, so treat as remainder.
			remainder = remainder.Add(NewPolyOverFieldMonomial(fieldVar, c, n))
			continue
		}

		nRat := NewRationalFuncFromInt(n)
		f := nRat.Mul(eta) // n·η

		rdeResult, err := rischDEGeneralFn(f, c, subField.DerivOp, subField, subTopVar)
		if err != nil {
			if errors.Is(err, ErrRischDEUndecided) {
				// Not decided: the term stays in the remainder WITHOUT the rdeNoSolution mark, so
				// nothing downstream reads it as a proved "no solution" (Ferratica-rjcsr.3).
				remainder = remainder.Add(NewPolyOverFieldMonomial(fieldVar, c, n))
				rdeExpPowerUndecided(ps, err)
				if rdeUndecided == nil {
					rdeUndecided = map[int]error{}
				}
				rdeUndecided[n] = err
				continue
			}
			return nil, fmt.Errorf("IntegrateHyperexponentialPolynomial: RDE solver failed: %w", err)
		}

		if !rdeResult.HasSolution {
			// RDE has no rational solution in the coefficient field.
			remainder = remainder.Add(NewPolyOverFieldMonomial(fieldVar, c, n))
			if rdeNoSolution == nil {
				rdeNoSolution = map[int]bool{}
				rdeCert = map[int]*NoSolutionCertificate{}
			}
			rdeNoSolution[n] = true
			rdeCert[n] = rdeResult.Certificate
			if ps != nil {
				rdeExpPowerNoSolution(ps, hyperexpPolyCertificate(fieldVar, n, f, c, rdeResult.Certificate))
			}
			continue
		}

		q = q.Add(NewPolyOverFieldMonomial(fieldVar, rdeResult.Y, n))
		rdeExpPowerSolved(ps, rdeResult.Y)
	}
	rec.End(ps)

	// Check for constant term - cannot be integrated as polynomial in t
	// For hyperexponential, ∫c dt (where c ∈ k) requires solving D(q) = c
	// If D(t^n) = n·η·t^n, then no polynomial q satisfies D(q) = c (constant)
	if p.Const != nil && !p.Const.IsZero() {
		// Constant term present - add to remainder
		constTerm := NewPolyOverFieldConst(p.Const)
		remainder = remainder.Add(constTerm)
	}

	// If there's a remainder, the polynomial part is not fully elementary
	// but the caller can apply residue reduction to the remainder
	isElementary := remainder.IsZero()

	return &IntegrateHyperexponentialPolynomialResult{
		Q:             q,
		Remainder:     remainder,
		IsElementary:  isElementary,
		rdeNoSolution: rdeNoSolution,
		rdeCert:       rdeCert,
		rdeUndecided:  rdeUndecided,
	}, nil
}

// createMinimalField creates a minimal DifferentialField from a DiffOperator.
// This is for backwards compatibility with functions that only have an operator.
func createMinimalField(D *DiffOperator, topVar string) *DifferentialField {
	// Find the base variable (first variable that's not topVar)
	baseVar := "x"
	for _, v := range sortedDerivationVars(D) {
		if v != topVar {
			baseVar = v
			break
		}
	}

	// Create a field with the base variable
	field := &DifferentialField{
		BaseVar:    baseVar,
		Extensions: []*Extension{},
		DerivOp:    D,
	}

	// Add the top extension as hyperexponential if it's not the base var
	if topVar != baseVar {
		ext := &Extension{
			Var:  topVar,
			Type: ExtensionExp,
		}
		field.Extensions = append(field.Extensions, ext)
	}

	return field
}

// VerifyHyperexponentialIntegral verifies that the result is an antiderivative of f.
// That is, D(polyPart + gNum/gDen) = fNum/fDen.
func VerifyHyperexponentialIntegral(result *IntegrateHyperexponentialResult, fNum, fDen *PolyOverField, D *DiffOperator) (bool, error) {
	// Compute D(polyPart)
	DpolyPart, err := D.DerivPolyOverField(result.PolyPart)
	if err != nil {
		return false, err
	}

	// Compute D(gNum/gDen) using quotient rule
	// D(g) = (D(gNum)*gDen - gNum*D(gDen)) / gDen²
	DgNum, err := D.DerivPolyOverField(result.GNum)
	if err != nil {
		return false, err
	}

	DgDen, err := D.DerivPolyOverField(result.GDen)
	if err != nil {
		return false, err
	}

	// Numerator of D(gNum/gDen): D(gNum)*gDen - gNum*D(gDen)
	ratPartNum := DgNum.Mul(result.GDen).Sub(result.GNum.Mul(DgDen))
	// Denominator of D(gNum/gDen): gDen²
	ratPartDen := result.GDen.Mul(result.GDen)

	// Total derivative: D(polyPart) + ratPartNum/ratPartDen
	// = (D(polyPart) * ratPartDen + ratPartNum) / ratPartDen
	totalNum := DpolyPart.Mul(ratPartDen).Add(ratPartNum)
	totalDen := ratPartDen

	// Check if totalNum/totalDen = fNum/fDen
	// Cross multiply: totalNum * fDen = fNum * totalDen
	lhs := totalNum.Mul(fDen)
	rhs := fNum.Mul(totalDen)

	diff := lhs.Sub(rhs)
	if diff.IsZero() {
		return true, nil
	}
	rf, err := polyOverFieldToRationalFuncMultivariate(diff)
	if err != nil {
		return false, nil
	}
	return rf.Simplify().IsZero(), nil
}

// VerifyHyperexponentialIntegralSimple verifies that g is an antiderivative of f.
// That is, Dg = f. This is the simpler version for rational-only results.
func VerifyHyperexponentialIntegralSimple(gNum, gDen, fNum, fDen *PolyOverField, D *DiffOperator) (bool, error) {
	// Compute D(gNum/gDen) using quotient rule
	// D(g) = (D(gNum)*gDen - gNum*D(gDen)) / gDen²

	DgNum, err := D.DerivPolyOverField(gNum)
	if err != nil {
		return false, err
	}

	DgDen, err := D.DerivPolyOverField(gDen)
	if err != nil {
		return false, err
	}

	// Numerator of D(g): D(gNum)*gDen - gNum*D(gDen)
	resultNum := DgNum.Mul(gDen).Sub(gNum.Mul(DgDen))
	// Denominator of D(g): gDen²
	resultDen := gDen.Mul(gDen)

	// Check if resultNum/resultDen = fNum/fDen
	// Cross multiply: resultNum * fDen = fNum * resultDen
	lhs := resultNum.Mul(fDen)
	rhs := fNum.Mul(resultDen)

	diff := lhs.Sub(rhs)
	if diff.IsZero() {
		return true, nil
	}
	rf, err := polyOverFieldToRationalFuncMultivariate(diff)
	if err != nil {
		return false, nil
	}
	return rf.Simplify().IsZero(), nil
}

// CoupledIntegrateResult holds the result of coupled integration for a term c·t^n.
type CoupledIntegrateResult struct {
	// PolyPart is the polynomial part of the integral (g such that ∫c·t^n = g·t^something + ...)
	PolyPart *PolyOverField
	// RationalPartNum/Den is the rational function part
	RationalPartNum *PolyOverField
	RationalPartDen *PolyOverField
	// LogParts are the plain logarithmic terms (not multiplied by exp)
	LogParts []LogPart
	// ExpLogParts are log terms multiplied by exp(x)^n
	ExpLogParts []ExpLogPart
	// IsElementary is true if the integral was found to be elementary
	IsElementary bool
	// Certificate (steps mode) says why the integral is not elementary when that was proved by a
	// decided Risch differential equation (IntegrateHyperexponentialPolynomial, p.162,
	// Theorem 5.9.1), or by the coefficient field's own integrator for n = 0. Data: IsElementary
	// is the verdict.
	Certificate *NoSolutionCertificate
}

// CoupledIntegrateTerm implements the direct RDE approach for coupled integration.
//
// Given a term c·t^n where:
//   - t is hyperexponential with Dt/t = η ∈ k
//   - c is a rational function in the subfield k
//
// This function uses the direct RDE approach from Trager/Bronstein:
//
// 1. Set up the RDE: Dy + n·η·y = c in the subfield K
// 2. Solve the RDE with obstruction detection
// 3. If rational solution y exists: add y·t^n to result
// 4. If logarithmic obstruction exists: add (log part)·t^n + (rational part)·t^n
//
// This correctly handles cases like ∫ exp(x)·(trig expression) dx where
// the trig part has both a rational component and a logarithmic obstruction.
func CoupledIntegrateTerm(c *RationalFunc, n int, field *DifferentialField, fieldVar string, maxIter int) (*CoupledIntegrateResult, error) {
	return coupledIntegrateTerm(c, n, field, fieldVar, maxIter, false)
}

// coupledIntegrateTerm is CoupledIntegrateTerm. rdeKnownNoSolution = true means the caller has
// already run RischDEGeneral(n*eta, c, subfield derivation, subfield, subfield top variable)
// without error and found no solution, so Step 1's RDE is not repeated (see
// rischDEWithObstruction).
func coupledIntegrateTerm(c *RationalFunc, n int, field *DifferentialField, fieldVar string, maxIter int, rdeKnownNoSolution bool) (*CoupledIntegrateResult, error) {
	return coupledIntegrateTermCert(c, n, field, fieldVar, maxIter, rdeKnownNoSolution, nil, nil)
}

// coupledIntegrateTermCert is coupledIntegrateTerm with the certificate of the Risch DE the caller
// already decided (knownCert, steps mode); in a derivation run it records the power's step unless
// the caller recorded it (a known "no solution" for n != 0). knownUndecided is the
// ErrRischDEUndecided error the caller's identical coefficient RDE returned (nil if none).
func coupledIntegrateTermCert(c *RationalFunc, n int, field *DifferentialField, fieldVar string, maxIter int, rdeKnownNoSolution bool, knownCert *NoSolutionCertificate, knownUndecided error) (*CoupledIntegrateResult, error) {
	rec := field.recorder()
	if rec == nil || c == nil || c.IsZero() || (n != 0 && rdeKnownNoSolution) {
		return coupledIntegrateTermBody(c, n, field, fieldVar, maxIter, rdeKnownNoSolution, knownCert, knownUndecided)
	}
	s := rdeBeginExpPower(rec, n, c, expPowerRateIn(n, field, fieldVar))
	defer rec.End(s)
	res, err := coupledIntegrateTermBody(c, n, field, fieldVar, maxIter, rdeKnownNoSolution, knownCert, knownUndecided)
	rdeEndCoupledPower(s, res, err)
	return res, err
}

func coupledIntegrateTermBody(c *RationalFunc, n int, field *DifferentialField, fieldVar string, maxIter int, rdeKnownNoSolution bool, knownCert *NoSolutionCertificate, knownUndecided error) (*CoupledIntegrateResult, error) {
	if c == nil || c.IsZero() {
		return &CoupledIntegrateResult{
			PolyPart:     NewPolyOverFieldZero(),
			IsElementary: true,
		}, nil
	}

	D := field.DerivOp
	subField := field.GetSubField()
	if subField == nil {
		return nil, fmt.Errorf("CoupledIntegrateTerm: no subfield available")
	}

	// Get η = Dt/t
	eta, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("CoupledIntegrateTerm: failed to get η: %w", err)
	}

	subTopVar := subField.GetTopVariable()
	if subTopVar == "" {
		return nil, fmt.Errorf("CoupledIntegrateTerm: no subfield variable")
	}

	// Compute f = n·η for the RDE: Dy + f·y = c
	nRat := NewRationalFuncFromInt(n)
	f := nRat.Mul(eta) // n·η

	// Step 1: Try the direct RDE approach with obstruction detection
	// Pass subField so the RDE solver knows about algebraic extensions (e.g. sqrt(x))
	rdeResult, err := rischDEWithObstruction(f, c, subField.DerivOp, subField, subTopVar, rdeKnownNoSolution, knownUndecided)
	if err != nil {
		if n != 0 && errors.Is(err, errRischDEDecidedNoSolution) {
			// Dy + n*eta*y = c was DECIDED to have no solution in k and n != 0, so c*t^n has no
			// elementary integral over k(t) (Bronstein Thm 5.9.1, IntegrateHyperexponentialPolynomial,
			// printed p.162). Integration by parts cannot change that, and an "answer" from it
			// would be wrong.
			return &CoupledIntegrateResult{
				PolyPart:     NewPolyOverFieldZero(),
				IsElementary: false,
				Certificate:  hyperexpPolyCertificate(fieldVar, n, f, c, firstCertificate(certificateOf(err), knownCert)),
			}, nil
		}
		// RDE failed or is undecided - fall back to integration by parts, which declines
		// (an error) whenever it cannot finish.
		return fallbackCoupledIntegrate(c, n, field, fieldVar, maxIter)
	}

	// Step 2: Process the result
	var totalPolyPart = NewPolyOverFieldZero()
	var allLogParts []LogPart
	var allExpLogParts []ExpLogPart

	if rdeResult.HasSolution {
		// Complete rational solution found
		// Add y·t^n to the result
		if rdeResult.Y != nil && !rdeResult.Y.IsZero() {
			yTerm := NewPolyOverFieldMonomial(fieldVar, rdeResult.Y, n)
			totalPolyPart = totalPolyPart.Add(yTerm)
		}
		return &CoupledIntegrateResult{
			PolyPart:     totalPolyPart,
			LogParts:     allLogParts,
			ExpLogParts:  allExpLogParts,
			IsElementary: true,
		}, nil
	}

	// Step 3: No complete rational solution - use partial solution + log obstruction
	if rdeResult.IsElementary {
		// If the obstruction is multiplied by a non-constant hyperexponential factor
		// (n != 0), the integral is non-elementary (Ei-type obstruction).
		// Propagate non-elementary status
		// while still returning the obstruction data for diagnostics.
		if len(rdeResult.LogObstruction) > 0 && n != 0 {
			if !rdeResult.NoSolutionDecided {
				// The obstruction was found while the Risch DE itself was undecided: no proof
				// that Dy + n*eta*y = c has no solution, so no verdict (Ferratica-no1e4).
				return nil, rdeUndecidedError("CoupledIntegrateTerm: Dy + (%s)*y = %s was not decided", f.String(), c.String())
			}
			for _, lp := range rdeResult.LogObstruction {
				expLogPart := ExpLogPart{
					LogPart:  lp,
					ExpPower: n,
					ExpVar:   fieldVar,
				}
				allExpLogParts = append(allExpLogParts, expLogPart)
			}
			if rdeResult.Y != nil && !rdeResult.Y.IsZero() {
				yTerm := NewPolyOverFieldMonomial(fieldVar, rdeResult.Y, n)
				totalPolyPart = totalPolyPart.Add(yTerm)
			}
			return &CoupledIntegrateResult{
				PolyPart:     totalPolyPart,
				LogParts:     allLogParts,
				ExpLogParts:  allExpLogParts,
				IsElementary: false,
				Certificate:  hyperexpPolyCertificate(fieldVar, n, f, c, firstCertificate(rdeResult.Certificate, knownCert)),
			}, nil
		}

		// We have a partial rational solution and log obstruction

		// Add the rational part (multiplied by t^n)
		// The rational part in this context is the original c (the integrand)
		// multiplied by t^n - this represents the "rational contribution"
		if rdeResult.Y != nil && !rdeResult.Y.IsZero() {
			yTerm := NewPolyOverFieldMonomial(fieldVar, rdeResult.Y, n)
			totalPolyPart = totalPolyPart.Add(yTerm)
		}

		// Add the logarithmic obstruction (multiplied by t^n)
		for _, lp := range rdeResult.LogObstruction {
			if n == 0 {
				// For n=0, these are plain log terms
				allLogParts = append(allLogParts, lp)
			} else {
				// For n>0, wrap with exp factor
				expLogPart := ExpLogPart{
					LogPart:  lp,
					ExpPower: n,
					ExpVar:   fieldVar,
				}
				allExpLogParts = append(allExpLogParts, expLogPart)
			}
		}

		return &CoupledIntegrateResult{
			PolyPart:     totalPolyPart,
			LogParts:     allLogParts,
			ExpLogParts:  allExpLogParts,
			IsElementary: true,
		}, nil
	}

	// Not elementary
	return &CoupledIntegrateResult{
		PolyPart:     totalPolyPart,
		LogParts:     allLogParts,
		ExpLogParts:  allExpLogParts,
		IsElementary: false,
	}, nil
}

// fallbackCoupledIntegrate is the original integration-by-parts approach.
// Used as a fallback when direct RDE approach fails.
//
// It returns IsElementary = false only for a PROVED verdict (Ferratica-no1e4, review
// finding H3):
//   - n = 0: the coefficient-field integrator's own verdict on ∫c (the same question);
//   - n != 0: a remainder coefficient c' whose Risch DE Dy + n*eta*y = c' was DECIDED to have no
//     solution in k. Then ∫c'·t^n is not elementary over k(t) (Bronstein Thm 5.9.1, printed p.162;
//     c'·t^n is a one-term Laurent polynomial with zero t^0 part), and ∫c·t^n = S·t^n + ∫c'·t^n
//     is not elementary either.
//
// Every other way the iteration stops (a failed subfield integration, logarithms in ∫c for
// n != 0, an undecided Risch DE, a fixed point, the iteration cap) is a decline: an error that
// wraps ErrRischDEUndecided and the last cause.
func fallbackCoupledIntegrate(c *RationalFunc, n int, field *DifferentialField, fieldVar string, maxIter int) (*CoupledIntegrateResult, error) {
	D := field.DerivOp
	subField := field.GetSubField()
	if subField == nil {
		return nil, fmt.Errorf("fallbackCoupledIntegrate: no subfield available")
	}

	// Get η = Dt/t
	eta, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("fallbackCoupledIntegrate: failed to get η: %w", err)
	}

	subTopVar := subField.GetTopVariable()
	if subTopVar == "" {
		return nil, fmt.Errorf("fallbackCoupledIntegrate: no subfield variable")
	}

	// Accumulated results
	totalPolyPart := NewPolyOverFieldZero()
	var allLogParts []LogPart
	var allExpLogParts []ExpLogPart
	currentC := c
	nRat := NewRationalFuncFromInt(n)
	nEta := nRat.Mul(eta) // n·η
	var lastRDEErr error

	declined := func(format string, args ...any) (*CoupledIntegrateResult, error) {
		msg := fmt.Sprintf(format, args...)
		if lastRDEErr != nil {
			return nil, fmt.Errorf("%w: fallbackCoupledIntegrate: %s; last Risch DE: %w", ErrRischDEUndecided, msg, lastRDEErr)
		}
		return nil, rdeUndecidedError("fallbackCoupledIntegrate: %s", msg)
	}

	for iter := 0; iter < maxIter; iter++ {
		// Step 1: Integrate c in the subfield to get S + Σ log terms
		var S *RationalFunc
		var logParts []LogPart
		var integralElementary bool

		// Integrate c in the subfield using the general integrator
		cNum := convertPolyMVToPolyOverField(currentC.Num, subTopVar)
		cDen := convertPolyMVToPolyOverField(currentC.Den, subTopVar)
		subResult, err := Integrate(cNum, cDen, subField)
		if err != nil {
			return nil, fmt.Errorf("%w: fallbackCoupledIntegrate: integrating %s in the coefficient field: %w", ErrRischDEUndecided, currentC.String(), err)
		}
		if subResult == nil {
			return declined("no result integrating %s in the coefficient field", currentC.String())
		}

		integralElementary = subResult.IsElementary

		if subResult.RationalPartNum != nil && subResult.RationalPartDen != nil && !subResult.RationalPartNum.IsZero() {
			sNum, convErr := polyOverFieldToPolyMV(subResult.RationalPartNum)
			if convErr != nil {
				return declined("rational part not convertible: %v", convErr)
			}
			sDen, convErr := polyOverFieldToPolyMV(subResult.RationalPartDen)
			if convErr != nil {
				return declined("rational part not convertible: %v", convErr)
			}
			S = NewRationalFunc(sNum, sDen)
		} else {
			S = rationalZero
		}

		logParts = append(logParts, subResult.LogParts...)
		// The subfield integral may also carry real logarithms, arctangents and exp-weighted
		// logarithms (integrateBaseCase returns ArctanParts for quadratic denominators). Dropping
		// them returned a wrong antiderivative; carry them, or decline where they cannot be
		// carried (Ferratica-vtmhd).
		logParts = append(logParts, realLogTermsToLogParts(subResult.RealLogParts)...)
		logParts = append(logParts, realLogTermsToLogParts(subResult.ArctanParts)...)
		if len(subResult.ExpLogParts) > 0 {
			if n != 0 {
				// A decline, not a failure: the integral exists in the subfield, and only its product with t^n
				// has no representation here. hyperexpTermDeclined marks it for the outermost request.
				return nil, fmt.Errorf("fallbackCoupledIntegrate: the subfield integral carries exp-weighted logarithms; cannot multiply them by %s^%d", fieldVar, n)
			}
			allExpLogParts = append(allExpLogParts, subResult.ExpLogParts...)
		}

		if !integralElementary {
			if n == 0 && iter == 0 {
				// ∫c·t^0 = ∫c: the coefficient-field integrator answered this very question.
				return &CoupledIntegrateResult{
					PolyPart:     totalPolyPart,
					LogParts:     allLogParts,
					ExpLogParts:  allExpLogParts,
					IsElementary: false,
					Certificate:  coefficientFieldCertificate(subResult),
				}, nil
			}
			// For n != 0, ∫c ∉ elementary(k) says nothing about ∫c·t^n.
			return declined("∫(%s) is not elementary in the coefficient field, which proves nothing about the factor %s^%d", currentC.String(), fieldVar, n)
		}

		if n != 0 && len(logParts) > 0 {
			// Integration by parts would need (log u)·t^n, which is not in k(t); this proves
			// nothing about ∫c·t^n.
			return declined("∫(%s) needs logarithms; integration by parts against %s^%d cannot finish", currentC.String(), fieldVar, n)
		}

		// Step 2: Apply integration by parts
		if S != nil && !S.IsZero() {
			sTerm := NewPolyOverFieldMonomial(fieldVar, S, n)
			totalPolyPart = totalPolyPart.Add(sTerm)
		}

		// Add log parts with exp factor tracking
		for _, lp := range logParts {
			if n == 0 {
				allLogParts = append(allLogParts, lp)
			} else {
				expLogPart := ExpLogPart{
					LogPart:  lp,
					ExpPower: n,
					ExpVar:   fieldVar,
				}
				allExpLogParts = append(allExpLogParts, expLogPart)
			}
		}

		// Step 3: Compute the new remainder coefficient
		// Integration by parts with hyperexponential t^n:
		// If S' = currentC in the subfield, then
		//   ∫ currentC·t^n = S·t^n - ∫ (n·η·S)·t^n
		// so the next remainder coefficient is -(n·η·S).
		newRemainderCoeff := nEta.Mul(S).Neg()

		if newRemainderCoeff.IsZero() || newRemainderCoeff.Simplify().IsZero() {
			return &CoupledIntegrateResult{
				PolyPart:     totalPolyPart,
				LogParts:     allLogParts,
				ExpLogParts:  allExpLogParts,
				IsElementary: true,
			}, nil
		}

		// Step 4: Try to solve RDE for the new remainder
		rdeResult, err := rischDEGeneralFn(nEta, newRemainderCoeff, subField.DerivOp, subField, subTopVar)
		switch {
		case err != nil:
			lastRDEErr = err
		case rdeResult != nil && rdeResult.HasSolution && rdeResult.Y != nil:
			yTerm := NewPolyOverFieldMonomial(fieldVar, rdeResult.Y, n)
			totalPolyPart = totalPolyPart.Add(yTerm)
			return &CoupledIntegrateResult{
				PolyPart:     totalPolyPart,
				LogParts:     allLogParts,
				ExpLogParts:  allExpLogParts,
				IsElementary: true,
			}, nil
		case rdeResult != nil && !rdeResult.HasSolution:
			// Decided: Dy + n·η·y = c' has no solution in k (n != 0 here, since n·η·S ≠ 0), so
			// ∫c'·t^n and hence ∫c·t^n are not elementary over k(t) (Thm 5.9.1).
			return &CoupledIntegrateResult{
				PolyPart:     totalPolyPart,
				LogParts:     allLogParts,
				ExpLogParts:  allExpLogParts,
				IsElementary: false,
				Certificate:  hyperexpPolyCertificate(fieldVar, n, nEta, newRemainderCoeff, rdeResult.Certificate),
			}, nil
		}

		// Check for fixed point (avoid Simplify() which can cause infinite loops in GCD)
		// Instead, do a simpler structural comparison
		diffC := newRemainderCoeff.Sub(currentC)
		if diffC.IsZero() || (diffC.Num.IsZero()) {
			return declined("integration by parts reached the fixed point %s", currentC.String())
		}
		currentC = newRemainderCoeff
	}

	// Max iterations reached: nothing was decided.
	return declined("no decision after %d integration-by-parts steps", maxIter)
}

// containsVarInRationalFunc returns true if the RationalFunc contains the given variable.
func containsVarInRationalFunc(r *RationalFunc, varName string) bool {
	if r == nil {
		return false
	}
	return polyMVContainsVar(r.Num, varName) || polyMVContainsVar(r.Den, varName)
}
