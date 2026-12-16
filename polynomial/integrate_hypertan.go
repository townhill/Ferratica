package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

// IntegrateHypertangentResult holds the result of hypertangent integration.
type IntegrateHypertangentResult struct {
	G            *PolyOverField     // The integral (rational part + polynomial part)
	GNum         *PolyOverField     // Numerator of rational part
	GDen         *PolyOverField     // Denominator of rational part
	LogCoeff     *RationalFunc      // Coefficient c in c*log(t²+1) term (for hypertangent-specific log)
	LogParts     []LogPart          // Log parts from ResidueReduce (for general poles)
	BaseResult   *IntegrationResult // Integral of residual in the base field (constant in t)
	IsElementary bool               // True if integral is elementary over k(t)
	// RemainderNum/RemainderDen, set only when IsElementary is false, hold the exact integrand
	// remainder f - D(elementary part) that the algorithm proved has no elementary integral.
	// The elementary part is GNum/GDen + LogParts + LogCoeff*log(t^2+1), plus BaseResult when
	// BaseResult.IsElementary; a non-elementary BaseResult (attached only when its verdict
	// carries a certified NonElementaryReason) is the attempt on the remainder itself and is
	// NOT part of the elementary part. nil when the remainder could not be formed exactly.
	//
	// IsElementary=false is a PROOF only for the verdicts of this algorithm (ResidueReduce
	// beta=0, CoupledDESystem no solution, Dc != 0) or a certified BaseResult. A remainder in k
	// that the recursive integrator merely failed on is returned as an unintegrated residual:
	// IsElementary=false, RemainderNum set, BaseResult nil.
	RemainderNum, RemainderDen *PolyOverField
	// BaseIntegrandNum/BaseIntegrandDen hold the element s = f - D(g1 + g2 + q1 + q2 + c*log(t^2+1))
	// of k that BaseResult integrates (nil when s = 0 or the algorithm stopped earlier). With it
	// the t-part and the k-part of the answer can each be checked exactly in their own field.
	BaseIntegrandNum, BaseIntegrandDen *PolyOverField
	// Certificate is the proof behind IsElementary = false when it comes from the reduced step
	// (the coupled system (5.20), Theorem 5.10.3); nil for the other verdicts, which are not yet
	// recorded as certificates (Ferratica-nesgr).
	Certificate *NoSolutionCertificate
}

// IntegrateHypertangentPolynomialResult holds the result of polynomial integration
// over a hypertangent monomial.
type IntegrateHypertangentPolynomialResult struct {
	Q *PolyOverField // Polynomial part of integral
	C *RationalFunc  // Coefficient c such that p - Dq - c*D(t²+1)/(t²+1) ∈ k
}

// IntegrateHypertangentReducedResult holds the result of reduced integration.
type IntegrateHypertangentReducedResult struct {
	Q            *ReducedElement // The integral q ∈ k⟨t⟩ (proper representation with denominator)
	QPoly        *PolyOverField  // Q as polynomial (only valid if Q.DenPower == 0)
	IsElementary bool            // β: true if p - Dq ∈ k[t], false otherwise
	// Certificate, set when IsElementary is false, is the proof: (5.20) has no solution in k
	// (Theorem 5.10.3), with the coupled system's own certificate inside (Ferratica-nesgr).
	Certificate *NoSolutionCertificate
}

var integrateHypertangentPolynomialMainFn = IntegrateHypertangentPolynomial
var coupledDESystemHypertanFn = CoupledDESystemInK

// IntegrateHypertangent implements the algorithm from Bronstein page 172.
//
// Given a differential field k such that √-1 ∉ k, a hypertangent monomial
// t over k and f ∈ k(t), returns g elementary over k(t) and β ∈ {0,1} such that
// f - Dg ∈ k if β = 1, or f - Dg does not have an elementary integral over k(t)
// if β = 0.
//
// Algorithm:
//
//	(g₁, h, r) ← HermiteReduce(f, D)
//	(g₂, β) ← ResidueReduce(h, D)
//	if β = 0 then return(g₁ + g₂, 0)
//	p ← h - Dg₂ + r
//	(q₁, β) ← IntegrateHypertangentReduced(p, D)
//	if β = 0 then return(g₁ + g₂ + q₁, 0)
//	(q₂, c) ← IntegrateHypertangentPolynomial(p - Dq₁, D)
//	if Dc = 0 then return(g₁ + g₂ + q₁ + q₂ + c·log(t²+1), 1)
//	else return(g₁ + g₂ + q₁ + q₂, 0)
//
// errHypertangentImaginaryConstant reports that the algorithm's stated precondition sqrt(-1) not
// in k is violated, so IntegrateHypertangent declines. It is an ERROR, not IsElementary:false: a
// violated hypothesis says nothing whatever about elementarity, and asserting non-elementarity
// here would be a wrong answer rather than a decline.
//
// The dispatcher (Integrate, case MonomialTypeHypertangent) no longer lets this error abort an
// integration: when sqrt(-1) is in k it routes to integrateHypertangentOverImaginaryUnit
// (integrate_hypertan_imaginary.go), the change of monomial theta = (sqrt(-1) - t)/(sqrt(-1) + t)
// to a hyperexponential monomial that Bronstein states in section 5.10, printed p.166
// (Bronstein/Images/Chapter 5/page_182.png), and integrates with the hyperexponential algorithm
// (Ferratica-klwpd). This error is therefore reached only by DIRECT callers of
// IntegrateHypertangent, and the guard below stays for them (TestImaginaryUnitGuardRemainsForDirectCallers).
var errHypertangentImaginaryConstant = errors.New(
	"IntegrateHypertangent: precondition sqrt(-1) not in k is violated (Bronstein p.172)")

// constantFieldContainsImaginaryUnit reports whether Const(k) contains sqrt(-1), i.e. whether some
// algebraic constant of the field has minimal polynomial x^2 + 1.
func constantFieldContainsImaginaryUnit(field *DifferentialField) bool {
	if field == nil || field.ConstField == nil {
		return false
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil {
			continue
		}
		if polyMVIsXSquaredPlusOne(ac.MinimalPoly) {
			return true
		}
	}
	return false
}

// polyMVIsXSquaredPlusOne reports whether p is exactly x^2 + 1 in its own variable.
func polyMVIsXSquaredPlusOne(p *PolyMV) bool {
	if p == nil || p.Var == "" || p.Head == nil {
		return false
	}
	if p.Head.Exp != 2 || p.Head.Coeff == nil || !p.Head.Coeff.IsOne() {
		return false
	}
	// No x^1 term, and the constant term is exactly 1.
	next := p.Head.Next
	if next == nil {
		return false
	}
	if next.Exp != 0 || next.Coeff == nil || !next.Coeff.IsOne() || next.Next != nil {
		return false
	}
	return true
}

// errHypertangentDeclined marks every return of IntegrateHypertangent in which a sub-step could
// not be completed: a representation the algorithm guarantees did not materialize, a sub-solver
// errored, a self-check failed. Such a return is a DECLINE. It says nothing about elementarity
// and must never be reported as IsElementary:false (CLAUDE.md "Declining is not a proof";
// Ferratica-rhzgu). Callers test it with errors.Is.
var errHypertangentDeclined = errors.New("IntegrateHypertangent: declined")

func hypertangentDecline(format string, args ...any) error {
	return fmt.Errorf("%w: %s", errHypertangentDeclined, fmt.Sprintf(format, args...))
}

func IntegrateHypertangent(fNum, fDen *PolyOverField, field *DifferentialField, fieldVar string) (*IntegrateHypertangentResult, error) {
	if field == nil {
		return nil, fmt.Errorf("IntegrateHypertangent: field must not be nil")
	}
	// PRECONDITION, stated by the source and until now only transcribed into the doc comment
	// above (Bronstein/Chapter 5/page_188.png, printed p.172): "Given a differential field k such
	// that sqrt(-1) NOT-IN k, a hypertangent monomial t over k and f in k(t)...".
	//
	// It is not decorative. The algorithm's final step returns
	//     g1 + g2 + q1 + q2 + c*log(t^2 + 1)
	// which presupposes t^2+1 is irreducible over k. If sqrt(-1) is in k then t^2+1 = (t-i)(t+i)
	// splits and that construction is degenerate. Measured before this guard, 1/(tan(x)-i) came
	// back as
	//     Sum_{z: (4i^4+8i^2+4)z^3 + (i^2-3)z - 1 = 0} z*log((2zi^2-6z-3)tan(x) + (8z+1)i)
	// whose leading coefficient is 4(i^2+1)^2 = 0 under i^2 = -1 -- a RootSum indexed by a
	// polynomial that is not the degree it claims (Ferratica-7fec).
	//
	// Declining is the honest outcome: the caller falls through rather than running a
	// construction whose hypothesis fails. The integration dispatcher does not call this function
	// when sqrt(-1) is in k: it uses the hyperexponential change of monomial of Bronstein p.166
	// (integrateHypertangentOverImaginaryUnit, Ferratica-klwpd), so this guard is reached
	// only by direct callers.
	if constantFieldContainsImaginaryUnit(field) {
		return nil, errHypertangentImaginaryConstant
	}
	D := field.DerivOp
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)

	if fDen.IsZero() {
		return nil, fmt.Errorf("IntegrateHypertangent: zero denominator")
	}
	alpha := getHypertangentAlpha(D, fieldVar)
	if alpha == nil || alpha.IsZero() {
		return nil, hypertangentDecline("could not form alpha = Dt/(t^2+1) for %s", fieldVar)
	}
	if rationalFuncDependsOnVar(alpha, fieldVar) {
		return nil, hypertangentDecline("Dt/(t^2+1) depends on %s, so %s is not a hypertangent monomial", fieldVar, fieldVar)
	}

	// Step 1: (g1, h, r) <- HermiteReduce(f, D), Bronstein p.139 (Bronstein/Chapter 5/page_155.png).
	//
	// HermiteReduce first takes the CANONICAL REPRESENTATION f = f_p + f_s + f_n and Hermite-reduces
	// only the normal part f_n; the special part f_s goes into the reduced element r untouched.
	// By Theorem 5.10.1 (printed pp.164-165, page_181.png) every special irreducible of a
	// hypertangent monomial over a field without sqrt(-1) divides t^2+1, so the special part of
	// the denominator is exactly its (t^2+1)-power. Running Hermite on (t^2+1)^m instead -- as this
	// function did until Ferratica-rhzgu -- asks for a Bezout identity between u*D(t^2+1)
	// and t^2+1, which share the factor t^2+1 because D(t^2+1) = 2*alpha*t*(t^2+1); the step fails
	// with ErrNotInIdealGeneratedByAB, and that failure was then reported as "non-elementary"
	// (Bronstein's own Example 5.10.3, and x/(tan(x)^2+1)^2).
	split, err := hypertangentCanonicalSplit(fNum, fDen, fieldVar)
	if err != nil {
		return nil, err
	}

	g1Num, g1Den, hNum, hDen, reducedPoly, err := hypertangentHermitePart(split, D, fieldVar, field.recorder())
	if err != nil {
		return nil, err
	}
	if g1Den.IsZero() {
		g1Den = NewPolyOverFieldConst(rationalOne)
	}

	// Step 2: (g2, beta) <- ResidueReduce(h, D); if beta = 0 return (g1 + g2, 0).
	var logParts []LogPart
	dg2Num := NewPolyOverFieldZero()
	dg2Den := NewPolyOverFieldConst(rationalOne)
	if !hNum.IsZero() {
		// The field is passed only in a derivation run, so that ResidueReduce records its step.
		lps, isElem, residueCert, rerr := residueReduceCertified(hNum, hDen, D, recordingField(field))
		if rerr != nil {
			return nil, hypertangentDecline("ResidueReduce failed: %v", rerr)
		}
		logParts = lps
		if !isElem {
			// Theorem 5.6.1: beta = 0 proves that h + r has no elementary integral, hence f has
			// none. The remainder f - D(g1) - D(g2) is reported when D(g2) is computable.
			res := &IntegrateHypertangentResult{
				GNum:         g1Num,
				GDen:         g1Den,
				LogParts:     logParts,
				IsElementary: false,
				Certificate:  residueCert,
			}
			if n, d, ok := hypertangentLogPartsDerivative(logParts, D, field); ok {
				if rn, rd, ok2 := hypertangentRemainder(fNum, fDen, g1Num, g1Den, n, d, nil, D, fieldVar); ok2 {
					res.RemainderNum, res.RemainderDen = rn, rd
				}
			}
			return res, nil
		}
		// Step 3: p <- h - Dg2 + r. D(g2) is computed EXACTLY from the residue output, as a trace
		// over the residue field when the log arguments carry the RootSum index.
		n, d, ok := hypertangentLogPartsDerivative(logParts, D, field)
		if !ok {
			return nil, hypertangentDecline("could not form D(g2) exactly from the ResidueReduce log parts")
		}
		dg2Num, dg2Den = n, d
	}

	// h - Dg2 lies in k[t] when beta = 1 (Theorem 5.6.1). Cancel the common factor of the
	// cross-multiplied fraction before testing that; an uncancelled hDen*Dg2Den is what made the
	// old reduceToHypertangentElement reject every such p.
	hm2Num, hm2Den := addRationalFunctions(hNum, hDen, dg2Num.Neg(), dg2Den)
	hm2Num, hm2Den, err = hypertangentReduceFraction(hm2Num, hm2Den)
	if err != nil {
		return nil, err
	}
	if hm2Den.Degree() > 0 {
		return nil, hypertangentDecline("h - D(g2) = (%s)/(%s) is not in k[%s] (Theorem 5.6.1 guarantees it)", hm2Num, hm2Den, fieldVar)
	}
	hm2Poly := hm2Num.Mul(NewPolyOverFieldConst(hm2Den.LeadingCoeff().Inv()))
	p := NewReducedElement(split.specialNum, split.specialPower, fieldVar).
		Add(NewReducedElementFromPoly(reducedPoly.Add(hm2Poly), fieldVar)).Normalize()

	// Step 4: (q1, beta) <- IntegrateHypertangentReduced(p, D); if beta = 0 return (g1+g2+q1, 0).
	reducedResult, err := IntegrateHypertangentReducedRE(p, field)
	if err != nil {
		return nil, hypertangentDecline("IntegrateHypertangentReduced: %v", err)
	}
	q1 := reducedResult.Q
	if q1 == nil {
		q1 = NewReducedElementZero(fieldVar)
	}
	gq1Num, gq1Den := combineWithReducedElement(g1Num, g1Den, q1, fieldVar)
	if !reducedResult.IsElementary {
		// CoupledDESystem proved (5.20) has no solution in k, so p - Dq1 has no elementary integral
		// over k(t) (Theorem 5.10.3, printed p.169).
		res := &IntegrateHypertangentResult{
			GNum:         gq1Num,
			GDen:         gq1Den,
			LogParts:     logParts,
			IsElementary: false,
			Certificate:  reducedResult.Certificate,
		}
		if rn, rd, ok := hypertangentRemainder(fNum, fDen, gq1Num, gq1Den, dg2Num, dg2Den, nil, D, fieldVar); ok {
			res.RemainderNum, res.RemainderDen = rn, rd
		}
		return res, nil
	}

	// Step 5: (q2, c) <- IntegrateHypertangentPolynomial(p - Dq1, D).
	dq1, err := q1.Deriv(D)
	if err != nil {
		return nil, hypertangentDecline("D(q1) failed: %v", err)
	}
	pMinusDq1 := p.Sub(dq1).Normalize()
	if !pMinusDq1.IsPoly() {
		return nil, hypertangentDecline("p - D(q1) is not in k[%s] (IntegrateHypertangentReduced guarantees it)", fieldVar)
	}
	pMinusDq1Poly, _ := pMinusDq1.ToPoly()
	polyResult, err := hypertangentPolynomialPart(pMinusDq1Poly, D, fieldVar, field.recorder())
	if err != nil {
		return nil, hypertangentDecline("IntegrateHypertangentPolynomial: %v", err)
	}
	q2 := normalizePolyOverFieldInput(polyResult.Q)
	c := polyResult.C
	if c == nil {
		c = rationalZero
	}
	totalQ := q1.Add(NewReducedElementFromPoly(q2, fieldVar)).Normalize()
	gNum, gDen := combineWithReducedElement(g1Num, g1Den, totalQ, fieldVar)
	var totalQPoly *PolyOverField
	if totalQ.IsPoly() {
		totalQPoly, _ = totalQ.ToPoly()
	}

	dc, dcKnown := hypertangentCoefficientDerivativeIsZero(c, D, field)
	if !dcKnown {
		return nil, hypertangentDecline("could not decide whether D(c) = 0 for c = %s", c)
	}
	if !dc {
		// Dc != 0: p - Dq1 - Dq2 has no elementary integral over k(t) (IntegrateHypertangentPolynomial,
		// printed p.167; IntegrateHypertangent, p.172).
		res := &IntegrateHypertangentResult{
			GNum:         gNum,
			GDen:         gDen,
			G:            totalQPoly,
			LogParts:     logParts,
			IsElementary: false,
		}
		if rn, rd, ok := hypertangentRemainder(fNum, fDen, gNum, gDen, dg2Num, dg2Den, nil, D, fieldVar); ok {
			res.RemainderNum, res.RemainderDen = rn, rd
		}
		return res, nil
	}

	// Dc = 0: f - D(g1 + g2 + q1 + q2 + c*log(t^2+1)) lies in k. Compute it EXACTLY from f itself,
	// not from the chain of intermediate pieces, so every earlier step is checked: if the
	// difference is not free of t, some step did not deliver what the source guarantees and the
	// only honest outcome is a decline. The remainder must still be INTEGRATED in k
	// (Theorem 5.10.4, printed p.171: "f - Dg in k"); dropping it was Ferratica-rhzgu T4.
	sNum, sDen, ok := hypertangentRemainder(fNum, fDen, gNum, gDen, dg2Num, dg2Den, c, D, fieldVar)
	if !ok {
		return nil, hypertangentDecline("could not form the remainder f - Dg exactly")
	}
	if sNum.Degree() > 0 || sDen.Degree() > 0 ||
		polyOverFieldCoeffsDependOnVar(sNum, fieldVar) || polyOverFieldCoeffsDependOnVar(sDen, fieldVar) {
		return nil, hypertangentDecline("f - Dg = (%s)/(%s) is not in k (self-check failed)", sNum, sDen)
	}

	result := &IntegrateHypertangentResult{
		GNum:     gNum,
		GDen:     gDen,
		G:        totalQPoly,
		LogCoeff: c,
		LogParts: logParts,
	}
	if sNum.IsZero() {
		result.IsElementary = true
		return result, nil
	}
	if len(field.Extensions) == 0 {
		return nil, hypertangentDecline("remainder %s in k but the field has no extension to strip", sNum)
	}
	result.BaseIntegrandNum, result.BaseIntegrandDen = sNum, sDen
	baseResult, err := integrateInSubfield(sNum, sDen, field, NoOpTracer{})
	if err != nil {
		return nil, err
	}
	if baseResult == nil {
		return nil, hypertangentDecline("integration of the remainder in k returned nothing")
	}
	if !baseResult.IsElementary {
		// The remainder s in k was not integrated. f is elementary over k(t) iff s is elementary
		// over k (Theorem 5.10.4, printed p.171, reduces the problem to integrating f - Dg in k),
		// so a CERTIFIED negative for s is a negative for f. But a recursive "not elementary"
		// without a certified reason is only a descriptive outcome -- the exact algebraic core, for
		// one, returns NonElementaryPart with an empty reason when it merely fails (nested radicals
		// such as sqrt(x+sqrt(x)), which are elementary), and the service treats such a bare
		// algebraic-core answer as unsupported, not proved (isUncertifiedExactCoreAlgebraicMiss).
		// Lifting it through this route would launder that miss into a hypertangent "proof":
		// sqrt(x+sqrt(x))+cos(x) came back proved_non_elementary (lead review of
		// Ferratica-rhzgu). So the k-part is attached -- and with it its NonElementaryPart and
		// reason -- only when the subfield verdict is certified; otherwise s is reported as an
		// unintegrated residual (RemainderNum/RemainderDen) next to the integrated t-part, the same
		// way IntegratePrimitive treats a non-elementary residual in k.
		result.IsElementary = false
		result.RemainderNum, result.RemainderDen = sNum, sDen
		if strings.TrimSpace(baseResult.NonElementaryReason) != "" {
			result.BaseResult = baseResult
		}
		return result, nil
	}
	result.BaseResult = baseResult
	result.IsElementary = true
	return result, nil
}

// hypertangentSplit is the canonical representation f = f_p + f_s + f_n of Bronstein p.103 /
// p.139 for a hypertangent monomial: f_s = specialNum/(t^2+1)^specialPower (specialNum may be
// improper; ReducedElement keeps it exact) and f_n = normalNum/normalDen with normalDen coprime
// to t^2+1.
type hypertangentSplit struct {
	polyPart             *PolyOverField
	specialNum           *PolyOverField
	specialPower         int
	normalNum, normalDen *PolyOverField
}

// hypertangentHermitePart is step 1 of IntegrateHypertangent: HermiteReduce of the normal part of
// the canonical representation. It returns g1 = g1Num/g1Den, the proper part h = hNum/hDen of what
// is left, and reducedPoly, the polynomial parts of r: f_p and the quotient Hermite leaves behind
// (D raises degrees by delta(t)-1 = 1, so h may come back improper). The special part stays as
// split.specialNum / (t^2+1)^split.specialPower. rec is the step recorder (nil outside a
// derivation run).
func hypertangentHermitePart(split *hypertangentSplit, D *DiffOperator, fieldVar string, rec *stepRecorder) (
	g1Num, g1Den, hNum, hDen, reducedPoly *PolyOverField, err error) {
	g1Num = NewPolyOverFieldZero()
	g1Den = NewPolyOverFieldConst(rationalOne)
	hNum = NewPolyOverFieldZero()
	hDen = NewPolyOverFieldConst(rationalOne)
	reducedPoly = split.polyPart
	if split.normalNum.IsZero() {
		recordHermiteSkipped(rec, "tan")
		return g1Num, g1Den, hNum, hDen, reducedPoly, nil
	}
	hermiteStep := beginHypertangentHermite(rec, split, fieldVar)
	defer rec.End(hermiteStep)
	gN, gD, hN, hD, herr := hermiteReduceStep(split.normalNum, split.normalDen, D, hermiteStep)
	if herr != nil {
		return nil, nil, nil, nil, nil, hypertangentDecline("Hermite reduction of the normal part failed: %v", herr)
	}
	g1Num, g1Den = normalizePolyOverFieldInput(gN), normalizePolyOverFieldInput(gD)
	hN = normalizePolyOverFieldInput(hN)
	hD = normalizePolyOverFieldInput(hD)
	if !hN.IsZero() {
		hq, hr, derr := PolyDivide(hN, hD)
		if derr != nil {
			return nil, nil, nil, nil, nil, hypertangentDecline("splitting the polynomial part of h failed: %v", derr)
		}
		reducedPoly = reducedPoly.Add(hq)
		hNum, hDen = normalizePolyOverFieldInput(hr), hD
	}
	endHypertangentHermite(hermiteStep, split, fieldVar, g1Num, g1Den, hNum, hDen, reducedPoly)
	return g1Num, g1Den, hNum, hDen, reducedPoly, nil
}

func hypertangentCanonicalSplit(fNum, fDen *PolyOverField, fieldVar string) (*hypertangentSplit, error) {
	quot, rem, err := PolyDivide(fNum, fDen)
	if err != nil {
		return nil, hypertangentDecline("polynomial division of the integrand failed: %v", err)
	}
	out := &hypertangentSplit{
		polyPart:   normalizePolyOverFieldInput(quot),
		specialNum: NewPolyOverFieldZero(),
		normalNum:  NewPolyOverFieldZero(),
		normalDen:  NewPolyOverFieldConst(rationalOne),
	}
	rem = normalizePolyOverFieldInput(rem)
	if rem.IsZero() {
		return out, nil
	}
	tSq := createTSquaredPlusOne(fieldVar)
	m := 0
	dn := fDen
	for dn.Degree() >= 2 {
		q, r, derr := PolyDivide(dn, tSq)
		if derr != nil || !r.IsZero() {
			break
		}
		dn = normalizePolyOverFieldInput(q)
		m++
	}
	switch {
	case m == 0:
		out.normalNum, out.normalDen = rem, fDen
	case dn.Degree() <= 0:
		// fDen = u*(t^2+1)^m with u in k*.
		u := dn.LeadingCoeff()
		if u == nil || u.IsZero() {
			return nil, hypertangentDecline("zero unit in the special denominator")
		}
		out.specialNum = rem.Mul(NewPolyOverFieldConst(u.Inv()))
		out.specialPower = m
	default:
		ds := polyPowHypertan(tSq, m)
		C, B, ok := splitProperFractionOverCoprimeDenominators(rem, dn, ds)
		if !ok {
			return nil, hypertangentDecline("Bezout split of the normal and special parts failed")
		}
		// rem/(dn*ds) = C/dn + B/ds. Reduce C modulo dn so the normal part is proper.
		cq, cr, derr := PolyDivide(C, dn)
		if derr != nil {
			return nil, hypertangentDecline("reducing the normal numerator failed: %v", derr)
		}
		out.polyPart = out.polyPart.Add(cq)
		out.normalNum, out.normalDen = normalizePolyOverFieldInput(cr), dn
		out.specialNum = normalizePolyOverFieldInput(B)
		out.specialPower = m
	}
	return out, nil
}

// hypertangentReduceFraction cancels gcd(num, den) in k[t]. A gcd failure is a decline.
func hypertangentReduceFraction(num, den *PolyOverField) (*PolyOverField, *PolyOverField, error) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if den.IsZero() {
		return nil, nil, hypertangentDecline("zero denominator")
	}
	if num.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}
	if den.Degree() <= 0 {
		return num.Mul(NewPolyOverFieldConst(den.LeadingCoeff().Inv())), NewPolyOverFieldConst(rationalOne), nil
	}
	g, err := PolyGCD(num, den)
	if err != nil {
		return nil, nil, hypertangentDecline("gcd failed: %v", err)
	}
	if g != nil && g.Degree() > 0 {
		nq, nr, err1 := PolyDivide(num, g)
		dq, dr, err2 := PolyDivide(den, g)
		if err1 != nil || err2 != nil || !nr.IsZero() || !dr.IsZero() {
			return nil, nil, hypertangentDecline("gcd does not divide exactly")
		}
		num, den = normalizePolyOverFieldInput(nq), normalizePolyOverFieldInput(dq)
	}
	if den.Degree() <= 0 {
		return num.Mul(NewPolyOverFieldConst(den.LeadingCoeff().Inv())), NewPolyOverFieldConst(rationalOne), nil
	}
	return num, den, nil
}

// hypertangentRemainder returns f - D(g) - Dg2 - c*D(t^2+1)/(t^2+1), reduced, where g = gNum/gDen
// and Dg2 = dg2Num/dg2Den. c may be nil (no log(t^2+1) term).
func hypertangentRemainder(fNum, fDen, gNum, gDen, dg2Num, dg2Den *PolyOverField, c *RationalFunc, D *DiffOperator, fieldVar string) (*PolyOverField, *PolyOverField, bool) {
	dgNum, dgDen, err := differentiateRationalPart(gNum, gDen, D)
	if err != nil {
		return nil, nil, false
	}
	num, den := addRationalFunctions(fNum, fDen, dgNum.Neg(), dgDen)
	if dg2Num != nil && !dg2Num.IsZero() {
		num, den = addRationalFunctions(num, den, dg2Num.Neg(), dg2Den)
	}
	if c != nil && !c.IsZero() {
		// D(t^2+1)/(t^2+1) = 2*alpha*t.
		alpha := getHypertangentAlpha(D, fieldVar)
		if alpha == nil {
			return nil, nil, false
		}
		coeff := c.Mul(alpha).Mul(NewRationalConst(big.NewRat(2, 1)))
		num, den = addRationalFunctions(num, den, NewPolyOverFieldMonomial(fieldVar, coeff.Neg(), 1), NewPolyOverFieldConst(rationalOne))
	}
	rn, rd, rerr := hypertangentReduceFraction(num, den)
	if rerr != nil {
		return nil, nil, false
	}
	return rn, rd, true
}

// hypertangentLogPartsDerivative computes D(g2) for g2 = sum of the ResidueReduce log parts,
// EXACTLY, as a fraction in k[t]. Each part is Sum_{s(a)=0} a*log(u(t, a)); its derivative is the
// trace Tr_{k(t)[z]/(s)}(z*D(u)/u) with D(z) = 0. Parts whose argument is free of z use the root
// sum directly; otherwise the repo's exact verifiers (linear root substitution, quadratic and
// general trace, verification*.go) are used. Any part those cannot certify makes the whole
// computation fail (ok = false), which the caller turns into a decline.
func hypertangentLogPartsDerivative(logParts []LogPart, D *DiffOperator, field *DifferentialField) (*PolyOverField, *PolyOverField, bool) {
	num := NewPolyOverFieldZero()
	den := NewPolyOverFieldConst(rationalOne)
	for _, lp := range logParts {
		if lp.IsArctan || lp.HasAlgebraicCoeff() || lp.CoeffPoly == nil || lp.CoeffPoly.IsZero() {
			return nil, nil, false
		}
		if lp.ArgPoly == nil || lp.ArgPoly.IsZero() {
			return nil, nil, false
		}
		var n, d *PolyOverField
		rootCoeff := lp.RootCoeffPoly != nil && !lp.RootCoeffPoly.IsZero()
		if !rootCoeff {
			if tn, td, ok := tryComputeDg2ForLogParts([]LogPart{lp}, D); ok {
				n, d = tn, td
			}
		}
		if n == nil {
			// differentiateLogParts treats a z-free argument under a residue polynomial of degree
			// >= 2 as if the coefficient were the polynomial itself; tryComputeDg2ForLogParts
			// handles exactly that shape, so reaching here with it means it failed.
			if !rootCoeff && lp.CoeffPoly.Degree() >= 2 && findZVariable(lp.ArgPoly) == "" {
				return nil, nil, false
			}
			en, ed, err := differentiateLogParts([]LogPart{lp}, D, field)
			if err != nil || en == nil || ed == nil || ed.IsZero() {
				return nil, nil, false
			}
			n, d = en, ed
		}
		num, den = addRationalFunctions(num, den, n, d)
	}
	return normalizePolyOverFieldInput(num), normalizePolyOverFieldInput(den), true
}

// hypertangentCoefficientDerivativeIsZero decides D(c) = 0 for c in k. ok = false when the zero
// test cannot be certified (an algebraic extension below whose reduction is inconclusive).
func hypertangentCoefficientDerivativeIsZero(c *RationalFunc, D *DiffOperator, field *DifferentialField) (isZero, ok bool) {
	if c == nil || c.IsZero() {
		return true, true
	}
	dc := D.DerivRationalFunc(c)
	if dc == nil {
		return false, false
	}
	if dc.IsZero() {
		return true, true
	}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic {
			switch CertifyZeroInField(dc.Simplify(), field).Status {
			case ZeroInFieldZero:
				return true, true
			case ZeroInFieldNonZero:
				return false, true
			default:
				return false, false
			}
		}
	}
	return false, true
}

// IntegrateHypertangentPolynomial implements the algorithm from Bronstein page 167.
//
// Given a differential field k such that √-1 ∉ k, a hypertangent monomial t over k
// and p ∈ k[t], returns q ∈ k[t] and c ∈ k such that
// p - Dq - c·D(t²+1)/(t²+1) ∈ k.
//
// Furthermore, if Dc ≠ 0, then p has no elementary integral over k.
//
// Algorithm:
//
//	(q, r) ← PolynomialReduce(p, D)      (* deg(r) ≤ 1 *)
//	α ← Dt/(t²+1)
//	c ← coefficient(r, t)/(2α)
//	return(q, c)
func IntegrateHypertangentPolynomial(p *PolyOverField, D *DiffOperator, fieldVar string) (*IntegrateHypertangentPolynomialResult, error) {
	return integrateHypertangentPolynomialStep(p, D, fieldVar, nil)
}

// hypertangentPolynomialPart is IntegrateHypertangentPolynomial as IntegrateHypertangent calls it.
// In a derivation run (rec non-nil) it records PolynomialReduce; the shipped run goes through
// integrateHypertangentPolynomialMainFn, which tests replace.
func hypertangentPolynomialPart(p *PolyOverField, D *DiffOperator, fieldVar string, rec *stepRecorder) (*IntegrateHypertangentPolynomialResult, error) {
	if rec == nil {
		return integrateHypertangentPolynomialMainFn(p, D, fieldVar)
	}
	return integrateHypertangentPolynomialStep(p, D, fieldVar, rec)
}

// integrateHypertangentPolynomialStep is IntegrateHypertangentPolynomial recording the
// PolynomialReduce step (box p.141) on rec; a nil rec records nothing.
func integrateHypertangentPolynomialStep(p *PolyOverField, D *DiffOperator, fieldVar string, rec *stepRecorder) (*IntegrateHypertangentPolynomialResult, error) {
	p = normalizePolyOverFieldInput(p)

	if p.IsZero() {
		return &IntegrateHypertangentPolynomialResult{
			Q: NewPolyOverFieldZero(),
			C: rationalZero,
		}, nil
	}

	// Step 1: (q, r) ← PolynomialReduce(p, D) where deg(r) ≤ 1
	// For hypertangent, δ(t) = 2, so we reduce until deg(r) < 2, i.e., deg(r) ≤ 1
	reduceStep := beginPolynomialReduceStep(rec, "tan", p)
	q, r, err := polynomialReduceHypertanStep(p, D, fieldVar, reduceStep)
	endPolynomialReduceStep(rec, reduceStep, hypertangentDelta, q, r)
	if err != nil {
		return nil, fmt.Errorf("IntegrateHypertangentPolynomial: PolynomialReduce failed: %w", err)
	}
	// PolynomialReduceHypertan stops early (rather than erroring) when a reduction step makes
	// no progress. The source guarantees deg(r) <= 1 (Theorem 5.10.2 via Theorem 5.4.1, printed
	// p.166); reading c off an r of higher degree would be wrong, so that is an error.
	if r != nil && r.Degree() > 1 {
		return nil, fmt.Errorf("IntegrateHypertangentPolynomial: PolynomialReduce left degree %d > 1", r.Degree())
	}

	// Step 2: α ← Dt/(t²+1)
	// For hypertangent, Dt = (1 + t²) * η where η ∈ k
	// So α = Dt/(t²+1) = η
	alpha := getHypertangentAlpha(D, fieldVar)
	if alpha == nil || alpha.IsZero() {
		return nil, fmt.Errorf("IntegrateHypertangentPolynomial: could not compute α = Dt/(t²+1)")
	}

	// Step 3: c ← coefficient(r, t)/(2α)
	// r = a*t + b where a, b ∈ k
	// coefficient(r, t) = a
	coeffT := getLinearCoefficient(r, fieldVar)

	// c = a / (2α)
	twoAlpha := alpha.Mul(NewRationalConst(big.NewRat(2, 1)))
	var c *RationalFunc
	if coeffT == nil || coeffT.IsZero() {
		c = rationalZero
	} else {
		c = coeffT.Div(twoAlpha)
	}

	return &IntegrateHypertangentPolynomialResult{
		Q: q,
		C: c,
	}, nil
}

// IntegrateHypertangentReduced implements the algorithm from Bronstein page 169.
func IntegrateHypertangentReduced(p *PolyOverField, field *DifferentialField, fieldVar string) (*IntegrateHypertangentReducedResult, error) {
	// Convert input to ReducedElement representation
	pReduced := ReducedElementFromValuation(p, fieldVar)
	return IntegrateHypertangentReducedRE(pReduced, field)
}

// IntegrateHypertangentReducedRE is IntegrateHypertangentReduced (Bronstein printed p.169,
// Bronstein/Chapter 5/page_185.png) on the ReducedElement representation of k<t>, which tracks
// the (t^2+1)^m denominator exactly. The source's recursion is unrolled into a loop on
// m = -nu_{t^2+1}(p), which strictly decreases (proof of Theorem 5.10.3, p.169), so the loop is
// finite.
//
// Return semantics:
//   - IsElementary = true: p - Dq is in k[t] (this includes p - Dq = 0, which the source's
//     "if m <= 0 then return(q, 1)" covers; Ferratica-rhzgu T5 had it fall into a
//     "non-elementary" exit).
//   - IsElementary = false: the coupled system (5.20) was PROVED to have no solution in k
//     (CoupledDESystemInK, Bronstein Ch.8; Certificate is set), which by Theorem 5.10.3 proves
//     p - Dq has no elementary integral over k(t). An undecided coupled system is an error.
//   - error: a step could not be completed (CoupledDESystem errored, returned a solution outside
//     k, or a "solution" that does not lower the order at t^2+1). That is a DECLINE, never a
//     negative verdict.
func IntegrateHypertangentReducedRE(p *ReducedElement, field *DifferentialField) (*IntegrateHypertangentReducedResult, error) {
	if p == nil {
		return &IntegrateHypertangentReducedResult{
			Q:            NewReducedElementZero(""),
			QPoly:        NewPolyOverFieldZero(),
			IsElementary: true,
		}, nil
	}
	if p.IsZero() {
		return &IntegrateHypertangentReducedResult{
			Q:            NewReducedElementZero(p.FieldVar),
			QPoly:        NewPolyOverFieldZero(),
			IsElementary: true,
		}, nil
	}
	if field == nil || field.DerivOp == nil {
		return nil, fmt.Errorf("IntegrateHypertangentReducedRE: nil field")
	}

	fieldVar := p.FieldVar
	D := field.DerivOp
	alpha := getHypertangentAlpha(D, fieldVar)
	if alpha == nil || alpha.IsZero() {
		return nil, fmt.Errorf("IntegrateHypertangentReducedRE: could not form alpha = Dt/(t^2+1) for %s", fieldVar)
	}
	tSquaredPlusOne := createTSquaredPlusOne(fieldVar)

	result := func(q *ReducedElement, elementary bool) *IntegrateHypertangentReducedResult {
		var qPoly *PolyOverField
		if q.IsPoly() {
			qPoly, _ = q.ToPoly()
		}
		return &IntegrateHypertangentReducedResult{Q: q, QPoly: qPoly, IsElementary: elementary}
	}

	totalQ := NewReducedElementZero(fieldVar)
	currentP := p.Normalize()
	for {
		// m <- -nu_{t^2+1}(p); if m <= 0 then return(q, 1). A zero p has no pole either.
		if currentP == nil || currentP.IsZero() {
			return result(totalQ, true), nil
		}
		m := currentP.Valuation()
		if m <= 0 {
			return result(totalQ, true), nil
		}

		// h <- (t^2+1)^m p in k[t]; (q, r) <- PolyDivide(h, t^2+1); r = a t + b.
		hPoly, err := currentP.MulTSqPlusOnePower(m).ToPoly()
		if err != nil {
			return nil, fmt.Errorf("IntegrateHypertangentReducedRE: h is not polynomial: %w", err)
		}
		_, r, err := PolyDivide(hPoly, tSquaredPlusOne)
		if err != nil {
			return nil, fmt.Errorf("IntegrateHypertangentReducedRE: division failed: %w", err)
		}
		a := getLinearCoefficient(r, fieldVar)
		b := getConstantTerm(r)

		// (c, d) <- CoupledDESystem(0, 2m Dt/(t^2+1), a, b).
		twoMAlpha := alpha.Mul(NewRationalConst(big.NewRat(int64(2*m), 1)))
		coupledResult, err := coupledDESystemHypertanFn(NewPolyOverFieldZero(), NewPolyOverFieldConst(twoMAlpha),
			NewPolyOverFieldConst(a), NewPolyOverFieldConst(b), field, fieldVar, 0)
		if err != nil {
			return nil, fmt.Errorf("IntegrateHypertangentReducedRE: CoupledDESystem failed (decline): %w", err)
		}
		if coupledResult == nil {
			return nil, fmt.Errorf("IntegrateHypertangentReducedRE: CoupledDESystem returned no result")
		}
		if !coupledResult.HasSolution {
			// if (c, d) = "no solution" then return(0, 0) -- here the accumulated q, beta = 0. Only
			// a certified "no solution" is a proof (Ferratica-nesgr): the solver reports an
			// undecided system as an error, which declines above.
			if coupledResult.Certificate == nil {
				return nil, fmt.Errorf("IntegrateHypertangentReducedRE: CoupledDESystem reported no solution without a certificate (decline)")
			}
			res := result(totalQ, false)
			res.Certificate = &NoSolutionCertificate{
				Step:      "IntegrateHypertangentReduced (Bronstein p.169)",
				Theorem:   "Theorem 5.10.3, p.167 (proof pp.168-169)",
				Statement: fmt.Sprintf("the coupled system (5.20) with m = %d, a = %v, b = %v has no solution in k", m, a, b),
				Inner:     coupledResult.Certificate,
			}
			return res, nil
		}
		cCoeff, okC := hypertangentCoefficientInK(coupledResult.Y1, fieldVar)
		dCoeff, okD := hypertangentCoefficientInK(coupledResult.Y2, fieldVar)
		if !okC || !okD {
			return nil, fmt.Errorf("IntegrateHypertangentReducedRE: CoupledDESystem solution (%v, %v) is not in k", coupledResult.Y1, coupledResult.Y2)
		}

		// q0 <- (ct + d)/(t^2+1)^m; p <- p - Dq0.
		ctPlusD := NewPolyOverFieldMonomial(fieldVar, cCoeff, 1).Add(NewPolyOverFieldConst(dCoeff))
		q0 := NewReducedElement(ctPlusD, m, fieldVar)
		Dq0, err := q0.Deriv(D)
		if err != nil {
			return nil, fmt.Errorf("IntegrateHypertangentReducedRE: failed to compute Dq0: %w", err)
		}
		next := currentP.Sub(Dq0).Normalize()
		// Theorem 5.10.3's proof: a solution of (5.20) gives nu_{t^2+1}(p - Dq0) > -m. A
		// "solution" that does not lower the order is not one; continuing would not terminate.
		if !next.IsZero() && next.Valuation() >= m {
			return nil, fmt.Errorf("IntegrateHypertangentReducedRE: CoupledDESystem solution did not lower the order at t^2+1 (m = %d)", m)
		}
		totalQ = totalQ.Add(q0)
		currentP = next
	}
}

// hypertangentCoefficientInK returns the coefficient-field element a polynomial in t represents
// when it has degree <= 0 and no t inside its coefficient.
func hypertangentCoefficientInK(p *PolyOverField, fieldVar string) (*RationalFunc, bool) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return rationalZero, true
	}
	if p.Degree() > 0 {
		return nil, false
	}
	c := p.LeadingCoeff()
	if c == nil || rationalFuncDependsOnVar(c, fieldVar) {
		return nil, false
	}
	return c, true
}

// ================================================================================
// Helper Functions
// ================================================================================

// computeDg2FromLogParts computes Dg₂ where g₂ = Σ cᵢ * log(uᵢ).
// It returns ok=false when the exact derivative cannot be reconstructed
// from the residue representation.
func computeDg2FromLogParts(logParts []LogPart, D *DiffOperator) (*PolyOverField, *PolyOverField, bool) {
	return tryComputeDg2ForLogParts(logParts, D)
}

// getHypertangentAlpha computes α = Dt/(t²+1) for a hypertangent monomial t.
func getHypertangentAlpha(D *DiffOperator, fieldVar string) *RationalFunc {
	if D == nil || D.VarDeriv == nil {
		return nil
	}

	Dt, ok := D.VarDeriv[fieldVar]
	if !ok || Dt == nil {
		return nil
	}

	// For hypertangent: Dt = (1 + t²) * α
	// So α = Dt / (1 + t²)
	tSquaredPlusOne := createTSquaredPlusOnePolyMV(fieldVar)
	tSquaredPlusOneRat := NewRationalFunc(tSquaredPlusOne, polyOne)

	return Dt.Div(tSquaredPlusOneRat)
}

// createTSquaredPlusOne creates the polynomial t² + 1 as PolyOverField.
func createTSquaredPlusOne(fieldVar string) *PolyOverField {
	// t²
	tSquared := NewPolyOverFieldMonomial(fieldVar, rationalOne, 2)
	// 1
	one := NewPolyOverFieldConst(rationalOne)
	// t² + 1
	return tSquared.Add(one)
}

func isPowerOfTSquaredPlusOne(den *PolyOverField, fieldVar string) bool {
	den = normalizePolyOverFieldInput(den)
	if den.IsZero() {
		return false
	}
	if den.IsOne() {
		return true
	}
	tSquaredPlusOne := createTSquaredPlusOne(fieldVar)
	current := den
	for {
		// Units in k (degree-0 nonzero elements) are allowed:
		// denominator may be u*(t^2+1)^m with u in k*.
		if current.Head == nil {
			return current.Const != nil && !current.Const.IsZero()
		}
		q, r, err := PolyDivide(current, tSquaredPlusOne)
		if err != nil || !r.IsZero() {
			return false
		}
		current = q
	}
}

func reducedElementToFraction(r *ReducedElement, fieldVar string) (*PolyOverField, *PolyOverField) {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne)
	}
	if fieldVar == "" {
		fieldVar = r.FieldVar
	}
	qNum := normalizePolyOverFieldInput(r.Num)
	qDen := NewPolyOverFieldConst(rationalOne)
	if r.DenPower > 0 {
		qDen = polyPowHypertan(createTSquaredPlusOne(fieldVar), r.DenPower)
	}
	return qNum, qDen
}

func combineWithReducedElement(gNum, gDen *PolyOverField, q *ReducedElement, fieldVar string) (*PolyOverField, *PolyOverField) {
	gNum = normalizePolyOverFieldInput(gNum)
	gDen = normalizePolyOverFieldInput(gDen)
	if gDen.IsZero() {
		gDen = NewPolyOverFieldConst(rationalOne)
	}
	qNum, qDen := reducedElementToFraction(q, fieldVar)
	resultNum := gNum.Mul(qDen).Add(qNum.Mul(gDen))
	resultDen := gDen.Mul(qDen)
	return resultNum, resultDen
}

// createTSquaredPlusOnePolyMV creates t² + 1 as PolyMV.
func createTSquaredPlusOnePolyMV(fieldVar string) *PolyMV {
	// t²
	tSquared := &PolyMV{
		Var:  fieldVar,
		Head: newTermMV(polyOne, 2, nil),
	}
	// + 1
	return tSquared.Add(polyOne)
}

// getLinearCoefficient extracts the coefficient of t in a polynomial.
// For p = a*t + b + higher terms, returns a.
func getLinearCoefficient(p *PolyOverField, fieldVar string) *RationalFunc {
	if p == nil {
		return rationalZero
	}
	if p.Var != fieldVar {
		// p doesn't have the expected variable
		return rationalZero
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			return t.Coeff
		}
	}
	return rationalZero
}

// getConstantTerm extracts the constant term of a polynomial.
func getConstantTerm(p *PolyOverField) *RationalFunc {
	if p == nil {
		return rationalZero
	}
	if p.Const != nil {
		return p.Const
	}
	return rationalZero
}

// countTSquaredPlusOnePower counts the highest power of (t²+1) that divides p.
func countTSquaredPlusOnePower(p *PolyMV, fieldVar string) int {
	if p == nil || p.IsZero() || p.IsOne() {
		return 0
	}

	// Check if p has the correct variable
	if p.Var != fieldVar {
		return 0
	}

	// Create t²+1 for division tests
	tSquaredPlusOne := createTSquaredPlusOnePolyMV(fieldVar)

	count := 0
	current := p

	for {
		// Try to divide current by (t²+1)
		quotient, remainder, err := polyMVDivide(current, tSquaredPlusOne)
		if err != nil || !remainder.IsZero() {
			break
		}
		count++
		current = quotient
		if current.IsZero() || current.IsOne() {
			break
		}
	}

	return count
}

// polyMVDivide performs polynomial division of PolyMV polynomials.
// Returns quotient and remainder.
func polyMVDivide(num, den *PolyMV) (*PolyMV, *PolyMV, error) {
	if den == nil || den.IsZero() {
		return nil, nil, fmt.Errorf("division by zero")
	}
	if num == nil || num.IsZero() {
		return polyZero, polyZero, nil
	}

	// Convert to PolyOverField for division, then convert back
	numPoly, err := polyMVToPolyOverFieldGeneral(num)
	if err != nil {
		return nil, nil, err
	}
	denPoly, err := polyMVToPolyOverFieldGeneral(den)
	if err != nil {
		return nil, nil, err
	}

	q, r, err := PolyDivide(numPoly, denPoly)
	if err != nil {
		return nil, nil, err
	}

	// Convert back to PolyMV
	qMV, err := polyOverFieldToPolyMV(q)
	if err != nil {
		return nil, nil, err
	}
	rMV, err := polyOverFieldToPolyMV(r)
	if err != nil {
		return nil, nil, err
	}

	return qMV, rMV, nil
}

// polyMVToPolyOverFieldGeneral converts PolyMV to PolyOverField.
func polyMVToPolyOverFieldGeneral(p *PolyMV) (*PolyOverField, error) {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	if p.Var == "" {
		// Constant polynomial
		if p.Const != nil {
			return NewPolyOverFieldConst(NewRationalConst(p.Const)), nil
		}
		return NewPolyOverFieldZero(), nil
	}

	result := NewPolyOverFieldZero()

	// Add constant if present
	if p.Const != nil && p.Const.Sign() != 0 {
		result = result.Add(NewPolyOverFieldConst(NewRationalConst(p.Const)))
	}

	// Add terms
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if polyMVDependsOnVar(t.Coeff, p.Var) {
			return nil, fmt.Errorf("polyMVToPolyOverFieldGeneral: coefficient depends on main variable %q", p.Var)
		}

		coeff := NewRationalFunc(t.Coeff, polyOne)

		term := NewPolyOverFieldMonomial(p.Var, coeff, t.Exp)
		result = result.Add(term)
	}

	return result, nil
}

// polyOverFieldToPolyMV converts PolyOverField back to PolyMV.
func polyOverFieldToPolyMV(p *PolyOverField) (*PolyMV, error) {
	if p == nil || p.IsZero() {
		return polyZero, nil
	}

	if p.Var == "" {
		// Constant
		if p.Const == nil || p.Const.IsZero() {
			return polyZero, nil
		}
		if !p.Const.Den.IsOne() {
			return nil, fmt.Errorf("polyOverFieldToPolyMV: constant has non-polynomial denominator")
		}
		return p.Const.Num, nil
	}

	result := polyZero

	// Add constant
	if p.Const != nil && !p.Const.IsZero() {
		if !p.Const.Den.IsOne() {
			return nil, fmt.Errorf("polyOverFieldToPolyMV: constant has non-polynomial denominator")
		}
		if polyMVDependsOnVar(p.Const.Num, p.Var) {
			return nil, fmt.Errorf("polyOverFieldToPolyMV: constant depends on main variable %q", p.Var)
		}
		result = result.Add(p.Const.Num)
	}

	// Add terms
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if !t.Coeff.Den.IsOne() {
			return nil, fmt.Errorf("polyOverFieldToPolyMV: term coefficient has non-polynomial denominator")
		}
		if polyMVDependsOnVar(t.Coeff.Num, p.Var) {
			return nil, fmt.Errorf("polyOverFieldToPolyMV: term coefficient depends on main variable %q", p.Var)
		}

		// Build var^exp term
		term := &PolyMV{
			Var:  p.Var,
			Head: newTermMV(t.Coeff.Num, t.Exp, nil),
		}
		result = result.Add(term)
	}

	return result, nil
}

// polyPowHypertan computes p^n for polynomial p and non-negative integer n.
func polyPowHypertan(p *PolyOverField, n int) *PolyOverField {
	if n <= 0 {
		return NewPolyOverFieldConst(rationalOne)
	}
	if n == 1 {
		return p
	}

	result := NewPolyOverFieldConst(rationalOne)
	base := p

	for n > 0 {
		if n%2 == 1 {
			result = result.Mul(base)
		}
		n /= 2
		if n > 0 {
			base = base.Mul(base)
		}
	}
	return result
}

// PolynomialReduceHypertan performs polynomial reduction for hypertangent case.
// Returns (q, r) such that p - Dq = r and deg(r) ≤ δ(t) - 1 = 1.
func PolynomialReduceHypertan(p *PolyOverField, D *DiffOperator, fieldVar string) (*PolyOverField, *PolyOverField, error) {
	return polynomialReduceHypertanStep(p, D, fieldVar, nil)
}

// polynomialReduceHypertanStep is PolynomialReduceHypertan recording each pass of the box
// (p.141) on step: m = deg p - delta + 1, q0 = lc(p)/(m*lambda(t))*t^m and p - Dq0. A nil step
// records nothing.
func polynomialReduceHypertanStep(p *PolyOverField, D *DiffOperator, fieldVar string, step *DerivationStep) (*PolyOverField, *PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)

	if p.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldZero(), nil
	}

	// For hypertangent, δ(t) = 2, so we reduce until deg(r) ≤ 1
	q := NewPolyOverFieldZero()
	r := p

	// α = Dt/(t²+1)
	alpha := getHypertangentAlpha(D, fieldVar)
	if alpha == nil || alpha.IsZero() {
		// Fallback: cannot reduce further
		if step != nil {
			step.Deviation = "α = Dt/(t²+1) could not be formed, so no reduction was possible"
		}
		return q, r, nil
	}
	if step != nil {
		step.AddWork("λ(t) = α = Dt/(t²+1)", alpha.String())
	}

	// Iteratively reduce degree
	// For hypertangent: D(t^n) involves (1+t²)
	// D(t^n) = n * t^(n-1) * Dt = n * t^(n-1) * (1+t²) * α
	//        = n*α * (t^(n-1) + t^(n+1))
	// So to reduce t^n term, we need to handle the coupling

	pass := 1
	for r.Degree() > 1 {
		n := r.Degree()
		an := r.LeadingCoeff()
		if an == nil || an.IsZero() {
			break
		}

		// For hypertangent reduction:
		// If p has leading term an*t^n where n ≥ 2,
		// we need q_term such that D(q_term) has leading coefficient matching an*t^n
		//
		// D(c*t^m) = Dc*t^m + c*m*t^(m-1)*Dt
		//          = Dc*t^m + c*m*t^(m-1)*(1+t²)*α
		//          = Dc*t^m + c*m*α*t^(m-1) + c*m*α*t^(m+1)
		//
		// To get leading t^n from D(c*t^m), we need m+1 = n, so m = n-1
		// Coefficient of t^n in D(c*t^(n-1)) is (n-1)*α*c
		// So c = an / ((n-1)*α)

		if n <= 1 {
			break
		}

		m := n - 1
		mRat := NewRationalConst(big.NewRat(int64(m), 1))
		denom := mRat.Mul(alpha)

		if denom.IsZero() {
			break
		}

		coeff := an.Div(denom)
		qTerm := NewPolyOverFieldMonomial(fieldVar, coeff, m)
		q = q.Add(qTerm)

		// r = r - D(qTerm)
		DqTerm, err := D.DerivPolyOverField(qTerm)
		if err != nil {
			break
		}
		r = r.Sub(DqTerm)
		if step != nil {
			recordPolynomialReducePass(step, pass, n, hypertangentDelta, an, qTerm, r)
		}
		pass++

		// Safety check
		newDeg := r.Degree()
		if newDeg >= n {
			// Reduction didn't decrease degree - break to avoid infinite loop
			break
		}
	}

	return q, r, nil
}

// extractConstantCoeff extracts the constant coefficient from a polynomial.
func extractConstantCoeff(p *PolyOverField) *RationalFunc {
	if p == nil {
		return rationalZero
	}
	if p.Const != nil {
		return p.Const
	}
	// If it's a zero polynomial or has only higher degree terms
	if p.Head != nil && p.Head.Exp == 0 {
		return p.Head.Coeff
	}
	return rationalZero
}
