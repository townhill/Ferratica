package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
)

// LogPart represents a term in the integral: sum_{alpha | s_i(alpha)=0} alpha * log(g_i(alpha))
type LogPart struct {
	// CoeffPoly is the polynomial s_i(z) defining the algebraic numbers alpha.
	CoeffPoly *PolyOverField
	// ArgPoly is the polynomial g_i(t, z) inside the log.
	// It is a polynomial in t, with coefficients in k(z) (represented as RationalFunc).
	ArgPoly *PolyOverField
	// IsArctan indicates this is an arctan term (from hypertangent integration).
	// When true, this represents coeff * arctan(arg) instead of coeff * log(arg).
	IsArctan bool
	// RootCoeffPoly generalizes the RootSum coefficient from the bare root z to a
	// polynomial c(z), so the term means Σ_{CoeffPoly(z)=0} c(z)·log(ArgPoly(t,z)).
	// nil means c(z) = z, preserving the meaning of every existing LogPart.
	//
	// This is needed when the residue is not a primitive element of the coefficient
	// field: the RootSum parameter is then a primitive θ and the residue is c(θ).
	// See algebraic.LogTerm.RootCoeffPoly and Trager Ch. 6 p.281.
	RootCoeffPoly *PolyOverField
	// ExplicitQuadratic marks a quadratic RootSum with coefficient κ·z whose producer certifies
	// that the two conjugate log arguments have a constant product, so the formatter renders it
	// as an explicit κ·r·log((Q+P·r)/(Q−P·r)) (tryFormatConstantScaledQuadraticLog) rather than
	// Σ-notation. See algebraic.LogTerm.ExplicitQuadratic (Ferratica-gulq3).
	ExplicitQuadratic bool
	// AlgebraicCoeff is the coefficient when it lies in ℚ(α) rather than ℚ(z).
	// When set, this provides a direct algebraic constant coefficient instead of
	// using CoeffPoly for symbolic representation. Used for integrals like ∫ exp(x*√2) dx
	// where the residue 1/√2 is an algebraic constant in the constant field.
	AlgebraicCoeff *AlgebraicNumber
	// ExplicitRootPair asks the formatter to write a RootSum over p2*z^2 + p0 (no linear term,
	// argument linear in z) as its two roots spelled out, r*log(A + r*B) - r*log(A - r*B) with
	// r^2 = -p0/p2 (formatExplicitQuadraticRootPair), instead of the Σ notation. Set by the
	// algebraic core's parametric genus-0 completion (Ferratica-xxwqk); the meaning of
	// the log part is unchanged.
	ExplicitRootPair bool
	// ExplicitRootPairConstantNorm (with ExplicitRootPair) records that the norm
	// (A + r*B)(A - r*B) = A^2 - r^2*B^2 of the argument is a constant, so the pair equals
	// 2*r*log(A + r*B) up to an additive constant and is rendered as that single logarithm.
	ExplicitRootPairConstantNorm bool
}

// HasAlgebraicCoeff returns true if this LogPart has an algebraic constant coefficient.
func (lp *LogPart) HasAlgebraicCoeff() bool {
	return lp.AlgebraicCoeff != nil && !lp.AlgebraicCoeff.IsZero()
}

// ResidueReduce implements the Lazard-Rioboo-Rothstein-Trager resultant
// reduction algorithm.
// Given a rational function f (represented as num/den) and a derivation D, it
// returns the elementary logarithmic part (as LogParts) and whether the
// remaining part is elementary.
// An optional Tracer captures algorithm steps.
func ResidueReduce(num, den *PolyOverField, D *DiffOperator, tracers ...Tracer) ([]LogPart, bool, error) {
	return ResidueReduceWithField(num, den, D, nil, tracers...)
}

// ResidueReduceWithField implements the Rothstein-Trager resultant reduction algorithm,
// respecting the algebraic relationships in the provided DifferentialField.
//
// f = num/den
// D is the derivation on k(t).
// field contains the field tower structure, allowing for coefficient reduction modulo minimal polynomials.
func ResidueReduceWithField(num, den *PolyOverField, D *DiffOperator, field *DifferentialField, tracers ...Tracer) ([]LogPart, bool, error) {
	parts, elementary, _, err := residueReduceCertified(num, den, D, field, tracers...)
	return parts, elementary, err
}

// residueReduceCertified is ResidueReduceWithField that also returns the proof behind a "not
// elementary" answer: when r_n is not a constant, Theorem 5.6.1(ii), p.149, shows that f + h has
// no elementary integral over k(t) for any reduced h, and the certificate says so (steps mode,
// Ferratica-2tlmv). The shipped verdict reads it only through residueCriterionProofFor
// (residue_criterion_verdict.go, Ferratica-i4zj5), which first checks that the proof holds
// at the values of the integrand's constants. It is nil for every
// other outcome; in particular the power-descent route (residue_power_descent.go) runs the box on
// a subfield and does not pass the subfield's certificate up.
func residueReduceCertified(num, den *PolyOverField, D *DiffOperator, field *DifferentialField, tracers ...Tracer) ([]LogPart, bool, *NoSolutionCertificate, error) {
	return residueReduceCertifiedWithWork(num, den, D, field, maxIntegralSubresultantPseudoDivisionWork, tracers...)
}

// residueReduceCertifiedWithWork is residueReduceCertified with the per-step coefficient-work
// budget of the field subresultant PRS as a parameter (residueReduceEscalated passes
// maxResidueReduceEscalatedPRSWork).
func residueReduceCertifiedWithWork(num, den *PolyOverField, D *DiffOperator, field *DifferentialField, prsWork int, tracers ...Tracer) ([]LogPart, bool, *NoSolutionCertificate, error) {
	// The parametric subresultant PRS below has its own work limits and declines on swell;
	// a full-budget Brown fallback on every step turns that decline into minutes.
	defer BrownFallbackScopeDefault()()
	// Resolve tracer
	var tracer Tracer = NoOpTracer{}
	if len(tracers) > 0 && tracers[0] != nil {
		tracer = tracers[0]
	}

	tracer.PushSection("ResidueReduce (Lazard-Rioboo-Rothstein-Trager)")
	defer tracer.PopSection()

	// 1. d = denominator(f) -> den
	// 2. (p, a) = PolyDivide(numerator(f), d)

	_, a, err := PolyDivide(num, den)
	if err != nil {
		return nil, false, nil, fmt.Errorf("ResidueReduce: division failed: %w", err)
	}

	// denominator(f) and numerator(f) are those of f in lowest terms. HermiteReduce does not cancel
	// (p.139, box): a pole that Hermite reduction removed stays as a common factor of its h, where it only
	// contributes the residue 0. On 1/(sin(x)+x) - c*log(2+(sin(x)-x)^2) it raised deg(d) from 4 to 6 and
	// the subresultant PRS past its work budget (Ferratica-zm7jq).
	a, den = cancelCommonFactor(a, den)

	// Steps mode (Ferratica-k3wnj): step is nil outside a derivation run.
	rec := field.recorder()
	step := beginResidueReduceStep(rec, den, field)
	defer rec.End(step)
	if step != nil {
		step.AddInput("A", FieldValue{Tower: a.String()})
		step.AddInput("D", FieldValue{Tower: den.String()})
	}

	if a.IsZero() {
		tracer.AddStep("Zero Remainder", "No logarithmic part needed", "")
		step.AddWork("A = 0", "there is no logarithmic part")
		return nil, true, nil, nil
	}

	// When t is hyperexponential and a, den are polynomials in t^n, run the box over the
	// differential subfield k(t^n) (residue_power_descent.go): the same residues and log
	// arguments, by a normal PRS of degree deg(den)/n instead of an abnormal one of degree
	// deg(den) whose resultant correction swells.
	if parts, elementary, applied, descentErr := residueReduceByPowerDescent(
		a, den, D, field, step, tracer, tracers,
	); applied {
		if descentErr != nil {
			return nil, false, nil, descentErr
		}
		if step != nil {
			recordResidueLogParts(step, parts)
		}
		return parts, elementary, nil, nil
	}

	// 3. z <- a new indeterminate over k(t)
	// We need to construct a - z * D(d)
	// D(d) is the derivative of den w.r.t t (using the operator D).
	Dd, err := D.DerivPolyOverField(den)
	if err != nil {
		return nil, false, nil, fmt.Errorf("ResidueReduce: derivation failed: %w", err)
	}

	// Construct z as a polynomial in a new variable.
	// Generate a unique variable name to avoid collision with existing variables.
	zVar := generateUniqueVarName(num, den, "z")

	// zPolyMV = z
	zTerm := newTermMV(NewPolyConst(big.NewRat(1, 1)), 1, nil)
	zPolyMV := &PolyMV{
		Var:   zVar,
		Head:  zTerm,
		Const: nil,
	}

	// zRatFunc = z / 1
	zRatFunc := &RationalFunc{
		Num: zPolyMV,
		Den: NewPolyConst(big.NewRat(1, 1)),
	}

	// zPoly = z (as constant in t)
	zPoly := NewPolyOverFieldConst(zRatFunc)

	// term = z * Dd
	term := Dd.Mul(zPoly)

	// poly = a - z * Dd
	poly := a.Sub(term)

	tracer.AddStep("Resultant Poly", "Constructing R = a - z·D'(d)",
		fmt.Sprintf("a = %s, D'(d) = %s", a, Dd))
	if step != nil {
		step.AddWork("D(D)", Dd.String())
	}

	// Residue backend selection. The Czichowski backend (Bronstein §2.6, pp.53-54) reads the log
	// arguments S_i = pp_x(P_{i+1}) off the reduced lex Gröbner basis and returns them only after
	// verifyResidueLogParts certifies them exactly; otherwise it declines with an error. It used
	// to replace only the residue polynomial by the (squarefree) eliminant and keep the PRS
	// pairing, which then picked a degree-1 subresultant for every residue and returned wrong
	// arguments with elementary = true (Ferratica-0y53q.4).
	backend := strings.ToLower(strings.TrimSpace(os.Getenv("BL_RESIDUE_BACKEND")))
	switch backend {
	case "", "lrt":
		// Default backend: PRS-based Lazard-Rioboo-Rothstein-Trager.
	case "czichowski":
		parts, czErr := czichowskiResidueReduce(a, den, poly, D, zVar, field)
		if czErr != nil {
			return nil, false, nil, fmt.Errorf("ResidueReduce: Czichowski backend: %w", czErr)
		}
		tracer.AddStep("Backend", "Czichowski reduced Gröbner basis (lex x > z): S_i = pp_x(P_{i+1}), verified by differentiation", "")
		if step != nil {
			step.Deviation = "BL_RESIDUE_BACKEND=czichowski: the log part comes from Czichowski's reduced Gröbner basis " +
				"(Thm 2.6.1, p.53), verified by differentiation, not from the subresultant PRS"
			recordResidueLogParts(step, parts)
		}
		return parts, true, nil, nil
	default:
		return nil, false, nil, fmt.Errorf("ResidueReduce: unknown backend %q", backend)
	}

	// 4. (r, (R_0, R_1, ..., R_q, 0)) <- SubResultant_x(d, a - zDd)
	// Try the standard SubresultantPRS first. If the resultant has z-denominators
	// (from inverting z-dependent leading coefficients), fall back to the
	// integral domain variant per Lazard-Rioboo-Trager.
	// Use MonicPRS instead of SubresultantPRS. SubresultantPRS uses pseudo-division
	// which causes coefficient explosion when coefficients are rational functions (fields).
	// MonicPRS keeps coefficients normalized (simple fractions).
	// Since we are working over a field (RationalFunc), MonicPRS is preferred and
	// sufficient for the Rothstein-Trager algorithm (resultant roots are preserved
	// and intermediate polynomials S_i are proportional to subresultants).

	tracer.Progress(fmt.Sprintf("Computing resultant (degree %d polynomial)...", den.Degree()))
	var prs []*PolyOverField
	// err reused from outer scope

	// OPTIMIZATION: Clear denominators from the polynomials before computing PRS.
	// Working with polynomials over a Field (RationalFunc) involving complex fractions
	// causes "coefficient explosion" in GCD/Simplification steps during PRS arithmetic.
	// By clearing denominators, we work in the polynomial ring (RationalFuncs with Den=1),
	// which behaves like a UFD where pseudo-division is efficient and defined.

	_, denLCM := clearPolyDenominators(den)
	_, polyLCM := clearPolyDenominators(poly)

	denIntegral := makeIntegralPoly(den, denLCM)
	polyIntegral := makeIntegralPoly(poly, polyLCM)

	// Use SubresultantPRS on the integral polynomials.
	// Since coefficients have Den=1, arithmetic acts like Polynomial arithmetic (UFD).
	if field != nil {
		prs, err = subresultantPRSWithFieldAndCoefficientWorkLimit(
			denIntegral, polyIntegral, field, prsWork,
		)
	} else {
		prs, err = subresultantPRSWithCoefficientWorkLimit(
			denIntegral, polyIntegral, prsWork,
		)
	}
	fieldPRS := prs
	fieldPRSErr := err
	var fallbackResultantZ *PolyOverField
	// usedFieldPRSFallback marks the rarely taken path that pairs the field PRS over K(z) with an
	// independently computed resultant. Its elementary log part is verified exactly before it is
	// returned (Ferratica-0y53q.4).
	usedFieldPRSFallback := false

	useIntegralDomain := false
	if err != nil {
		useIntegralDomain = true
	} else {
		// Check if any coefficient has a denominator that depends on z.
		for i := len(prs) - 1; i >= 0; i-- {
			if prs[i].IsZero() {
				continue
			}
			// Constant term
			if prs[i].Const != nil && polyMVDependsOnVar(prs[i].Const.Den, zVar) {
				useIntegralDomain = true
				break
			}
			// Non-constant terms
			for term := prs[i].Head; term != nil; term = term.Next {
				if term.Coeff != nil && polyMVDependsOnVar(term.Coeff.Den, zVar) {
					useIntegralDomain = true
					break
				}
			}
			break
		}
	}

	if useIntegralDomain {
		// Keep the same integralized inputs as the primary PRS path so PRS-degree
		// selection is consistent up to unit scaling.
		integralPRS, integralErr := SubresultantPRSIntegralDomain(denIntegral, polyIntegral, zVar)
		if integralErr != nil {
			if len(fieldPRS) == 0 {
				return nil, false, nil, residueReducePRSFailure(fieldPRSErr, integralErr)
			}
			// The ordinary PRS over K(z) is still a valid Rothstein-Trager
			// computation. The integral-domain variant is preferred because it
			// avoids z-denominators, but exact beta division can fail when other
			// symbolic parameters live in the coefficient domain. Falling back to
			// the field PRS preserves the subresultants; the residue polynomial is
			// recomputed independently below to avoid spurious roots from rational
			// PRS denominator clearing.
			prs = fieldPRS
			tracer.AddStep("PRS Fallback",
				"Integral-domain subresultant PRS failed; trying the verified Czichowski log part, else the field PRS over K(z) with the true resultant.",
				integralErr.Error())
			// Czichowski's algorithm gives the residues AND their log arguments without a PRS
			// (Bronstein Thm 2.6.1, p.53). Its eliminant must not be paired with this PRS: it is
			// squarefree, so the multiplicity-indexed subresultant selection below would pick a
			// degree-1 argument for every residue (Ferratica-0y53q.4). Use its own S_i,
			// verified exactly, or fall through to the true resultant, whose multiplicities are
			// the LRT gcd degrees (Bronstein p.51).
			czParts, czErr := czichowskiResidueReduce(a, den, poly, D, zVar, field)
			if czErr == nil {
				tracer.AddStep("Czichowski Log Part",
					"Used the reduced Gröbner basis log arguments S_i = pp_x(P_{i+1}) (Bronstein Thm 2.6.1, p.53), verified by differentiation.", "")
				if step != nil {
					step.Deviation = "the integral-domain subresultant PRS failed, so the log part comes from Czichowski's " +
						"reduced Gröbner basis (Thm 2.6.1, p.53), verified by differentiation"
					recordResidueLogParts(step, czParts)
				}
				return czParts, true, nil, nil
			}
			tracer.AddStep("Czichowski Log Part Declined", "Falling back to the true resultant.", czErr.Error())
			if errors.Is(integralErr, errPolynomialCoefficientWorkBudget) &&
				errors.Is(czErr, errCzichowskiStructuralBudget) {
				return nil, false, nil, fmt.Errorf(
					"ResidueReduce: exact eliminant presentations exceeded structural budgets: integral PRS: %w; Czichowski: %v",
					integralErr, czErr,
				)
			}
			if resultantXY, resultantErr := Resultant(denIntegral, polyIntegral); resultantErr == nil {
				if resultantZ, convertErr := convertToZPoly(resultantXY, zVar); convertErr == nil {
					fallbackResultantZ = resultantZ
				}
			}
			usedFieldPRSFallback = true
			if step != nil {
				step.Deviation = "the integral-domain subresultant PRS failed; the PRS over K(z) is paired with the true " +
					"resultant, and the log part is verified exactly before it is returned"
			}
		} else {
			prs = integralPRS
		}
	}

	// Bronstein's SubResultant algorithm returns the resultant together with
	// the PRS. The resultant is not always the last non-zero PRS element: when
	// the PRS degree drops from m>1 directly to a constant, Theorem 1.5.3
	// requires a correction factor built from the leading coefficients and beta
	// terms. Compute that corrected resultant before converting to the z-polynomial.
	var r *PolyOverField
	if fallbackResultantZ == nil {
		r, err = subresultantResultantFromPRS(prs)
		if err != nil {
			return nil, false, nil, fmt.Errorf("ResidueReduce: subresultant resultant correction failed: %w", err)
		}
	}

	// r is a PolyOverField in t (degree 0 unless the input has a common factor),
	// effectively a polynomial in z.
	var r_z *PolyOverField
	if fallbackResultantZ != nil {
		r_z = fallbackResultantZ
	} else {
		r_z, err = convertToZPoly(r, zVar)
		if err != nil {
			return nil, false, nil, fmt.Errorf("ResidueReduce: conversion to z-poly failed (resultant degree %d): %w", r.Degree(), err)
		}
	}

	if err := checkResidueResultantStructuralBudget(r_z); err != nil {
		return nil, false, nil, err
	}

	tracer.AddStep("Resultant Calculated", "The roots of this resultant in 'z' are the residues",
		fmt.Sprintf("Res = %s", r_z))
	if step != nil {
		step.AddWork("R(z) = resultant(D, A - z*D(D))", r_z.String())
	}

	// 5. ((n_1, ..., n_n), (s_1, ..., s_n)) <- SplitSquarefreeFactor(r, kappa_D)
	// We pass D, but since r_z depends only on z and D acts on x, D(r_z) = 0.
	// SplitFactor(r_z, D) will return r_n=1 and r_s=r_z (if D is zero on coeffs).

	r_n, r_s, err := SplitFactor(r_z, D)
	if err != nil {
		return nil, false, nil, fmt.Errorf("ResidueReduce: SplitFactor failed: %w", err)
	}
	if step != nil {
		step.AddWork("SplitFactor(R, κ_D): r_n", r_n.String())
		step.AddWork("SplitFactor(R, κ_D): r_s", r_s.String())
	}

	// 6. factors <- factor(r_s)
	// We need distinct irreducible factors of r_s.
	// FactorUnivariateQ returns all factors with multiplicities.
	// To get distinct factors, we first compute the square-free decomposition.
	tracer.Progress(fmt.Sprintf("Squarefree factorization (degree %d)...", r_s.Degree()))
	sqFactors, err := Squarefree(r_s)
	if err != nil {
		return nil, false, nil, fmt.Errorf("ResidueReduce: Squarefree failed: %w", err)
	}
	if step != nil {
		parts := make([]string, 0, len(sqFactors))
		for _, f := range sqFactors[1:] {
			parts = append(parts, f.String())
		}
		step.AddWork("SquareFree(r_s) = (Q_1, ..., Q_n)", "("+strings.Join(parts, ", ")+")")
	}

	// 6. for i <- 1 to n such that deg(s_i) > 0 do
	var logParts []LogPart

	// sqFactors[0] is content/unit.
	// sqFactors[i] is the product of all irreducible factors with multiplicity i.
	//
	// For the LRRT algorithm, we need to:
	// 1. First collect ALL irreducible factors of r_s (the resultant)
	// 2. For each irreducible factor, find the appropriate S from the PRS
	//
	// The key insight is that for a square-free denominator, all irreducible factors
	// of the resultant have multiplicity 1, and they ALL should use the denominator
	// as S (the log argument).

	// Collect all irreducible factors of r_s by factoring each sqFactors[i]
	type factorInfo struct {
		factor       *PolyOverField
		multiplicity int
	}
	var allFactors []factorInfo

	// Over K = Q(alpha), with alpha an algebraic constant of the field, the squarefree decomposition
	// and the factorization must be taken over K (Ferratica-uzrxh): Squarefree and
	// FactorUnivariateQ read alpha as a free symbol, and a resultant that is a perfect square over K
	// -- RUBI 1.2.1.3 (5+10*x+sqrt(35))/((2+3*x+5*x^2)*sqrt(1+2*x)), whose quartic resultant over
	// Q(sqrt(35)) is 6727*(z^2 - w)^2 -- reaches the root sum with its roots doubled, a double count
	// no verifier accepts. Trager's algorithm (Ch.4, printed pp.262-269: factor the norm over Q,
	// recover the factors by gcds over K) gives the distinct irreducible factors over K and the
	// gcd over K gives their multiplicities.
	kFactors, factoredOverK := residueFactorsOverNumberField(r_s, field, zVar, tracer)
	for _, kf := range kFactors {
		allFactors = append(allFactors, factorInfo{factor: kf.factor, multiplicity: kf.multiplicity})
	}
	if factoredOverK && step != nil {
		step.AddWork("the constant field is a number field K, so r_s is factored over K (Trager Ch.4, pp.262-269)", "")
	}

	for mult := 1; !factoredOverK && mult < len(sqFactors); mult++ {
		s_mult := sqFactors[mult]
		if s_mult.Degree() < 1 {
			continue
		}

		// Avoid expensive irreducible factorization for large resultants.
		// A squarefree resultant factor of degree d can always be represented
		// directly as a single log-part with a Σ_{z:P(z)=0} sum over its d roots.
		//
		// This keeps the algorithm responsive for high-degree rational inputs
		// (e.g. cyclotomic-like denominators), where full factorization over ℚ can
		// involve large Hensel-lift recombinations.
		const maxDegreeToFactorResultantOverQ = 18
		if s_mult.Degree() > maxDegreeToFactorResultantOverQ {
			tracer.Progress(fmt.Sprintf(
				"Skipping irreducible factorization of large resultant factor (deg=%d); keeping as a single log-part (Σ over its roots)...",
				s_mult.Degree(),
			))
			allFactors = append(allFactors, factorInfo{factor: s_mult, multiplicity: mult})
			continue
		}

		// Factor s_mult into irreducibles
		// If factorization fails (e.g., Hensel lift error), fall back to using
		// the unfactored square-free polynomial
		tracer.Progress(fmt.Sprintf("Factoring degree-%d polynomial...", s_mult.Degree()))
		subFactors, err := FactorUnivariateQWithTracer(s_mult, tracer)
		if err != nil {
			// Fallback: use s_mult as a single factor (may not be fully factored)
			allFactors = append(allFactors, factorInfo{factor: s_mult, multiplicity: mult})
			continue
		}

		var factorStrings []string
		for _, factor := range subFactors {
			if factor.Degree() < 1 {
				continue
			}
			allFactors = append(allFactors, factorInfo{factor: factor, multiplicity: mult})
			if step != nil {
				factorStrings = append(factorStrings, factor.String())
			}
		}
		if step != nil && len(factorStrings) > 1 {
			step.AddWork(fmt.Sprintf("Q_%d factored over Q", mult), strings.Join(factorStrings, ", "))
			step.Deviation = "the code factors each Q_i into irreducibles over Q, which the box does not need: the sum over " +
				"the roots of Q_i is the sum over the roots of its factors, and Thm 2.5.1 applies root by root"
		}
	}

	// Report both the number of (possibly unfactored) resultant factors and the total number
	// of residues/log-summands in the splitting field.
	//
	// Source: Bronstein/Chapter 5/page_169.png ("ResidueReduce(f,D)" algorithm box): after
	// squarefree factorization (SplitSquarefreeFactor), the log part is a sum over roots of
	// the (squarefree) resultant factors, i.e. each degree-m factor contributes m residues.
	totalResidues := 0
	for _, fi := range allFactors {
		if fi.factor == nil {
			continue
		}
		// Each root of a degree-d factor yields one residue; multiplicity indicates gcd degree
		// but the residues are still indexed by roots of the factor.
		totalResidues += fi.factor.Degree()
	}
	tracer.AddStep(
		"Logarithmic Terms",
		fmt.Sprintf("Found %d resultant factor(s) (log parts); total residues in splitting field: %d", len(allFactors), totalResidues),
		"",
	)

	// For each irreducible factor, find the appropriate S (the log argument)
	//
	// In the Rothstein-Trager algorithm, S should be gcd(den, a - z*D')
	// which is a polynomial in t with coefficients depending on z.
	//
	// For LINEAR factors (z - alpha), we can substitute z = alpha into the PRS
	// to get the actual GCD polynomial.
	choosePRSSubresultant := func(targetDeg int) *PolyOverField {
		// Prefer the PRS entry whose degree in t matches the expected GCD degree.
		if targetDeg > 0 {
			for i := len(prs) - 1; i >= 0; i-- {
				if prs[i] == nil || prs[i].IsZero() {
					continue
				}
				if prs[i].Degree() == targetDeg {
					return prs[i]
				}
			}
		}
		// Fallback: last non-constant PRS entry.
		for i := len(prs) - 1; i >= 0; i-- {
			if prs[i] == nil || prs[i].IsZero() {
				continue
			}
			if prs[i].Degree() > 0 {
				return prs[i]
			}
		}
		return nil
	}

	for _, fi := range allFactors {
		factor := fi.factor
		multiplicity := fi.multiplicity

		// Select the appropriate subresultant from the PRS.
		// For a resultant factor with multiplicity m, the gcd degree is m at its roots,
		// so the degree-m subresultant encodes the correct log argument polynomial
		// in k(z)[t]. This avoids dropping the z-dependence (which would zero out the
		// trace when roots sum to 0).
		symbolicS := choosePRSSubresultant(multiplicity)
		if symbolicS == nil {
			symbolicS = den
		}

		// For linear factors (degree 1), substitute the root into symbolicS
		// to get the actual log argument.
		var S *PolyOverField
		if factor.Degree() == 1 {
			// Linear factor: z - alpha = 0 => z = alpha
			// Extract alpha = -constant_term / leading_coeff
			lc := factor.LeadingCoeff()
			constTerm := factor.Const
			if constTerm == nil {
				constTerm = rationalZero
			}
			// alpha = -constTerm / lc
			// To avoid z-variable contamination, extract raw rational values
			alphaRat := constTerm.Neg().Div(lc)

			// Make sure alpha is a clean constant in the coefficient field.
			// IMPORTANT: preserve numerator/denominator (e.g. 1/2) rather than dropping
			// the denominator, otherwise gcd evaluation can pick the wrong PRS entry.
			alphaConst := alphaRat
			if alphaRat != nil && IsConstantWithDerivation(alphaRat, D) {
				if rat, ok := rationalFuncAsRat(alphaRat.Simplify()); ok && rat != nil {
					alphaConst = NewRationalConst(rat)
				}
			}

			// Compute S = gcd(den, a - alpha * D(d)) directly.
			// This correctly identifies which denominator factors have residue alpha.
			//
			// We need to substitute alpha (a constant) for z in "poly = a - z*Dd"
			// Since z appears only as a coefficient, substitute z = alpha:
			//   a - alpha * Dd
			alphaDd := Dd.Mul(NewPolyOverFieldConst(alphaConst))
			polyAtAlpha := a.Sub(alphaDd)

			// Compute gcd(den, polyAtAlpha) using the tuned backend.
			// This path is often hit on large resultant coefficients.
			gcdResult, err := PolyGCDTuned(den, polyAtAlpha)
			if err == nil && gcdResult != nil && gcdResult.Degree() > 0 {
				S = gcdResult
				if step != nil {
					step.AddWork(fmt.Sprintf("Q = %s (multiplicity %d): S = gcd(D, A - α*D(D)) at α = %s", factor, multiplicity, alphaConst), S.String())
				}
			} else {
				// Fallback to symbolic S
				S = symbolicS
				if step != nil {
					step.AddWork(fmt.Sprintf("Q = %s (multiplicity %d): S = the PRS remainder of degree %d", factor, multiplicity, multiplicity), fmt.Sprint(S))
				}
			}
		} else {
			// For non-linear factors, use the symbolic S
			S = symbolicS
			if step != nil {
				step.AddWork(fmt.Sprintf("Q = %s (multiplicity %d): S = the PRS remainder of degree %d", factor, multiplicity, multiplicity), fmt.Sprint(S))
			}
		}
		if S == nil {
			S = den
		}

		// Process leading coefficient reduction (as before)
		lct := S.LeadingCoeff()
		lctPoly, err := rationalFuncToZPoly(lct, zVar)
		if err != nil {
			// If lct conversion fails, just use S as-is
			logParts = append(logParts, LogPart{
				CoeffPoly: factor,
				ArgPoly:   S,
			})
			continue
		}

		lctSqFactors, err := Squarefree(lctPoly)
		if err != nil {
			// If squarefree fails, just use S as-is
			logParts = append(logParts, LogPart{
				CoeffPoly: factor,
				ArgPoly:   S,
			})
			continue
		}

		// Divide S by gcd powers to get proper argument
		S_adjusted := S
		corrected := false
		for j := 1; j < len(lctSqFactors); j++ {
			A_j := lctSqFactors[j]
			if A_j.Degree() < 1 {
				continue
			}

			g, err := PolyGCDTuned(A_j, factor)
			if err != nil {
				continue
			}

			if g.Degree() > 0 {
				gPow, err := polyPow(g, j)
				if err != nil {
					continue
				}

				gPowRat := zPolyToRationalFunc(gPow)
				gPowConstT := NewPolyOverFieldConst(gPowRat)

				newS, _, err := PolyDivide(S_adjusted, gPowConstT)
				if err == nil {
					S_adjusted = newS
					corrected = true
					if step != nil {
						step.AddWork(fmt.Sprintf("Mulders (footnote 4, p.51): S divided by gcd(A_%d, Q)^%d with gcd", j, j), g.String())
					}
				}
			}
		}

		if step != nil && !corrected && factor.Degree() > 1 {
			step.AddWork(fmt.Sprintf("Q = %s: gcd(lc_x(S), Q) = 1, so no Mulders correction (footnote 4, p.51); lc_x(S)", factor), lct.String())
		}
		logParts = append(logParts, LogPart{
			CoeffPoly: factor,
			ArgPoly:   S_adjusted,
		})
	}

	// 8. if r_n in k then b <- 1 else b <- 0
	// r_n in k means degree 0 in z.
	isElementary := r_n.Degree() == 0
	var cert *NoSolutionCertificate
	if !isElementary {
		cert = newNoSolution("ResidueReduce (Bronstein p.153)", "Theorem 5.6.1(ii), p.149 (proof pp.149-151)",
			"r_n = %v is not a constant, so f + h has no elementary integral over k(t) for any reduced h", r_n)
		if step != nil {
			cert.StepID = step.ID
		}
	}

	normalizedLogParts := splitLogPartContent(logParts, D)
	if step != nil {
		if fmt.Sprint(logPartArgStrings(logParts)) != fmt.Sprint(logPartArgStrings(normalizedLogParts)) {
			step.AddWork("contents removed from the log arguments (allowed: a constant factor does not change "+
				"the derivative of a logarithm, p.51)", "")
		}
		if isElementary {
			step.AddWork("r_n is a constant", "the residue criterion holds (Thm 5.6.1(ii), p.149)")
		} else {
			step.AddWork("r_n is not a constant", "the residue criterion fails (Thm 5.6.1(ii), p.149)")
		}
		recordResidueLogParts(step, normalizedLogParts)
	}

	if usedFieldPRSFallback && isElementary {
		if verr := verifyResidueLogParts(a, den, D, zVar, normalizedLogParts, field); verr != nil {
			return nil, false, nil, fmt.Errorf("ResidueReduce: field-PRS fallback log part failed exact verification: %w", verr)
		}
	}

	return normalizedLogParts, isElementary, cert, nil
}

// beginResidueReduceStep opens the log-part step: IntRationalLogPart (LRT, box p.51) when den is in
// the base variable, ResidueReduce (box p.153) in a tower. Nil when rec is nil.
func beginResidueReduceStep(rec *stepRecorder, den *PolyOverField, field *DifferentialField) *DerivationStep {
	if rec == nil {
		return nil
	}
	if field == nil || den == nil || den.Var == "" || den.Var == field.BaseVar {
		s := rec.Begin("rat.logpart", StepAlgorithm{Name: "IntRationalLogPart (Lazard-Rioboo-Trager)", Box: "Bronstein p.51"})
		s.Why = "the remaining fraction has a squarefree denominator, so its integral is a sum of logarithms whose coefficients are its residues"
		s.Justify = Justification{
			Theorem: "Thm 2.5.1, p.49 (proof pp.49-50) and Thm 2.4.1, p.47",
			Guarantees: "the roots of R are exactly the residues, and S(a, x) vanishes exactly at the poles with residue a; " +
				"the subresultant of degree i gives gcd(D, A - a*dD/dx) for a root a of multiplicity i, so no algebraic " +
				"gcd and no factorization of R are needed, and the constants are the fewest possible (Thm 2.4.1(iii))",
		}
		return s
	}
	s := rec.Begin("tower.residue", StepAlgorithm{Name: "ResidueReduce", Box: "Bronstein p.153"})
	s.Why = "the remaining fraction is simple, so its integral is a sum of logarithms whose coefficients are its residues"
	s.Justify = Justification{
		Theorem: "Thm 5.6.1, p.149 (proof pp.149-151)",
		Guarantees: "if r_n is not a constant the integral is not elementary over k(t) (Thm 5.6.1(ii)); otherwise the " +
			"log part leaves a remainder in k[t]",
	}
	return s
}

func logPartArgStrings(parts []LogPart) []string {
	out := make([]string, 0, len(parts))
	for _, lp := range parts {
		out = append(out, fmt.Sprint(lp.ArgPoly))
	}
	return out
}

// recordResidueLogParts records the log parts Σ_{Q(z)=0} z·log(S(z, x)) of a ResidueReduce step.
func recordResidueLogParts(step *DerivationStep, parts []LogPart) {
	for k, lp := range parts {
		coeff := "z"
		if lp.RootCoeffPoly != nil {
			coeff = lp.RootCoeffPoly.String()
		}
		step.AddOutput(fmt.Sprintf("log part %d", k+1), FieldValue{Tower: fmt.Sprintf("Σ_{%s = 0} (%s)*log(%s)",
			fmt.Sprint(lp.CoeffPoly), coeff, fmt.Sprint(lp.ArgPoly))})
	}
}

// residueReducePRSFailure reports that both subresultant presentations failed, keeping BOTH
// causes in the error chain. A coefficient-work overrun in either one means "not decided here",
// and integrateBaseCase keys its certified pole-root fallback (Bronstein Thm 2.7.1) on
// errors.Is(err, errPolynomialCoefficientWorkBudget). The field cause used to be formatted with
// %v, so an overrun of the primary field PRS was invisible whenever the integral-domain PRS
// failed for another reason, and the fallback never ran (Ferratica-izrbj).
func residueReducePRSFailure(fieldErr, integralErr error) error {
	if fieldErr == nil {
		return fmt.Errorf("ResidueReduce: integral-domain subresultant PRS failed: %w", integralErr)
	}
	return fmt.Errorf(
		"ResidueReduce: both field and integral-domain subresultant PRS failed: field: %w; integral domain: %w",
		fieldErr, integralErr,
	)
}

const (
	maxResidueResultantDegree           = 128
	maxResidueResultantCoefficientTerms = 10000
	maxResidueResultantCoefficientBits  = 4096
)

// checkResidueResultantStructuralBudget prevents a coefficient-swollen exact
// eliminant from entering squarefree factorization. LRRT requires factoring the
// residue polynomial, but no theorem requires realizing a particular swollen
// presentation: callers may decline this candidate and try an equivalent field
// chart. The bounds depend only on exact input structure, never elapsed time.
func checkResidueResultantStructuralBudget(resultant *PolyOverField) error {
	resultant = normalizePolyOverFieldInput(resultant)
	if resultant.IsZero() {
		return nil
	}
	if resultant.Degree() > maxResidueResultantDegree {
		return fmt.Errorf("ResidueReduce: residue resultant degree %d exceeds structural budget %d",
			resultant.Degree(), maxResidueResultantDegree)
	}
	terms := polyOverFieldCoefficientWeight(resultant, maxResidueResultantCoefficientTerms)
	if terms > maxResidueResultantCoefficientTerms {
		return fmt.Errorf("ResidueReduce: residue resultant coefficient terms exceed structural budget %d",
			maxResidueResultantCoefficientTerms)
	}
	bits := polyOverFieldCoefficientMaxBits(resultant)
	if bits > maxResidueResultantCoefficientBits {
		return fmt.Errorf("ResidueReduce: residue resultant coefficient height %d bits exceeds structural budget %d",
			bits, maxResidueResultantCoefficientBits)
	}
	return nil
}

func polyOverFieldCoefficientMaxBits(p *PolyOverField) int {
	if p == nil {
		return 0
	}
	maxBits := rationalFuncCoefficientMaxBits(p.Const)
	for term := p.Head; term != nil; term = term.Next {
		if bits := rationalFuncCoefficientMaxBits(term.Coeff); bits > maxBits {
			maxBits = bits
		}
	}
	return maxBits
}

func rationalFuncCoefficientMaxBits(r *RationalFunc) int {
	if r == nil {
		return 0
	}
	maxBits := polyMVCoefficientMaxBits(r.Num)
	if bits := polyMVCoefficientMaxBits(r.Den); bits > maxBits {
		maxBits = bits
	}
	return maxBits
}

func polyMVCoefficientMaxBits(p *PolyMV) int {
	if p == nil {
		return 0
	}
	maxBits := 0
	if p.Const != nil {
		maxBits = p.Const.Num().BitLen()
		if bits := p.Const.Denom().BitLen(); bits > maxBits {
			maxBits = bits
		}
	}
	for term := p.Head; term != nil; term = term.Next {
		if bits := polyMVCoefficientMaxBits(term.Coeff); bits > maxBits {
			maxBits = bits
		}
	}
	return maxBits
}

// rationalFuncToZPoly converts a RationalFunc (which should be a polynomial in z)
// to a PolyOverField in z.
func rationalFuncToZPoly(r *RationalFunc, zVar string) (*PolyOverField, error) {
	if r.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	numPoly, err := polyMVToPolyOverFieldByVar(r.Num, zVar)
	if err != nil {
		return nil, err
	}
	denPoly, err := polyMVToPolyOverFieldByVar(r.Den, zVar)
	if err != nil {
		return nil, err
	}
	if denPoly.Degree() > 0 {
		return nil, fmt.Errorf("rational function is not a polynomial in %s (denominator depends on %s)", zVar, zVar)
	}
	if denPoly.Const == nil || denPoly.Const.IsZero() {
		return nil, fmt.Errorf("rational function has zero denominator")
	}
	if !denPoly.Const.IsOne() {
		numPoly = numPoly.Mul(NewPolyOverFieldConst(denPoly.Const.Inv()))
	}
	return numPoly, nil
}

// zPolyToRationalFunc converts a PolyOverField in z to a RationalFunc (polynomial in z).
func zPolyToRationalFunc(p *PolyOverField) *RationalFunc {
	// Convert via the multivariate helper so coefficients may contain algebraic constants.
	rf, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		return rationalZero
	}
	return rf
}

// Resultant computes the resultant of A and B with respect to their main variable.
// It uses the Subresultant PRS algorithm.
func Resultant(A, B *PolyOverField) (*PolyOverField, error) {
	return resultantWithCoefficientWorkLimit(A, B, 0)
}

// resultantWithCoefficientWorkLimit is Resultant with a coefficient-work limit on the
// subresultant PRS. maxWork <= 0 is unlimited, i.e. exactly Resultant's historic behaviour;
// above zero the PRS declines with errPolynomialCoefficientWorkBudget rather than swelling
// without bound (Ferratica-qb8s).
func resultantWithCoefficientWorkLimit(A, B *PolyOverField, maxWork int) (*PolyOverField, error) {
	A = normalizePolyOverFieldInput(A)
	B = normalizePolyOverFieldInput(B)
	if A.IsZero() || B.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	swapped := false
	origDegA, origDegB := A.Degree(), B.Degree()
	if A.Degree() < B.Degree() {
		A, B = B, A
		swapped = true
	}

	prs, err := subresultantPRSWithCoefficientWorkLimit(A, B, maxWork)
	if err != nil {
		return nil, err
	}

	// The correction is metered by the same limit as the PRS steps (maxWork <= 0 meters nothing):
	// in the defective case it forms R_k^m and powers of the leading coefficients outside the
	// PRS loop, which can cost far more than any step. Left unmetered, the limited resultant of
	// residuesRefuteLogDerivative ran without end on
	// (d*sinh(e+f*x))^m*(a+b*sinh(e+f*x)^2)^p (RUBI 6.1.7 row 129, Ferratica-ms2rs).
	res, err := subresultantResultantFromPRSMetered(prs, maxWork)
	if err != nil {
		return nil, err
	}
	if swapped && (origDegA*origDegB)%2 != 0 && !res.IsZero() {
		res = res.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))))
	}
	return normalizePolyOverFieldInput(res), nil
}

// ResultantWithField computes the resultant using field-aware coefficient reduction.
// ErrCoefficientWorkBudget is the exported identity of errPolynomialCoefficientWorkBudget, for
// callers outside the package that must tell a guardrail overrun ("not decided") from a failure.
var ErrCoefficientWorkBudget = errPolynomialCoefficientWorkBudget

// fieldReductionFingerprint renders everything reducePolyOverFieldForExactArithmetic reads from
// field: the arithmetic mode (UseCanonicalConstantArithmetic) and every algebraic relation the
// reduction applies — the constant-field algebraic constants (reduceRationalFuncModuloFieldOpt's
// first loop, skipping the same nil/zero entries it skips), then the algebraic extensions (its
// second loop, same skip conditions). Each list is rendered in stored order; the reduction walks
// both in reverse, so the stored order determines the application order. Equal fingerprints
// therefore put every input through the identical field PRS: a remembered overrun is a
// deterministic function of the key. A pointer is not — it does not identify a mutable field's
// contents, and it makes outcomes depend on earlier requests once a dead field's address is
// reused by an unrelated later field (review of PR #131).
func fieldReductionFingerprint(field *DifferentialField) string {
	if field == nil {
		return "nil"
	}
	var relations strings.Builder
	if field.HasAlgebraicConstants() {
		for _, ac := range field.ConstField.AlgebraicConstants {
			if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.IsZero() || ac.Rep == nil {
				continue
			}
			fmt.Fprintf(&relations, "c[%s:%s]", ac.Rep.Var, ac.MinimalPoly.String())
		}
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() {
			continue
		}
		fmt.Fprintf(&relations, "e[%s:%s]", ext.Var, normalizePolyOverFieldInput(ext.MinimalPoly).String())
	}
	if relations.Len() == 0 {
		return "plain"
	}
	return fmt.Sprintf("canon=%t|%s", field.UseCanonicalConstantArithmetic(), relations.String())
}

// ResultantWithFieldBudget is ResultantWithField with the field PRS bounded by maxBits total
// coefficient bits per remainder (Ferratica-kj3a); an overrun returns
// ErrCoefficientWorkBudget. maxBits <= 0 is ResultantWithField exactly.
func ResultantWithFieldBudget(A, B *PolyOverField, field *DifferentialField, maxBits int) (*PolyOverField, error) {
	return ResultantWithFieldBudgets(A, B, field, maxBits, 0)
}

// ResultantWithFieldBudgets is ResultantWithFieldBudget with a second, independent guardrail:
// maxWork bounds the coefficient-work estimate of every pseudo-division STEP of the field PRS
// (polyOverFieldMulWorkEstimate of the two operands, the product of their coefficient term
// counts), checked before the step runs; an overrun returns ErrCoefficientWorkBudget. It does not
// bound the products inside a pseudo-division (the qb8s budget stays off on this path, as it was).
// maxWork <= 0 disables it. The bit cap only inspects a remainder after it exists, which is too
// late when a single step takes minutes (Ferratica-js2w6).
func ResultantWithFieldBudgets(A, B *PolyOverField, field *DifferentialField, maxBits, maxWork int) (*PolyOverField, error) {
	if maxBits <= 0 && maxWork <= 0 {
		return ResultantWithField(A, B, field)
	}
	// An overrun is a deterministic function of (A, B, field, maxBits): remember it, so the
	// cascade re-running the same exact core (exact core, then the string cascade, then each
	// compositum route) pays for it once instead of every time.
	// The field enters only through the relations fieldReductionFingerprint renders (the
	// reductions the field PRS applies); keying on that content, not the field pointer, is what
	// makes the memo correct for a field mutated between calls (see fieldReductionFingerprint).
	fieldKey := fieldReductionFingerprint(field)
	key := fmt.Sprintf("%d|%d|%s|%s|%s", maxBits, maxWork, fieldKey, A.String(), B.String())
	if _, over := resultantBudgetOverruns.Load(key); over {
		return nil, fmt.Errorf("%w: resultant known to exceed %d coefficient bits or %d coefficient work", errPolynomialCoefficientWorkBudget, maxBits, maxWork)
	}
	res, err := resultantWithFieldBudgets(A, B, field, maxBits, maxWork)
	if err != nil && errors.Is(err, errPolynomialCoefficientWorkBudget) {
		if resultantBudgetOverrunCount.Add(1) <= maxRememberedResultantOverruns {
			resultantBudgetOverruns.Store(key, struct{}{})
		}
	}
	return res, err
}

// resultantBudgetOverruns remembers budgeted resultants known to overrun (bounded in number).
var (
	resultantBudgetOverruns     sync.Map
	resultantBudgetOverrunCount atomic.Int64
)

const maxRememberedResultantOverruns = 4096

func ResultantWithField(A, B *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	return resultantWithFieldBudget(A, B, field, 0)
}

func resultantWithFieldBudget(A, B *PolyOverField, field *DifferentialField, maxBits int) (*PolyOverField, error) {
	return resultantWithFieldBudgets(A, B, field, maxBits, 0)
}

func resultantWithFieldBudgets(A, B *PolyOverField, field *DifferentialField, maxBits, maxWork int) (*PolyOverField, error) {
	if field == nil && maxBits <= 0 && maxWork <= 0 {
		return Resultant(A, B)
	}
	// A budgeted call with a nil field (review of PR #131; reachable via IntegrateLogPartGeneral,
	// which passes a nil field) must still honour maxBits: it runs the same subresultant PRS below
	// with the per-remainder bit check and simply no field reduction, rather than silently falling
	// back to the unbudgeted Resultant above.
	A = normalizePolyOverFieldInput(A)
	B = normalizePolyOverFieldInput(B)
	// The canonicalization meter (fieldWorkMeter, Ferratica-nsczg) covers every field
	// reduction of this resultant, the entry reductions included: they are where the Q(a)(a^(1/3))
	// presentation of RUBI 1.3.2 row 46 ran for minutes on operands of weight 36.
	meter := newFieldWorkMeter(residueCanonicalizationBudget(maxWork))
	var err error
	if field != nil {
		A, err = reducePolyOverFieldForExactArithmeticMetered(A, field, meter)
		if err != nil {
			return nil, err
		}
		B, err = reducePolyOverFieldForExactArithmeticMetered(B, field, meter)
		if err != nil {
			return nil, err
		}
	}
	if A.IsZero() || B.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	swapped := false
	origDegA, origDegB := A.Degree(), B.Degree()
	if A.Degree() < B.Degree() {
		A, B = B, A
		swapped = true
	}

	var peak, peakWork int
	var peakPtr, peakWorkPtr *int
	if residueBitsLogFile != "" {
		peakPtr = &peak
		peakWorkPtr = &peakWork
		logResidueResultantEntry(A, B, field)
	}
	prs, err := subresultantPRSWithFieldBudgets(A, B, field, 0, maxBits, maxWork, peakPtr, peakWorkPtr, meter)
	if peakPtr != nil {
		logResidueResultantBits(A, B, maxBits, peak, maxWork, peakWork, meter, field == nil, err)
	}
	if err != nil {
		return nil, err
	}

	res, err := subresultantResultantFromPRSMetered(prs, maxWork)
	if err != nil {
		return nil, err
	}
	if swapped && (origDegA*origDegB)%2 != 0 && !res.IsZero() {
		res = res.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))))
	}
	if field != nil {
		res, err = reducePolyOverFieldForExactArithmetic(res, field)
		if err != nil {
			return nil, err
		}
	}
	return normalizePolyOverFieldInput(res), nil
}

// subresultantResultantFromPRS applies Bronstein's SubResultant correction
// (Symbolic Integration I, Ch. 1, Theorem 1.5.3 / SubResultant algorithm, pp. 23-24).
//
// The last non-zero PRS element is the resultant only when the previous PRS
// element has degree 1. If the degree drops directly from m>1 to a constant,
// the resultant is s*c*R_k^m, not R_k. Dropping this correction loses residue
// factors in Rothstein-Trager reductions over parametric leading coefficients.
func subresultantResultantFromPRS(prs []*PolyOverField) (*PolyOverField, error) {
	return subresultantResultantFromPRSMetered(prs, 0)
}

// subresultantResultantFromPRSMetered is subresultantResultantFromPRS with every product of the
// correction checked against stepWork, the per-step work cap of the budgeted resultant
// (ResultantWithFieldBudgets). See correctionWorkMeter for what is checked.
// stepWork <= 0 checks nothing.
//
// The PRS loop meters its pseudo-division steps, but in the defective case the correction forms
// powers of R_k and of the leading coefficients outside that loop. An overrun returns
// ErrCoefficientWorkBudget. Same status as the other caps: an implementation guardrail
// (CLAUDE.md Sec 7), never a verdict.
func subresultantResultantFromPRSMetered(prs []*PolyOverField, stepWork int) (*PolyOverField, error) {
	if len(prs) == 0 {
		return nil, fmt.Errorf("subresultant resultant: empty PRS")
	}

	k := -1
	for i := len(prs) - 1; i >= 0; i-- {
		if prs[i] != nil && !prs[i].IsZero() {
			k = i
			break
		}
	}
	if k < 0 {
		return NewPolyOverFieldZero(), nil
	}

	Rk := normalizePolyOverFieldInput(prs[k])
	if Rk.Degree() > 0 {
		return NewPolyOverFieldZero(), nil
	}
	if k == 0 {
		return simplifyDegreeZeroPolyOverField(Rk), nil
	}

	prev := normalizePolyOverFieldInput(prs[k-1])
	if prev.Degree() <= 1 {
		return simplifyDegreeZeroPolyOverField(Rk), nil
	}

	RkConst := polyOverFieldDegreeZeroCoeff(Rk)
	if RkConst == nil {
		return nil, fmt.Errorf("subresultant resultant: final PRS term has no constant coefficient")
	}

	correction, err := subresultantCorrectionMonomial(prs[:k+1])
	if err != nil {
		return nil, err
	}
	resultCoeff, err := correction.evaluateTimesPower(RkConst, prev.Degree(), &correctionWorkMeter{stepWork: stepWork})
	if err != nil {
		return nil, err
	}
	return NewPolyOverFieldConst(simplifyExactRationalFunc(resultCoeff)), nil
}

func simplifyDegreeZeroPolyOverField(p *PolyOverField) *PolyOverField {
	coeff := polyOverFieldDegreeZeroCoeff(p)
	if coeff == nil {
		return normalizePolyOverFieldInput(p)
	}
	return NewPolyOverFieldConst(simplifyExactRationalFunc(coeff))
}

func simplifyExactRationalFunc(r *RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() {
		return rationalZero
	}
	r = r.Simplify()
	if r.Den == nil || r.Den.IsOne() {
		return r
	}
	if q, err := PolyMVExactDiv(r.Num, r.Den); err == nil && q != nil {
		return NewRationalFunc(q, polyOne)
	}
	if q, rem := polyMVQuoRem(r.Num, r.Den); q != nil && (rem == nil || rem.IsZero()) {
		return NewRationalFunc(q, polyOne)
	}
	return r
}

func polyOverFieldDegreeZeroCoeff(p *PolyOverField) *RationalFunc {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return rationalZero
	}
	if p.Degree() != 0 {
		return nil
	}
	if p.Const != nil {
		return p.Const
	}
	if p.Head != nil && p.Head.Exp == 0 {
		return p.Head.Coeff
	}
	return rationalZero
}

// generateUniqueVarName creates a variable name that doesn't conflict with
// variables already present in the input polynomials.
func generateUniqueVarName(p1, p2 *PolyOverField, base string) string {
	usedVars := collectVariables(p1, p2)
	candidate := base
	suffix := 0
	for {
		if _, exists := usedVars[candidate]; !exists {
			return candidate
		}
		suffix++
		candidate = fmt.Sprintf("%s%d", base, suffix)
	}
}

// collectVariables gathers all variable names used in the polynomials.
func collectVariables(polys ...*PolyOverField) map[string]struct{} {
	vars := make(map[string]struct{})
	for _, p := range polys {
		if p == nil {
			continue
		}
		if p.Var != "" {
			vars[p.Var] = struct{}{}
		}
		// Also check variables in coefficients (RationalFuncs)
		if p.Const != nil {
			collectVarsFromRationalFunc(p.Const, vars)
		}
		for t := p.Head; t != nil; t = t.Next {
			collectVarsFromRationalFunc(t.Coeff, vars)
		}
	}
	return vars
}

// collectVarsFromRationalFunc extracts variable names from a RationalFunc.
func collectVarsFromRationalFunc(r *RationalFunc, vars map[string]struct{}) {
	if r == nil {
		return
	}
	collectVarsFromPolyMV(r.Num, vars)
	collectVarsFromPolyMV(r.Den, vars)
}

// collectVarsFromPolyMV extracts variable names from a PolyMV.
func collectVarsFromPolyMV(p *PolyMV, vars map[string]struct{}) {
	if p == nil || p.IsZero() {
		return
	}
	if p.Var != "" {
		vars[p.Var] = struct{}{}
	}
	for t := p.Head; t != nil; t = t.Next {
		collectVarsFromPolyMV(t.Coeff, vars)
	}
}

// splitLogPartContent makes the argument polynomial for each LogPart primitive in the top
// variable. If the argument has a non-trivial content in the coefficient field (e.g. x*t),
// the content is factored out so the logarithm is recorded as two terms:
//
//	c * log(content) + c * log(primitive part)
//
// This avoids carrying spurious factors of the base-field variables inside the log argument.
func splitLogPartContent(parts []LogPart, D *DiffOperator) []LogPart {
	var normalized []LogPart

	for _, lp := range parts {
		if lp.ArgPoly == nil || lp.ArgPoly.IsZero() || lp.IsArctan {
			normalized = append(normalized, lp)
			continue
		}

		// If the coefficient is algebraic (degree > 0) and the argument depends on z,
		// keep the log part intact to avoid splitting Σ terms into separate logs that
		// can mask cancellations or introduce mismatched z-free factors in the display.
		// Still strip constant content so linear z-logs normalize for pattern matching.
		if lp.CoeffPoly != nil && lp.CoeffPoly.Degree() > 0 && argPolyContainsZ(lp.ArgPoly) {
			arg := normalizePolyOverFieldInput(lp.ArgPoly)
			content := arg.Content()
			if content != nil && !content.IsZero() && !content.IsOne() {
				primitive, err := arg.PrimitivePart()
				if err == nil && primitive != nil && !primitive.IsZero() {
					// Source: Trager/images/Chapter 5/page_271.png (Properties of Logarithmic Differentials:
					// df/f = k dt/t + dg/g; constants with D(c)=0 contribute only additive constants).
					if D == nil || D.DerivRationalFunc(content).IsZero() {
						lp.ArgPoly = primitive
					}
				}
			}
			normalized = append(normalized, lp)
			continue
		}

		// NEW: If the coefficient polynomial is linear (degree 1) and the argument
		// polynomial has degree > 1, try to factor the argument into irreducibles.
		// This handles cases like 1/(x*(x+1)*(x+2)) where two roots have the same
		// residue, producing log(x*(x+2)) which should be split into log(x) + log(x+2).
		if lp.CoeffPoly != nil && lp.CoeffPoly.Degree() == 1 && lp.ArgPoly.Degree() > 1 {
			factors, err := FactorUnivariateQ(lp.ArgPoly)
			// "Multiple irreducibles" counts NON-CONSTANT factors (Ferratica-4r0j): the
			// list carries the sign and content of the argument as a separate constant factor at
			// index 0, so a single irreducible argument with negative leading coefficient is
			// [-1, g] (len 2). Splitting that would silently replace log(-x^3+2) by log(x^3-2);
			// with this count it falls through to the content-stripping code below, which is what
			// the branch intended for a single irreducible argument.
			nonConstFactors := 0
			for _, f := range factors {
				if f != nil && f.Degree() >= 1 {
					nonConstFactors++
				}
			}
			if err == nil && nonConstFactors > 1 {
				// Successfully factored into multiple irreducibles
				for _, f := range factors {
					if f.Degree() < 1 {
						continue // Skip constant factors
					}
					normalized = append(normalized, LogPart{
						CoeffPoly: lp.CoeffPoly,
						ArgPoly:   f,
						IsArctan:  lp.IsArctan,
					})
				}
				continue // Skip the original log part
			}
			// If factorization fails, fall through to normal processing
		}

		arg := normalizePolyOverFieldInput(lp.ArgPoly)
		content := arg.Content()
		// If no content to strip, keep the log part as-is.
		if content == nil || content.IsZero() || content.IsOne() {
			normalized = append(normalized, lp)
			continue
		}

		primitive, err := arg.PrimitivePart()
		if err != nil || primitive == nil || primitive.IsZero() {
			normalized = append(normalized, lp)
			continue
		}

		// If the content is constant with respect to the derivation, dropping it only
		// changes the antiderivative by an additive constant, so we can safely ignore it.
		if D == nil || D.DerivRationalFunc(content).IsZero() {
			lp.ArgPoly = primitive
			normalized = append(normalized, lp)
			continue
		}

		// Otherwise, record log(content) explicitly alongside log(primitive part).
		contentPoly := NewPolyOverFieldConst(content)
		normalized = append(normalized, LogPart{
			CoeffPoly: lp.CoeffPoly,
			ArgPoly:   contentPoly,
			IsArctan:  lp.IsArctan,
		})
		normalized = append(normalized, LogPart{
			CoeffPoly: lp.CoeffPoly,
			ArgPoly:   primitive,
			IsArctan:  lp.IsArctan,
		})
	}

	return normalized
}

// substituteZValueInPolyOverField substitutes a specific rational value for z in a PolyOverField.
// This is used to compute the log argument for a specific residue value.
// The input polynomial p is in the main variable (e.g., x) with coefficients that may contain z.
// We substitute z = alpha in all coefficients.
func substituteZValueInPolyOverField(p *PolyOverField, zVar string, alpha *RationalFunc) (*PolyOverField, error) {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// Substitute z in the constant term
	var newConst *RationalFunc
	if p.Const != nil && !p.Const.IsZero() {
		newConst = substituteZValueInRationalFunc(p.Const, zVar, alpha)
	}

	// Substitute z in each coefficient of the terms
	terms := []*TermOverField{}
	for t := p.Head; t != nil; t = t.Next {
		newCoeff := substituteZValueInRationalFunc(t.Coeff, zVar, alpha)
		if newCoeff != nil && !newCoeff.IsZero() {
			terms = append(terms, &TermOverField{
				Coeff: newCoeff,
				Exp:   t.Exp,
			})
		}
	}

	// Build the result polynomial
	result := &PolyOverField{
		Var:   p.Var,
		Const: newConst,
	}

	// Link the terms
	if len(terms) > 0 {
		result.Head = terms[0]
		for i := 0; i < len(terms)-1; i++ {
			terms[i].Next = terms[i+1]
		}
	}

	return normalizePolyOverFieldInput(result), nil
}

// substituteZValueInRationalFunc substitutes z = alpha in a RationalFunc.
// This evaluates the rational function at a specific value of z.
func substituteZValueInRationalFunc(r *RationalFunc, zVar string, alpha *RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() {
		return rationalZero
	}

	// Evaluate numerator/denominator as rational functions in z = alpha.
	newNum := substituteZInPolyMV(r.Num, zVar, alpha)
	newDen := substituteZInPolyMV(r.Den, zVar, alpha)
	if newDen == nil || newDen.IsZero() {
		return rationalZero // Avoid division by zero
	}

	return newNum.Div(newDen).Simplify()
}

// residueBitsLogFile (env BL_RESIDUE_BITS_LOG) is a calibration aid for Ferratica-kj3a:
// every budgeted resultant appends its peak remainder size there.
var residueBitsLogFile = os.Getenv("BL_RESIDUE_BITS_LOG")

// logResidueResultantEntry records the operand sizes BEFORE the PRS canonicalizes them, so a run
// that never returns still leaves its input sizes in the log (Ferratica-nsczg).
func logResidueResultantEntry(A, B *PolyOverField, field *DifferentialField) {
	f, ferr := os.OpenFile(residueBitsLogFile, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if ferr != nil {
		return
	}
	defer f.Close()
	nConst := 0
	if field != nil && field.ConstField != nil {
		nConst = len(field.ConstField.AlgebraicConstants)
	}
	fmt.Fprintf(f, "entry degA=%d degB=%d bitsA=%d bitsB=%d weightA=%d weightB=%d algConsts=%d canon=%v\n",
		A.Degree(), B.Degree(), polyOverFieldCoefficientBits(A, 0), polyOverFieldCoefficientBits(B, 0),
		polyOverFieldCoefficientWeight(A, 0), polyOverFieldCoefficientWeight(B, 0), nConst, field.UseCanonicalConstantArithmetic())
}

func logResidueResultantBits(A, B *PolyOverField, maxBits, peak, maxWork, peakWork int, meter *fieldWorkMeter, nilField bool, err error) {
	f, ferr := os.OpenFile(residueBitsLogFile, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if ferr != nil {
		return
	}
	defer f.Close()
	fmt.Fprintf(f, "parametric=%v nilField=%v cap=%d peak=%d workCap=%d peakWork=%d canonCap=%d canonSpent=%d degA=%d degB=%d exceeded=%v\n",
		polyOverFieldHasParametricCoefficients(A) || polyOverFieldHasParametricCoefficients(B),
		nilField, maxBits, peak, maxWork, peakWork, residueCanonicalizationBudget(maxWork), meter.spentWork(), A.Degree(), B.Degree(), err != nil)
}

// residueCanonicalizationBudget is the fieldWorkMeter limit of one budgeted resultant: the work
// its field canonicalizations may materialize, in coefficient weights. It is the resultant's
// step budget maxWork unless BL_RESIDUE_CANON_CAP (a calibration aid like BL_RESIDUE_WORK_CAP)
// overrides it; maxWork <= 0, the unbudgeted call, leaves the meter accounting only.
//
// Calibration (Ferratica-nsczg, BL_RESIDUE_BITS_LOG canonSpent): the resultants of the
// RUBI 1.3.2 rows 42-49 in the presentation this repository now integrates them in spend at most
// a few thousand units each, and the Q(a)(a^(1/3)) presentation of row 46 spends the whole
// 2,000,000 within seconds where it formerly ran for 150 s and 163 GB.
func residueCanonicalizationBudget(maxWork int) int {
	if v := os.Getenv("BL_RESIDUE_CANON_CAP"); v != "" {
		if n, err := strconv.Atoi(v); err == nil {
			return n
		}
	}
	return maxWork
}

// residueNumberFieldFactor is one distinct irreducible factor of the resultant over K = Q(alpha)
// with its multiplicity in the resultant.
type residueNumberFieldFactor struct {
	factor       *PolyOverField
	multiplicity int
}

// residueFactorsOverNumberField returns the distinct irreducible factors of the resultant r (a
// polynomial in zVar) over K = Q(alpha) when field carries exactly one algebraic constant alpha
// and r's coefficients mention it; ok=false in every other case (the caller then factors over Q as
// before). The squarefree part is r/gcd_K(r, r'), its factors come from FactorOverNumberField
// (Trager Ch.4), and each multiplicity is the number of exact divisions of r by the factor over K.
// Any failure is a decline, never a partial list: a missing factor would drop a residue.
func residueFactorsOverNumberField(r *PolyOverField, field *DifferentialField, zVar string, tracer Tracer) ([]residueNumberFieldFactor, bool) {
	if r == nil || r.Degree() < 1 || field == nil {
		return nil, false
	}
	// The algebraic constant: a constant-field entry, or (as the builder presents a radical of a
	// number, sqrt(35) as y1 with y1^2 = 35 and D(y1) = 0) a zero-derivative algebraic extension.
	// Exactly one such constant may occur in r; two would need a tower of number fields.
	var algVar string
	var minPoly *PolyOverField
	if field.HasAlgebraicConstants() {
		for _, ac := range field.ConstField.AlgebraicConstants {
			if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.IsZero() || ac.Rep == nil || ac.Rep.Var == "" ||
				!polyOverFieldCoefficientsMention(r, ac.Rep.Var) {
				continue
			}
			if algVar != "" {
				return nil, false
			}
			algVar, minPoly = ac.Rep.Var, convertPolyMVToPolyOverField(ac.MinimalPoly, ac.Rep.Var)
		}
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() ||
			!polyOverFieldCoefficientsMention(r, ext.Var) {
			continue
		}
		var d *RationalFunc
		if field.DerivOp != nil {
			d = field.DerivOp.VarDeriv[ext.Var]
		}
		if d != nil && !d.IsZero() && !IsZeroInField(d, field) {
			return nil, false // a genuine function-field generator in the resultant: not this case
		}
		if algVar != "" {
			return nil, false
		}
		algVar, minPoly = ext.Var, ext.MinimalPoly
	}
	if algVar == "" || minPoly == nil || minPoly.Degree() < 2 || minPoly.Var != algVar {
		return nil, false
	}
	// CLAUDE.md §7 override (Ferratica-uzrxh): only a resultant with coefficients in
	// Q(alpha) itself is factored here. Over Q(params)(alpha) the number-field gcd and Trager's
	// norm factorization run unbudgeted on parametric coefficients, and the izrbj family
	// (c+d*x+...+i*x^6)/(a-b*x^4), whose constant is i, did not finish in two hours in
	// PolyGCDInNumberField. Such a resultant keeps the per-multiplicity path below, which is
	// what it had before; it is not a negative verdict. The correct version specialises the
	// parameters, factors over Q(alpha), and certifies the lift (bead k492m's follow-up).
	coefficientVars := map[string]bool{}
	collectRationalFuncVars(r.Const, coefficientVars)
	for t := r.Head; t != nil; t = t.Next {
		collectRationalFuncVars(t.Coeff, coefficientVars)
	}
	for v := range coefficientVars {
		if v != algVar {
			return nil, false
		}
	}
	deriv, err := r.Differentiate()
	if err != nil || deriv == nil {
		return nil, false
	}
	squarefree := r
	if !deriv.IsZero() {
		g, gerr := PolyGCDInNumberField(r, deriv, minPoly, algVar, zVar)
		if gerr != nil || g == nil {
			return nil, false
		}
		if g.Degree() > 0 {
			q, rem, derr := PolyDivideInK(r, g, minPoly, algVar, zVar)
			if derr != nil || q == nil || (rem != nil && !rem.IsZero()) {
				return nil, false
			}
			squarefree = q
		}
	}
	if tracer != nil {
		tracer.Progress(fmt.Sprintf("Factoring the degree-%d resultant over Q(%s) (Trager Ch.4)...", squarefree.Degree(), algVar))
	}
	raw, err := FactorOverNumberField(squarefree, minPoly, algVar, zVar)
	if err != nil || len(raw) == 0 {
		return nil, false
	}
	var out []residueNumberFieldFactor
	seen := map[string]bool{}
	degreeSum := 0
	for _, f := range raw {
		if f == nil || f.Degree() < 1 {
			continue
		}
		f = normalizePolyOverFieldInput(f)
		key := f.String()
		if seen[key] {
			continue
		}
		seen[key] = true
		// Multiplicity in r: exact divisions over K.
		mult, q := 0, r
		for mult < r.Degree() {
			q2, rem, derr := PolyDivideInK(q, f, minPoly, algVar, zVar)
			if derr != nil || q2 == nil || (rem != nil && !rem.IsZero()) {
				break
			}
			q, mult = q2, mult+1
		}
		if mult == 0 {
			return nil, false
		}
		out = append(out, residueNumberFieldFactor{factor: f, multiplicity: mult})
		degreeSum += f.Degree()
	}
	if len(out) == 0 || degreeSum != squarefree.Degree() {
		return nil, false // an incomplete factorization would drop residues
	}
	return out, true
}

// cancelCommonFactor returns a/d with the monic gcd of a and d divided out of both. The arguments come back
// unchanged when the gcd is trivial or was not computed: the fraction is the same either way.
func cancelCommonFactor(a, d *PolyOverField) (*PolyOverField, *PolyOverField) {
	if a.IsZero() {
		return a, d
	}
	g, err := PolyGCD(a, d)
	if err != nil || g == nil || g.Degree() < 1 {
		return a, d
	}
	aq, ar, err := PolyDivide(a, g)
	if err != nil || !ar.IsZero() {
		return a, d
	}
	dq, dr, err := PolyDivide(d, g)
	if err != nil || !dr.IsZero() {
		return a, d
	}
	return normalizePolyOverFieldInput(aq), normalizePolyOverFieldInput(dq)
}
