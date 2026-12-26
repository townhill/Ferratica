package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
)

// VerificationResult holds the result of verifying an integration.
//
// The authoritative outcome is the typed verdict (Verdict, read through Kind; see
// verification_verdict.go, Ferratica-m3xp8). Valid and Skipped are kept for compatibility
// and are set from the verdict by the record constructors. Callers must not test them directly: they
// call Certifies, AcceptsUnskipped, AcceptsUncertified or Refuted, whose names say what they accept.
type VerificationResult struct {
	// Verdict is the typed outcome. The zero value (VerdictUnset) marks a record built as a bare
	// literal; Kind then derives the verdict from the flags below.
	Verdict VerificationVerdict

	// Valid is the legacy acceptance flag: true for a verified record AND, for backwards
	// compatibility, for a skip, a route recomputation and a pending-review acceptance. Do not test
	// it in a new caller; use the verdict helpers.
	Valid bool

	// Skipped is true when verification was intentionally not completed. For backwards
	// compatibility some callers still see Valid=true on skips, so the verdict (Kind), not Valid,
	// is the authoritative way to distinguish success from skip.
	Skipped bool

	// Error describes why verification failed (nil if Valid)
	Error error

	// Details provides additional information about the verification
	Details string

	// PendingReview marks a record that carries NO verification: the candidate shipped only
	// because an unreviewed route's own theorem text was accepted while every check was
	// inconclusive (acceptPreExactCandidate step (4b), the CLAUDE.md section 7 override
	// Ferratica-4wco; the label split is Ferratica-6mvdk). Valid stays true so that
	// every caller that accepts a Valid record keeps shipping the answer (coverage is unchanged),
	// but nothing was checked, so Certifies() is false and the outcome is labelled
	// IntegrationSemanticElementaryPendingReview rather than proved_elementary. A reviewed
	// (allowlisted) theorem certificate, step (4a), is NOT pending review. It is the legacy
	// spelling of VerdictPendingReview.
	PendingReview bool
}

// VerificationOptions controls how verification is performed.
type VerificationOptions struct {
	// SkipNonElementary skips verification for non-elementary results
	SkipNonElementary bool

	// SkipAlgebraic skips verification for results involving algebraic extensions
	// (these require reduction by the minimal polynomial)
	SkipAlgebraic bool

	// Tolerance for numerical comparison (not used currently - we use exact arithmetic)
	Tolerance *big.Rat
}

// DefaultVerificationOptions returns sensible defaults for verification.
func DefaultVerificationOptions() *VerificationOptions {
	return &VerificationOptions{
		SkipNonElementary: true,
		SkipAlgebraic:     true,
	}
}

// verificationInputsFor returns the integrand (and its field) a result must be verified against: the
// integrand the integrator ACTUALLY worked on when a preprocessing phase rewrote algebraically
// dependent generators into a Risch tower (IntegrationResult.WorkingNum/WorkingDen/WorkingField;
// cosh(u) -> (E + E^-1)/2 over E = exp(u)), otherwise the caller's own inputs. The pre-rewrite pair
// carries "cosh(u)" as an INDEPENDENT variable and so does not denote the integrand, and comparing a
// correct answer against it is spuriously inconclusive. The rewrite is an identity, so this compares
// against the same function in the only field where both sides are meaningful; it does not weaken the
// check (Ferratica-4u8xt).
func verificationInputsFor(result *IntegrationResult, fNum, fDen *PolyOverField, field *DifferentialField) (*PolyOverField, *PolyOverField, *DifferentialField) {
	if result != nil && result.WorkingNum != nil && result.WorkingDen != nil && result.WorkingField != nil {
		return result.WorkingNum, result.WorkingDen, result.WorkingField
	}
	return fNum, fDen, field
}

// VerifyIntegrationResult checks that D(result) = integrand.
//
// Given an IntegrationResult and the original integrand fNum/fDen,
// this function differentiates the result and verifies equality.
//
// The verification covers:
//   - Rational part: D(RationalPartNum/RationalPartDen)
//   - Log parts: D(Σ cᵢ log(vᵢ)) = Σ cᵢ D(vᵢ)/vᵢ
//   - Arctan parts: D(Σ cᵢ arctan(vᵢ)) = Σ cᵢ D(vᵢ)/(1+vᵢ²)
//
// Returns a VerificationResult indicating success or failure.
func VerifyIntegrationResult(
	result *IntegrationResult,
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	opts *VerificationOptions,
) *VerificationResult {
	if opts == nil {
		opts = DefaultVerificationOptions()
	}

	// Handle nil result
	if result == nil {
		return newInconclusive(fmt.Errorf("nil integration result"), "")
	}

	// Skip non-elementary results if requested
	if !result.IsElementary && opts.SkipNonElementary {
		return newSkipped("skipped: non-elementary result")
	}

	// Check for algebraic extensions
	if opts.SkipAlgebraic && field != nil {
		for _, ext := range field.Extensions {
			if ext != nil && ext.Type == ExtensionAlgebraic {
				return newSkipped("skipped: algebraic extension requires reduction by minimal polynomial")
			}
		}
	}
	if field != nil {
		field.SyncDerivationFromExtensions()
	}

	// Get the derivation operator
	var D *DiffOperator
	if field != nil {
		D = field.DerivOp
	}
	if D == nil {
		D = &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"x": rationalOne,
			},
		}
	}

	// During verification we must do all rational arithmetic (add/mul) in a single
	// univariate "carrier" variable. In the field tower, that carrier is the top
	// extension variable (or the base variable if there are no extensions).
	//
	// Without this, we end up multiplying PolyOverField polynomials with different
	// main variables (e.g., t1 vs x), and the current polynomial arithmetic silently
	// picks one variable, yielding incorrect results.
	mainVar := "x"
	if field != nil {
		mainVar = field.GetTopVariable()
	}
	if mainVar == "" {
		// Best-effort fallback to whatever the integrand uses.
		if fNum != nil && fNum.Var != "" {
			mainVar = fNum.Var
		} else if fDen != nil && fDen.Var != "" {
			mainVar = fDen.Var
		}
	}

	// coerceFailed records a lossy embedding: a verification that used one must not accept.
	coerceFailed := false
	coerceToMainVar := func(p *PolyOverField) *PolyOverField {
		p = normalizePolyOverFieldInput(p)
		if p.IsZero() || mainVar == "" {
			return p
		}
		if p.Var == "" || p.Var == mainVar {
			return p
		}
		// Treat p as an element of the coefficient field and embed it as a constant
		// polynomial in mainVar, without losing rational-function denominators.
		rf, err := polyOverFieldToRationalFuncMultivariate(p)
		if err != nil || rf == nil {
			// Conservative fallback (effectively unreachable for valid inputs): embed
			// via the non-panicking ToPolyMVOK; if even that is not a polynomial, the
			// embedding is lossy and the verification ends inconclusive at Step 6,
			// never accepted (Ferratica-pqu2o).
			if mv, ok := p.ToPolyMVOK(); ok {
				return NewPolyOverFieldConst(NewRationalFunc(mv, polyOne))
			}
			coerceFailed = true
			return NewPolyOverFieldConst(rationalZero)
		}
		return NewPolyOverFieldConst(rf)
	}

	// Step 1: Differentiate the rational part
	ratDerivNum, ratDerivDen, err := differentiateRationalPart(result.RationalPartNum, result.RationalPartDen, D)
	if err != nil {
		return newInconclusive(fmt.Errorf("failed to differentiate rational part: %w", err), "")
	}
	ratDerivNum = coerceToMainVar(ratDerivNum)
	ratDerivDen = coerceToMainVar(ratDerivDen)

	// Step 2: Differentiate the log parts. A RootSum scaled by a constant κ of the tower
	// (RootCoeffPoly = κ·z) is split off first: its derivative is κ times that of the bare
	// RootSum, which holds only because D(κ) = 0, so that is certified here, not assumed.
	plainLogParts, scaledLogParts, scaledKappas, err := splitConstantScaledLogParts(result.LogParts, D, field)
	if err != nil {
		return newInconclusive(fmt.Errorf("failed to differentiate log parts: %w", err), "")
	}
	//
	// Each log part is differentiated on its own and coerced to mainVar BEFORE the sum. The log
	// arguments of a coefficient-field integral lifted into the tower (h - Dg2 + r integrated in
	// k, Ferratica-pqu2o) are polynomials in a LOWER variable such as x, while the
	// others are polynomials in the top monomial; adding PolyOverField fractions with different
	// main variables silently picks one of them (see coerceToMainVar), which rejected correct
	// antiderivatives.
	logDerivNum, logDerivDen := NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne)
	for _, lp := range plainLogParts {
		n, d, pErr := differentiateLogParts([]LogPart{lp}, D, field)
		if pErr != nil {
			err = pErr
			break
		}
		logDerivNum, logDerivDen = addRationalFunctions(logDerivNum, logDerivDen, coerceToMainVar(n), coerceToMainVar(d))
	}
	if err == nil {
		for i, lp := range scaledLogParts {
			n, d, sErr := differentiateLogParts([]LogPart{lp}, D, field)
			if sErr != nil {
				err = sErr
				break
			}
			n = NewPolyOverFieldConst(scaledKappas[i]).Mul(coerceToMainVar(n))
			logDerivNum, logDerivDen = addRationalFunctions(logDerivNum, logDerivDen, n, coerceToMainVar(d))
		}
	}
	if err != nil {
		// ApplyRiobooSimplification partitions source terms between LogParts and
		// RealLogParts/ArctanParts. A retained RootSum term therefore has no
		// alternate owner: treating a failed derivative as zero would certify a
		// candidate after silently deleting part of its antiderivative.
		return newInconclusive(fmt.Errorf("failed to differentiate log parts: %w", err), "")
	}
	logDerivNum = coerceToMainVar(logDerivNum)
	logDerivDen = coerceToMainVar(logDerivDen)

	// Step 3: Differentiate the real log parts
	realLogDerivNum, realLogDerivDen, err := differentiateRealLogParts(result.RealLogParts, D)
	if err != nil {
		return newInconclusive(fmt.Errorf("failed to differentiate real log parts: %w", err), "")
	}
	realLogDerivNum = coerceToMainVar(realLogDerivNum)
	realLogDerivDen = coerceToMainVar(realLogDerivDen)

	// Step 4: Differentiate the arctan parts
	arctanDerivNum, arctanDerivDen, err := differentiateArctanParts(result.ArctanParts, D)
	if err != nil {
		return newInconclusive(fmt.Errorf("failed to differentiate arctan parts: %w", err), "")
	}
	arctanDerivNum = coerceToMainVar(arctanDerivNum)
	arctanDerivDen = coerceToMainVar(arctanDerivDen)

	// Step 5: Sum all derivatives
	// totalDeriv = ratDeriv + logDeriv + realLogDeriv + arctanDeriv
	totalNum, totalDen := ratDerivNum, ratDerivDen

	// Add BOTH the raw-log and real-log derivatives. ApplyRiobooSimplification partitions
	// the terms it converts out of LogParts and into RealLogParts/ArctanParts, so the two
	// lists are disjoint: each source term is scored exactly once. Preferring RealLogParts
	// and discarding LogParts wholesale — as this did while the two lists could overlap —
	// silently drops every residue LogToReal is unable to convert (RootSum coefficients),
	// which turns a correct antiderivative into a verification mismatch.
	if realLogDerivNum != nil && !realLogDerivNum.IsZero() {
		totalNum, totalDen = addRationalFunctions(totalNum, totalDen, realLogDerivNum, realLogDerivDen)
	}
	if logDerivNum != nil && !logDerivNum.IsZero() {
		totalNum, totalDen = addRationalFunctions(totalNum, totalDen, logDerivNum, logDerivDen)
	}

	// Add arctan derivative
	if arctanDerivNum != nil && !arctanDerivNum.IsZero() {
		totalNum, totalDen = addRationalFunctions(totalNum, totalDen, arctanDerivNum, arctanDerivDen)
	}

	// Step 6: Compare with original integrand
	// Check if totalNum/totalDen = fNum/fDen
	// i.e., totalNum * fDen = fNum * totalDen
	fNum = coerceToMainVar(fNum)
	fDen = coerceToMainVar(fDen)
	if coerceFailed {
		return newInconclusive(fmt.Errorf("could not embed a derivative term in the main variable"), "")
	}

	lhs := totalNum.Mul(fDen)
	rhs := fNum.Mul(totalDen)
	diff := lhs.Sub(rhs)

	diffZero := diff.IsZero()
	if !diffZero && field != nil {
		if diffRF, err := polyOverFieldToRationalFuncMultivariate(diff); err == nil && diffRF != nil {
			cert := CertifyZeroInField(diffRF, field)
			diffZero = cert.Status == ZeroInFieldZero
			if cert.Status == ZeroInFieldUnknown {
				return newInconclusive(
					fmt.Errorf("D(result) equivalence is unknown: %s", cert.Reason),
					"verification inconclusive: zero equivalence could not be certified in the field tower")
			}
		} else if reduced, rerr := ReducePolyOverFieldModuloField(diff, field); rerr == nil && reduced != nil {
			diffZero = reduced.IsZero()
		}
	}

	if diffZero {
		return newVerified("D(result) = integrand ✓")
	}

	// Verification failed. A non-zero difference in the field tower is Inconclusive, not Refuted: the
	// in-field reduction has documented false negatives on dependent towers, so only a numeric or
	// component witness (newRefuted) is a decisive refutation. Valid=false declines the candidate
	// exactly as before.
	return newInconclusive(
		fmt.Errorf("D(result) ≠ integrand"),
		fmt.Sprintf(
			"D(result) = (%s)/(%s), expected (%s)/(%s), diff = %s",
			totalNum, totalDen, fNum, fDen, diff,
		))
}

// rootCoeffConstantMultiple recognises the generalized RootSum coefficient c(z) = κ·z with κ
// free of z, returning κ. Σ_{s(α)=0} κ·α·log v(α) is then κ times an ordinary RootSum.
func rootCoeffConstantMultiple(rc *PolyOverField) (*RationalFunc, bool) {
	rc = normalizePolyOverFieldInput(rc)
	if rc == nil || rc.IsZero() || rc.Degree() != 1 || rc.Var == "" {
		return nil, false
	}
	if rc.Const != nil && !rc.Const.IsZero() {
		return nil, false
	}
	kappa := rc.LeadingCoeff()
	if kappa == nil || kappa.IsZero() || rationalFuncDependsOnVar(kappa, rc.Var) {
		return nil, false
	}
	return kappa, true
}

// splitConstantScaledLogParts separates the log parts whose coefficient is κ·z (see
// rootCoeffConstantMultiple) from the rest, returning each such part with the bare root
// coefficient together with its κ. A κ that is not visibly an element of the constant
// field must be certified D(κ) = 0 in the tower; without the field that is impossible and
// the verification fails rather than scaling by a κ that might vary.
func splitConstantScaledLogParts(parts []LogPart, D *DiffOperator, field *DifferentialField) (plain, scaled []LogPart, kappas []*RationalFunc, err error) {
	for _, lp := range parts {
		kappa, ok := rootCoeffConstantMultiple(lp.RootCoeffPoly)
		if !ok || lp.IsArctan {
			plain = append(plain, lp)
			continue
		}
		dKappa := D.DerivRationalFunc(kappa)
		if dKappa == nil {
			return nil, nil, nil, fmt.Errorf("could not differentiate the RootSum scale %s", kappa)
		}
		if !dKappa.IsZero() {
			if field == nil {
				return nil, nil, nil, fmt.Errorf("RootSum scale %s is not certified constant (no field)", kappa)
			}
			if cert := CertifyZeroInField(dKappa.Simplify(), field); cert.Status != ZeroInFieldZero {
				return nil, nil, nil, fmt.Errorf("RootSum scale %s is not a constant of the tower", kappa)
			}
		}
		bare := lp
		bare.RootCoeffPoly = nil
		scaled = append(scaled, bare)
		kappas = append(kappas, kappa)
	}
	return plain, scaled, kappas, nil
}

// differentiateRationalPart computes D(num/den) = (D(num)*den - num*D(den)) / den²
func differentiateRationalPart(num, den *PolyOverField, D *DiffOperator) (derivNum, derivDen *PolyOverField, err error) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)

	if num.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}

	if den.IsZero() {
		return nil, nil, fmt.Errorf("zero denominator")
	}

	// Handle constant denominator case
	if den.IsOne() {
		derivNum, err := D.DerivPolyOverField(num)
		if err != nil {
			return nil, nil, err
		}
		return derivNum, NewPolyOverFieldConst(rationalOne), nil
	}

	// General case: D(num/den) = (D(num)*den - num*D(den)) / den²
	dNum, err := D.DerivPolyOverField(num)
	if err != nil {
		return nil, nil, fmt.Errorf("D(num) failed: %w", err)
	}

	dDen, err := D.DerivPolyOverField(den)
	if err != nil {
		return nil, nil, fmt.Errorf("D(den) failed: %w", err)
	}

	// Numerator: D(num)*den - num*D(den)
	term1 := dNum.Mul(den)
	term2 := num.Mul(dDen)
	derivNum = term1.Sub(term2)

	// Denominator: den²
	derivDen = den.Mul(den)

	return derivNum, derivDen, nil
}

// differentiateLogParts computes D(Σ cᵢ log(vᵢ)) = Σ cᵢ D(vᵢ)/vᵢ
// Returns the sum as num/den.
//
// For LogParts from Rothstein-Trager, CoeffPoly defines the roots (residues)
// and ArgPoly may contain the symbolic variable z. We substitute the actual
// roots for z before differentiating.
//
// The log arguments of one result can have different main variables (the base variable x for one
// part, an algebraic generator y1 for another), and the fractions D(vᵢ)/vᵢ cannot be added as
// polynomials in a single variable then: PolyOverField.Mul/Add refuse it, and used to relabel one
// variable as the other (Ferratica-suq03). logDerivSum adds them as ordinary
// PolyOverField fractions while they share a main variable, and moves the sum into the
// multivariate RationalFunc, returned as a constant PolyOverField (the encoding of
// differentiateRealLogParts and differentiateArctanParts), at the first part that does not.
func differentiateLogParts(logParts []LogPart, D *DiffOperator, fields ...*DifferentialField) (num, den *PolyOverField, err error) {
	if len(logParts) == 0 {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}

	acc := newLogDerivSum()
	var field *DifferentialField
	if len(fields) > 0 {
		field = fields[0]
	}

	for _, lp := range logParts {
		// Skip arctan parts (handled separately)
		if lp.IsArctan {
			continue
		}

		// Generalized coefficients are accepted only through the checked pole-root
		// identity; other forms still need the algebraic-side trace verifier.
		// Existing renderers also use an explicit zero polynomial as the legacy
		// bare-root sentinel; retain that convention at the verification boundary.
		if lp.RootCoeffPoly != nil && !lp.RootCoeffPoly.IsZero() {
			contribution, e := differentiatePoleRootLogPart(lp, D, field)
			if e != nil {
				return nil, nil, fmt.Errorf("differentiateLogParts: generalized RootSum coefficient: %w", e)
			}
			if addErr := acc.add(contribution.num, contribution.den); addErr != nil {
				return nil, nil, addErr
			}
			continue
		}

		coeff := lp.CoeffPoly
		arg := lp.ArgPoly

		if coeff == nil || arg == nil {
			continue
		}

		// For Rothstein-Trager log parts:
		// - CoeffPoly is s(z) whose roots are the residues
		// - ArgPoly is v(x,z) which may or may not contain z
		//
		// The log part represents: Σ_{α: s(α)=0} α * log(v(x,α))
		// Its derivative is: Σ_{α: s(α)=0} α * D(v(x,α)) / v(x,α)

		if coeff.Degree() > 0 {
			// CoeffPoly has positive degree - this is from Rothstein-Trager
			// Check if arg contains z
			zVar := findZVariable(arg)
			if zVar != "" {
				// A bare RootSum over a pole polynomial, sum_{q(alpha)=0} alpha log(s - alpha) (the lazy
				// form of a rational integral over K = Q(i)(params)), is the c(z) = z case of the pole-root
				// identity (Bronstein Theorem 2.7.1, equation (2.10)): its derivative is
				// D(s) (z q' mod q)(s) / q(s), with no inverse in K(x)[z]/(q). The trace below inverts the
				// argument modulo q over K(x), which ran for minutes with two parameters
				// (Ferratica-klwpd). Any failed hypothesis of the identity (q not squarefree,
				// coefficients not constant, argument not s - z) falls through to the trace.
				if coeff.Degree() >= 2 && coeff.Var == zVar {
					withZ := lp
					withZ.RootCoeffPoly = NewPolyOverFieldVar(zVar)
					if contribution, pErr := differentiatePoleRootLogPart(withZ, D, field); pErr == nil {
						if addErr := acc.add(contribution.num, contribution.den); addErr != nil {
							return nil, nil, addErr
						}
						continue
					}
					// An argument linear in the integration variable: the characteristic-polynomial
					// identity of verification_linear_arg.go, again without the inverse over K(x).
					if contribution, lErr := differentiateLinearArgLogPartByCharPoly(lp, zVar, field); lErr == nil {
						if addErr := acc.add(contribution.num, contribution.den); addErr != nil {
							return nil, nil, addErr
						}
						continue
					}
				}
				// Both CoeffPoly and ArgPoly involve z - need full substitution
				contribution, err := differentiateLogPartWithRootSubstitution(lp, D, zVar)
				if err != nil {
					// Return the error to surface it during debugging
					return nil, nil, fmt.Errorf("log part substitution failed: %w", err)
				}

				if addErr := acc.add(contribution.num, contribution.den); addErr != nil {
					return nil, nil, addErr
				}
				continue
			} else {
				// ArgPoly doesn't contain z - just need the root from CoeffPoly
				// For linear s(z) = az + b, root α = -b/a
				// Contribution: α * D(arg) / arg
				if coeff.Degree() == 1 {
					root, err := computeLinearRoot(coeff)
					if err == nil {
						dArg, err := D.DerivPolyOverField(arg)
						if err == nil {
							// Contribution: root * D(arg) / arg
							rootPoly := NewPolyOverFieldConst(root)
							termNum := rootPoly.Mul(dArg)
							termDen := arg
							if addErr := acc.add(termNum, termDen); addErr != nil {
								return nil, nil, addErr
							}
							continue
						}
					}
				}
				// Higher degree: the argument is free of z, so sum_{s(alpha)=0} alpha*log(v) =
				// (sum alpha)*log(v) and the contribution is (sum alpha)*D(v)/v, with sum alpha = -a_{d-1}/a_d
				// (the first power sum, as tryComputeDg2ForLogParts forms it for this shape). This used to
				// fall through to the constant-coefficient case below, which multiplied the residue
				// polynomial in z by D(v) in x as if it were a coefficient: a wrong value that failed
				// verification, and since Ferratica-suq03 a panic (incompatible variables z and x).
				sum, ok := sumOfRoots(coeff)
				if !ok {
					return nil, nil, fmt.Errorf("log part with a z-free argument: no first power sum for the residue polynomial of degree %d", coeff.Degree())
				}
				dArg, dErr := D.DerivPolyOverField(arg)
				if dErr != nil {
					return nil, nil, fmt.Errorf("D(log arg) failed: %w", dErr)
				}
				if addErr := acc.add(NewPolyOverFieldConst(sum).Mul(dArg), arg); addErr != nil {
					return nil, nil, addErr
				}
				continue
			}
		}

		// Regular case: constant coefficient or degree-0 CoeffPoly
		// D(c*log(v)) = c * D(v) / v
		dArg, err := D.DerivPolyOverField(arg)
		if err != nil {
			return nil, nil, fmt.Errorf("D(log arg) failed: %w", err)
		}

		// Contribution: coeff * D(arg) / arg
		termNum := coeff.Mul(dArg)
		termDen := arg

		if addErr := acc.add(termNum, termDen); addErr != nil {
			return nil, nil, addErr
		}
	}

	num, den = acc.result()
	return num, den, nil
}

// logDerivContribution holds the derivative contribution from a log part.
type logDerivContribution struct {
	num, den *PolyOverField
}

// differentiateLogPartWithRootSubstitution handles log parts with symbolic z.
// It substitutes the roots of CoeffPoly into ArgPoly before differentiating.
func differentiateLogPartWithRootSubstitution(lp LogPart, D *DiffOperator, zVar string) (*logDerivContribution, error) {
	coeff := lp.CoeffPoly
	arg := lp.ArgPoly
	deg := coeff.Degree()

	switch deg {
	case 1:
		// Linear: z + c has root α = -c/leadingCoeff
		// D(α * log(v(α))) = α * D(v(α)) / v(α)
		root, err := computeLinearRoot(coeff)
		if err != nil {
			return nil, fmt.Errorf("computeLinearRoot failed: %w", err)
		}

		// Substitute z = root in arg
		argSubst := substituteZInPolyOverField(arg, zVar, root)
		if argSubst == nil {
			return nil, fmt.Errorf("substitution of z in log argument is undefined")
		}

		// D(argSubst)
		dArg, err := D.DerivPolyOverField(argSubst)
		if err != nil {
			return nil, fmt.Errorf("D(substituted arg) failed: %w", err)
		}

		// Contribution: root * D(argSubst) / argSubst
		rootPoly := NewPolyOverFieldConst(root)
		termNum := rootPoly.Mul(dArg)
		termDen := argSubst

		return &logDerivContribution{num: termNum, den: termDen}, nil

	case 2:
		// Quadratic: compute Σ_{s(α)=0} α·D(v(x,α))/v(x,α) exactly without extracting roots.
		// See polynomial/verification_quadratic.go for details.
		return differentiateQuadraticLogPartByTrace(lp, D, zVar)

	default:
		// Degree >= 3: use general trace-based computation.
		return differentiateHighDegreeLogPartByTrace(lp, D, zVar)
	}
}

// computeLinearRoot computes the root of a linear polynomial az + b.
// Root = -b/a
func computeLinearRoot(p *PolyOverField) (*RationalFunc, error) {
	if p.Degree() != 1 {
		return nil, fmt.Errorf("not a linear polynomial")
	}

	// Leading coefficient (coefficient of z)
	lc := p.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, fmt.Errorf("zero leading coefficient")
	}

	// Constant term
	cc := p.Const
	if cc == nil {
		// Root is 0 (polynomial is just az)
		return rationalZero, nil
	}

	// Root = -cc / lc
	negCC := cc.Neg()
	root := negCC.Div(lc)

	return root, nil
}

// findZVariable looks for a variable named "z" (or "z1", "z2", etc.) in the polynomial.
// Returns the variable name if found, empty string otherwise.
func findZVariable(p *PolyOverField) string {
	if p == nil {
		return ""
	}

	// Check the polynomial's main variable
	if p.Var != "" && isZVariable(p.Var) {
		return p.Var
	}

	// Check coefficients (they are RationalFunc which may contain z)
	if p.Const != nil {
		if zVar := findZInRationalFunc(p.Const); zVar != "" {
			return zVar
		}
	}

	for t := p.Head; t != nil; t = t.Next {
		if zVar := findZInRationalFunc(t.Coeff); zVar != "" {
			return zVar
		}
	}

	return ""
}

// isZVariable checks if a variable name looks like a Rothstein-Trager z variable.
func isZVariable(v string) bool {
	if v == "" {
		return false
	}
	if v == "z" {
		return true
	}
	// Also match z1, z2, etc.
	if len(v) >= 2 && v[0] == 'z' && v[1] >= '0' && v[1] <= '9' {
		return true
	}
	return false
}

// findZInRationalFunc looks for a z variable in a RationalFunc.
func findZInRationalFunc(r *RationalFunc) string {
	if r == nil {
		return ""
	}
	if zVar := findZInPolyMV(r.Num); zVar != "" {
		return zVar
	}
	return findZInPolyMV(r.Den)
}

// findZInPolyMV looks for a z variable in a PolyMV.
func findZInPolyMV(p *PolyMV) string {
	if p == nil {
		return ""
	}
	if isZVariable(p.Var) {
		return p.Var
	}
	// Recursively check coefficients
	for t := p.Head; t != nil; t = t.Next {
		if zVar := findZInPolyMV(t.Coeff); zVar != "" {
			return zVar
		}
	}
	return ""
}

// substituteZInPolyOverField replaces z with a RationalFunc value in a PolyOverField.
func substituteZInPolyOverField(p *PolyOverField, zVar string, value *RationalFunc) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	// If p's main variable is z, evaluate it at z = value
	if p.Var == zVar {
		return evaluatePolyOverFieldAtZ(p, value)
	}

	// Otherwise, substitute z in the coefficients
	result := &PolyOverField{
		Var:   p.Var,
		Head:  nil,
		Const: NewRationalZero(),
	}

	// Substitute in constant term
	if p.Const != nil {
		substConst := substituteZInRationalFunc(p.Const, zVar, value)
		if substConst == nil {
			return nil
		}
		result = result.Add(NewPolyOverFieldConst(substConst))
	}

	// Substitute in each term's coefficient
	for t := p.Head; t != nil; t = t.Next {
		substCoeff := substituteZInRationalFunc(t.Coeff, zVar, value)
		if substCoeff == nil {
			return nil
		}
		term := NewPolyOverFieldMonomial(p.Var, substCoeff, t.Exp)
		result = result.Add(term)
	}

	return result
}

// evaluatePolyOverFieldAtZ evaluates a polynomial in z at z = value.
// Returns the result as a PolyOverField (which may be constant).
func evaluatePolyOverFieldAtZ(p *PolyOverField, value *RationalFunc) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	// p = a_n * z^n + ... + a_1 * z + a_0
	// Evaluate using Horner's method
	result := rationalZero

	// Build coefficient map from terms
	coeffs := make(map[int]*RationalFunc)
	maxExp := 0
	for t := p.Head; t != nil; t = t.Next {
		coeffs[t.Exp] = t.Coeff
		if t.Exp > maxExp {
			maxExp = t.Exp
		}
	}

	// Evaluate using Horner's method in descending order
	for exp := maxExp; exp >= 1; exp-- {
		coeff := coeffs[exp]
		if coeff == nil {
			coeff = rationalZero
		}
		// result = result * value + coeff
		result = result.Mul(value).Add(coeff)
	}

	// Add constant term
	if p.Const != nil {
		result = result.Add(p.Const)
	}

	return NewPolyOverFieldConst(result)
}

// substituteZInRationalFunc replaces z with value in a RationalFunc.
func substituteZInRationalFunc(r *RationalFunc, zVar string, value *RationalFunc) *RationalFunc {
	if r == nil {
		return rationalZero
	}

	// Substitute in numerator and denominator
	numResult := substituteZInPolyMV(r.Num, zVar, value)
	denResult := substituteZInPolyMV(r.Den, zVar, value)
	if numResult == nil || denResult == nil || denResult.IsZero() {
		return nil
	}

	// numResult and denResult are RationalFunc
	// The result is numResult / denResult
	return numResult.Div(denResult)
}

// substituteZInPolyMV replaces z with value in a PolyMV.
// Returns the result as a RationalFunc.
func substituteZInPolyMV(p *PolyMV, zVar string, value *RationalFunc) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}

	// If this polynomial's variable is z, evaluate at z = value
	if p.Var == zVar {
		return evaluatePolyMVAtZ(p, value)
	}

	// If this polynomial doesn't involve z at all, just wrap it
	if !polyMVContainsZ(p, zVar) {
		return NewRationalFunc(p, polyOne)
	}

	// Otherwise, z is in the coefficients - we need to evaluate coefficient terms at z = value
	// and build a new polynomial with the substituted coefficients
	//
	// For example: -2*z*x - z + 1 with x as main var
	// = x * (-2*z) + (-z + 1)
	// At z = -1: = x * 2 + (1 + 1) = 2x + 2
	// At z = 1: = x * (-2) + (-1 + 1) = -2x

	// Build result as RationalFunc
	result := rationalZero

	// Process each term: coeff * x^exp
	// The coefficient is a PolyMV (possibly containing z)
	// We substitute z in the coefficient and multiply by x^exp
	mainVar := p.Var

	for t := p.Head; t != nil; t = t.Next {
		// Substitute z in the coefficient
		coeffSubst := substituteZInPolyMV(t.Coeff, zVar, value)
		if coeffSubst == nil {
			return nil
		}

		// Multiply by x^exp: create x^exp as RationalFunc
		if t.Exp > 0 {
			xPoly := NewPolyVar(mainVar)
			for i := 1; i < t.Exp; i++ {
				xPoly = xPoly.Mul(NewPolyVar(mainVar))
			}
			xRF := NewRationalFunc(xPoly, polyOne)
			termResult := coeffSubst.Mul(xRF)
			result = result.Add(termResult)
		} else {
			result = result.Add(coeffSubst)
		}
	}

	// Add constant term
	if p.Const != nil {
		constRF := NewRationalConst(p.Const)
		result = result.Add(constRF)
	}

	return result
}

// evaluatePolyMVAtZ evaluates a PolyMV in z at z = value using Horner's method.
func evaluatePolyMVAtZ(p *PolyMV, value *RationalFunc) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}

	// Build coefficient map from terms (including Exp=0)
	coeffs := make(map[int]*PolyMV)
	maxExp := 0
	for t := p.Head; t != nil; t = t.Next {
		coeffs[t.Exp] = t.Coeff
		if t.Exp > maxExp {
			maxExp = t.Exp
		}
	}

	// Horner's method: p(z) = a_n*z^n + ... + a_1*z + a_0
	// Rewritten as: ((a_n*z + a_{n-1})*z + ... + a_1)*z + a_0
	//
	// Start with result = a_n (highest degree coefficient)
	// Then for each degree k from n-1 down to 0:
	//   result = result * z + a_k

	// Get starting coefficient (highest degree)
	var result *RationalFunc
	if maxExp == 0 {
		// Polynomial is a constant
		if coeff0 := coeffs[0]; coeff0 != nil {
			return NewRationalFunc(coeff0, polyOne)
		}
		if p.Const != nil {
			return NewRationalConst(p.Const)
		}
		return rationalZero
	}

	highCoeff := coeffs[maxExp]
	if highCoeff == nil || highCoeff.IsZero() {
		result = rationalZero
	} else {
		result = NewRationalFunc(highCoeff, polyOne)
	}

	// Apply Horner's method for remaining terms
	for exp := maxExp - 1; exp >= 1; exp-- {
		coeff := coeffs[exp]
		result = result.Mul(value)
		if coeff != nil && !coeff.IsZero() {
			coeffRF := NewRationalFunc(coeff, polyOne)
			result = result.Add(coeffRF)
		}
	}

	// Final step: multiply by value and add constant term
	result = result.Mul(value)

	// Add constant term from Exp=0 term in the list (if present)
	if exp0Coeff, ok := coeffs[0]; ok && !exp0Coeff.IsZero() {
		coeffRF := NewRationalFunc(exp0Coeff, polyOne)
		result = result.Add(coeffRF)
	}

	// Also add p.Const if present (for polynomials that store constant separately)
	if p.Const != nil {
		constRF := NewRationalConst(p.Const)
		result = result.Add(constRF)
	}

	return result
}

// polyMVContainsZ checks if a PolyMV contains the variable z.
func polyMVContainsZ(p *PolyMV, zVar string) bool {
	return findZInPolyMV(p) == zVar
}

// differentiateRealLogParts computes D(Σ cᵢ log(vᵢ)) = Σ cᵢ D(vᵢ)/vᵢ for RealLogTerm parts.
//
// The arguments are rational functions of SEVERAL variables (the base variable x and constants or
// generators such as y1 inside the coefficients), so the sum is formed in the multivariate
// RationalFunc, as differentiateArctanParts does, and returned as a constant PolyOverField. It used
// to convert the numerator and denominator of each argument to PolyOverField on their own main
// variables, whose main variable is whichever of x and y1 the PolyMV order puts first, and then
// multiplied them: fractions in x and in y1 were identified by PolyOverField.Mul, which relabelled y1
// as x and produced a wrong product (Ferratica-suq03).
func differentiateRealLogParts(parts []*RealLogTerm, D *DiffOperator) (num, den *PolyOverField, err error) {
	if len(parts) == 0 {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}

	total := rationalZero
	for _, rl := range parts {
		if rl == nil || rl.Arg == nil {
			continue
		}
		if rl.Arg.IsZero() {
			return nil, nil, fmt.Errorf("real log argument is zero during verification")
		}
		// D(c * log(v)) = c * D(v) / v
		dArg := D.DerivRationalFunc(rl.Arg)
		if dArg == nil {
			return nil, nil, fmt.Errorf("D(real log argument) failed during verification")
		}
		total = total.Add(rl.Coeff.Mul(dArg).Div(rl.Arg).Simplify()).Simplify()
	}

	if total == nil || total.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}
	return NewPolyOverFieldConst(total), NewPolyOverFieldConst(rationalOne), nil
}

// differentiateArctanParts computes D(Σ cᵢ arctan(vᵢ)) = Σ cᵢ D(vᵢ)/(1+vᵢ²)
func differentiateArctanParts(parts []*RealLogTerm, D *DiffOperator) (num, den *PolyOverField, err error) {
	if len(parts) == 0 {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}

	total := rationalZero

	for _, at := range parts {
		if at == nil || at.Arg == nil || !at.IsArctan {
			continue
		}

		// D(c * arctan(v)) = c * D(v) / (1 + v²)
		coeff := at.Coeff
		arg := at.Arg

		dArg := D.DerivRationalFunc(arg)
		if dArg == nil {
			continue
		}

		denom := rationalOne.Add(arg.Mul(arg)).Simplify()
		if denom == nil || denom.IsZero() {
			return nil, nil, fmt.Errorf("arctan denominator vanished during verification")
		}
		contrib := coeff.Mul(dArg).Div(denom).Simplify()
		total = total.Add(contrib).Simplify()
	}

	if total == nil || total.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}
	return NewPolyOverFieldConst(total), NewPolyOverFieldConst(rationalOne), nil
}

// addRationalFunctions computes (a/b) + (c/d) = (a*d + b*c) / (b*d)
func addRationalFunctions(aNum, aDen, bNum, bDen *PolyOverField) (resNum, resDen *PolyOverField) {
	aNum = normalizePolyOverFieldInput(aNum)
	aDen = normalizePolyOverFieldInput(aDen)
	bNum = normalizePolyOverFieldInput(bNum)
	bDen = normalizePolyOverFieldInput(bDen)

	// (a/b) + (c/d) = (a*d + b*c) / (b*d)
	resNum = aNum.Mul(bDen).Add(aDen.Mul(bNum))
	resDen = aDen.Mul(bDen)

	return resNum, resDen
}

// convertPolyMVToPolyOverFieldDirect is defined in integrate.go

// IntegrateWithVerification integrates and verifies the result.
// If verification fails, returns an error describing the failure.
func IntegrateWithVerification(
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	opts *VerificationOptions,
	tracers ...Tracer,
) (*IntegrationResult, error) {
	// Perform integration
	result, err := Integrate(fNum, fDen, field, tracers...)
	if err != nil {
		return nil, err
	}

	// Verify the result
	vNum, vDen, vField := verificationInputsFor(result, fNum, fDen, field)
	verification := VerifyIntegrationResult(result, vNum, vDen, vField, opts)
	// Advisory: a skipped verification (SkipNonElementary / SkipAlgebraic) passes here, as it always
	// has; only a failing record is an error. This API returns no verified/unverified label.
	if !verification.AcceptsUncertified() {
		return result, fmt.Errorf("verification failed: %w\nDetails: %s", verification.Error, verification.Details)
	}

	return result, nil
}

// IntegrateStringWithVerification is like IntegrateString but verifies the result.
func IntegrateStringWithVerification(expr string, variable string, opts *VerificationOptions, tracers ...Tracer) (string, error) {
	outcome, err := IntegrateExpr(expr, variable, &IntegrateOptions{
		AllowSplit:          true,
		AllowHeuristics:     true,
		Verify:              true,
		VerificationOptions: opts,
		DisplayMode:         AlgebraicLogDisplayExplicit,
	}, tracers...)
	if err != nil {
		return "", err
	}
	if outcome == nil {
		return "", fmt.Errorf("integration returned no outcome")
	}
	if outcome.Status == IntegrationStatusSuccess {
		if outcome.Certificate == nil || outcome.Certificate.Verification == nil {
			return "", fmt.Errorf("verification unavailable for successful integration outcome")
		}
		// A pending-review record (Ferratica-6mvdk) is Valid and not skipped, so it passes here
		// exactly as before the label split: coverage is unchanged. The answer is NOT verified, though;
		// a caller that needs that distinction reads Certificate.Verified or Semantics from IntegrateExpr.
		if !outcome.Certificate.Verification.AcceptsUnskipped() {
			return "", fmt.Errorf("verification failed or was skipped: %s", outcome.Certificate.Verification.Details)
		}
	}
	// The same public text as IntegrateString (Codex review of PR #235): "Non-elementary integral" only
	// for a proved verdict, UndecidedIntegralText for a decline.
	return publicIntegrationText(outcome), nil
}

// nonElementaryIntegralSentinel is the exact text the integration producers emit for a proved
// non-elementary result. VerifyByDifferentiation skips exactly this string by equality.
const nonElementaryIntegralSentinel = "Non-elementary integral"

// VerifyByDifferentiation is a string-based verification function.
// It parses the integral, differentiates it, and compares to the original integrand.
// Returns a VerificationResult with details about whether D(integral) = integrand.
//
// The result carries a typed verdict (verification_verdict.go, Ferratica-m3xp8); callers ask
// it Certifies, AcceptsUnskipped, AcceptsUncertified or Refuted rather than reading Valid.
func VerifyByDifferentiation(integrand, integral, variable string) *VerificationResult {
	// Handle edge cases
	if integrand == "" || integral == "" {
		return newInconclusive(fmt.Errorf("empty integrand or integral"), "cannot verify empty expressions")
	}

	// Skip verification for special outputs: the exact sentinel the producers emit, and only that.
	// The acceptance set is deliberately NOT widened to isNonElementaryOutputString: that recogniser
	// also matches any text CONTAINING the sentinel words ("x + Non-elementary integral") and the
	// undecided text (UndecidedIntegralText), which this function used to send through normal
	// verification (an unparsable or non-matching candidate is Inconclusive, never a Skipped pass)
	// (Ferratica-m3xp8).
	if integral == nonElementaryIntegralSentinel {
		return newSkipped("skipped: non-elementary result")
	}

	// Parse both sides once, up front: the unsupported-syntax decision below is made on the AST
	// (function names, node kinds), not on substrings of the text. A parse failure is acted on after
	// the two guards that never needed a parse (complexity, AppellF1), exactly as before.
	parsedIntegral, integralErrs := parser.Parse(integral)
	parsedIntegrand, integrandErrs := parser.Parse(integrand)
	if verificationSideUnsupported(integral, parsedIntegral, len(integralErrs) > 0) ||
		verificationSideUnsupported(integrand, parsedIntegrand, len(integrandErrs) > 0) {
		return newSkipped("skipped: unsupported verification syntax")
	}
	if containsUnsupportedVerificationComplexity(integrand, variable) || containsUnsupportedVerificationComplexity(integral, variable) {
		if len(integrandErrs) == 0 && len(integralErrs) == 0 &&
			!verificationHasCubicRootExpansion(integrand) && !verificationHasCubicRootExpansion(integral) &&
			verifyMixedLogRadical(parsedIntegrand, parsedIntegral, variable) {
			return newVerified("Verified exactly by differentiating the printed primitive and reducing in the radical field over logarithmic generators.")
		}
		return newSkipped(verificationComplexitySkipDetails)
	}
	// Appell F1 answers (Ferratica-swnq): the symbolic differential-field verifier has no F1
	// extension, and only a branch-aware evaluation can see a wrong principal-branch prefactor, so
	// decide them by complex AD (complex_ad_verifier.go). Every other answer is unaffected.
	if len(integralErrs) == 0 && parsedIntegral != nil && astHasCall(parsedIntegral, "AppellF1") {
		return verifyHypergeometricAnswerByComplexAD(integrand, integral, variable)
	}

	// 1. The integral must have parsed
	if len(integralErrs) > 0 {
		return newInconclusive(
			fmt.Errorf("failed to parse integral: %v", integralErrs[0].Message),
			"integral expression could not be parsed for verification")
	}

	// 2. The integrand must have parsed too; both are needed early to discover symbolic parameters
	// shared by both sides before constructing the verification field.
	if len(integrandErrs) > 0 {
		return newInconclusive(
			fmt.Errorf("failed to parse integrand: %v", integrandErrs[0].Message),
			"integrand could not be parsed for comparison")
	}

	// Function-algebra components (Ferratica-c3q0): when the integrand's and answer's
	// square roots are jointly Kummer-DEPENDENT (e.g. the integrand's own sqrt(x+100)*sqrt(x+99)
	// and the answer's merged sqrt(x^2+199*x+9900)), the ring they live in is not a field but a
	// direct product of components (Schultz §7 Lemma 7.4), and normalizeForVerification's
	// branch-blind merge below would silently certify only one of them. Handle that case first,
	// from the raw ASTs, before any of that merging happens.
	if compVer, handled := verifyAcrossRadicalComponents(integrand, integral, parsedIntegrand, parsedIntegral, variable); handled {
		return compVer
	}

	// Fresnel derivative theorem: a genuine check. The candidate is a (scaled) FresnelS/FresnelC of
	// sqrt(2/pi)*u, whose derivative is read off the DEFINITION (d/dz FresnelS(z) = sin(pi z^2/2), DLMF
	// 7.2.7-7.2.8, so d/du FresnelS(sqrt(2/pi) u) = sqrt(2/pi) sin(u^2) u') and compared with the integrand
	// by exact zero-testing in the field tower. It does not run any route of this package.
	if theoremVer := verifyFresnelByTheorem(parsedIntegrand, parsedIntegral, variable); theoremVer != nil {
		return theoremVer
	}
	// Whittaker definitional rewrite (DLMF 13.14.2 and 13.14.3): the verdict of the rewritten form.
	if defVer := verifySlaterWhittakerByDefinition(parsedIntegrand, parsedIntegral, variable); defVer != nil {
		return defVer
	}

	// Route-recomputation hooks (Ferratica-m3xp8). These re-run the package's OWN route for
	// the integrand and compare formatted text, so they are circular: they certify any bug in that
	// route. They used to short-circuit here and report "verified". Now the candidate is verified by
	// real differentiation FIRST (the exact path below); the recomputation is only the fallback when
	// that is inconclusive or skipped, and it is labelled VerdictRouteRecomputation: Valid, so the
	// answer ships exactly as before (coverage unchanged), but never Certifies(). A real refutation
	// is not overridden by it.
	//
	// CLAUDE.md section 7 override, documented: keeping the recomputation as a shipping fallback is
	// the user's "3-valued, keep coverage" decision for this family (Ferratica-6mvdk), not the
	// correct end state. It is INCOMPLETE in that an answer carried only by a recomputation is still
	// unchecked; it is labelled so (Verified=false, elementary_pending_review). The correct version
	// retires each hook once the exact path decides its family. Measured on the existing suites (the
	// verification, pending-review, erf, SSC, Phase4, IntegrateString, Chebyshev, Slater/Whittaker/
	// Tricomi, special-function, chain-rule, hyperbolic, nested-radical and edge-case families): 524
	// hook matches, 186 distinct integrand/answer pairs, and real differentiation returned Verified
	// for every one (0 route recomputations, 0 refutations, 0 inconclusive), so no answer in those
	// suites relied on the fallback. The one exception ever seen was a route bug the hook had been
	// hiding: the Slater monomial 1F1 route printed x^(1/2)/1/2 for exp(x)/sqrt(x), a factor 4 off,
	// and its text-comparison "theorem" verifier certified it (fixed in
	// tryIntegrateMonomialExpPowerHypergeometric1F1).
	//
	// COST of exact-first, measured with stack samples on this process (not pprof, which misattributes
	// on macOS): the hook matched in ~3 ms, real differentiation takes ~0.1 s for x*sqrt(x+sqrt(x)),
	// ~0.45 s for sqrt(x)*arctan(x) and ~0.4 s for 1/sqrt(x^2+sqrt(x^4+1)). For the first two 96% of it
	// is computing and normalizing D(candidate) in the tower (42% DerivRationalFunc, 27%
	// rebuildNormalizedVerificationRF, 27% the two Simplify calls; the final zero test is under 1%);
	// for the quartic nested radical 92% is verifyByStandaloneDifferentiationFallback. All of it is
	// PolyMVGCD inside RationalFunc arithmetic (one GCD per Add), the known cost of the tower, so there
	// is no cheap exact shortcut here: skipping the rebuild step saves ~40% for sqrt(x)*arctan(x) and
	// nothing for the other two, and it is the step that keeps the algebraic-tower reductions bounded.
	recomputed := verifyByRouteRecomputation(parsedIntegrand, parsedIntegral, variable)
	exact := verifyByDifferentiationExact(integrand, integral, variable, parsedIntegrand, parsedIntegral)
	exact = demoteReciprocalRadicandCertificate(exact, parsedIntegrand, parsedIntegral)
	exact = auditPrincipalBranchCertificate(exact, integrand, integral, variable, parsedIntegrand, parsedIntegral)
	return combineRouteRecomputation(exact, recomputed)
}

// combineRouteRecomputation decides between the result of real differentiation (exact) and a matching
// route-recomputation hook (recomputed, nil when no hook matched). Real differentiation wins whenever
// it decided: a Verified record is the answer, and a Refuted record is never overridden by the
// recomputation (the whole point: a bug in the route reproduces itself in the recomputation). Only
// when real differentiation was Inconclusive or Skipped does the recomputation stand, labelled
// VerdictRouteRecomputation, which ships the answer exactly as before (Valid) but does not Certify().
func combineRouteRecomputation(exact, recomputed *VerificationResult) *VerificationResult {
	if recomputed == nil {
		return exact
	}
	if k := exact.Kind(); k == VerdictVerified || k == VerdictRefuted {
		return exact
	}
	out := *recomputed
	out.Details += "; real differentiation was " + exact.Kind().String() + " (" + strings.TrimSpace(exact.Details) + ")"
	return &out
}

// routeRecomputationVerifiers are the verifier hooks that rebuild the candidate with the package's own
// route (tryIntegrateChainRule, tryIntegrateLogTimesDerivative, ...) and compare normalized formatted
// text with the candidate. They are listed in the order VerifyByDifferentiation always tried them.
// Each returns a record whose verdict is VerdictRouteRecomputation, or nil when the candidate is not
// that route's text. The bead names six of them (chain rule, log times derivative, shifted sin ratio,
// trig even power, LCM radical base, sqrt-arctan IBP); the Chebyshev elementary, Chebyshev rational
// exponent, hyperbolic odd-power and nested-radical hooks have the identical shape and are
// labelled the same way. So do the four hypergeometric verifiers that were documented as
// derivative-theorem checks ("matched Chebyshev differential binomial 2F1 theorem", "verified by
// Slater 1F1 / Tricomi U / Whittaker theorem") but only compared the candidate with the text of
// their own route: Chebyshev 2F1 (verifyChebyshevHypergeometricByTheorem, DLMF 15.5.1), Slater 1F1
// (DLMF 13.3.15), Slater Tricomi U (DLMF 13.3.22) and the text-matching half of the Whittaker
// verifier (DLMF 13.14.2, 13.14.3). The Fresnel verifier is NOT among them: it reads the derivative
// off the definition and zero-tests it in the field, which is a check. The other half of the
// Whittaker verifier, the definitional rewrite, is a real check of the rewritten form
// (verifySlaterWhittakerByDefinition) and runs before this list.
//
// It is a function, not a package variable: the hooks reach VerifyByDifferentiation through the
// routes they recompute, and a package-level slice would be an initialization cycle.
func routeRecomputationVerifiers() []func(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	return []func(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult{
		verifyChebyshevHypergeometricByTheorem,
		verifySlaterHypergeometric1F1ByTheorem,
		verifySlaterHypergeometricUByTheorem,
		verifySlaterWhittakerByTheorem,
		verifyChebyshevElementaryByTheorem,
		verifyChebyshevRationalExponentReductionByTheorem,
		verifyShiftedSinRatioByTheorem,
		verifyChainRuleByTheorem,
		verifyTrigEvenPowerReductionByTheorem,
		verifyLogTimesDerivativeByTheorem,
		verifyLCMRadicalBaseVarByTheorem,
		verifySqrtArctanIBPByTheorem,
		verifyHyperbolicElementarySpecialsByTheorem,
		verifyNestedRadicalK52BByTheorem,
	}
}

// verificationComplexitySkipDetails is the Details of the skip containsUnsupportedVerificationComplexity
// produces. acceptExactSqrtQuadraticVerification accepts exactly this skip, so both name this constant.
const verificationComplexitySkipDetails = "skipped: explicit algebraic root expansion is too costly for string verification"

// routeRecomputationRecord is the record of a hook whose normalized text equals the text the package's
// own route produced. route names that route, theorem is the identity the route cites. The record is
// Valid (the answer ships) and never Certifies(): it recomputes the route, it does not differentiate the
// candidate.
func routeRecomputationRecord(route, theorem string) *VerificationResult {
	return newRouteRecomputation("route recomputation, not a check of the antiderivative: the candidate is the text of " + route +
		" in this package, which cites " + theorem + " (Ferratica-m3xp8)")
}

// verifyByRouteRecomputation returns the first route-recomputation record that matches, or nil.
func verifyByRouteRecomputation(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	for _, hook := range routeRecomputationVerifiers() {
		if ver := hook(parsedIntegrand, parsedIntegral, variable); ver != nil {
			return ver
		}
	}
	return nil
}

// verifyByDifferentiationExact is the real-differentiation path of VerifyByDifferentiation: the
// candidate is differentiated and the difference to the integrand is decided in a differential field
// tower (with the standalone-differentiation and numeric fallbacks). parsedIntegrand and
// parsedIntegral are the already-parsed, un-normalized sides.
func verifyByDifferentiationExact(integrand, integral, variable string, parsedIntegrand, parsedIntegral ast.Expr) *VerificationResult {
	// Gauss 2F1 answers no theorem verifier above recognized (e.g. the branch-correct a < 0 prefactor
	// a^floor(p)*(a+b*x^n)^phi/(1+(b/a)*x^n)^phi of Ferratica-5bsf, which is not a constant times
	// a monomial times a 2F1): the symbolic verifier has no 2F1 extension, so certify by branch-aware
	// complex AD. Only a CERTIFICATE is returned; a refuted or skipped check falls through to the
	// remaining paths exactly as before, so no previously valid verdict can change.
	// Kummer M(a,a+1,w) answers (Ferratica-x6img): the exact derivative rule of
	// kummer_m_exact_verifier.go; only a certificate is returned, anything else falls through.
	if astHasCall(parsedIntegral, "Hypergeometric1F1") {
		if kv := verifyKummerMByDerivativeRule(integrand, integral, parsedIntegrand, parsedIntegral, variable); kv.Certifies() {
			return kv
		}
	}
	if astHasCall(parsedIntegral, "Hypergeometric2F1") {
		if hv := verifyHypergeometricAnswerByComplexAD(integrand, integral, variable); hv.Certifies() {
			return hv
		}
	}
	if tooLarge, shape := verificationASTFieldBuildTooLarge(parsedIntegral, variable); tooLarge {
		return verificationStructuralUnknown(shape)
	}
	if tooLarge, shape := verificationASTFieldBuildTooLarge(parsedIntegrand, variable); tooLarge {
		return verificationStructuralUnknown(shape)
	}

	parsedIntegral = normalizeForVerification(parsedIntegral, variable)
	parsedIntegrand = normalizeForVerification(parsedIntegrand, variable)

	// 3. Build rational representation in a shared field. Include symbolic
	// parameters appearing in either side (D(param)=0) so verification supports
	// constant-parameter special functions like GammaInc(a,x).
	paramSet := make(map[string]bool)
	for _, param := range extractSymbolicParams(parsedIntegral, variable) {
		paramSet[param] = true
	}
	for _, param := range extractSymbolicParams(parsedIntegrand, variable) {
		paramSet[param] = true
	}
	params := make([]string, 0, len(paramSet))
	for param := range paramSet {
		params = append(params, param)
	}

	builder := NewFieldBuilderWithParams(variable, params)
	builder.NormalizePiToPiHalf = true
	// Verification renders nothing, so it can afford the representation that keeps
	// e^a * e^b = e^(a+b) decidable. Without it exp(2), exp(4) and exp(-1) are three unrelated
	// constants and a shifted-Ei sum whose correctness rests on e^4 * (e^-1)^2 = e^2 is rejected
	// even though it is right (Ferratica-oey3).
	builder.CanonicalizeExpConstants = true
	// The exponentials of both sides are written over their primitive generators together, as
	// BuildNormalized writes an integrand's (exp_primitive_generator.go; exp(a+b) = exp(a)*exp(b), exact
	// on every branch). Built as written, exp(2*x) before exp(x/2) is an error, exp(x/2) being algebraic
	// over it, so whether an answer was checked hung on the order of its terms: the answer to
	// exp((x+1)/2)*sinh(x) over exp(1/2)*exp(x/2) was left unchecked (Ferratica-ouwe9).
	if joint, ok := builder.rewriteExpToPrimitiveGenerator(ast.NewAdd(parsedIntegral, parsedIntegrand)).(*ast.BinaryExpr); ok && joint.Op == ast.BinaryAdd {
		parsedIntegral, parsedIntegrand = joint.Left, joint.Right
	}
	builder.promoteNestedNumericRadicals(parsedIntegral, parsedIntegrand)
	intRF, err := builder.Build(parsedIntegral)
	if err != nil {
		if fallback := verifyByStandaloneDifferentiationFallback(integrand, integral, variable); fallback.Certifies() {
			return fallback
		}
		return numericRescueOrKeep(integrand, integral, variable, newInconclusive(
			fmt.Errorf("unsupported integral for verification: %w", err),
			"integral contains unsupported expressions for verification"))
	}
	intRF = builder.simplifyDependentRadicals(intRF)
	builder.Field.SyncDerivationFromExtensions()

	// 4. Differentiate the integral
	D := builder.Field.DerivOp
	derivRF := D.DerivRationalFunc(intRF)
	if derivRF == nil {
		return newInconclusive(fmt.Errorf("failed to differentiate integral"), "differentiation of integral failed")
	}
	derivRF = derivRF.Simplify()
	if normalizedDeriv, ok := rebuildNormalizedVerificationRF(builder, derivRF, variable); ok && normalizedDeriv != nil {
		derivRF = normalizedDeriv.Simplify()
	}

	// 5. Build rational representation of integrand using the same builder
	integrandRF, err := builder.Build(parsedIntegrand)
	if err != nil {
		if fallback := verifyByStandaloneDifferentiationFallback(integrand, integral, variable); fallback.Certifies() {
			return fallback
		}
		return numericRescueOrKeep(integrand, integral, variable, newInconclusive(
			fmt.Errorf("unsupported integrand for verification: %w", err),
			"integrand contains unsupported expressions for verification"))
	}
	integrandRF = builder.simplifyDependentRadicals(integrandRF).Simplify()
	builder.Field.SyncDerivationFromExtensions()

	if shouldSkipVerificationForField(builder.Field) {
		// The symbolic field reduction for dependent trig towers (e.g. tan(x),tan(2x),tan(3x) from a
		// Weierstrass substitution of sin(x)sin(2x)sin(3x)) is unreliable here — CertifyZeroInField
		// even reports a CORRECT primitive's D(integral)−integrand as nonzero. Historically this path
		// returned skip-as-valid, which let WRONG product-to-sum answers through unflagged
		// (Ferratica-fvtm). Trig is entire (no branch cuts), so a real-axis finite difference
		// is a reliable oracle: confirm on a unanimous match, REFUTE on a unanimous mismatch, and only
		// fall back to skip-as-valid when numerics are inconclusive (poles / unevaluable points).
		if verified, refuted := numericTrigDifferenceVerify(parsedIntegrand, parsedIntegral, variable); verified {
			// A pass at ten fixed real abscissae is a SAMPLE, not a certificate: an error below the 1e-4
			// relative tolerance, or one that vanishes at all ten points, passes it
			// (Ferratica-x3lna). It ships, labelled pending review.
			return newNumericallyConsistent("numerically consistent by real-axis finite difference (not a certificate): D(integral) matches the integrand at the sampled points; dependent trig reduction not symbolically reducible")
		} else if refuted {
			return newRefuted(nil, "rejected by real-axis numeric finite difference: D(integral) does not match the integrand")
		}
		// A real skip: this branch used to build {Valid: true} with only the Details text "skipped:",
		// so a caller that read .Skipped directly (special_functions_phase3_ei_direct.go,
		// string_support_derivative.go) missed it (Ferratica-m3xp8).
		return newSkipped("skipped: verification requires dependent trig reduction")
	}

	// 6. Compare: D(integral) should equal integrand.
	//
	// Important: For algebraic towers, we must reduce modulo minimal polynomials
	// before simplification/equality checks. Doing a full Simplify() first can be
	// extremely expensive (and can time out tests) without providing useful work.
	// RationalFunc.Sub simplifies internally, so we reduce BOTH operands modulo the
	// minimal polynomials first — over an algebraic tower (e.g. sqrt(1-x^2)) the
	// unreduced derivative of the integral has unbounded degree in the algebraic
	// generator and that internal Simplify blows up super-polynomially (the
	// int(x*arctan(x)/sqrt(1-x^2)) hang). CertifyZeroInField then certifies zero.
	// Source: Trager Ch.1 — work in the quotient field K(x)(...)/(minimal polys).
	if fieldHasAlgebraicExtension(builder.Field) {
		if r, err := ReduceRationalFuncModuloField(derivRF, builder.Field); err == nil && r != nil {
			derivRF = r
		}
		if r, err := ReduceRationalFuncModuloField(integrandRF, builder.Field); err == nil && r != nil {
			integrandRF = r
		}
	}
	diff := derivRF.Sub(integrandRF)
	cert := CertifyZeroInField(diff, builder.Field)
	if cert.Status == ZeroInFieldZero {
		return newVerified("✓ verified: D(integral) = integrand")
	}
	if cert.Status == ZeroInFieldUnknown {
		return numericRescueOrKeep(integrand, integral, variable, newInconclusive(
			fmt.Errorf("D(integral) equivalence is unknown: %s", cert.Reason),
			"verification inconclusive: zero equivalence could not be certified in the field tower"))
	}
	if fallback := verifyByStandaloneDifferentiationFallback(integrand, integral, variable); fallback.Certifies() {
		return fallback
	}

	// Not equal - provide details. A symbolic non-zero is INCONCLUSIVE, not refuted: the reduction
	// has documented false negatives (numericRescueOrKeep below, Ferratica-eln7); only the
	// numeric oracle can turn it into a decisive refutation.
	return numericRescueOrKeep(integrand, integral, variable, newInconclusive(
		fmt.Errorf("D(integral) ≠ integrand"),
		"verification failed: difference is non-zero"))
}

// numericRescueOrKeep consults the real-axis numeric derivative oracle before returning a
// symbolic NON-verification. The symbolic field reduction produces FALSE NEGATIVES on
// mathematically CORRECT answers whose form it cannot reduce — a rationally scaled arcsin
// (arcsin(x/2) for 1/sqrt(4-x^2), or arcsin(2x/sqrt(8)) for 1/sqrt(2-x^2), where
// sqrt(1-x^2/k) and sqrt(k-x^2)/sqrt(k) do not reconcile), log(abs(...)) ("unsupported
// function abs"), and arccos of a sqrt-rational. Callers that treat !Valid as a rejection
// therefore discard correct primitives (Ferratica-eln7).
//
// Soundness contract, matching the dependent-trig block above: the numeric check may only
// CONFIRM (unanimous agreement on smooth, well-defined samples) or REFUTE (a decisive
// smooth disagreement). When it abstains — too few evaluable points, poles, branch cuts —
// the ORIGINAL symbolic verdict stands. A wrong answer is therefore never upgraded to
// "verified" by an inconclusive sample, which is the skip-as-valid regression that let
// wrong product-to-sum answers through in Ferratica-fvtm.
//
// A CONFIRMATION IS A SAMPLE, NOT A CERTIFICATE (Ferratica-x3lna). The sampler draws x in
// (-2, 2) at a relative tolerance of 1e-4, so "1" against "x+exp(100*(x-3))" (derivative 101 at
// x = 3) and against "x+x/10^12" both agree. The pass is VerdictNumericallyConsistent: Valid, so the
// answer ships exactly as before, but never Certifies() and labelled pending review; a decisive
// disagreement is still a refutation.
func numericRescueOrKeep(integrand, integral, variable string, symbolic *VerificationResult) *VerificationResult {
	// Only an INCONCLUSIVE symbolic verdict is rescued: a verified, skipped or already refuted record
	// stands as it is.
	if symbolic == nil || symbolic.Kind() != VerdictInconclusive {
		return symbolic
	}
	params := numericRescueFreeParams(integrand, integral, variable)
	switch verifyAntiderivativeNumericVerdict(integrand, integral, variable, params) {
	case numericDerivativePass:
		return newNumericallyConsistent("numerically consistent by real-axis finite difference (not a certificate): the sampled derivative matches the integrand; symbolic reduction incomplete: " + symbolic.Details)
	case numericDerivativeFail:
		return newRefuted(
			fmt.Errorf("D(integral) ≠ integrand (numeric finite difference)"),
			"rejected by real-axis numeric finite difference: D(integral) does not match the integrand")
	}
	return symbolic
}

// numericRescueFreeParams collects the free (non-variable) symbols of the integrand and
// integral so the numeric oracle can bind them; without this a parametric form has unbound
// symbols, every sample fails to evaluate, and the rescue always abstains.
func numericRescueFreeParams(integrand, integral, variable string) []string {
	seen := map[string]bool{}
	var out []string
	for _, src := range []string{integrand, integral} {
		parsed, errs := parser.Parse(src)
		if len(errs) > 0 || parsed == nil {
			continue
		}
		for _, p := range collectFreeParams(parsed, variable) {
			if !seen[p] {
				seen[p] = true
				out = append(out, p)
			}
		}
	}
	sort.Strings(out)
	return out
}

// numericTrigDifferenceVerify checks d/dx(integral) ≈ integrand at several real abscissae by a
// centered finite difference (Ferratica-fvtm). It is used only for dependent-trig towers
// whose symbolic field reduction is unreliable. Trig functions are entire (no branch cuts), so the
// real-axis FD is trustworthy; sample points avoid the obvious tan/sec poles near (k+½)π. It is
// conclusive only on a unanimous verdict over ≥ 4 evaluable points: verified = all match,
// refuted = all mismatch; otherwise both false (inconclusive → caller keeps skip-as-valid).
func numericTrigDifferenceVerify(parsedIntegrand, parsedIntegral ast.Expr, variable string) (verified, refuted bool) {
	if parsedIntegrand == nil || parsedIntegral == nil || variable == "" {
		return false, false
	}
	const h = 1e-6
	samples := []float64{0.3, 0.7, 1.1, 1.9, 2.3, -0.4, -1.2, 0.55, 2.9, -2.1}
	match, mismatch := 0, 0
	for _, x0 := range samples {
		fp, ep := evalNumericExprFloat64(parsedIntegral, map[string]float64{variable: x0 + h})
		fm, em := evalNumericExprFloat64(parsedIntegral, map[string]float64{variable: x0 - h})
		g, eg := evalNumericExprFloat64(parsedIntegrand, map[string]float64{variable: x0})
		if ep != nil || em != nil || eg != nil {
			continue
		}
		d := (fp - fm) / (2 * h)
		if math.IsNaN(d) || math.IsInf(d, 0) || math.IsNaN(g) || math.IsInf(g, 0) {
			continue
		}
		if math.Abs(d-g) <= 1e-4*(1+math.Abs(g)) {
			match++
		} else {
			mismatch++
		}
	}
	verified = match >= 4 && mismatch == 0
	refuted = mismatch >= 4 && match == 0
	return verified, refuted
}

func verifyByStandaloneDifferentiationFallback(integrand, integral, variable string) *VerificationResult {
	if astVer := verifyByStandaloneDerivativeASTFallback(integrand, integral, variable); astVer.Certifies() {
		return astVer
	}
	if termVer := verifyByTermwiseStandaloneDifferentiationFallback(integrand, integral, variable); termVer.Certifies() {
		return termVer
	}
	deriv, err := DifferentiateString(integral, variable)
	if err != nil || strings.TrimSpace(deriv) == "" {
		return nil
	}
	// Structural size cap (Ferratica-ee1r): SimplifyString on a huge
	// derivative-difference quotient is itself the unbounded pass (its rational GCD
	// cost grows super-polynomially with the expression), and this fallback is
	// advisory — declining ships the answer unverified rather than grinding minutes
	// for a maybe-verdict. Same doctrine as the parametric-log-derivative cap.
	if len(deriv) > verificationZeroTextMaxLen {
		return nil
	}
	if fieldVer := verifyStandaloneDerivativeMatchesIntegrand(deriv, integrand, variable); fieldVer.Certifies() {
		return fieldVer
	}
	diffExpr := "((" + deriv + ")-(" + integrand + "))"
	simplified, err := SimplifyString(diffExpr, variable)
	if err != nil {
		return nil
	}
	if verificationTextIsZero(simplified, variable) {
		return newVerified("✓ verified by standalone symbolic differentiation and simplification")
	}
	return nil
}

func verifyByTermwiseStandaloneDifferentiationFallback(integrand, integral, variable string) *VerificationResult {
	parsedIntegral, err := parseStandaloneExpr(integral)
	if err != nil || parsedIntegral == nil {
		return nil
	}
	parsedIntegral = normalizeStandaloneExpr(parsedIntegral, variable)
	terms := collectStandaloneAdditiveTerms(parsedIntegral)
	if len(terms) <= 1 {
		return nil
	}

	derivParts := make([]string, 0, len(terms))
	for _, term := range terms {
		termText := strings.TrimSpace(formatExpr(term))
		if termText == "" {
			return nil
		}
		deriv, err := DifferentiateString(termText, variable)
		if err != nil || strings.TrimSpace(deriv) == "" {
			return nil
		}
		derivParts = append(derivParts, "("+strings.TrimSpace(deriv)+")")
	}
	derivSum := strings.Join(derivParts, "+")
	ver := verifyStandaloneDerivativeMatchesIntegrand(derivSum, integrand, variable)
	if !ver.Certifies() {
		return nil
	}
	ver.Details = "✓ verified by termwise standalone differentiation and exact field comparison"
	return ver
}

func collectStandaloneAdditiveTerms(expr ast.Expr) []ast.Expr {
	var terms []ast.Expr
	collectStandaloneAdditiveTermsSigned(expr, 1, &terms)
	return terms
}

func collectStandaloneAdditiveTermsSigned(expr ast.Expr, sign int, terms *[]ast.Expr) {
	if expr == nil {
		return
	}
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		if n == nil {
			return
		}
		switch n.Op {
		case ast.BinaryAdd:
			collectStandaloneAdditiveTermsSigned(n.Left, sign, terms)
			collectStandaloneAdditiveTermsSigned(n.Right, sign, terms)
			return
		case ast.BinarySub:
			collectStandaloneAdditiveTermsSigned(n.Left, sign, terms)
			collectStandaloneAdditiveTermsSigned(n.Right, -sign, terms)
			return
		}
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			collectStandaloneAdditiveTermsSigned(n.Expr, -sign, terms)
			return
		}
	}
	term := cloneExprAST(expr)
	if sign < 0 {
		term = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
	}
	*terms = append(*terms, term)
}

func verifyByStandaloneDerivativeASTFallback(integrand, integral, variable string) *VerificationResult {
	parsedIntegral, err := parseStandaloneExpr(integral)
	if err != nil || parsedIntegral == nil {
		return nil
	}
	parsedIntegral = normalizeStandaloneExpr(parsedIntegral, variable)
	if tooLarge, _ := verificationASTFieldBuildTooLarge(parsedIntegral, variable); tooLarge {
		return nil
	}
	derivAST, err := differentiateStandaloneRealAST(parsedIntegral, variable)
	if err != nil || derivAST == nil {
		return nil
	}
	derivAST = normalizeStandaloneExpr(rewriteNeutralElements(derivAST), variable)
	derivAST = normalizeStandaloneExpr(simplifyKnownConstantCallsAST(derivAST), variable)

	parsedIntegrand, err := parseStandaloneExpr(integrand)
	if err != nil || parsedIntegrand == nil {
		return nil
	}
	ver := verifyDerivativeASTMatchesIntegrand(derivAST, parsedIntegrand, variable)
	if !ver.Certifies() {
		return nil
	}
	ver.Details = "✓ verified by standalone AST differentiation and exact field comparison"
	return ver
}

func verifyStandaloneDerivativeMatchesIntegrand(deriv, integrand, variable string) *VerificationResult {
	deriv = strings.TrimSpace(deriv)
	integrand = strings.TrimSpace(integrand)
	if deriv == "" || integrand == "" {
		return nil
	}

	parsedDeriv, errs := parser.Parse(deriv)
	if len(errs) > 0 || parsedDeriv == nil {
		return nil
	}
	parsedIntegrand, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsedIntegrand == nil {
		return nil
	}
	ver := verifyDerivativeASTMatchesIntegrand(parsedDeriv, parsedIntegrand, variable)
	if !ver.Certifies() {
		return nil
	}
	ver.Details = "✓ verified by standalone differentiation and exact field comparison"
	return ver
}

// verificationFieldBuildMaxNodes bounds the exact field construction below: building
// the tower for a derivative AST beyond this size spends unbounded time in dense
// multivariate arithmetic (FieldBuilder.Build → RationalFunc ops), while the
// comparison is advisory — a decline ships the answer unverified rather than wrong
// (Ferratica-ee1r; the sign-carrier skip in verifyHeuristicAfterExactCore
// catches one spelling family, this cap bounds the general case).
const verificationFieldBuildMaxNodes = 4000

// verificationFieldBuildWorkMax bounds the coefficient-field work which AST node count alone
// cannot see. A compact public primitive may reuse a degree-d radical inside many logarithmic or
// inverse-trigonometric calls. FieldBuilder must then run one primitive-dependency reduction per
// call over a d-dimensional algebraic coefficient field; dense conversion can grow far faster
// than the source AST (Ferratica-uhz5: 385 nodes, degree 4, seven primitive calls consumed
// multiple GiB without terminating). The score is structural and saturating; no wall clock or
// machine-dependent measurement participates in production behavior.
const verificationFieldBuildWorkMax = 10000

type verificationFieldBuildShape struct {
	Nodes           int
	AlgebraicDegree int
	PrimitiveCalls  int
	Work            int
}

func verificationStructuralUnknown(shape verificationFieldBuildShape) *VerificationResult {
	// A skip (Valid for backwards compatibility; the verdict is authoritative): verification was not
	// attempted, and it remains unknown.
	return newSkipped(fmt.Sprintf(
		"skipped: advisory exact field verification exceeds structural work cap (nodes=%d, algebraic_degree=%d, primitive_calls=%d, work=%d); verification remains unknown",
		shape.Nodes, shape.AlgebraicDegree, shape.PrimitiveCalls, shape.Work))
}

func verificationASTFieldBuildTooLarge(expr ast.Expr, variable string) (bool, verificationFieldBuildShape) {
	shape := verificationFieldBuildShape{Nodes: astNodeCount(expr), AlgebraicDegree: 1}
	degrees := make(map[string]int)
	// DISTINCT primitive calls: the builder caches a call by its argument, so a repeated asec(x) is one
	// generator and one dependency reduction (asec(x)^4/x^5's answer repeats asec(x) six times and was
	// refused the exact check its component needs; Ferratica-egnyy).
	calls := make(map[string]bool)
	collectVerificationFieldBuildShape(expr, variable, degrees, calls)
	shape.PrimitiveCalls = len(calls)
	for _, degree := range degrees {
		shape.AlgebraicDegree = verificationSaturatingMul(shape.AlgebraicDegree, degree, verificationFieldBuildWorkMax+1)
	}
	shape.Work = verificationSaturatingMul(shape.Nodes, shape.AlgebraicDegree, verificationFieldBuildWorkMax+1)
	shape.Work = verificationSaturatingMul(shape.Work, shape.PrimitiveCalls+1, verificationFieldBuildWorkMax+1)
	return shape.AlgebraicDegree > 1 && shape.Work > verificationFieldBuildWorkMax, shape
}

func collectVerificationFieldBuildShape(expr ast.Expr, variable string, degrees map[string]int, primitiveCalls map[string]bool) {
	if expr == nil {
		return
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		collectVerificationFieldBuildShape(n.Expr, variable, degrees, primitiveCalls)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
			if p, q, ok := extractRationalLiteralExponent(n.Right); ok && q > 1 && p%q != 0 {
				verificationRecordRadicalDegree(degrees, formatExpr(n.Left), q)
			}
		}
		collectVerificationFieldBuildShape(n.Left, variable, degrees, primitiveCalls)
		collectVerificationFieldBuildShape(n.Right, variable, degrees, primitiveCalls)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			switch name {
			case "sqrt":
				verificationRecordRadicalDegree(degrees, formatExpr(n.Args[0]), 2)
			case "cbrt":
				verificationRecordRadicalDegree(degrees, formatExpr(n.Args[0]), 3)
			case "log", "ln", "arctan", "atan", "arcsin", "asin", "arccos", "acos",
				"arcsec", "asec", "arccsc", "acsc", "arccot", "acot", "arctanh", "atanh", "arccoth", "acoth", "asech", "arcsech", "acsch", "arccsch",
				"arccosh", "acosh", "arcsinh", "asinh":
				primitiveCalls[name+"("+strings.TrimSpace(formatExpr(n.Args[0]))+")"] = true
			}
		}
		for _, arg := range n.Args {
			collectVerificationFieldBuildShape(arg, variable, degrees, primitiveCalls)
		}
	}
}

func verificationRecordRadicalDegree(degrees map[string]int, key string, degree int) {
	if degree <= 1 || key == "" {
		return
	}
	if old := degrees[key]; old > 1 {
		g := gcdInt(old, degree)
		degree = old / g * degree
	}
	degrees[key] = degree
}

func verificationSaturatingMul(a, b, cap int) int {
	if a <= 0 || b <= 0 {
		return 0
	}
	if a > cap/b {
		return cap
	}
	return a * b
}

func verifyDerivativeASTMatchesIntegrand(parsedDeriv, parsedIntegrand ast.Expr, variable string) *VerificationResult {
	if parsedDeriv == nil || parsedIntegrand == nil {
		return nil
	}
	if astNodeCount(parsedDeriv) > verificationFieldBuildMaxNodes ||
		astNodeCount(parsedIntegrand) > verificationFieldBuildMaxNodes {
		return nil
	}
	parsedDeriv = normalizeForVerification(parsedDeriv, variable)
	parsedIntegrand = normalizeForVerification(parsedIntegrand, variable)

	paramSet := make(map[string]bool)
	for _, param := range extractSymbolicParams(parsedDeriv, variable) {
		paramSet[param] = true
	}
	for _, param := range extractSymbolicParams(parsedIntegrand, variable) {
		paramSet[param] = true
	}
	params := make([]string, 0, len(paramSet))
	for param := range paramSet {
		params = append(params, param)
	}

	builder := NewFieldBuilderWithParams(variable, params)
	builder.NormalizePiToPiHalf = true
	// Verification renders nothing, so it can afford the representation that keeps
	// e^a * e^b = e^(a+b) decidable. Without it exp(2), exp(4) and exp(-1) are three unrelated
	// constants and a shifted-Ei sum whose correctness rests on e^4 * (e^-1)^2 = e^2 is rejected
	// even though it is right (Ferratica-oey3).
	builder.CanonicalizeExpConstants = true
	builder.promoteNestedNumericRadicals(parsedDeriv, parsedIntegrand)
	derivRF, err := builder.Build(parsedDeriv)
	if err != nil || derivRF == nil {
		return nil
	}
	derivRF = builder.simplifyDependentRadicals(derivRF).Simplify()
	integrandRF, err := builder.Build(parsedIntegrand)
	if err != nil || integrandRF == nil {
		return nil
	}
	integrandRF = builder.simplifyDependentRadicals(integrandRF).Simplify()

	diff := derivRF.Sub(integrandRF).Simplify()
	if normalizedDiff, ok := rebuildNormalizedVerificationRF(builder, diff, variable); ok && normalizedDiff != nil {
		diff = normalizedDiff.Simplify()
	}
	if CertifyZeroInField(diff, builder.Field).Status != ZeroInFieldZero {
		return nil
	}
	return newVerified("✓ verified by exact field comparison")
}

// verificationZeroTextMaxLen bounds the exact in-field zero certification below: a
// difference string SimplifyString could not collapse below this size sends the field
// build into unbounded dense multivariate GCD work (Ferratica-ee1r: the
// 506-char Euler-chart primitive for −2cot²x/(1+5tan²x)^(3/2) left a 177KB simplified
// difference whose zero-check ground for minutes). Verification here is ADVISORY —
// declining it ships the answer unverified rather than wrong — so a structural size
// cap (never a wall clock) is the correct guard.
const verificationZeroTextMaxLen = 20000

func verificationTextIsZero(expr, variable string) bool {
	trimmed := strings.TrimSpace(expr)
	if trimmed == "" {
		return false
	}
	if trimmed == "0" || trimmed == "(0)" {
		return true
	}
	if len(trimmed) > verificationZeroTextMaxLen {
		return false
	}
	parsed, errs := parser.Parse(trimmed)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	parsed = normalizeForVerification(parsed, variable)
	builder := NewFieldBuilder(variable)
	rf, err := builder.Build(parsed)
	if err != nil || rf == nil {
		return false
	}
	return CertifyZeroInField(rf, builder.Field).Status == ZeroInFieldZero
}

func verifyLogTimesDerivativeByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	expected, ok := tryIntegrateLogTimesDerivative(parsedIntegrand, variable)
	if !ok || strings.TrimSpace(expected) == "" {
		return nil
	}

	expectedAST, errs := parser.Parse(expected)
	if len(errs) > 0 || expectedAST == nil {
		return nil
	}

	normalizedExpected := normalizeForVerification(expectedAST, variable)
	normalizedActual := normalizeForVerification(parsedIntegral, variable)
	if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
		return nil
	}

	return routeRecomputationRecord("the log-times-derivative route", "∫log(g(x))*g'(x) dx = g(x)*log(g(x)) - g(x)")
}

func verifyShiftedSinRatioByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	expected, ok := tryIntegrateShiftedSinRatioDirect(parsedIntegrand, "", variable)
	if !ok || strings.TrimSpace(expected) == "" {
		return nil
	}

	expectedAST, errs := parser.Parse(expected)
	if len(errs) > 0 || expectedAST == nil {
		return nil
	}

	normalizedExpected := normalizeForVerification(expectedAST, variable)
	normalizedActual := normalizeForVerification(parsedIntegral, variable)
	if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
		return nil
	}

	return routeRecomputationRecord("the shifted sin-ratio route", "sin(B-δ)/sin(B) = cos(δ) - sin(δ)cot(B) and its exact logarithmic primitive")
}

func verifyChainRuleByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	expected, ok := tryIntegrateChainRule(parsedIntegrand, variable)
	if !ok || strings.TrimSpace(expected) == "" {
		return nil
	}

	expectedAST, errs := parser.Parse(expected)
	if len(errs) > 0 || expectedAST == nil {
		return nil
	}

	normalizedExpected := normalizeForVerification(expectedAST, variable)
	normalizedActual := normalizeForVerification(parsedIntegral, variable)
	if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
		return nil
	}

	return routeRecomputationRecord("the chain-rule route", "∫f(g(x))g'(x) dx = F(g(x))")
}

func verifyTrigEvenPowerReductionByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	expected, ok := tryIntegrateTrigEvenPowerReduction(parsedIntegrand, variable)
	if !ok || strings.TrimSpace(expected) == "" {
		return nil
	}

	expectedAST, errs := parser.Parse(expected)
	if len(errs) > 0 || expectedAST == nil {
		return nil
	}

	normalizedExpected := normalizeForVerification(expectedAST, variable)
	normalizedActual := normalizeForVerification(parsedIntegral, variable)
	if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
		return nil
	}

	return routeRecomputationRecord("the even-power trig reduction route", "the reduction recurrences for even powers of sin, cos and tan")
}

func verifyLCMRadicalBaseVarByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}
	if !supportsLCMRadicalBaseVarTheoremIntegral(parsedIntegral) {
		return nil
	}

	expected, ok := tryIntegrateLCMRadicalBaseVar(parsedIntegrand, variable)
	if !ok || strings.TrimSpace(expected) == "" {
		return nil
	}

	expectedAST, errs := parser.Parse(expected)
	if len(errs) > 0 || expectedAST == nil {
		return nil
	}

	normalizedExpected := normalizeForVerification(expectedAST, variable)
	normalizedActual := normalizeForVerification(parsedIntegral, variable)
	if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
		return nil
	}

	return routeRecomputationRecord("the LCM radical-base route", "the x=u^n radical-base substitution reducing the integrand to a rational function in the auxiliary variable")
}

func supportsLCMRadicalBaseVarTheoremIntegral(expr ast.Expr) bool {
	switch e := expr.(type) {
	case nil:
		return false
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return true
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		return supportsLCMRadicalBaseVarTheoremIntegral(e.Expr)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		return supportsLCMRadicalBaseVarTheoremIntegral(e.Left) &&
			supportsLCMRadicalBaseVarTheoremIntegral(e.Right)
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		switch name {
		case "log", "ln", "arctan", "atan", "sqrt", "cbrt":
		default:
			return false
		}
		for _, arg := range e.Args {
			if !supportsLCMRadicalBaseVarTheoremIntegral(arg) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func verifyChebyshevElementaryByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	in, ok := matchChebyshevBinomialIntegrand(parsedIntegrand, variable)
	if !ok || in == nil {
		return nil
	}

	one := big.NewRat(1, 1)
	s := new(big.Rat).Quo(new(big.Rat).Add(in.m, one), in.n)
	sInt, sIntVal := ratAsInt64IfInteger(s)
	if !sInt || sIntVal != 1 {
		return nil
	}
	if in.p == nil || in.p.Denom() == nil || !in.p.Denom().IsInt64() || !in.p.Num().IsInt64() {
		return nil
	}
	q := in.p.Denom().Int64()
	r := in.p.Num().Int64()
	expected, ok := integrateChebyshevCase2UnitExponent(in, q, r, variable)
	if !ok || strings.TrimSpace(expected) == "" {
		return nil
	}

	expectedAST, errs := parser.Parse(expected)
	if len(errs) > 0 || expectedAST == nil {
		return nil
	}

	normalizedExpected := normalizeForVerification(expectedAST, variable)
	normalizedActual := normalizeForVerification(parsedIntegral, variable)
	if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
		return nil
	}

	return routeRecomputationRecord("the Chebyshev (m+1)/n = 1 route", "Chebyshev's theorem in the (m+1)/n = 1 elementary branch (a single affine-power chain rule)")
}

func normalizeChebyshevTheoremExpr(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return nil
	}
	s := formatExpr(expr)
	s = strings.ReplaceAll(s, "asinh(", "arcsinh(")
	s = strings.ReplaceAll(s, "arsinh(", "arcsinh(")
	s = expandInverseHyperbolicToLog(s)
	parsed, errs := parser.Parse(s)
	if len(errs) == 0 && parsed != nil {
		expr = parsed
	}
	return normalizeForVerification(expr, variable)
}

func verifyChebyshevRationalExponentReductionByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	in, ok := matchChebyshevBinomialIntegrand(parsedIntegrand, variable)
	if !ok || in == nil {
		return nil
	}

	expected, ok := buildChebyshevRationalExponentReductionAntiderivative(parsedIntegrand, in, variable)
	if !ok || strings.TrimSpace(expected) == "" {
		return nil
	}

	expectedAST, errs := parser.Parse(expected)
	if len(errs) > 0 || expectedAST == nil {
		return nil
	}

	normalizedExpected := normalizeChebyshevTheoremExpr(expectedAST, variable)
	normalizedActual := normalizeChebyshevTheoremExpr(parsedIntegral, variable)
	if normalizedExpected == nil || normalizedActual == nil {
		return nil
	}
	if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
		return nil
	}

	return routeRecomputationRecord("the Chebyshev rational-exponent route", "the x = u^l Chebyshev reduction clearing rational exponents")
}

func verifySqrtArctanIBPByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	expected, ok := tryIntegrateSqrtVarTimesArctanVar(parsedIntegrand, variable)
	if !ok || strings.TrimSpace(expected) == "" {
		return nil
	}

	expectedAST, errs := parser.Parse(expected)
	if len(errs) > 0 || expectedAST == nil {
		return nil
	}

	normalizedExpected := normalizeForVerification(expectedAST, variable)
	normalizedActual := normalizeForVerification(parsedIntegral, variable)
	if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
		return nil
	}

	return routeRecomputationRecord("the sqrt-times-arctan route", "integration by parts with x=t^2 and the quartic identity for ∫dt/(1+t^4)")
}

func verifyHyperbolicElementarySpecialsByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	builders := []func(ast.Expr, string) (string, bool){
		tryIntegrateHyperbolicOddPowerProduct,
		tryIntegrateReciprocalCoshEvenPower,
	}
	for _, buildExpected := range builders {
		expected, ok := buildExpected(parsedIntegrand, variable)
		if !ok || strings.TrimSpace(expected) == "" {
			continue
		}
		expectedAST, errs := parser.Parse(expected)
		if len(errs) > 0 || expectedAST == nil {
			continue
		}
		normalizedExpected := normalizeForVerification(expectedAST, variable)
		normalizedActual := normalizeForVerification(parsedIntegral, variable)
		if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
			continue
		}
		return routeRecomputationRecord("the odd-power hyperbolic route", "the odd-power hyperbolic substitutions u=cosh(ax+b), u=sinh(ax+b), or u=tanh(ax+b)")
	}
	return nil
}

func verifyNestedRadicalK52BByTheorem(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult {
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}

	builders := []func(ast.Expr, string) (string, bool){
		tryIntegrateChainInvSqrtOnePlusSqrt,
		tryIntegrateInvSqrtVarPlusSqrtVar,
		tryIntegrateMonomialOverSqrtVarPlusSqrtVar,
		tryIntegratePolynomialOverSqrtVarPlusSqrtVar,
		tryIntegrateMonomialTimesSqrtVarPlusSqrtVar,
		tryIntegrateInvSqrtVarSquaredPlusSqrtQuarticPlusOne,
	}
	for _, buildExpected := range builders {
		expected, ok := buildExpected(parsedIntegrand, variable)
		if !ok || strings.TrimSpace(expected) == "" {
			continue
		}
		expectedAST, errs := parser.Parse(expected)
		if len(errs) > 0 || expectedAST == nil {
			continue
		}
		normalizedExpected := normalizeForVerification(expectedAST, variable)
		normalizedActual := normalizeForVerification(parsedIntegral, variable)
		if strings.TrimSpace(formatExpr(normalizedExpected)) != strings.TrimSpace(formatExpr(normalizedActual)) {
			continue
		}
		return routeRecomputationRecord("the nested-radical route", "the nested-radical substitution family used before algebraic residue reduction")
	}
	return nil
}

// normalizeForVerification applies the same high-value AST normalizations used by the integrator.
// This keeps verification aligned with the integration pipeline (e.g. trig∘inverse-trig simplifications).
//
// It does NOT apply rewriteSqrtReciprocal: the same rewrite on both sides makes them wrong the
// same way, so sqrt(cot(x)) and an answer in sqrt(tan(x)), which differentiates to -sqrt(cot(x))
// wherever tan(x) < 0, compared equal (Ferratica-jr29g). For the same reason it splits
// sqrt(p/q) only for a positive numeric q (rewriteSqrtRationalArgumentBranchSafe): the unguarded
// sqrt(1/x) -> sqrt(1)/sqrt(x) is off by the sign -1 on x < 0 (Corless-Jeffrey p.32, Aslaksen test
// 3), and applied to both sides it certified 2*sqrt(x) as an antiderivative of sqrt(1/x)
// (Ferratica-k0co7).
func normalizeForVerification(expr ast.Expr, variable string) ast.Expr {
	expr = rewriteSqrtRationalArgumentBranchSafe(expr)
	expr = rewriteSqrtProductForVar(expr, variable)
	expr = rewriteSqrtQuotientForVar(expr, variable)
	expr = rewriteCbrtCallsToPowers(expr)
	expr = rewriteNestedRationalPowers(expr)
	// (1/2)*log((1+u)/(1-u)) is not rewritten to arctanh(u) (rewriteInverseHyperbolicLogForms): the
	// two differ by i*pi for real u > 1, and with the rewrite x*((1/2)*log((1+x)/(1-x))) + ... was
	// certified as an antiderivative of arctanh(x), whose conjugate it differentiates to there
	// (Ferratica-ry8rt).
	expr = rewriteTrigInverseTrigCompositions(expr)
	expr = simplifyPythagoreanIdentityAST(expr, variable)
	expr = rewriteCommonNegatedQuotientsForVerification(expr)
	expr = rewriteExpLogCompositions(expr)
	expr = rewritePositiveIntegerLogPowersForVerification(expr, variable)
	expr = rewriteLi2VerificationLogQuotients(expr)
	expr = rewritePhase13ClausenLogForms(expr, variable)
	expr = rewriteNeutralElements(expr)
	expr = rewriteHyperbolicCallsToExponential(expr)
	expr = rewriteSameBaseRationalPowerProducts(expr)
	expr = rewriteHyperbolicLogComposition(expr)
	expr = rewriteChebyshevHypergeometric2F1ToIncompleteBeta(expr, variable)
	expr = rewriteNonRationalPowersToExpLog(expr, variable)
	return expr
}

func rewriteCbrtCallsToPowers(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteCbrtCallsToPowers(arg)
		}
		if e.Callee != nil && strings.EqualFold(e.Callee.Name, "cbrt") && len(args) == 1 {
			return ast.NewPower(args[0], ast.NewNumberLiteral(big.NewRat(1, 3)))
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteCbrtCallsToPowers(e.Left),
			Right: rewriteCbrtCallsToPowers(e.Right),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteCbrtCallsToPowers(e.Expr)}
	default:
		return expr
	}
}

func peelOverallNegationForVerification(expr ast.Expr) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e != nil && e.Op == ast.UnaryMinus {
			return e.Expr, true
		}
	case *ast.NumberLiteral:
		if e != nil && e.Value != nil && e.Value.Sign() < 0 {
			return ast.NewNumberLiteral(new(big.Rat).Neg(e.Value)), true
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryAdd:
			left, leftNeg := peelOverallNegationForVerification(e.Left)
			right, rightNeg := peelOverallNegationForVerification(e.Right)
			if leftNeg && rightNeg {
				return ast.NewAdd(left, right), true
			}
		case ast.BinarySub:
			left, leftNeg := peelOverallNegationForVerification(e.Left)
			right, rightNeg := peelOverallNegationForVerification(e.Right)
			switch {
			case leftNeg && rightNeg:
				return ast.NewSub(left, right), true
			case leftNeg && !rightNeg:
				return ast.NewAdd(left, e.Right), true
			}
		case ast.BinaryMul:
			left, leftNeg := peelOverallNegationForVerification(e.Left)
			right, rightNeg := peelOverallNegationForVerification(e.Right)
			if leftNeg != rightNeg {
				if leftNeg {
					return ast.NewMul(left, e.Right), true
				}
				return ast.NewMul(e.Left, right), true
			}
			if leftNeg && rightNeg {
				return expr, false
			}
		}
	}
	return nil, false
}

func rewriteCommonNegatedQuotientsForVerification(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteCommonNegatedQuotientsForVerification(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := rewriteCommonNegatedQuotientsForVerification(e.Left)
		right := rewriteCommonNegatedQuotientsForVerification(e.Right)
		if e.Op == ast.BinaryDiv {
			if leftInner, leftNeg := peelOverallNegationForVerification(left); leftNeg {
				if rightInner, rightNeg := peelOverallNegationForVerification(right); rightNeg {
					return rewriteCommonNegatedQuotientsForVerification(ast.NewDiv(leftInner, rightInner))
				}
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteCommonNegatedQuotientsForVerification(arg)
		}
		return ast.NewCall(e.Callee.Name, args...)
	default:
		return expr
	}
}

func rewriteLi2VerificationLogQuotients(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteLi2VerificationLogQuotients(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteLi2VerificationLogQuotients(e.Left),
			Right: rewriteLi2VerificationLogQuotients(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteLi2VerificationLogQuotients(arg)
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		if len(args) == 1 && (name == "log" || name == "ln") {
			if div, ok := args[0].(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv {
				if _, ok := extractLi2CandidateArg(div.Left); ok {
					if _, ok := extractLi2CandidateArg(div.Right); ok {
						return ast.NewSub(ast.NewLog(div.Left), ast.NewLog(div.Right))
					}
				}
			}
		}
		return ast.NewCall(e.Callee.Name, args...)
	default:
		return expr
	}
}

func rewritePositiveIntegerLogPowersForVerification(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewritePositiveIntegerLogPowersForVerification(e.Expr, variable)}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewritePositiveIntegerLogPowersForVerification(e.Left, variable),
			Right: rewritePositiveIntegerLogPowersForVerification(e.Right, variable),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewritePositiveIntegerLogPowersForVerification(arg, variable)
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		if len(args) == 1 && (name == "log" || name == "ln") {
			if pow, ok := args[0].(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow && isSymbolNamed(pow.Left, variable) {
				if n, ok := integerLiteralValue(pow.Right); ok && n > 1 {
					return ast.NewMul(ast.NewNumberLiteral(big.NewRat(int64(n), 1)), ast.NewLog(pow.Left))
				}
			}
		}
		return ast.NewCall(e.Callee.Name, args...)
	default:
		return expr
	}
}

// Repeated copies of a radical over a logarithmic field can trip the
// display-length guard even when the underlying extension is small.
// Differentiate first, then treat remaining logs and inverse tangents
// as indeterminates shared across the two expressions. This proves an
// identity without combining distinct principal logarithms or building
// a tower for the outer primitives. A failure supplies no verdict.
func verifyMixedLogRadical(f, a ast.Expr, variable string) (verified bool) {
	if f == nil || a == nil || !astHasCall(f, "log") ||
		!resultHasTranscendentalOverHighDegreeRadical(a, variable) ||
		!astCallsWithin(f, "log", "ln", "sqrt", "cbrt") ||
		!astCallsWithin(a, "log", "ln", "sqrt", "cbrt", "arctan", "atan") ||
		astNodeCount(f) > preExactCertMaxNodes || astNodeCount(a) > preExactCertMaxNodes ||
		len(radicalTransportParams(variable, f, a)) != 0 {
		return false
	}
	defer func() {
		if recover() != nil {
			verified = false
		}
	}()
	for _, side := range []ast.Expr{f, a} {
		if large, _ := verificationASTFieldBuildTooLarge(side, variable); large {
			return false
		}
	}
	d, ok := signCarrierDerivative(a, variable)
	if !ok {
		return false
	}
	op := newSignCarrierOpaque()
	left := op.abstract(rewriteCbrtCallsToPowers(d))
	right := op.abstract(rewriteCbrtCallsToPowers(f))
	params := op.params()
	for _, p := range params {
		if strings.EqualFold(p, variable) {
			return false
		}
	}
	b := NewFieldBuilderWithParams(variable, params)
	b.SetBranchSafeRadicals(true)
	l, err := b.Build(left)
	if err != nil || l == nil {
		return false
	}
	r, err := b.Build(right)
	if err != nil || r == nil {
		return false
	}
	for _, ext := range b.Field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic {
			return false
		}
	}
	if !builderSquareRootsKummerIndependentWith(b.Field, variable, params, false, nil) {
		return false
	}
	return CertifyZeroInField(l.Sub(r), b.Field).Status == ZeroInFieldZero
}

// verificationHasCubicRootExpansion reports the first pattern of containsUnsupportedVerificationComplexity
// on its own: an explicit exact-root cubic expansion (>= 2 cbrt(, sqrt(-3), >= 2 log(). Ferratica-x6img
// keeps it as the one guard the gate-mode radical-transport certificate still honours.
func verificationHasCubicRootExpansion(expr string) bool {
	expr = strings.TrimSpace(expr)
	return len(expr) >= 180 &&
		strings.Count(expr, "cbrt(") >= 2 &&
		strings.Contains(expr, "sqrt(-3)") &&
		strings.Count(expr, "log(") >= 2
}

// containsUnsupportedVerificationComplexity reports whether the expression text is a display form the
// string verifier cannot afford to rebuild. variable is the integration variable: the last guard
// counts powers of THAT variable (it used to count the literal "x^", the wrong variable in every
// integration in t, u, z, ...; Ferratica-m3xp8).
func containsUnsupportedVerificationComplexity(expr, variable string) bool {
	expr = strings.TrimSpace(expr)
	if len(expr) < 180 {
		return false
	}
	// Explicit cubic root expansions from exact-root display mode are mathematically
	// valid, but the string verifier currently pays a prohibitive cost rebuilding
	// and simplifying their algebraic towers. Treat these as unsupported for the
	// lightweight verifier rather than hanging on them.
	if verificationHasCubicRootExpansion(expr) {
		return true
	}
	if strings.Count(expr, "^(1/2)") >= 2 &&
		strings.Contains(expr, "arctan(") &&
		strings.Contains(expr, "log(") {
		return true
	}
	if strings.Count(expr, "arctan(") >= 2 &&
		strings.Contains(expr, "log(") &&
		strings.Contains(expr, "sqrt(3)") {
		return true
	}
	if strings.Contains(expr, "log(") &&
		(strings.Contains(expr, "sqrt(") || strings.Contains(expr, "^(1/2)")) &&
		verificationVariablePowerCount(expr, variable) >= 5 {
		return true
	}
	return false
}

func rewriteHyperbolicCallsToExponential(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}

	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{
			Op:   e.Op,
			Expr: rewriteHyperbolicCallsToExponential(e.Expr),
		}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteHyperbolicCallsToExponential(e.Left),
			Right: rewriteHyperbolicCallsToExponential(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteHyperbolicCallsToExponential(a)
		}
		if len(args) != 1 {
			return &ast.CallExpr{Callee: e.Callee, Args: args}
		}

		name := strings.ToLower(e.Callee.Name)
		u := args[0]
		expU := ast.NewCall("exp", u)
		expNegU := ast.NewCall("exp", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: u})
		two := ast.NewNumberLiteral(big.NewRat(2, 1))

		switch name {
		case "sinh":
			return ast.NewDiv(ast.NewSub(expU, expNegU), two)
		case "cosh":
			return ast.NewDiv(ast.NewAdd(expU, expNegU), two)
		case "tanh":
			return ast.NewDiv(ast.NewSub(expU, expNegU), ast.NewAdd(expU, expNegU))
		case "coth":
			return ast.NewDiv(ast.NewAdd(expU, expNegU), ast.NewSub(expU, expNegU))
		case "sech":
			return ast.NewDiv(two, ast.NewAdd(expU, expNegU))
		case "csch":
			return ast.NewDiv(two, ast.NewSub(expU, expNegU))
		default:
			return &ast.CallExpr{Callee: e.Callee, Args: args}
		}
	default:
		return expr
	}
}

func shouldSkipVerificationForField(field *DifferentialField) bool {
	if field == nil {
		return false
	}
	var tanOps []*RationalFunc
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		if ext.Type == ExtensionTan {
			tanOps = append(tanOps, ext.Operand)
		}
	}
	if len(tanOps) <= 1 {
		return false
	}
	base := tanOps[0]
	for _, op := range tanOps[1:] {
		if !rationalFuncEqual(base, op) {
			return true
		}
	}
	return false
}

// QuickVerify is a convenience function for quick verification.
// Returns (isValid, message) for easy use.
func QuickVerify(integrand, integral, variable string) (bool, string) {
	result := VerifyByDifferentiation(integrand, integral, variable)
	// Advisory convenience: a skip counts as "ok" with its details, as it always has.
	if result.AcceptsUncertified() {
		return true, result.Details
	}
	if result.Error != nil {
		return false, result.Error.Error()
	}
	return false, result.Details
}
