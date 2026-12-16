package polynomial

import (
	"errors"
	"fmt"
)

// RischDEWithObstructionResult extends RischDEResult with logarithmic obstruction.
// When Dy + f·y = g has no rational solution, the obstruction captures the
// logarithmic term that prevents the existence of a rational solution.
type RischDEWithObstructionResult struct {
	Y              *RationalFunc // Rational part of the solution (may be partial)
	HasSolution    bool          // True if a complete rational solution exists
	LogObstruction []LogPart     // Logarithmic obstruction terms when no rational solution
	IsElementary   bool          // True if the integral exists (rational + log parts)
	// NoSolutionDecided is true only when the rational Risch DE Dy + f*y = g was DECIDED to have
	// no solution in the coefficient field: RischDEGeneral returned no error and no solution, or
	// the caller passed that verdict in. A caller may read HasSolution = false as Bronstein's "no
	// solution" (Thm 5.9.1: a nonzero exponent then has no elementary integral) only when it is
	// set; otherwise HasSolution = false says nothing (Ferratica-no1e4, review finding H3).
	NoSolutionDecided bool
	// Certificate is the Chapter 6 driver's certificate for that decided "no solution" (steps
	// mode); nil when NoSolutionDecided is false, or when the caller passed the verdict in.
	Certificate *NoSolutionCertificate
}

// errRischDEDecidedNoSolution is returned by rischDEWithObstruction when the Risch DE was DECIDED
// to have no solution in the coefficient field and no logarithmic obstruction was found. It is a
// proof only of that statement; for f = n*eta with n != 0 it proves that c*t^n has no elementary
// integral over k(t) (Bronstein Thm 5.9.1, IntegrateHyperexponentialPolynomial, printed p.162).
//
// The errors this package returns for it are *rdeNoSolutionError values (steps_rde_cert.go): they
// satisfy errors.Is(err, errRischDEDecidedNoSolution) and carry the driver's certificate, which
// certificateOf reads.
var errRischDEDecidedNoSolution = errors.New("the Risch DE was decided to have no solution in the coefficient field and no logarithmic obstruction was found")

// RischDEWithObstruction solves the rational ODE: Dy + f·y = g
// where f, g ∈ K(t), and detects logarithmic obstructions.
//
// This implements the algorithm from the Risch breakdown:
// 1. Try to find a rational solution y = A/B such that y' + f·y = g
// 2. If no rational solution exists, check if g has a logarithmic derivative component
// 3. Return both the partial rational solution and the log obstruction
//
// The logarithmic obstruction arises when:
//
//	g - (y' + f·y) = (Du)/u for some u ∈ K(t)*
//
// This gives a log(u) term in the integral.
//
// The field parameter is optional. If provided, it should be the real DifferentialField
// containing algebraic extension information (MinimalPoly, etc). If nil, a minimal
// transcendental field will be created for backwards compatibility.
func RischDEWithObstruction(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string) (*RischDEWithObstructionResult, error) {
	return rischDEWithObstruction(f, g, D, field, fieldVar, false, nil)
}

// rischDEWithObstruction is RischDEWithObstruction. knownNoRationalSolution = true skips Step 1
// when the caller has ALREADY run RischDEGeneral on these exact arguments and it returned no
// error and no solution: Step 1 would repeat that deterministic call and reach the same
// verdict. IntegrateHyperexponentialPolynomial followed by CoupledIntegrateTerm did exactly that
// for every unsolvable coefficient, doubling the cost of each non-elementary term
// (Ferratica-g797). knownUndecided != nil likewise skips Step 1 when the caller ran the
// identical call and it returned that error (wrapping ErrRischDEUndecided): the error is reused
// as Step 1's error instead of re-running the deterministic call (Ferratica-dw4ii).
func rischDEWithObstruction(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string, knownNoRationalSolution bool, knownUndecided error) (*RischDEWithObstructionResult, error) {
	if g == nil || IsZeroInField(g, field) {
		return &RischDEWithObstructionResult{
			Y:            rationalZero,
			HasSolution:  true,
			IsElementary: true,
		}, nil
	}

	// Step 1: Try to find a rational solution using the general rational RDE solver.
	// This is required even when a polynomial solution doesn't exist (e.g. solutions
	// with denominators like 1+t^2 in hypertangent subfields).
	// Use the provided field if available, otherwise create a minimal field for legacy compatibility.
	//
	// An ERROR from RischDEGeneral (ErrRischDEUndecided, or any failure) is not "no solution": it
	// is recorded and travels with every result below, so no caller can read the obstruction
	// analysis that follows as a decided negative (Ferratica-no1e4, review finding H3).
	noSolutionDecided := knownNoRationalSolution
	var noSolutionCert *NoSolutionCertificate
	var rdeErr error
	if !knownNoRationalSolution && knownUndecided != nil {
		rdeErr = knownUndecided
	} else if !knownNoRationalSolution {
		workingField := field
		if workingField == nil {
			workingField = createMinimalField(D, fieldVar)
		}
		rdeResult, err := rischDEGeneralFn(f, g, D, workingField, fieldVar)
		switch {
		case err != nil:
			rdeErr = err
		case rdeResult != nil && rdeResult.HasSolution && rdeResult.Y != nil:
			return &RischDEWithObstructionResult{
				Y:            rdeResult.Y,
				HasSolution:  true,
				IsElementary: true,
			}, nil
		case rdeResult != nil && !rdeResult.HasSolution:
			noSolutionDecided = true
			noSolutionCert = rdeResult.Certificate
		default:
			rdeErr = fmt.Errorf("RischDEWithObstruction: RischDEGeneral returned no usable result")
		}
	}

	// In algebraic extensions, the current obstruction machinery is both expensive and
	// incomplete. If we didn't find a rational solution in Step 1, bail out early so
	// callers can fall back to alternative strategies rather than hanging in GCD-heavy
	// log-derivative classification.
	// Step 2: No rational solution - try to detect logarithmic obstruction
	logObstruction, partialRational, err := detectLogObstruction(f, g, D, fieldVar, field)
	if err != nil {
		// Detection failed - trigger fallback. Every cause is wrapped, so a decided "no solution"
		// stays visible (errors.Is) and an undecided Risch DE is never mistaken for one.
		switch {
		case rdeErr != nil:
			return nil, fmt.Errorf("RischDEWithObstruction: %w; obstruction detection: %w", rdeErr, err)
		case noSolutionDecided:
			return nil, fmt.Errorf("RischDEWithObstruction: %w; obstruction detection: %w", &rdeNoSolutionError{Cert: noSolutionCert}, err)
		}
		return nil, err
	}

	if len(logObstruction) > 0 {
		// Found logarithmic obstruction
		return &RischDEWithObstructionResult{
			Y:                 partialRational,
			HasSolution:       false,
			LogObstruction:    logObstruction,
			IsElementary:      true,
			NoSolutionDecided: noSolutionDecided,
			Certificate:       noSolutionCert,
		}, nil
	}

	// No rational solution and no log obstruction detected - trigger fallback
	// by returning an error (the fallback integration-by-parts approach may succeed)
	switch {
	case rdeErr != nil:
		return nil, fmt.Errorf("RischDEWithObstruction: no obstruction detected: %w", rdeErr)
	case noSolutionDecided:
		return nil, fmt.Errorf("RischDEWithObstruction: %w", &rdeNoSolutionError{Cert: noSolutionCert})
	}
	return nil, fmt.Errorf("RischDEWithObstruction: no solution and no obstruction detected, fallback needed")
}

// detectLogObstruction attempts to find a logarithmic obstruction for Dy + f·y = g.
//
// The idea: For ODE y' + f·y = g, if no rational y exists, we try:
//  1. If f admits an integrating factor μ in the same field (e.g. f = D(μ)/μ),
//     rewrite as D(μ·y) = μ·g and integrate μ·g to identify the (plain) log terms.
//  2. Otherwise, fall back to residue analysis on g as a best-effort heuristic.
//
// The returned log parts come from integrating an "effective integrand" (μ·g when μ is known),
// and the returned rational part is the rational part of that same integral.
func detectLogObstruction(f, g *RationalFunc, D *DiffOperator, fieldVar string, field *DifferentialField) ([]LogPart, *RationalFunc, error) {
	if D == nil {
		return nil, rationalZero, fmt.Errorf("detectLogObstruction: nil DiffOperator")
	}
	if g == nil || IsZeroInField(g, field) {
		return nil, rationalZero, nil
	}

	fInfo := classifyLogDerivativeStructureWithField(f, D, field)
	effectiveG, mu, err := computeEffectiveIntegrand(f, g, D, fieldVar, fInfo)
	if err != nil {
		return nil, rationalZero, err
	}
	if effectiveG == nil || effectiveG.IsZero() {
		return nil, rationalZero, nil
	}

	logParts, rationalPart, isElem, err := integrateForObstructionWithField(effectiveG, D, fieldVar, field)
	if err != nil {
		return nil, rationalZero, err
	}
	if !isElem {
		return nil, rationalZero, nil
	}

	adjusted := adjustObstructionCoefficients(logParts, mu, fInfo)
	return adjusted, rationalPart, nil
}

type logDerivStructure struct {
	// IsLogDerivative indicates we found μ such that f = D(μ)/μ.
	IsLogDerivative bool
	// U is the integrating factor μ when IsLogDerivative is true.
	U *RationalFunc
	// IsConstant indicates D(f)=0 in the provided derivation.
	IsConstant bool
	// IsZero indicates f=0.
	IsZero bool
}

func classifyLogDerivativeStructureWithField(f *RationalFunc, D *DiffOperator, field *DifferentialField) *logDerivStructure {
	info := &logDerivStructure{}
	if f == nil || IsZeroInField(f, field) {
		info.IsZero = true
		info.IsConstant = true
		info.IsLogDerivative = true
		info.U = rationalOne
		return info
	}
	if D == nil {
		return info
	}

	if IsZeroInField(D.DerivRationalFunc(f).Simplify(), field) {
		info.IsConstant = true
	}

	// Try the base-case log-derivative detector.
	if u, ok := IsDerivativeOfLog(f, D); ok && u != nil && !u.IsZero() {
		info.IsLogDerivative = true
		info.U = u.Simplify()
		return info
	}

	// Also allow existing hyperexponential variables v with D(v)/v = f.
	if D.VarDeriv != nil {
		for v, dv := range D.VarDeriv {
			if v == "" || dv == nil || dv.IsZero() {
				continue
			}
			vRF := NewRationalFunc(NewPolyVar(v), polyOne)
			ratio := dv.Div(vRF).Simplify()
			if IsZeroInField(ratio.Sub(f).Simplify(), field) {
				info.IsLogDerivative = true
				info.U = vRF
				return info
			}
		}
	}

	// Try a 2-term decomposition f = D(u)/u + D(v)/v with u in the base field and
	// v an existing variable from the derivation (typical when the integrating factor
	// is a product of a base-field term and an existing hyperexponential monomial).
	if D.VarDeriv != nil {
		for v, dv := range D.VarDeriv {
			if v == "" || dv == nil || dv.IsZero() {
				continue
			}
			vRF := NewRationalFunc(NewPolyVar(v), polyOne)
			lambda := dv.Div(vRF).Simplify()
			rest := f.Sub(lambda).Simplify()
			u, ok := IsDerivativeOfLog(rest, D)
			if !ok || u == nil || u.IsZero() {
				continue
			}
			info.IsLogDerivative = true
			info.U = u.Mul(vRF).Simplify()
			return info
		}
	}

	return info
}

func computeEffectiveIntegrand(f, g *RationalFunc, D *DiffOperator, fieldVar string, fInfo *logDerivStructure) (*RationalFunc, *RationalFunc, error) {
	if g == nil || g.IsZero() {
		return rationalZero, rationalOne, nil
	}
	if fInfo != nil && fInfo.IsZero {
		return g, rationalOne, nil
	}
	if fInfo != nil && fInfo.IsLogDerivative && fInfo.U != nil && !fInfo.U.IsZero() {
		return fInfo.U.Mul(g).Simplify(), fInfo.U, nil
	}

	// No integrating factor available in the current field: fall back to direct residue analysis on g.
	// This is not equivalent to the full integrating-factor method, but still provides useful
	// best-effort obstructions in practice.
	_ = f
	_ = D
	_ = fieldVar
	return g, nil, nil
}

func integrateForObstructionWithField(g *RationalFunc, D *DiffOperator, fieldVar string, field *DifferentialField) ([]LogPart, *RationalFunc, bool, error) {
	if g == nil || IsZeroInField(g, field) {
		return nil, rationalZero, true, nil
	}

	if field != nil {
		if ext := field.GetExtension(fieldVar); ext != nil && ext.Type == ExtensionAlgebraic {
			return integrateForObstructionAlgebraic(g, fieldVar, field)
		}
	}

	return integrateForObstructionByResidues(g, D, fieldVar, field)
}

func integrateForObstructionByResidues(g *RationalFunc, D *DiffOperator, fieldVar string, field *DifferentialField) ([]LogPart, *RationalFunc, bool, error) {
	if g == nil || IsZeroInField(g, field) {
		return nil, rationalZero, true, nil
	}

	// If g is a polynomial in the integration variable, there is no logarithmic obstruction.
	// (Any obstruction would come from the RDE itself, not residue analysis.)
	if g.Den.IsOne() || g.Den.Degree() == 0 {
		return nil, rationalZero, true, nil
	}

	gNumPOF := convertPolyMVToPolyOverField(g.Num, fieldVar)
	gDenPOF := convertPolyMVToPolyOverField(g.Den, fieldVar)

	// This routine integrates g in the field whose top variable is fieldVar (for f = 0 it IS
	// ∫g). Bronstein's integration algorithms (IntegratePrimitive printed p.160,
	// IntegrateHyperexponential printed p.163 with Theorem 5.9.2) integrate the WHOLE element:
	// HermiteReduce + ResidueReduce give g1 and g2, and the remainder h - Dg2 + r, where r is
	// the polynomial quotient of g and h - Dg2 the coefficient-field part of the log
	// derivatives, still has to be integrated. ResidueReduce discards the quotient
	// (residue_reduce.go) and nothing here integrated it, so RischDEWithObstruction(0, x + 1/x)
	// returned log(x) without x^2/2 (Ferratica-vtmhd, review finding H2).
	// Split the quotient off first so Hermite reduction works on a proper fraction.
	quotient, properNum, err := PolyDivide(gNumPOF, gDenPOF)
	if err != nil {
		return nil, rationalZero, false, err
	}

	gNum, gDen, hNum, hDen, err := HermiteReduce(properNum, gDenPOF, D)
	if err != nil {
		return nil, rationalZero, false, err
	}

	rationalPart, err := polyOverFieldFracToRationalFuncMultivariate(gNum, gDen)
	if err != nil {
		return nil, rationalZero, false, err
	}

	hRat, err := polyOverFieldFracToRationalFuncMultivariate(hNum, hDen)
	if err != nil {
		return nil, rationalZero, false, err
	}
	var logParts []LogPart
	if !IsZeroInField(hRat, field) {
		var isElem bool
		logParts, isElem, err = obstructionResidueLogParts(hNum, hDen, D, fieldVar, field)
		if err != nil {
			return nil, rationalZero, false, err
		}
		if !isElem {
			return nil, rationalZero, false, nil
		}
	} else {
		hNum, hDen = NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne)
	}

	// The coefficient-field remainder r + (h - Dg2): by Theorem 5.6.1 the proper part of Dg2
	// cancels h, leaving (quotient of g) + (polynomial part of h) - (polynomial part of Dg2).
	remainder := normalizePolyOverFieldInput(quotient)
	if !normalizePolyOverFieldInput(hNum).IsZero() {
		hQuot, _, divErr := PolyDivide(hNum, hDen)
		if divErr != nil {
			return nil, rationalZero, false, divErr
		}
		dg2Poly, dg2Err := logPartsDerivativePolynomialPart(logParts, D, fieldVar)
		if dg2Err != nil {
			return nil, rationalZero, false, fmt.Errorf("integrateForObstructionByResidues: polynomial part of Dg2 not computable: %w", dg2Err)
		}
		remainder = normalizePolyOverFieldInput(remainder.Add(normalizePolyOverFieldInput(hQuot)).Sub(dg2Poly))
	}
	if remainder.IsZero() {
		return logParts, rationalPart, true, nil
	}

	extraLogs, extraRational, elementary, err := integrateObstructionRemainder(remainder, fieldVar, field)
	if err != nil {
		return nil, rationalZero, false, err
	}
	if !elementary {
		return nil, rationalZero, false, nil
	}
	return append(logParts, extraLogs...), rationalPart.Add(extraRational).Simplify(), true, nil
}

// obstructionResidueLogParts is the residue-reduction step of integrateForObstructionByResidues.
func obstructionResidueLogParts(hNum, hDen *PolyOverField, D *DiffOperator, fieldVar string, field *DifferentialField) ([]LogPart, bool, error) {
	// Check if field has algebraic constants - use specialized residue reduction
	if field != nil && field.HasAlgebraicConstants() {
		residueResult, err := ResidueReduceWithAlgebraicConstants(hNum, hDen, D, field)
		if err == nil && residueResult != nil {
			return residueResult.LogParts, residueResult.IsElementary, nil
		}
		// Fall through to standard processing if algebraic reduction fails
	}

	// Check monomial type to determine which residue reduction to use.
	var monomialInfo *MonomialInfo
	if field != nil {
		monomialInfo, _ = AnalyzeMonomialWithField(D, fieldVar, field)
	} else {
		monomialInfo, _ = AnalyzeMonomial(D, fieldVar)
	}
	if monomialInfo != nil && monomialInfo.Type == MonomialTypeHypertangent {
		return ResidueReduceHypertangent(hNum, hDen, D, fieldVar)
	}
	return ResidueReduce(hNum, hDen, D)
}

// integrateObstructionRemainder integrates the coefficient-field remainder r ∈ k[fieldVar] of
// integrateForObstructionByResidues with the full integrator on field (whose top variable must
// be fieldVar), and returns its logarithmic and rational parts (real logarithms and arctangents
// become constant-argument LogParts, arctangents keeping IsArctan, as realLogTermsToLogParts
// does). elementary = false only when the integrator reports the remainder non-elementary;
// anything this cannot represent (exp-weighted logs, a field it cannot integrate in) is a
// decline (error), never a verdict.
func integrateObstructionRemainder(remainder *PolyOverField, fieldVar string, field *DifferentialField) ([]LogPart, *RationalFunc, bool, error) {
	if field == nil {
		return nil, nil, false, fmt.Errorf("integrateForObstructionByResidues: coefficient-field remainder %s needs a field to be integrated in", remainder.String())
	}
	if top := field.GetTopVariable(); top != fieldVar {
		return nil, nil, false, fmt.Errorf("integrateForObstructionByResidues: remainder is in %s but the field's top variable is %s", fieldVar, top)
	}
	res, err := Integrate(remainder, NewPolyOverFieldConst(rationalOne), field)
	if err != nil {
		return nil, nil, false, fmt.Errorf("integrateForObstructionByResidues: integrating the remainder %s: %w", remainder.String(), err)
	}
	if res == nil {
		return nil, nil, false, fmt.Errorf("integrateForObstructionByResidues: no result for the remainder %s", remainder.String())
	}
	if !res.IsElementary || res.NonElementaryPart != nil {
		return nil, nil, false, nil
	}
	if len(res.ExpLogParts) > 0 {
		return nil, nil, false, fmt.Errorf("integrateForObstructionByResidues: the remainder's integral has exp-weighted logarithms, which a log obstruction cannot carry")
	}
	rational := rationalZero
	if res.RationalPartNum != nil && !res.RationalPartNum.IsZero() {
		rDen := res.RationalPartDen
		if rDen == nil || rDen.IsZero() {
			rDen = NewPolyOverFieldConst(rationalOne)
		}
		rational, err = polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, rDen)
		if err != nil {
			return nil, nil, false, err
		}
	}
	logs := append([]LogPart{}, res.LogParts...)
	logs = append(logs, realLogTermsToLogParts(res.RealLogParts)...)
	logs = append(logs, realLogTermsToLogParts(res.ArctanParts)...)
	return logs, rational, true, nil
}

func integrateForObstructionAlgebraic(g *RationalFunc, fieldVar string, field *DifferentialField) ([]LogPart, *RationalFunc, bool, error) {
	if g == nil || IsZeroInField(g, field) {
		return nil, rationalZero, true, nil
	}
	if field == nil {
		return nil, rationalZero, false, fmt.Errorf("integrateForObstructionAlgebraic: nil field")
	}
	if field.DerivOp != nil {
		// Source: Trager/images/Chapter 5/page_270.png (Section 5.1, logarithmic differentials:
		// df/f decomposes into dt/t and dg/g, so D(u)/u contributes log(u) terms).
		tryLogDerivative := func(u *RationalFunc, sign *RationalFunc) ([]LogPart, *RationalFunc, bool) {
			if u == nil || u.IsZero() {
				return nil, nil, false
			}
			ratio := field.DerivOp.DerivRationalFunc(u).Div(u).Simplify()
			if sign != nil && !sign.IsOne() {
				ratio = ratio.Mul(sign).Simplify()
			}
			if IsZeroInField(ratio.Sub(g).Simplify(), field) {
				coeff := rationalOne
				if sign != nil && !sign.IsOne() {
					coeff = sign
				}
				lp := LogPart{
					CoeffPoly: NewPolyOverFieldConst(coeff),
					ArgPoly:   NewPolyOverFieldConst(u),
				}
				return []LogPart{lp}, rationalZero, true
			}
			return nil, nil, false
		}

		denU := NewRationalFunc(g.Den, polyOne)
		if logParts, ratPart, ok := tryLogDerivative(denU, rationalOne); ok {
			return logParts, ratPart, true, nil
		}
		if logParts, ratPart, ok := tryLogDerivative(denU, rationalOne.Neg()); ok {
			return logParts, ratPart, true, nil
		}

		numU := NewRationalFunc(g.Num, polyOne)
		if logParts, ratPart, ok := tryLogDerivative(numU, rationalOne); ok {
			return logParts, ratPart, true, nil
		}
		if logParts, ratPart, ok := tryLogDerivative(numU, rationalOne.Neg()); ok {
			return logParts, ratPart, true, nil
		}
	}

	if getAlgebraicIntegrator() == nil {
		return integrateForObstructionByResidues(g, field.DerivOp, fieldVar, field)
	}

	num := convertPolyMVToPolyOverField(g.Num, fieldVar)
	den := convertPolyMVToPolyOverField(g.Den, fieldVar)
	res, err := Integrate(num, den, field)
	if err != nil {
		return nil, rationalZero, false, err
	}
	if res == nil || !res.IsElementary || res.NonElementaryPart != nil {
		return nil, rationalZero, false, nil
	}

	rationalPart := rationalZero
	if res.RationalPartNum != nil {
		rDen := res.RationalPartDen
		if rDen == nil {
			rDen = NewPolyOverFieldConst(rationalOne)
		}
		rationalPart, err = polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, rDen)
		if err != nil {
			return nil, rationalZero, false, err
		}
	}

	logParts := make([]LogPart, 0, len(res.LogParts)+len(res.ExpLogParts)+len(res.RealLogParts)+len(res.ArctanParts))
	logParts = append(logParts, res.LogParts...)
	for _, expLog := range res.ExpLogParts {
		logParts = append(logParts, expLog.LogPart)
	}
	logParts = append(logParts, realLogTermsToLogParts(res.RealLogParts)...)
	logParts = append(logParts, realLogTermsToLogParts(res.ArctanParts)...)

	return logParts, rationalPart, true, nil
}

func realLogTermsToLogParts(terms []*RealLogTerm) []LogPart {
	if len(terms) == 0 {
		return nil
	}
	out := make([]LogPart, 0, len(terms))
	for _, term := range terms {
		if term == nil || term.Arg == nil {
			continue
		}
		coeff := term.Coeff
		if coeff == nil {
			coeff = rationalOne
		}
		out = append(out, LogPart{
			CoeffPoly: NewPolyOverFieldConst(coeff),
			ArgPoly:   NewPolyOverFieldConst(term.Arg),
			IsArctan:  term.IsArctan,
		})
	}
	return out
}

func adjustObstructionCoefficients(logParts []LogPart, mu *RationalFunc, fInfo *logDerivStructure) []LogPart {
	// For now we do not attempt to rewrite the log parts by dividing by μ; the LogPart
	// representation encodes constant coefficients (algebraic residues) and does not
	// support multiplying the log terms by arbitrary non-constant factors.
	_ = mu
	_ = fInfo
	return logParts
}
