// polynomial/integrate_log_tower.go
//
// Optimized integration for purely logarithmic field towers.
// Based on Trager's thesis Chapter 5: Integration of Functions with Only Logarithmic Extensions.
//
// When the field tower K = ℚ(x, θ₁, ..., θₙ) consists only of logarithmic extensions
// (θᵢ = log(uᵢ)), Liouville's theorem simplifies:
//
//   If f ∈ K has an elementary integral, then:
//   ∫f = v₀ + Σ cᵢ·log(vᵢ)
//
//   where v₀, vᵢ ∈ K and cᵢ ∈ Const(ℚ)
//
// This means we don't need RDE solving - just Hermite + Residue reduction!

package polynomial

import (
	"fmt"
	"math/big"
)

// IntegratePurelyLogarithmic integrates a rational function when the field tower
// contains only logarithmic extensions.
//
// Algorithm (simplified Trager Chapter 5):
//  1. Hermite reduction: f = D(g) + h where h is reduced
//  2. Residue reduction: ∫h = Σ cᵢ·log(vᵢ)
//
// No Risch DE solving is needed for purely logarithmic towers.
func IntegratePurelyLogarithmic(fNum, fDen *PolyOverField, field *DifferentialField, topVar string) (*IntegrationResult, error) {
	if field == nil {
		return nil, fmt.Errorf("IntegratePurelyLogarithmic: field must not be nil")
	}

	if !field.IsPurelyLogarithmic() {
		// Fall back to general algorithm
		return nil, fmt.Errorf("field is not purely logarithmic")
	}

	if fDen == nil || fDen.IsZero() {
		return nil, fmt.Errorf("IntegratePurelyLogarithmic: zero denominator")
	}

	D := field.DerivOp
	if D == nil {
		return nil, fmt.Errorf("IntegratePurelyLogarithmic: no derivation operator")
	}

	// Step 1: Hermite reduction
	// f = D(g) + h where h = hNum/hDen is reduced (squarefree denominator)
	gNum, gDen, hNum, hDen, err := HermiteReduce(fNum, fDen, D)
	if err != nil {
		return nil, fmt.Errorf("Hermite reduction failed: %w", err)
	}

	// Start building result
	result := &IntegrationResult{
		IsElementary:    true,
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
	}

	// Add rational part from Hermite reduction
	if gNum != nil && !gNum.IsZero() {
		result.RationalPartNum = gNum
		result.RationalPartDen = gDen
	}

	// If h = 0, we're done
	if hNum == nil || hNum.IsZero() {
		return result, nil
	}

	// Step 2: Residue reduction for logarithmic part
	// This computes ∫h = Σ cᵢ·log(vᵢ)
	logParts, isElem, cert, err := residueReduceCertified(hNum, hDen, D, nil)
	if err != nil {
		return nil, fmt.Errorf("Residue reduction failed: %w", err)
	}

	result.LogParts = logParts
	result.IsElementary = isElem
	if !isElem {
		// ResidueReduce's b = 0 is Bronstein Theorem 5.6.1's proof that h (plus any element of
		// k<t>) has no elementary integral, so no coefficient-field remainder can change it.
		// The certificate and, where it holds at the constants' values, the shipped verdict are
		// those of integratePrimitiveWrapper (residue_criterion_verdict.go, Ferratica-i4zj5):
		// this path is the same HermiteReduce + ResidueReduce, taken by non-faithful runs.
		cert = residueCertificateInField(cert, hNum, hDen, D, field)
		result.NonElementaryCertificate = cert
		result.residueCriterionProof = residueCriterionProofFor(fNum, fDen, D, field, cert)
		return result, nil
	}

	// SOURCE. Bronstein IntegratePrimitive (printed p.160, Bronstein/Images/Chapter 5/
	// page_176.png) continues with IntegratePrimitivePolynomial(h - Dg2 + r). Here f is proper,
	// so r = 0 and h is proper, hence h - Dg2 = -(polynomial part of Dg2) = -Σ c(α)·D(lc S_α)/lc S_α
	// ∈ k (Example 5.6.3, printed pp.153-154: S need not be monic). This fast path has no limited
	// integration, so it may return g1 + g2 only when that remainder is exactly zero; otherwise
	// it declines and the general primitive algorithm integrates the remainder
	// (Ferratica-pqu2o, review finding P1(b)).
	dg2Poly, dg2Err := logPartsDerivativePolynomialPart(logParts, D, topVar)
	if dg2Err != nil {
		return nil, fmt.Errorf("IntegratePurelyLogarithmic: polynomial part of Dg2 not computable: %w", dg2Err)
	}
	hQuot, _, divErr := PolyDivide(hNum, hDen)
	if divErr != nil {
		return nil, fmt.Errorf("IntegratePurelyLogarithmic: polynomial part of h: %w", divErr)
	}
	if rem := normalizePolyOverFieldInput(hQuot).Sub(dg2Poly); !normalizePolyOverFieldInput(rem).IsZero() {
		return nil, fmt.Errorf("IntegratePurelyLogarithmic: h - Dg2 = %s is a nonzero coefficient-field remainder; use the general primitive algorithm", rem.String())
	}

	return result, nil
}

// CanUseFastLogPath returns true if the given integration can use the fast
// logarithmic path from Trager Chapter 5.
//
// Conditions:
//  1. Field tower is purely logarithmic
//  2. The integrand is a rational function (not involving algebraic extensions in a complex way)
func CanUseFastLogPath(field *DifferentialField) bool {
	if field == nil {
		return false
	}

	if !field.IsPurelyLogarithmic() {
		return false
	}

	// Additional checks could be added here for special cases
	return true
}

// SimplifyLogParts combines and simplifies a list of logarithmic parts.
// This applies algebraic identities like:
//   - log(a) + log(b) = log(ab) when coefficients match
//   - log(a^n) = n*log(a)
//   - log(1) = 0
func SimplifyLogParts(parts []LogPart) []LogPart {
	if len(parts) == 0 {
		return parts
	}

	// Phase 1: Remove trivial log(1) terms
	filtered := make([]LogPart, 0, len(parts))
	for _, lp := range parts {
		if !isLogOfOne(lp) {
			filtered = append(filtered, lp)
		}
	}

	// Phase 2: Combine logs with matching coefficients
	// This is more complex and would need careful implementation
	// For now, just return filtered parts
	return filtered
}

// isLogOfOne checks if a LogPart represents log(1) which equals 0
func isLogOfOne(lp LogPart) bool {
	if lp.ArgPoly == nil {
		return true
	}

	// Check if ArgPoly is the constant 1
	if lp.ArgPoly.Degree() == 0 && lp.ArgPoly.Const != nil {
		return lp.ArgPoly.Const.IsOne()
	}

	return false
}

// CombineAdjacentLogs looks for log parts with identical coefficients and combines their arguments.
// log(a) + log(b) → log(ab) when both have coefficient 1
//
// A group whose arguments are polynomials in different main variables (log(x) and log(y1)) is
// left as it is: their product is not a polynomial in either variable, and PolyOverField
// multiplication refuses it rather than relabelling one variable as the other
// (Ferratica-suq03).
func CombineAdjacentLogs(parts []LogPart) []LogPart {
	if len(parts) < 2 {
		return parts
	}

	// Group by coefficient polynomial (using string representation for simplicity)
	groups := make(map[string][]LogPart)
	order := make([]string, 0)

	for _, lp := range parts {
		key := lp.CoeffPoly.String()
		if _, exists := groups[key]; !exists {
			order = append(order, key)
		}
		groups[key] = append(groups[key], lp)
	}

	result := make([]LogPart, 0, len(parts))

	for _, key := range order {
		group := groups[key]
		if len(group) == 1 {
			result = append(result, group[0])
		} else {
			// Combine arguments: log(a) + log(b) → log(ab)
			combined, ok := combineLogArguments(group)
			if !ok {
				result = append(result, group...)
				continue
			}
			result = append(result, combined)
		}
	}

	return result
}

// combineLogArguments combines multiple log parts with the same coefficient
// into a single log part with product argument. ok is false, and the parts are not
// combined, when two of the arguments are polynomials in different main variables
// (resolveFieldVarErr): their product is not a polynomial over the field.
func combineLogArguments(parts []LogPart) (combined LogPart, ok bool) {
	if len(parts) == 0 {
		return LogPart{}, true
	}
	if len(parts) == 1 {
		return parts[0], true
	}

	// Multiply all arguments together
	combinedArg := parts[0].ArgPoly
	for i := 1; i < len(parts); i++ {
		if _, err := resolveFieldVarErr(normalizePolyOverFieldInput(combinedArg), normalizePolyOverFieldInput(parts[i].ArgPoly)); err != nil {
			return LogPart{}, false
		}
		combinedArg = combinedArg.Mul(parts[i].ArgPoly)
	}

	return LogPart{
		CoeffPoly: parts[0].CoeffPoly,
		ArgPoly:   combinedArg,
	}, true
}

// PullOutPowers rewrites log(x^n) as n*log(x) when possible.
// This extracts integer powers from the log argument.
func PullOutPowers(lp LogPart) LogPart {
	if lp.ArgPoly == nil || lp.ArgPoly.Degree() <= 1 {
		return lp
	}

	// Check if ArgPoly is a pure power: x^n
	if lp.ArgPoly.Head != nil && lp.ArgPoly.Head.Next == nil && lp.ArgPoly.Const == nil {
		// This is a monomial x^n
		exp := lp.ArgPoly.Head.Exp
		if exp > 1 && lp.ArgPoly.Head.Coeff.IsOne() {
			// log(x^n) → n*log(x)
			varName := lp.ArgPoly.Var
			newArg := NewPolyOverFieldMonomial(varName, NewRationalOne(), 1)

			// Multiply coefficient by n
			nRat := NewRationalConst(intToBigRat(exp))
			newCoeff := lp.CoeffPoly.Mul(NewPolyOverFieldConst(nRat))

			return LogPart{
				CoeffPoly: newCoeff,
				ArgPoly:   newArg,
			}
		}
	}

	return lp
}

// intToBigRat converts an integer to a big.Rat
func intToBigRat(n int) *big.Rat {
	return big.NewRat(int64(n), 1)
}
