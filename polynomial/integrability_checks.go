package polynomial

import (
	"math/big"
)

// IntegrabilityCheck encodes the result of a pre-integration check
// (Trager Ch.5, §5.1–5.2 quick failure tests).
type IntegrabilityCheck struct {
	Integrable bool
	Reason     string
}

// CheckResidueIntegrability performs Trager Ch.5 quick failure tests on a
// simple (square-free denominator) rational function h = hNum/hDen before
// invoking the full Rothstein–Trager resultant algorithm.
//
// Two necessary conditions for ∫ h dx to have an elementary antiderivative
// with logarithmic terms:
//
//  1. The differential h·dx must have order ≥ −1 at every place (i.e., only
//     simple poles). Since hDen is already square-free after Hermite reduction,
//     this is automatically satisfied.
//
//  2. The residues at every pole must be "constant" (i.e., in the constant
//     field of the differential field). For rational functions over ℚ(x) this
//     means the residues must be algebraic numbers. If any residue is
//     transcendental, the integral is non-elementary.
//
// In practice, condition 1 is ensured by HermiteReduce. Condition 2 is checked
// by verifying that gcd(hDen, hDen') = 1 (already square-free) and that the
// degree constraint deg(hNum) < deg(hDen) holds (proper fraction).
//
// Returns Integrable=true if the checks pass (does NOT guarantee elementary
// integrability; the full Rothstein–Trager is still needed), or
// Integrable=false with a Reason if a quick failure is detected.
func CheckResidueIntegrability(hNum, hDen *PolyOverField, D *DiffOperator) IntegrabilityCheck {
	hNum = normalizePolyOverFieldInput(hNum)
	hDen = normalizePolyOverFieldInput(hDen)

	if hNum.IsZero() {
		return IntegrabilityCheck{Integrable: true, Reason: "zero numerator"}
	}

	if hDen.IsZero() {
		return IntegrabilityCheck{Integrable: false, Reason: "zero denominator"}
	}

	// Check properness: deg(hNum) < deg(hDen)
	if hNum.Degree() >= hDen.Degree() {
		return IntegrabilityCheck{
			Integrable: false,
			Reason:     "numerator degree >= denominator degree: not a proper fraction after Hermite reduction",
		}
	}

	// Check square-free: gcd(hDen, hDen') should be constant
	if D != nil {
		hDenDeriv, err := D.DerivPolyOverField(hDen)
		if err == nil && hDenDeriv != nil && !hDenDeriv.IsZero() {
			g, err := PolyGCD(hDen, hDenDeriv)
			if err == nil && g != nil && g.Degree() > 0 {
				return IntegrabilityCheck{
					Integrable: false,
					Reason:     "denominator is not square-free: gcd(D, D') has positive degree",
				}
			}
		}
	}

	// For the base case over ℚ(x), check that the denominator splits into
	// factors whose degrees are compatible with having algebraic residues.
	// Specifically, the sum of residues must be zero (since the integral is
	// assumed proper). For a denominator of degree n, there are n residues
	// (counted with multiplicity in the algebraic closure) and they must
	// sum to zero. This is automatically true for proper fractions by the
	// residue theorem, so no further check is needed here.

	// Check for a degenerate case: if hDen is linear, the residue is simply
	// hNum evaluated at the root, which is always in the coefficient field.
	if hDen.Degree() == 1 {
		return IntegrabilityCheck{Integrable: true, Reason: "linear denominator: single simple pole"}
	}

	return IntegrabilityCheck{Integrable: true, Reason: "passed quick failure tests"}
}

// CheckResultantIntegrability examines the resultant polynomial R(z) from
// the Rothstein–Trager algorithm for quick failure conditions.
//
// For the integral to be elementary, R(z) must have all roots in the
// constant field (i.e., algebraic numbers for K = ℚ(x)). This is
// automatically true for polynomials in z with rational coefficients.
//
// The key check: if R(z) has a factor whose coefficients are not in the
// constant field (i.e., depend on x), the integral is non-elementary.
func CheckResultantIntegrability(resultant *PolyOverField, zVar string) IntegrabilityCheck {
	if resultant == nil || resultant.IsZero() {
		return IntegrabilityCheck{Integrable: true, Reason: "zero resultant"}
	}

	// All coefficients of R(z) should be in the constant field.
	// For the base case K = ℚ(x), this means R(z) ∈ ℚ[z].
	for t := resultant.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !isConstantRationalFunc(t.Coeff) {
			return IntegrabilityCheck{
				Integrable: false,
				Reason:     "resultant has non-constant coefficients: residues not in constant field",
			}
		}
	}
	if resultant.Const != nil && !isConstantRationalFunc(resultant.Const) {
		return IntegrabilityCheck{
			Integrable: false,
			Reason:     "resultant constant term is not in constant field",
		}
	}

	return IntegrabilityCheck{Integrable: true, Reason: "resultant coefficients in constant field"}
}

func isConstantRationalFunc(rf *RationalFunc) bool {
	if rf == nil {
		return true
	}
	if rf.Num != nil && !rf.Num.IsConstant() {
		return false
	}
	if rf.Den != nil && !rf.Den.IsConstant() {
		return false
	}
	return true
}

// VerifyResidueIsInteger checks whether a rational number r is an integer.
// Used for Trager Ch.5 condition that all residues must be integers
// (when working over ℤ rather than ℚ).
func VerifyResidueIsInteger(r *big.Rat) bool {
	if r == nil {
		return true
	}
	return r.IsInt()
}
