package polynomial

import (
	"math"
	"math/cmplx"

	"ferratica/ast"
	"ferratica/parser"
)

// ddUnitPrescreenMinPoints is how many sample points must show a clearly nonzero D(kappa^2) before
// the derivative-divides unit test declines without its exact zero test.
const ddUnitPrescreenMinPoints = 3

// ddUnitPrescreenRelTol is the size of the logarithmic derivative |D(kappa^2)| / |kappa^2| that counts
// as clearly nonzero: far above float64 rounding, and far below the O(1) logarithmic derivative of a
// factor that varies. The ratio is taken against the VALUE, not against 1 + |kappa^2|: a candidate
// g = whole denominator of f = 1/g leaves kappa^2 = 1/(g*g')^2, which is ~1e-8 at every sample point
// of 1/((c+d*x)*(a*T^2)^2) with T = cosh(v) + i*sinh(v) (RUBI 6.1.1, Ferratica-c6zc8), so
// an absolute threshold never fired and the exact zero test ran on a 1.9 MB derivative for 40 s.
const ddUnitPrescreenRelTol = 1e-2

// ddUnitPrescreenMinValue is the smallest |kappa^2| the logarithmic derivative is read at. Below it a
// sample is skipped, never counted: a value that small at a moderate point is an underflow in the
// making, not evidence either way.
const ddUnitPrescreenMinValue = 1e-100

// ddUnitSquareVaries is a cheap, one-sided screen for derivativeDividesImageWithUnit (Ferratica-
// sb2wq). The unit test asks whether the factors kappa still carrying x are locally constant, by the
// exact zero test of D(kappa^2) in a field built from the expression. For a nested image that field
// build ran for most of 36 minutes on (d+e*x^2)^(3/2)*(a+b*asec(c*x))/x^3 (RUBI 5.5), on a kappa that
// varies.
//
// If D(kappa^2) is zero in the field, kappa^2 is constant as an analytic function on every region of
// its principal-branch realization: the field's relations hold for principal roots up to locally
// constant units (Corless-Jeffrey 1996, Thm 1-5), whose derivative vanishes. So forward-mode complex AD
// (cdEval) of kappa^2 has derivative ~0 at every regular sample point. A derivative that is clearly
// nonzero at several off-axis points therefore proves the exact test would fail, and the unit test may
// decline at once. The screen never accepts: anything short of clear evidence runs the exact test.
//
// "Clearly nonzero" is measured against the value, |D(kappa^2)| > tol*|kappa^2|, which is invariant
// under scaling kappa: a constant kappa^2 = K has D(kappa^2) = K*0 up to rounding of the terms that
// cancel, so its logarithmic derivative is ~1e-15 whatever the size of K, while a factor that varies
// has one of order its own growth rate, O(1) at the sample points.
func ddUnitSquareVaries(kappaSquared ast.Expr, variable string) bool {
	_, sets, ok := hypergeometricFreeParams(variable, kappaSquared)
	if !ok {
		return false
	}
	varying := 0
	for _, params := range sets {
		for _, x := range hypergeometricVerifyPoints {
			env := make(map[string]complex128, len(params)+1)
			for k, v := range params {
				env[k] = v
			}
			env[variable] = x
			val, err := cdEval(kappaSquared, variable, env)
			if err != nil || !ddFinite(val.v) || !ddFinite(val.d) {
				continue
			}
			size := cmplx.Abs(val.v)
			if size < ddUnitPrescreenMinValue {
				continue
			}
			if cmplx.Abs(val.d) > ddUnitPrescreenRelTol*size {
				varying++
				if varying >= ddUnitPrescreenMinPoints {
					return true
				}
			}
		}
	}
	return false
}

func ddFinite(z complex128) bool {
	return !math.IsNaN(real(z)) && !math.IsNaN(imag(z)) && !math.IsInf(real(z), 0) && !math.IsInf(imag(z), 0)
}

// ddDistinctPrescreenMinPoints is how many sample points must show clearly different sizes before two
// factor texts are reported different without the exact zero test.
const ddDistinctPrescreenMinPoints = 3

// ddDistinctPrescreenRelTol is the relative gap ||a| - |b|| / max(|a|, |b|) that counts as clearly
// different: far above the float64 rounding of two spellings of one expression, and far below the O(1)
// gap between two unrelated factors.
const ddDistinctPrescreenRelTol = 1e-2

// ddClearlyDistinct is a cheap, one-sided screen for ddSameExpr (Ferratica-vgrrm). The factor
// matching of derivativeDividesPieces asks, for every factor of D(g) against every factor of f, whether
// the two are one field element, by an exact zero test of their difference. On the Mobius image of
// (d+e*x)^(5/2)*(f+g*x)^(5/2)/(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^(5/2) (RUBI 1.2.1.4) that was 276
// tests, each building a six-parameter difference for 0.2 to 7 s, 175 s in all, every one answering
// "different".
//
// The screen compares SIZES, |a| against |b|, by complex evaluation (cdEval) at the verifier's sample
// points. Two factors that are one field element have principal-branch values that agree up to the
// locally constant units of the radicals (Corless-Jeffrey 1996, Thm 1-5: sqrt(x)*sqrt(x+1) and
// sqrt(x^2+x) differ by a sign on part of the plane). For a product or quotient of radicals and
// rational factors that unit is a root of unity, so the sizes agree wherever the values do not, and
// comparing sizes never separates such a pair. A SUM that mixes two spellings of one radical can still
// differ in size where the unit is not 1; requiring the gap at several points makes that rare, not
// impossible.
//
// It is therefore a screen, not a proof, and it is used only in the direction that cannot produce an
// answer: "different" means the factor is not cancelled, and a missed cancellation makes this
// post-failure route decline, which is what it did before it existed. "The same" is never decided here.
// Anything short of a clear gap at ddDistinctPrescreenMinPoints points (an unparsable text, an
// evaluation error, too many parameters, a zero or non-finite value) runs the exact test.
func ddClearlyDistinct(a, b, variable string) bool {
	ea, errs := parser.Parse(a)
	if len(errs) > 0 || ea == nil {
		return false
	}
	eb, errs := parser.Parse(b)
	if len(errs) > 0 || eb == nil {
		return false
	}
	_, sets, ok := hypergeometricFreeParams(variable, ea, eb)
	if !ok {
		return false
	}
	distinct := 0
	for _, params := range sets {
		for _, x := range hypergeometricVerifyPoints {
			env := make(map[string]complex128, len(params)+1)
			for k, v := range params {
				env[k] = v
			}
			env[variable] = x
			va, err := cdEval(ea, variable, env)
			if err != nil || !ddFinite(va.v) {
				continue
			}
			vb, err := cdEval(eb, variable, env)
			if err != nil || !ddFinite(vb.v) {
				continue
			}
			sizeA, sizeB := cmplx.Abs(va.v), cmplx.Abs(vb.v)
			larger := math.Max(sizeA, sizeB)
			if larger < ddUnitPrescreenMinValue || math.IsInf(larger, 0) {
				continue
			}
			if math.Abs(sizeA-sizeB) > ddDistinctPrescreenRelTol*larger {
				distinct++
				if distinct >= ddDistinctPrescreenMinPoints {
					return true
				}
			}
		}
	}
	return false
}
