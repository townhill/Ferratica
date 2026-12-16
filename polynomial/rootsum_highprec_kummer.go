package polynomial

// Kummer's M(a, a+1, w) in the extended 256-bit evaluator (rootsum_highprec_eval.go), so that the 256-bit
// recheck of verifyHypergeometricAnswerByComplexAD can certify answers written with it (Ferratica-1pfgo).
// The exp-gamma and monomial-power-exponential routes write int u^m exp(k u^n) du as u^(m+1)/(m+1) M(s, s+1, k u^n)
// instead of the upper incomplete Gamma with a jumping unit, and a high-order row cancels its elementary part
// against that term to below float64 precision. (erf, erfc and erfi, the s = 1/2 spelling, are evalExtendedCall's,
// Ferratica-rz05c.)
//
// As for Ei and GAMMA (evalExtendedCall, evalGammaUpper), the VALUE is lifted from the complex128 evaluator
// and the DERIVATIVE factor is computed with the 256-bit kernels:
//
//	D M(a, a+1, w) = (a/w) (exp(w) - M(a, a+1, w)) w'   DLMF 13.2.2, 13.3.17, 13.6.1 (kummer_m_exact_verifier.go)
//
// The lifted value M itself appears there, multiplied by a/w; in a correct answer c(x)*M(a,a+1,w) that term
// cancels against c'(x)*M exactly, which the 256-bit arithmetic sees, so the caller's lift-sensitivity guard
// still decides honestly.

import (
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

// isKummerMSpelling reports the spellings cdEvalSpecialCall reads as Kummer's M(a, b, z).
func isKummerMSpelling(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "hypergeometric1f1", "hyp1f1", "kummerm":
		return true
	}
	return false
}

// evalKummerMShifted is M(a, a+1, w) for rational a != 0 with a+1 not a nonpositive integer, the only
// parameters whose derivative is elementary in the value; any other call is declined.
func (env *rsBigEnv) evalKummerMShifted(n *ast.CallExpr) (rsBigDual, bool) {
	ra, okA := evalNumericRationalConstant(n.Args[0])
	rb, okB := evalNumericRationalConstant(n.Args[1])
	if !okA || !okB || ra.Sign() == 0 || new(big.Rat).Sub(rb, ra).Cmp(big.NewRat(1, 1)) != 0 {
		return rsBigDual{}, false
	}
	if rb.IsInt() && rb.Sign() <= 0 {
		return rsBigDual{}, false
	}
	w, ok := env.eval(n.Args[2])
	if !ok || w.v.isZero() {
		return rsBigDual{}, false
	}
	af, _ := ra.Float64()
	bf, _ := rb.Float64()
	value, ok := env.lift(w.v, func(z complex128) complex128 {
		v, valid := cmplxHypergeometricPFQ([]complex128{complex(af, 0)}, []complex128{complex(bf, 0)}, z)
		if !valid {
			return complex(math.NaN(), math.NaN())
		}
		return v
	})
	if !ok {
		return rsBigDual{}, false
	}
	ex, ok := env.bigExp(w.v)
	if !ok {
		return rsBigDual{}, false
	}
	slope, ok := rsBigDiv(rsBigScale(rsBigSub(ex, value), rsBFloat().SetRat(ra)), w.v)
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{value, rsBigMul(slope, w.d)}, true
}
