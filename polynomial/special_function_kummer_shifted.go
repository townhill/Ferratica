package polynomial

// Kummer's M(a, a+1, z) for large |z| through the incomplete gamma function (Ferratica-1pfgo).
//
// MATH. NIST Handbook (DLMF) 8.5.2: gamma*(a, z) = M(a, 1+a, -z)/Gamma(1+a); 8.2.6: gamma*(a, w) =
// w^(-a) gamma(a, w)/Gamma(a) with the principal power; 8.2.3: gamma(a, w) = Gamma(a) - Gamma(a, w) for
// a != 0, -1, -2, .... So, with w = -z,
//
//	M(a, a+1, z) = a w^(-a) (Gamma(a) - Gamma(a, w))      for every z != 0.
//
// The right side is a Gamma(a) gamma*(a, w), entire in w (8.2(ii)), so it does not matter from which side of the
// cut the two principal factors are read as long as it is the same one: cmplx.Pow and cmplxGammaUpperAnyOrder
// (which builds Gamma(a, w) from the same cmplx.Pow) both follow the sign of Im w. The derivative is Kummer's
// rule (kummer_m_exact_verifier.go: DLMF 13.2.2, 13.3.17, 13.6.1):
//
//	D_z M(a, a+1, z) = (a/z) (e^z - M(a, a+1, z)).
//
// WHY. The series of M is summed in big.Float at a precision that covers the growth exp(|z|) of its terms
// (special_function_pfq.go): about 1.44|z| bits and e|z| terms, 12k bits and 11k terms per value at |z| = 4000.
// The exp-gamma route writes int u^m exp(k u^n) du as u^(m+1)/(m+1) M(s, s+1, k u^n) (egLowerGammaTerm), and
// the final-answer refuter binds a symbolic k to values that reach such |z|: e^(e*(c+d*x)^3)*(a+b*x) went
// from 0.1 s to a timeout. Gamma(a, w) there costs one convergence-checked continued fraction (NIST 8.9.2).
//
// SCOPE. The identity is used only for |z| > cmplxGammaUpperMaxAbs, where the series is the expensive path;
// below it the series stays (cheap there, and exact). Gamma(a, w) is the continued fraction itself, which
// converges in the cut plane |ph w| < pi, faster for larger |w|, and reports ok=false when its two truncations
// disagree (it is what cmplxGammaUpperAnyOrder uses there too, but without that function's |w| <= 600 range).
// On the cut itself (z on the positive real axis) it converges too, read from the side of Im w like w^(-a):
// measured against the series for z = 40 ... 700 and Im z = +0, -0 (TestKummerShiftedLargeArgumentAgreesWith-
// TheSeries_1pfgo). Past Re z ~ 709 the value overflows float64 and is declined.
// Where it declines, the series is still summed up to |z| = cmplxGammaFarMaxAbs; beyond that the value is
// declined: a CLAUDE.md section 7 cost guard, not a change of mathematics (the series would cost seconds per
// value, multiplied by every sample of every verifier that evaluates it). A decline is "not evaluable", never a
// value, so no verdict rests on it.
//
// LARGE ORDERS (Codex review of PR #372). M(80, 81, -31) came out 0.35 instead of 5.55e-14. The continued fraction
// is the tool for |w| above the order and the series below it (NIST 8.9.2, 8.11); for w = 31 and a = 80 this
// fraction passes its own truncation check and returns -7.1e109 for Gamma(80, 31), which is about Gamma(80) =
// 8.9e116. So the identity is used only for |w| > |a| + 1. Even there gamma(a, w) = Gamma(a) - Gamma(a, w) can be a
// small difference of nearly equal numbers, and so can e^z - M in the derivative: both are measured, and when
// more than four bits would cancel (kummerShiftedMaxCancellation) the identity is not used. The value then falls
// back to the series as above, the derivative to the series of (a/(a+1)) M(a+1, a+2, z) (NIST 16.3.1). The
// orders exp-gamma prints, s in (0, 1), never get there: |w| > 30 > s + 1, and |Gamma(s, w)| is about
// |w|^(s-1) e^(-Re w), far from Gamma(s).

import (
	"math"
	"math/cmplx"
)

// kummerShiftedOrder reads the parameters of M(a, a+1, z): one real upper parameter a, not a nonpositive
// integer, and the lower one a+1.
func kummerShiftedOrder(a, b []complex128) (float64, bool) {
	if len(a) != 1 || len(b) != 1 || imag(a[0]) != 0 || imag(b[0]) != 0 {
		return 0, false
	}
	av := real(a[0])
	if math.IsNaN(av) || math.IsInf(av, 0) || math.Abs(real(b[0])-av-1) > 1e-14*math.Max(1, math.Abs(av)) {
		return 0, false
	}
	if av <= 0 && av == math.Trunc(av) {
		return 0, false
	}
	return av, true
}

// kummerShiftedMaxCancellation bounds max(|p|, |q|)/|p - q| for the differences of the file comment: at most four
// bits of the continued fraction's accuracy are given up.
const kummerShiftedMaxCancellation = 16.0

// kummerShiftedResolved reports p - q computed without losing more than kummerShiftedMaxCancellation of its size.
func kummerShiftedResolved(p, q complex128) bool {
	return cmplx.Abs(p-q)*kummerShiftedMaxCancellation >= math.Max(cmplx.Abs(p), cmplx.Abs(q))
}

// kummerShiftedLargeArgument reports |z| in the range of cmplxKummerShiftedLarge.
func kummerShiftedLargeArgument(z complex128) bool {
	return cmplx.Abs(z) > cmplxGammaUpperMaxAbs
}

// cmplxKummerShiftedLarge is M(a, a+1, z) by the identity of the file comment; ok=false when |z| <= |a| + 1, the
// continued fraction of Gamma(a, -z) does not converge, or Gamma(a) - Gamma(a, -z) cancels (see LARGE ORDERS).
func cmplxKummerShiftedLarge(a float64, z complex128) (complex128, bool) {
	w := -z
	if cmplx.Abs(w) <= math.Abs(a)+1 {
		return 0, false
	}
	g, ok := cmplxGammaCF(a, w)
	if !ok {
		return 0, false
	}
	full := complex(math.Gamma(a), 0)
	if !kummerShiftedResolved(full, g) {
		return 0, false
	}
	// For a large order w^(-a) can underflow (300^(-150)) while Gamma(a) is finite, or Gamma(a) overflow: the
	// product would be a wrong 0 or a NaN, so either leaves the series in charge.
	scale := cmplx.Pow(w, complex(-a, 0))
	if scale == 0 || cmplx.IsInf(scale) || cmplx.IsNaN(scale) || cmplx.IsInf(full) {
		return 0, false
	}
	v := complex(a, 0) * scale * (full - g)
	if cmplx.IsNaN(v) || cmplx.IsInf(v) {
		return 0, false
	}
	return v, true
}

// cmplxKummerShiftedDerivative is D_z M(a, a+1, z) = (a/z)(e^z - M) from the value M; ok=false when e^z - M
// cancels (see LARGE ORDERS).
func cmplxKummerShiftedDerivative(a float64, z, m complex128) (complex128, bool) {
	ez := cmplx.Exp(z)
	if !kummerShiftedResolved(ez, m) {
		return 0, false
	}
	return complex(a, 0) / z * (ez - m), true
}
