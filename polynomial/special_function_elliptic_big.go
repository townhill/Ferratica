package polynomial

// Legendre's incomplete elliptic integrals in the extended 256-bit evaluator (rootsum_highprec_eval.go), for the
// high-precision recheck of verifyHypergeometricAnswerByComplexAD.
//
// WHY. An elliptic answer of RUBI 6.1.4, i*sqrt(a+b*sinh(e+f*x)^2)/sqrt(1+b*sinh(e+f*x)^2/a)*elliptic_e(i*(e+f*x), b/a)
// plus algebraic terms, is a sum of large terms whose derivative cancels to the integrand. With the parameter e at
// Euler's number (how a caller's text reads it) the float64 residual is 5e-8, between certification (1e-8) and
// refutation (1e-6), and the recheck at 256 bits had no elliptic integrals, so a correct answer stayed
// inconclusive.
//
// THE EVALUATION. As for Si/Ci (evalExtendedCall), the VALUE is lifted from the complex128 evaluators of
// cdEvalEllipticF / cdEvalEllipticE (the same functions, so the same branch conventions), and takes part in the
// caller's lift-sensitivity check; the DERIVATIVE factor is exact at 256 bits:
//
//	D_phi F(phi|m) = 1/sqrt(1 - m*sin(phi)^2),   D_phi E(phi|m) = sqrt(1 - m*sin(phi)^2)
//
// (DLMF 19.2.4, 19.2.5), with the principal square root closed on the top of the cut, as cmplxPlusZeroImag makes
// it in cdEval (rsBigSqrt reads a zero imaginary part as +0). The parameter m must be constant in the variable,
// as cdConstantEllipticParameter requires. Any evaluation the complex128 code declines is a decline here.

import (
	"math"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// ellipticBigCall reports whether a two-argument call is elliptic_f (isE false) or elliptic_e (isE true).
func ellipticBigCall(n *ast.CallExpr) (isE, ok bool) {
	if n.Callee == nil || len(n.Args) != 2 {
		return false, false
	}
	switch strings.ToLower(n.Callee.Name) {
	case "elliptic_f", "ellipticf":
		return false, true
	case "elliptic_e", "elliptice":
		return true, true
	}
	return false, false
}

// evalEllipticFE evaluates elliptic_f(phi, m) or elliptic_e(phi, m); see the file comment.
func (env *rsBigEnv) evalEllipticFE(n *ast.CallExpr, isE bool) (rsBigDual, bool) {
	m, ok := env.eval(n.Args[1])
	if !ok || !m.d.isZero() {
		return rsBigDual{}, false
	}
	mc, ok := m.v.c128()
	if !ok {
		return rsBigDual{}, false
	}
	mBig := m.v
	if math.Abs(imag(mc)) <= 1e-15 {
		// cdConstantEllipticParameter drops such an imaginary part: a real m keeps the real conventions.
		mc = complex(real(mc), 0)
		mBig = rsBigComplex{m.v.re, rsBFloat()}
	}
	phi, ok := env.eval(n.Args[0])
	if !ok {
		return rsBigDual{}, false
	}
	value, ok := env.lift(phi.v, func(z complex128) complex128 {
		var v complex128
		var valid bool
		if isE {
			v, valid = cmplxEllipticEComplexM(z, mc)
		} else {
			v, valid = cmplxEllipticFPiComplexM(z, 0, mc, false)
		}
		if !valid {
			return cmplx.NaN()
		}
		return v
	})
	if !ok {
		return rsBigDual{}, false
	}
	if phi.d.isZero() {
		return rsBigDual{value, rsBigZero()}, true
	}
	s, _, ok := env.bigSinCos(phi.v)
	if !ok {
		return rsBigDual{}, false
	}
	root := rsBigSqrt(ellipticBigRadicand(mBig, rsBigMul(s, s)))
	if isE {
		return rsBigDual{value, rsBigMul(root, phi.d)}, true
	}
	derivative, ok := rsBigDiv(phi.d, root)
	if !ok {
		return rsBigDual{}, false // a branch point of the integrand: a decline, never a mismatch
	}
	return rsBigDual{value, derivative}, true
}

// ellipticBigRadicand is D = 1 - m*s2, exactly real where it is real up to rounding (ellipticRadicand). The value, which
// is evaluated first, is declined where the side of the cut is not decided.
func ellipticBigRadicand(m, s2 rsBigComplex) rsBigComplex {
	return rsBigSnapRealAxis(rsBigSub(rsBigOne(), rsBigMul(m, s2)))
}

// ellipticBigPiCall reports a three-argument elliptic_pi(n, phi, m) call.
func ellipticBigPiCall(n *ast.CallExpr) bool {
	if n.Callee == nil || len(n.Args) != 3 {
		return false
	}
	name := strings.ToLower(n.Callee.Name)
	return name == "elliptic_pi" || name == "ellipticpi"
}

// evalEllipticPi evaluates elliptic_pi(nu, phi, m) like evalEllipticFE: the VALUE is lifted from complex128
// (cmplxEllipticFPiComplexM, the function cdEvalEllipticPi uses, so the same branch conventions) and takes part
// in the lift-sensitivity check; the DERIVATIVE factor is exact at 256 bits,
//
//	D_phi Pi(nu; phi|m) = 1/((1 - nu sin(phi)^2) sqrt(1 - m sin(phi)^2))      (DLMF 19.2.7),
//
// nu and m constant in the variable. Without this the recheck of every elliptic answer with a Pi term was
// inconclusive (RUBI 1.1.2.3 row 1/((a+b x^2)(c+d x^2)^(5/2)(e+f x^2)^(3/2)), whose float64 residual with e at
// Euler's number is 1.3e-6).
func (env *rsBigEnv) evalEllipticPi(n *ast.CallExpr) (rsBigDual, bool) {
	nu, ok := env.eval(n.Args[0])
	if !ok || !nu.d.isZero() {
		return rsBigDual{}, false
	}
	m, ok := env.eval(n.Args[2])
	if !ok || !m.d.isZero() {
		return rsBigDual{}, false
	}
	nuc, ok1 := nu.v.c128()
	mc, ok2 := m.v.c128()
	if !ok1 || !ok2 {
		return rsBigDual{}, false
	}
	mBig := m.v
	if math.Abs(imag(mc)) <= 1e-15 {
		mc = complex(real(mc), 0)
		mBig = rsBigComplex{m.v.re, rsBFloat()}
	}
	phi, ok := env.eval(n.Args[1])
	if !ok {
		return rsBigDual{}, false
	}
	value, ok := env.lift(phi.v, func(z complex128) complex128 {
		v, valid := cmplxEllipticFPiComplexM(z, nuc, mc, true)
		if !valid {
			return cmplx.NaN()
		}
		return v
	})
	if !ok {
		return rsBigDual{}, false
	}
	if phi.d.isZero() {
		return rsBigDual{value, rsBigZero()}, true
	}
	s, _, ok := env.bigSinCos(phi.v)
	if !ok {
		return rsBigDual{}, false
	}
	s2 := rsBigMul(s, s)
	root := rsBigSqrt(ellipticBigRadicand(mBig, s2))
	q := rsBigSub(rsBigOne(), rsBigMul(nu.v, s2))
	den := rsBigMul(q, root)
	derivative, ok := rsBigDiv(phi.d, den)
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{value, derivative}, true
}
