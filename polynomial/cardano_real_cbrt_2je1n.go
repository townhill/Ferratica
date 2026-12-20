package polynomial

import (
	"fmt"
	"math/big"
)

// One notation for cube roots (Ferratica-2je1n, Ferratica-h65e2).
//
// cbrt(z) is the PRINCIPAL cube root everywhere in this CAS (evalf, cdEval, the 256-bit evaluator):
// for a negative real z it is the complex number |z|^(1/3)*exp(i*pi/3), not the real root. Cardano's
// formula for a cubic with one real root (delta > 0) needs the REAL cube roots u, v of the two real
// radicands A + sqrt(delta) and A - sqrt(delta): only then is u*v = -p/3, and only then is u + v a
// root. The emitters therefore print the real cube root of a negative real r as -cbrt(-r), which has
// that value under the principal reading. The sign of r is decided exactly in rational arithmetic.

// ratPlusSqrtSign returns the sign of a + sgn*sqrt(d) for rational a and d >= 0, sgn = +1 or -1.
// Exact: when a and sgn*sqrt(d) have opposite signs the comparison |a| vs sqrt(d) is a^2 vs d.
func ratPlusSqrtSign(a *big.Rat, sgn int, d *big.Rat) int {
	if d.Sign() == 0 {
		return a.Sign()
	}
	if a.Sign() == 0 || a.Sign() == sgn {
		return sgn
	}
	switch new(big.Rat).Mul(a, a).Cmp(d) {
	case 1:
		return a.Sign()
	case -1:
		return sgn
	}
	return 0
}

// realCbrtOfRatPlusSqrtText prints the REAL cube root of r = a + sgn*sqrt(d) (rational a, d >= 0)
// so that it has that value under the principal cbrt: cbrt(r) for r >= 0 and (-cbrt(-r)) for r < 0.
func realCbrtOfRatPlusSqrtText(a *big.Rat, sgn int, d *big.Rat) string {
	op, negOp := "+", "-"
	if sgn < 0 {
		op, negOp = "-", "+"
	}
	if ratPlusSqrtSign(a, sgn, d) >= 0 {
		return fmt.Sprintf("cbrt(%s %s sqrt(%s))", ratExpr(a), op, ratExpr(d))
	}
	return fmt.Sprintf("(-cbrt(%s %s sqrt(%s)))", ratExpr(rootRatNeg(a)), negOp, ratExpr(d))
}

// realCbrtOfRatText prints the REAL cube root of the rational m under the principal cbrt.
func realCbrtOfRatText(m *big.Rat) string {
	if m.Sign() >= 0 {
		return fmt.Sprintf("cbrt(%s)", ratExpr(m))
	}
	return fmt.Sprintf("(-cbrt(%s))", ratExpr(rootRatNeg(m)))
}
