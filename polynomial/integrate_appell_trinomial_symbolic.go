package polynomial

// The trinomial Appell F1 route (integrate_appell_trinomial.go) with a SYMBOLIC exponent of x
// (Ferratica-fywtx; RUBI 1.2.2.2 (d*x)^m*(a+b*x^2+c*x^4)^p, 1.2.2.4
// (f*x)^m*(d+e*x^2)*(a+b*x^2+c*x^4)^(p/2), 1.2.3.2 (d*x)^m*(a+b*x^3+c*x^6)^p).
//
// THE MATH is that file's, unchanged. Lemma A (NIST Handbook of Mathematical Functions 2010, Ch.16,
// eq 16.13.1, p.413, differentiated termwise with (s)_N/(s+1)_N = s/(s+N) and the binomial series)
//
//	d/dx [ x^(nu+1)/(nu+1) F1(s; -p, -p; s+1; X_+, X_-) ] = x^nu (1 - X_+)^p (1 - X_-)^p,  s = (nu+1)/n,
//
// is a formal identity in nu, so nu = (rational) + (parameters) is as good as a rational nu: the
// excluded values s in {0,-1,-2,...} are never met by a form with a parameter (the generic
// assumption of the binomial route's symbolic exponent, absorbSymbolicXExponent). Lemma B (the
// locally constant ratio T^p/((1-X_+)^p (1-X_-)^p)) does not involve nu.
//
// UNITS. A factor (c*x)^E with a symbolic exponent E contributes E to nu, and the answer keeps
// (c*x)^E as written times x^(nu+1-E): the ratio (c*x)^E/x^E of principal powers has logarithmic
// derivative E/x - E/x = 0, hence is locally constant (Corless & Jeffrey, The Unwinding Number, SIGSAM
// Bulletin 30(2) (1996), Thm 1 p.30), and x^a/x^b = x^(a-b) is exact (one and the same Log x).
//
// Every piece is a Lemma A piece (no s is an integer), there is no pulled-back piece, and the answer
// ships only on the complex-AD certificate of appellF1TrinomialCandidate, with the symbolic
// exponent bound like any other parameter. ok=false is "not handled".

import (
	"math/big"

	"ferratica/ast"
)

// symbolicVarPower is a factor (c*x)^E, c free of x, with a symbolic exponent form E.
type symbolicVarPower struct {
	node ast.Expr // the factor as written
	form expForm
}

// hasSymbolicXExponent reports that the exponent of x carries a parameter.
func (in *trinomialIntegrand) hasSymbolicXExponent() bool {
	return len(in.muSym.coef) > 0
}

// absorbSymbolicXPower records the factor f = base^expSym when base is x or c*x (c free of x): the
// exponent joins the exponent of x, its rational part in mu and its parameter part in muSym (exact
// affine arithmetic, so parameters that cancel leave a rational exponent). handled=false means f
// is not such a factor; ok=false with handled=true declines the integrand.
func (in *trinomialIntegrand) absorbSymbolicXPower(f, base, expSym ast.Expr, variable string) (handled, ok bool) {
	if expSym == nil {
		return false, true
	}
	bare := isSymbolNamed(base, variable)
	if !bare {
		c, okC := homogeneousLinearCoeff(base, variable)
		if !okC || c == nil || exprDependsOnVariable(c, variable) {
			return false, true
		}
	}
	form, okF := parseExpForm(expSym)
	if !okF {
		return true, false
	}
	if in.muSym.coef == nil {
		in.muSym = newExpForm(nil)
	}
	in.mu.Add(in.mu, form.c)
	in.muSym = in.muSym.plus(form.plusConst(new(big.Rat).Neg(form.c)))
	if !bare {
		in.symUnits = append(in.symUnits, symbolicVarPower{node: f, form: form})
	}
	return true, true
}

// lemmaAPieceSymbolic is lemmaAPiece for a symbolic exponent of x (L = x only):
// coef * units * x^(nu+1-units' exponents)/(nu+1) * F1(s; -p, -p; s+1; X_+, X_-) * R, s = (nu+1)/n.
func (in *trinomialIntegrand) lemmaAPieceSymbolic(pc trinomialPiece, variable string) (ast.Expr, bool) {
	if in.tri.shift || !in.hasSymbolicXExponent() {
		return nil, false
	}
	one := big.NewRat(1, 1)
	nuPlus1 := in.muSym.plusConst(new(big.Rat).Add(pc.nu, one))
	s := nuPlus1.scaled(big.NewRat(1, in.tri.n))
	rat := new(big.Rat).Set(pc.rat)
	nums := append([]ast.Expr(nil), pc.nums...)
	dens := append([]ast.Expr(nil), pc.dens...)
	// 1/(nu+1), with a leading minus moved to the coefficient.
	den := nuPlus1
	if leadingTermSign(nuPlus1) < 0 {
		den = nuPlus1.neg()
		rat.Neg(rat)
	}
	dens = append(dens, den.expr())
	// The units as written and the remaining power of x.
	xExp := nuPlus1.clone()
	for _, sp := range in.scaled {
		xExp = xExp.plusConst(new(big.Rat).Neg(sp.r))
		nums = append(nums, cloneExprAST(sp.node))
	}
	for _, su := range in.symUnits {
		xExp = xExp.plus(su.form.neg())
		nums = append(nums, cloneExprAST(su.node))
	}
	if c, isRat := xExp.constant(); isRat {
		switch {
		case c.Sign() > 0:
			nums = append(nums, trinomialRadicalPower(ast.NewVariable(variable), c))
		case c.Sign() < 0:
			dens = append(dens, trinomialRadicalPower(ast.NewVariable(variable), new(big.Rat).Neg(c)))
		}
	} else {
		nums = append(nums, ast.NewPower(ast.NewVariable(variable), xExp.expr()))
	}
	negP := in.p.neg().expr()
	nums = append(nums, ast.NewCall("AppellF1", s.expr(), negP, cloneExprAST(negP), s.plusConst(one).expr(),
		in.tri.arg(1, false), in.tri.arg(-1, false)))
	nums, dens, ok := in.prefactor(rat, nums, dens)
	if !ok {
		return nil, false
	}
	return trinomialRenderProduct(rat, nums, dens), true
}
