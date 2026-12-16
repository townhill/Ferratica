package polynomial

// The even reduction of a chart image U^mu (1+U)^nu (1-U)^nu (lambda + kappa U)^(-k) with equal non-integer
// exponents nu of 1+U and 1-U, a non-integer mu, and a negative integer power of a fourth linear form (RUBI batch
// 24, 4.5.1.2 (d*tan(e+f*x))^n/(a+b*sec(e+f*x)): four forms are beyond Appell F1). Exactly,
//
//	(lambda + kappa U)^(-k) = (lambda - kappa U)^k / (lambda^2 - kappa^2 U^2)^k,
//
// and each monomial U^(mu+j) of (lambda - kappa U)^k leaves U^(mu+j) (1-U^2)^nu (lambda^2 - kappa^2 U^2)^(-k),
// a function of s = U^2 times U^(mu+j): with sigma = (mu+j+1)/2 and c = kappa^2/lambda^2, NIST Handbook 16.13.1
// differentiated termwise (as in integrate_trig_linear_chart.go) gives
//
//	d/ds [s^sigma/sigma F1(sigma; -nu, k; sigma+1; s, c s)] = s^(sigma-1) (1-s)^nu (1 - c s)^(-k),
//
// and ds = 2U dU, so (1/2) lambda^(-2k) (U^2)^sigma/sigma F1(...) is a primitive of U^(mu+j) (1-U^2)^nu
// (lambda^2 - kappa^2 U^2)^(-k) up to the locally constant ratios U^(mu+j+1)/(U^2)^sigma and
// (1+U)^nu (1-U)^nu/(1-U^2)^nu (zero logarithmic derivatives; Corless-Jeffrey, The Unwinding Number,
// Thm 1-5), which are written into the answer. The route's certificate decides.

import (
	"math/big"

	"ferratica/ast"
)

// trigChartEvenMaxK bounds the power k of the fourth form.
const trigChartEvenMaxK = 4

// evenizedPrimitive returns the primitive (in U) of the image, or ok=false outside the class above.
func (in *trigChartIntegrand) evenizedPrimitive(uSym ast.Expr) (ast.Expr, bool) {
	if in.mono == nil || in.extra == nil || len(in.cofactor) != 1 || !in.cofactor[0].isOne() {
		return nil, false
	}
	nu := in.plus
	if formatExpr(nu.expr()) != formatExpr(in.minus.expr()) || nu.isRationalInteger() {
		return nil, false
	}
	kNeg, ok := in.extra.exp.constant()
	if !ok || !kNeg.IsInt() || kNeg.Sign() >= 0 || kNeg.Cmp(big.NewRat(-trigChartEvenMaxK, 1)) < 0 {
		return nil, false
	}
	k := -kNeg.Num().Int64()
	lambda, kappa := in.extra.lambda, in.extra.mu
	if !sicfNonzero(lambda) || !sicfNonzero(kappa) {
		return nil, false
	}
	lamAST, ok1 := trigChartParse(lambda)
	c, ok2 := trigChartParse(sicfDiv(sicfMul(kappa, kappa), sicfMul(lambda, lambda)))
	if !ok1 || !ok2 {
		return nil, false
	}
	one := func() ast.Expr { return ast.NewInteger(big.NewInt(1)) }
	two := func() ast.Expr { return ast.NewInteger(big.NewInt(2)) }
	u2 := func() ast.Expr { return ast.NewPower(cloneExprAST(uSym), two()) }
	nuE := nu.expr()
	// (1+U)^nu (1-U)^nu / (1-U^2)^nu
	pairUnit := ast.NewDiv(
		ast.NewMul(ast.NewPower(ast.NewAdd(one(), cloneExprAST(uSym)), cloneExprAST(nuE)), ast.NewPower(ast.NewSub(one(), cloneExprAST(uSym)), cloneExprAST(nuE))),
		ast.NewPower(ast.NewSub(one(), u2()), cloneExprAST(nuE)))
	var total ast.Expr
	binom := big.NewInt(1)
	for j := int64(0); j <= k; j++ {
		if j > 0 {
			binom.Mul(binom, big.NewInt(k-j+1))
			binom.Quo(binom, big.NewInt(j))
		}
		// coefficient C(k,j) lambda^(k-j) (-kappa)^j
		coef := sicfMulRat(sicfInt(1), new(big.Rat).SetInt(binom))
		for i := int64(0); i < k-j; i++ {
			coef = sicfMul(coef, lambda)
		}
		for i := int64(0); i < j; i++ {
			coef = sicfMul(coef, sicfNeg(kappa))
		}
		if !sicfNonzero(coef) {
			continue
		}
		coefAST, ok := trigChartParse(coef)
		if !ok {
			return nil, false
		}
		muJ := in.mono.exp.plusConst(big.NewRat(j, 1))
		sigma := muJ.plusConst(big.NewRat(1, 1)).scaled(big.NewRat(1, 2))
		if sigma.isNonpositiveInteger() || sigma.isZero() {
			return nil, false
		}
		sE := sigma.expr()
		f1 := ast.NewCall("AppellF1", cloneExprAST(sE), ast.NewMul(ast.NewInteger(big.NewInt(-1)), cloneExprAST(nuE)), ast.NewInteger(big.NewInt(k)),
			ast.NewAdd(cloneExprAST(sE), one()), u2(), ast.NewMul(cloneExprAST(c), u2()))
		monoUnit := ast.NewDiv(ast.NewPower(cloneExprAST(uSym), muJ.plusConst(big.NewRat(1, 1)).expr()), ast.NewPower(u2(), cloneExprAST(sE)))
		scale := ast.NewDiv(one(), ast.NewMul(two(), ast.NewPower(lamAST, ast.NewInteger(big.NewInt(2*k)))))
		term := ast.NewMul(coefAST, ast.NewMul(scale, ast.NewMul(cloneExprAST(pairUnit), ast.NewMul(monoUnit,
			ast.NewMul(ast.NewDiv(ast.NewPower(u2(), cloneExprAST(sE)), cloneExprAST(sE)), f1)))))
		if total == nil {
			total = term
		} else {
			total = ast.NewAdd(total, term)
		}
	}
	return total, total != nil
}
