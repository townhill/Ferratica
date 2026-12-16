package polynomial

// A symbolic binomial carrier times a rational function of x^N with nonlinear poles (RUBI 1.2.2.2 batch 21,
// lines 406-411):
//
//	x^6*(d+e*x^2)^q/(a+b*x^2+c*x^4),  (d+e*x^2)^q/(x^4*(a+b*x^2+c*x^4)).
//
// THE MATH. Let the integrand be C * x^k * B^q * S(x^N): B = A0 + A1*x^N carries the symbolic exponent q, x^k is
// a monomial, and S(t) is a product of integer powers of polynomials in t = x^N. Every polynomial factor of S
// is split into linear factors of t over K(r) exactly as in CASE G of integrate_quadratic_power_b21.go
// (quadratics by t - rho_+-, rho = (-q1 +- r)/(2*q2), r a stand-in for sqrt(D); binomials of degree 3, 4 by the
// exact roots of unity), and the Gauss partial-fraction reduction (integrate_gauss_rational_symbolic_power.go,
// the identities L_i = (b_i/b_j) L_j - D_ij/b_j and 1/(L_i L_j) = (b_i/L_i - b_j/L_j)/D_ij, formal in the atoms)
// writes S(t) = sum_l c_l t^l + sum_(i,j) c_(i,j)/(a_i + b_i t)^j. Each additive term
//
//	C * c * x^(k + N*l) * B^q   or   C * c * x^k * B^q * (a_i + b_i*x^N)^(-j)
//
// is a one- or two-binomial product in x^N, integrated by the binomial 2F1 / Appell F1 builders (NIST Handbook
// 15.5.1, 16.13.1 termwise; each certified on its own, the stand-ins acting as free constants). Substituting
// r = sqrt(D) makes the sum an antiderivative of the integrand; the caller certifies it against the ORIGINAL.

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

// gaussFraction is one term of a partial-fraction decomposition: coef * t^power (pole < 0) or
// coef / (a + b t)^order (pole = index of the base).
type gaussFraction struct {
	coef  ast.Expr
	power int
	pole  int
	order int
}

// gaussPartialFractionTerms decomposes prod (a_i + b_i t)^(e_i) by the Gauss reduction and returns the terms.
func gaussPartialFractionTerms(as, bs []ast.Expr, exps []int) ([]gaussFraction, bool) {
	pf := newGaussPartialFractions()
	scalars := make([]gaussBaseScalars, len(as))
	for i := range as {
		aRat, _ := evalNumericRationalConstant(as[i])
		bRat, _ := evalNumericRationalConstant(bs[i])
		if (aRat != nil && aRat.Sign() == 0) || (bRat != nil && bRat.Sign() == 0) {
			return nil, false
		}
		scalars[i] = gaussBaseScalars{a: pf.atomScalar(as[i], aRat), b: pf.atomScalar(bs[i], bRat)}
	}
	polyPart, fracPart, ok := pf.decompose(scalars, exps)
	if !ok {
		return nil, false
	}
	coefExpr := func(p gaussPoly) ast.Expr {
		neg, nums, dens := pf.polyParts(p)
		e := gaussQuotient(nums, dens)
		if neg {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
		}
		return e
	}
	var out []gaussFraction
	var degrees []int
	for l := range polyPart {
		degrees = append(degrees, l)
	}
	sort.Ints(degrees)
	for _, l := range degrees {
		if len(polyPart[l]) > 0 {
			out = append(out, gaussFraction{coef: coefExpr(polyPart[l]), power: l, pole: -1})
		}
	}
	var poles []gaussPoleKey
	for k := range fracPart {
		poles = append(poles, k)
	}
	sort.Slice(poles, func(i, j int) bool {
		if poles[i].base != poles[j].base {
			return poles[i].base < poles[j].base
		}
		return poles[i].order < poles[j].order
	})
	for _, k := range poles {
		if len(fracPart[k]) > 0 {
			out = append(out, gaussFraction{coef: coefExpr(fracPart[k]), pole: k.base, order: k.order})
		}
	}
	return out, len(out) > 0
}

// binomialCarrierPartialFractionCandidates returns the candidate answers of the class above (uncertified).
func binomialCarrierPartialFractionCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	ci, N := -1, 0
	k := int64(0)
	var constants []ast.Expr
	type polyRead struct {
		coeffs []ast.Expr
		exp    int64
	}
	var polys []polyRead
	for i, f := range factors {
		if !containsVariable(f.base, variable) {
			constants = append(constants, ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exponent())))
			continue
		}
		if sfbpKey(f.base) == variable {
			kk, ok := sfbpSmallInteger(f.exponent())
			if !ok {
				return nil
			}
			k += kk
			continue
		}
		coeffs, deg, ok := sharedFactorCoefficients(f.base, variable, eng)
		if !ok || deg < 1 {
			return nil
		}
		if !spIsIntegerExponent(f.exp) {
			if ci >= 0 || isRationalLiteralExpr(f.exp) || containsVariable(f.exp, variable) || !polyIsBinomialTop(coeffs[:deg+1]) || polyIndexGCD(coeffs) != deg {
				return nil
			}
			ci = i
			N = intGCD(N, deg)
			continue
		}
		e, _ := sfbpSmallInteger(f.exponent())
		polys = append(polys, polyRead{coeffs: coeffs, exp: e})
		N = intGCD(N, polyIndexGCD(coeffs))
	}
	if ci < 0 || len(polys) == 0 || N < 1 {
		return nil
	}
	// Linear factors of t = x^N over K(stand-ins).
	var as, bs []ast.Expr
	var exps []int
	scale := []ast.Expr{}
	roots := map[string]ast.Expr{} // stand-in -> value
	fresh := func(prefix string) string {
		name := freshVariableName(prefix, ast.NewMul(cloneExprAST(normal), ast.NewVar(variable)))
		for roots[name] != nil {
			name = freshVariableName(name, ast.NewVar(name))
		}
		roots[name] = sfbpZero() // reserved; the value is set by the caller
		return name
	}
	hasPole := false
	for _, pr := range polys {
		red := reducedCoefficients(pr.coeffs, N)
		lins, lead, ok := splitPolynomialOverStandIns(red, eng, fresh, roots)
		if !ok {
			return nil
		}
		scale = append(scale, ast.NewPower(lead, ast.NewInteger(big.NewInt(pr.exp))))
		for _, l := range lins {
			as, bs = append(as, l[0]), append(bs, l[1])
			exps = append(exps, int(pr.exp))
		}
		if pr.exp < 0 {
			hasPole = true
		}
	}
	if !hasPole {
		return nil
	}
	fractions, ok := gaussPartialFractionTerms(as, bs, exps)
	if !ok {
		return nil
	}
	xN := func() ast.Expr {
		if N == 1 {
			return ast.NewVar(variable)
		}
		return ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(int64(N))))
	}
	carrier := ast.NewPower(cloneExprAST(factors[ci].base), cloneExprAST(factors[ci].exp))
	var terms []ast.Expr
	for _, fr := range fractions {
		parts := append(cloneExprsAST(constants), cloneExprsAST(scale)...)
		parts = append(parts, fr.coef, cloneExprAST(carrier))
		if fr.pole < 0 {
			if e := k + int64(N*fr.power); e != 0 {
				parts = append(parts, ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(e))))
			}
		} else {
			if k != 0 {
				parts = append(parts, ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(k))))
			}
			base := ast.NewAdd(cloneExprAST(as[fr.pole]), ast.NewMul(cloneExprAST(bs[fr.pole]), xN()))
			parts = append(parts, ast.NewPower(base, ast.NewInteger(big.NewInt(int64(-fr.order)))))
		}
		terms = append(terms, buildMulFromFactors(parts))
	}
	ans, ok := powerProductSpecialSum(terms, variable, params)
	if !ok {
		return nil
	}
	G, okP := sfbpParse(ans)
	if !okP {
		return nil
	}
	for name, value := range roots {
		G = substituteSymbolAST(G, name, cloneExprAST(value))
	}
	return []string{formatExpr(G)}
}

// splitPolynomialOverStandIns writes sum_j red[j] t^j = lead * prod_i (a_i + b_i t) with linear factors over K
// extended by stand-in symbols (the CASE G identities): degree 1 as is; degree 2 by its roots (-q1 +- r)/(2 q2),
// r = sqrt(D) (a double root when D = 0); a binomial of degree 3 or 4 by R*zeta^j, R = (-q0/qd)^(1/d). It
// records each stand-in's value in roots; ok=false for any other polynomial.
func splitPolynomialOverStandIns(red []ast.Expr, eng *sfbpEngine, fresh func(string) string, roots map[string]ast.Expr) ([][2]ast.Expr, ast.Expr, bool) {
	deg := len(red) - 1
	one := sfbpOne()
	switch {
	case deg == 1:
		return [][2]ast.Expr{{cloneExprAST(red[0]), cloneExprAST(red[1])}}, sfbpOne(), true
	case deg == 2:
		q0, q1, q2 := red[0], red[1], red[2]
		disc := eng.tidy(ast.NewSub(ast.NewPower(cloneExprAST(q1), ast.NewInteger(big.NewInt(2))),
			ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(4)), cloneExprAST(q0)), cloneExprAST(q2))))
		twoQ2 := eng.tidy(ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(q2)))
		if sfbpIsZero(disc) {
			h := eng.tidy(ast.NewDiv(cloneExprAST(q1), cloneExprAST(twoQ2)))
			return [][2]ast.Expr{{h, one}, {cloneExprAST(h), sfbpOne()}}, cloneExprAST(q2), true
		}
		r := fresh("rq")
		roots[r] = ast.NewCall("sqrt", disc)
		var out [][2]ast.Expr
		for _, sign := range []int64{1, -1} {
			c0 := eng.tidy(ast.NewDiv(ast.NewSub(cloneExprAST(q1), ast.NewMul(ast.NewInteger(big.NewInt(sign)), ast.NewVar(r))), cloneExprAST(twoQ2)))
			out = append(out, [2]ast.Expr{c0, sfbpOne()})
		}
		return out, cloneExprAST(q2), true
	case (deg == 3 || deg == 4) && polyIsBinomialTop(red):
		R := fresh("Rq")
		ratio := eng.tidy(ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(red[0])}, cloneExprAST(red[deg])))
		roots[R] = ast.NewPower(ratio, ast.NewNumberLiteral(big.NewRat(1, int64(deg))))
		var out [][2]ast.Expr
		for _, z := range rootsOfUnityExact(deg) {
			out = append(out, [2]ast.Expr{ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVar(R)}, z), sfbpOne()})
		}
		return out, cloneExprAST(red[deg]), true
	}
	return nil, nil, false
}
