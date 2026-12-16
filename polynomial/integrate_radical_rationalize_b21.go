package polynomial

// Two exact rationalizations of one square root (RUBI 1.3 batch 21, lines 561, 562, 656):
//
//	x^m/(a*c+b*c*x^n+d*sqrt(a+b*x^n))      (conjugate:  1/(P + Q*s) = (P - Q*s)/(P^2 - Q^2*B),  s = sqrt(B))
//	(a+b*sqrt(c+d*x))^p/x                  (pullback:   u = sqrt(c+d*x), x = (u^2-c)/d, dx = 2*u/d du)
//
// CONJUGATE. With s = sqrt(B) as written, s^2 = B exactly, so (P + Q*s)*(P - Q*s) = P^2 - Q^2*B is an identity and
// R/(P + Q*s) = R*P/(P^2 - Q^2*B) - R*Q*s/(P^2 - Q^2*B): two terms without the sum in the denominator, each
// integrated by the termwise cases (integrate_quadratic_power_b21.go: direct cases and pullbacks), each certified
// on its own term.
//
// PULLBACK. When every occurrence of x is polynomial or inside sqrt(L), L = c + d*x linear, put u = sqrt(L) (the
// radical as written, so sqrt(L) = u EXACTLY): x = (u^2 - c)/d and dx = 2*u/d du are rational identities, the image
// is integrated by the direct cases in u, and G(sqrt(L)) is an antiderivative (dG/dx = G'(u)*du/dx, du/dx = d/(2u)).
// The caller certifies every answer against the ORIGINAL integrand.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// radicalRationalizeCandidates returns the candidates of both rationalizations (uncertified).
func radicalRationalizeCandidates(parsed ast.Expr, variable string, params []string) []string {
	out := conjugateRationalizeCandidates(parsed, variable, params)
	return append(out, linearRadicalPullbackCandidates(parsed, variable, params)...)
}

func conjugateRationalizeCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	for i, f := range factors {
		if k, ok := sfbpSmallInteger(f.exponent()); !ok || k != -1 {
			continue
		}
		var terms []ast.Expr
		eulerAdditiveTerms(f.base, false, &terms)
		var P, Q []ast.Expr
		var rad ast.Expr
		for _, t := range terms {
			call, coef, ok := eulerSqrtTerm(t, variable)
			if !ok {
				P = append(P, t)
				continue
			}
			if rad != nil && sfbpKey(call) != sfbpKey(rad) {
				rad = nil
				break
			}
			rad = call
			Q = append(Q, coef)
		}
		if rad == nil || len(P) == 0 || len(Q) == 0 {
			continue
		}
		p, q := buildSumAST(P), buildSumAST(Q)
		B := rad.(*ast.CallExpr).Args[0]
		den := eng.tidy(ast.NewSub(ast.NewPower(cloneExprAST(p), ast.NewInteger(big.NewInt(2))),
			ast.NewMul(ast.NewPower(cloneExprAST(q), ast.NewInteger(big.NewInt(2))), cloneExprAST(B))))
		var rest []ast.Expr
		for j, g := range factors {
			if j != i {
				rest = append(rest, ast.NewPower(cloneExprAST(g.base), cloneExprAST(g.exponent())))
			}
		}
		minusOne := func() ast.Expr { return ast.NewInteger(big.NewInt(-1)) }
		t1 := buildMulFromFactors(append(cloneExprsAST(rest), cloneExprAST(p), ast.NewPower(cloneExprAST(den), minusOne())))
		t2 := buildMulFromFactors(append(cloneExprsAST(rest), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(q)}, cloneExprAST(rad),
			ast.NewPower(cloneExprAST(den), minusOne())))
		// P = k*B (k free of x): P^2 - Q^2*B = B*(k^2*B - Q^2) exactly, so the terms are k/(k^2*B - Q^2) and
		// -Q*B^(-1/2)/(k^2*B - Q^2) (s/B = B^(-1/2) for the principal root), binomial products in the radicand's atom.
		if k := eng.tidy(ast.NewDiv(cloneExprAST(p), cloneExprAST(B))); !containsVariable(k, variable) && !sfbpIsZero(k) {
			den2 := eng.tidy(ast.NewSub(ast.NewMul(ast.NewPower(cloneExprAST(k), ast.NewInteger(big.NewInt(2))), cloneExprAST(B)),
				ast.NewPower(cloneExprAST(q), ast.NewInteger(big.NewInt(2)))))
			t1 = buildMulFromFactors(append(cloneExprsAST(rest), cloneExprAST(k), ast.NewPower(cloneExprAST(den2), minusOne())))
			t2 = buildMulFromFactors(append(cloneExprsAST(rest), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(q)},
				ast.NewPower(cloneExprAST(B), ast.NewNumberLiteral(big.NewRat(-1, 2))), ast.NewPower(den2, minusOne())))
		}
		var parts []string
		for _, term := range []ast.Expr{t1, t2} {
			ans, ok := rationalizedTermAnswer(term, variable, params)
			if !ok {
				return nil
			}
			parts = append(parts, "("+ans+")")
		}
		return []string{strings.Join(parts, "+")}
	}
	return nil
}

// rationalizedTermAnswer integrates one term by the direct cases, the pullbacks and the termwise split, the first
// candidate certified on the term itself.
func rationalizedTermAnswer(term ast.Expr, variable string, params []string) (string, bool) {
	text := sfbpKey(term)
	cands := quadraticPowerDirectCandidates(term, variable, params)
	cands = append(cands, powerPullbackCandidates(term, variable, params)...)
	cands = append(cands, symbolicPowerPullbackCandidates(term, variable, params)...)
	cands = append(cands, termwisePowerCandidates(term, variable, params)...)
	for i, c := range cands {
		if i >= 2*maxSympowCandidatesChecked {
			break
		}
		if verifyHypergeometricAnswerByComplexAD(text, c, variable).Certifies() {
			return c, true
		}
	}
	return "", false
}

func linearRadicalPullbackCandidates(parsed ast.Expr, variable string, params []string) []string {
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	var rad *ast.CallExpr
	ok := true
	var find func(ast.Expr)
	find = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && v.Callee.Name == "sqrt" && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				if rad != nil && sfbpKey(rad) != sfbpKey(v) {
					ok = false
				}
				rad = v
				return
			}
			for _, a := range v.Args {
				find(a)
			}
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Right, variable) {
				ok = false
			}
			find(v.Left)
			find(v.Right)
		case *ast.UnaryExpr:
			find(v.Expr)
		}
	}
	find(parsed)
	if !ok || rad == nil {
		return nil
	}
	c0, d1, okL := spLinearParts(rad.Args[0], variable, eng)
	if !okL {
		return nil
	}
	u := freshVariableName("u", ast.NewMul(cloneExprAST(parsed), ast.NewVar(variable)))
	marker := freshVariableName("Sq", ast.NewMul(cloneExprAST(parsed), ast.NewVar(u)))
	replaced := replaceSubtreeByKey(cloneExprAST(parsed), sfbpKey(rad), ast.NewVar(marker))
	xOfU := ast.NewDiv(ast.NewSub(ast.NewPower(ast.NewVar(u), ast.NewInteger(big.NewInt(2))), cloneExprAST(c0)), cloneExprAST(d1))
	image := substituteSymbolAST(substituteSymbolAST(replaced, variable, xOfU), marker, ast.NewVar(u))
	if containsVariable(image, variable) {
		return nil
	}
	image = ast.NewMul(image, ast.NewDiv(ast.NewMul(ast.NewInteger(big.NewInt(2)), ast.NewVar(u)), cloneExprAST(d1)))
	var out []string
	for _, text := range quadraticPowerDirectCandidates(image, u, params) {
		G, okP := sfbpParse(text)
		if !okP {
			continue
		}
		out = append(out, formatExpr(substituteSymbolAST(G, u, cloneExprAST(rad))))
	}
	return out
}
