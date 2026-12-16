package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// U=(c+d*x)^(1/k), k a nonzero integer (including reciprocal roots),
// has the exact rational inverse x=(U^k-c)/d. Its Jacobian is
// (k/d)*U^(k-1). Retain the original root on substitution back; the inverse
// identity involves integer powers only (Bronstein Lemma 3.2.2, p.81).
func rationalAffinePowerTrigPrimitive(expr ast.Expr, variable string) (string, bool) {
	d, ok := sicfDecompose(expr, variable)
	if !ok {
		return "", false
	}
	parts, ok := sicfSplitTheta(d.theta, variable)
	if !ok || parts.q.Sign() == 0 {
		return "", false
	}
	inverse := new(big.Rat).Inv(parts.q)
	if !inverse.IsInt() || !inverse.Num().IsInt64() {
		return "", false
	}
	base, ok := sicfPoly(parts.base, variable, 1)
	if !ok || len(base) != 2 || !sicfNonzero(base[1]) {
		return "", false
	}
	uVar := freshVariableName("trigRootU", expr)
	u := ast.NewVariable(uVar)
	parse := func(s string) ast.Expr {
		e, _ := parseStandaloneExpr(s)
		return e
	}
	alpha, beta := parse(base[0].text()), parse(base[1].text())
	if alpha == nil || beta == nil {
		return "", false
	}
	k := inverse.Num().Int64()
	xOfU := ast.NewDiv(ast.NewSub(ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(inverse)), alpha), cloneExprAST(beta))
	jac := ast.NewMul(ast.NewDiv(ast.NewNumberLiteral(inverse), beta), ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(k-1, 1))))
	cofactor := ast.Expr(jac)
	for _, factor := range d.cof {
		if !factor.q.IsInt() {
			return "", false
		}
		image := substituteSymbolAST(cloneExprAST(factor.base), variable, xOfU)
		cofactor = ast.NewMul(cofactor, ast.NewPower(image, ast.NewNumberLiteral(factor.q)))
	}
	if coeff := parse(d.K.text()); coeff != nil {
		cofactor = ast.NewMul(coeff, cofactor)
	} else {
		return "", false
	}
	fb := NewFieldBuilder(uVar)
	rf, err := fb.BuildNormalized(cofactor)
	if err != nil || rf == nil || len(fb.Field.Extensions) != 0 {
		return "", false
	}
	rationalAST := parse(fb.FormatWithSubstitution(rf.String()))
	if rationalAST == nil {
		return "", false
	}
	var answers []string
	for power, coeff := range d.tp {
		if coeff.isZero() {
			continue
		}
		linear := sicfLinearise(d.kind, power)
		if power == 0 {
			linear = []sicfLinTerm{{w: big.NewRat(1, 1), kind: sicfConst}}
		}
		for _, term := range linear {
			scale := parse(sicfMulRat(coeff, term.w).text())
			if scale == nil {
				return "", false
			}
			piece := ast.NewMul(scale, cloneExprAST(rationalAST))
			var answer string
			if term.kind == sicfConst {
				answer, err = trigLinInner(piece, uVar, extractSymbolicParams(piece, uVar))
				if err != nil {
					return "", false
				}
			} else {
				phase := parse(sicfPhaseArg(sicfMul(sicfInteger(term.j), parts.a), sicfMul(sicfInteger(term.j), parts.b), uVar))
				if phase == nil {
					return "", false
				}
				piece = ast.NewMul(piece, ast.NewCall(sicfFn(term.kind), phase))
				answer, ok = rationalAffineTrigPrimitive(piece, uVar)
				if !ok {
					return "", false
				}
			}
			parsed := parse(answer)
			if parsed == nil {
				return "", false
			}
			root := ast.NewPower(cloneExprAST(parts.base), ast.NewNumberLiteral(parts.q))
			answers = append(answers, "("+formatExpr(substituteSymbolAST(parsed, uVar, root))+")")
		}
	}
	if len(answers) == 0 {
		return "", false
	}
	return strings.Join(answers, " + "), true
}
