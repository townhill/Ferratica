package polynomial

// The remainder of the by-parts step for arcsec(u) and arccsc(u), u rational in x (bench F 468, arcsec(a+b*x)/x^4).
//
// On principal branches arcsec(u) = arccos(1/u), so d/dx arcsec(u) = u'/(u^2*r) with r = sqrt(1 - 1/u^2), and
// d/dx arccsc(u) = -u'/(u^2*r). The remainder INT V*w' dx of tryIntegrateInverseTrigTimesRationalIBP is then
// INT V*u'/(u*Y) dx with Y = u*r, and Y^2 = u^2 - 1: a rational function of x times ONE square root of u^2 - 1.
// Written with r instead, -b/(3*x^3*(a+b*x)^2*sqrt(1-1/(a+b*x)^2)) took 32 s, past the default 20 s limit.
//
// TRANSPORT. Y = u*r and the principal sqrt(u^2 - 1) are both roots of Y^2 = u^2 - 1, so they differ by a sign that
// is locally constant (Corless-Jeffrey, The Unwinding Number, p.28 and Theorem 5). The map Y -> -Y is an
// automorphism of K(x)(Y) that commutes with d/dx, so an antiderivative G(x, Y) of g(x, Y), computed with Y the
// principal sqrt(u^2 - 1), gives the antiderivative G(x, u*r) of g(x, u*r): every sqrt(u^2 - 1) (and every
// half-integer power of u^2 - 1) of the answer is replaced by u*r. This is the transport CLAUDE.md records for
// merged radicals. Any OTHER radical of the variable in the answer would not be transported, so its presence
// declines (the caller then uses the derivative as written). The caller still checks the final antiderivative
// numerically.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// inverseSecantByPartsRemainder returns INT V*w' dx for w = arcsec(u) or arccsc(u) with u rational in the
// variable, written with sqrt(1 - 1/u^2) as w' has it; ok is false for any other w or when the integral is not
// found.
func inverseSecantByPartsRemainder(w ast.Expr, V, variable string) (string, bool) {
	call, ok := w.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	sign := ""
	switch strings.ToLower(call.Callee.Name) {
	case "arcsec", "asec":
	case "arccsc", "acsc":
		sign = "-"
	default:
		return "", false
	}
	u := call.Args[0]
	if !exprDependsOnVariable(u, variable) || !isRationalFunctionOfVar(u, variable) {
		return "", false
	}
	uText := strings.TrimSpace(formatExpr(u))
	uPrime, err := DifferentiateString(uText, variable)
	if err != nil || strings.TrimSpace(uPrime) == "" {
		return "", false
	}
	// The cofactor of 1/sqrt(u^2 - 1) is split into partial fractions over Q(params)(x) (Bronstein, Symbolic
	// Integration I, Ch. 2.7) and each piece is integrated on its own: for arcsec(a+b*x)/x^4 the pieces c/x^j and
	// c/(a+b*x) take a fraction of a second each, the whole cofactor 8 to 26 s.
	cofactor, err := parseStandaloneExpr(fmt.Sprintf("%s(%s)*(%s)/(%s)", sign, V, uPrime, uText))
	if err != nil || cofactor == nil {
		return "", false
	}
	pieces, ok := inverseSecantCofactorPieces(V, sign, u, variable)
	if !ok {
		pieces = []string{formatExpr(cofactor)}
	}
	var sum ast.Expr
	for _, piece := range pieces {
		out, ok := sqrtRadicandTransported(fmt.Sprintf("(%s)/sqrt((%s)^2-1)", piece, uText), variable, uText)
		if !ok {
			return "", false
		}
		if sum == nil {
			sum = out
		} else {
			sum = &ast.BinaryExpr{Op: ast.BinaryAdd, Left: sum, Right: out}
		}
	}
	if sum == nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(sum)), true
}

// inverseSecantCofactorPieces splits sign*V*u'/u, u = alpha + beta*x, into partial fractions over Q(params)(x).
// The factorizer does not split a squarefree factor with parametric coefficients, so x*(x+1)*(a+b*x) would stay
// whole; the split is therefore done in two stages. First G = sign*V*beta is split (its denominator, from V,
// usually has rational coefficients), then each piece A/D^j against u by PartialFraction(A, [D, u], [j, 1]),
// which needs only gcd(D, u) = 1, and a polynomial piece P as P = Q*u + r. ok is false for any other u or when
// a step does not apply.
func inverseSecantCofactorPieces(V, sign string, u ast.Expr, variable string) ([]string, bool) {
	_, beta, affine := affineCoeffStringsFromExpr(u, variable)
	if !affine || radicalStringIsZero(beta) {
		return nil, false
	}
	gExpr, err := parseStandaloneExpr(fmt.Sprintf("%s(%s)*(%s)", sign, V, beta))
	if err != nil || gExpr == nil {
		return nil, false
	}
	b := NewFieldBuilder(variable)
	g, errG := b.BuildNormalized(gExpr)
	uf, errU := b.BuildNormalized(u)
	if errG != nil || errU != nil || g == nil || uf == nil || g.IsZero() || len(b.Field.Extensions) > 0 {
		return nil, false
	}
	uNum, errN := PolyMVToPolyOverFieldSafe(uf.Num, variable)
	uDen, errD := PolyMVToPolyOverFieldSafe(uf.Den, variable)
	if errN != nil || errD != nil || uDen.Degree() != 0 || uNum.Degree() != 1 || uDen.Const == nil || uDen.Const.IsZero() {
		return nil, false
	}
	uPoly := normalizePolyOverFieldInput(uNum.Mul(NewPolyOverFieldConst(uDen.Const.Inv())))
	var gParts []struct {
		num, den *PolyOverField
		power    int
	}
	if pf, err := FullPartialFraction(g.Simplify(), variable); err == nil && pf != nil {
		if pf.PolynomialPart != nil && !normalizePolyOverFieldInput(pf.PolynomialPart).IsZero() {
			gParts = append(gParts, struct {
				num, den *PolyOverField
				power    int
			}{pf.PolynomialPart, nil, 0})
		}
		for _, term := range pf.Terms {
			if term.Denominator == nil {
				return nil, false
			}
			for j, num := range term.Numerators {
				if num != nil && !normalizePolyOverFieldInput(num).IsZero() {
					gParts = append(gParts, struct {
						num, den *PolyOverField
						power    int
					}{num, term.Denominator, j + 1})
				}
			}
		}
	} else {
		return nil, false
	}
	format := func(num, den *PolyOverField, power int) string {
		if den == nil {
			return b.FormatWithSubstitution(num.String())
		}
		return b.FormatWithSubstitution(fmt.Sprintf("(%s)/(%s)^(%d)", num.String(), den.String(), power))
	}
	var pieces []string
	for _, part := range gParts {
		if part.den == nil {
			q, r, err := PolyDivide(part.num, uPoly)
			if err != nil {
				return nil, false
			}
			if q != nil && !normalizePolyOverFieldInput(q).IsZero() {
				pieces = append(pieces, format(q, nil, 0))
			}
			if r != nil && !normalizePolyOverFieldInput(r).IsZero() {
				pieces = append(pieces, format(r, uPoly, 1))
			}
			continue
		}
		if gcd, err := PolyGCD(part.den, uPoly); err != nil || gcd == nil || gcd.Degree() != 0 {
			return nil, false
		}
		pf, err := PartialFraction(part.num, []*PolyOverField{part.den, uPoly}, []int{part.power, 1})
		if err != nil || pf == nil {
			return nil, false
		}
		if pf.PolynomialPart != nil && !normalizePolyOverFieldInput(pf.PolynomialPart).IsZero() {
			pieces = append(pieces, format(pf.PolynomialPart, nil, 0))
		}
		for _, term := range pf.Terms {
			for j, num := range term.Numerators {
				if num != nil && !normalizePolyOverFieldInput(num).IsZero() {
					pieces = append(pieces, format(num, term.Denominator, j+1))
				}
			}
		}
	}
	return pieces, len(pieces) > 0
}

// sqrtRadicandTransported integrates integrand in variable and writes every sqrt(u^2 - 1), and every half-integer
// power of u^2 - 1, of the answer as u*sqrt(1 - 1/u^2) (the transport above). ok is false when the integral is not
// found or the answer has any other radical of the variable.
func sqrtRadicandTransported(integrand, variable, uText string) (ast.Expr, bool) {
	rem, err := integrateStringSentinel(integrand, variable)
	if err != nil || strings.TrimSpace(rem) == "" || rem == "Non-elementary integral" {
		return nil, false
	}
	parsed, err := parseStandaloneExpr(rem)
	if err != nil || parsed == nil {
		return nil, false
	}
	carrier, err := parseStandaloneExpr("(" + uText + ")*sqrt(1-1/(" + uText + ")^2)")
	if err != nil || carrier == nil {
		return nil, false
	}
	radicand := "((" + uText + ")^2-1)"
	isRadicand := func(e ast.Expr) bool {
		return radicalStringIsZero("(" + formatExpr(e) + ")-" + radicand)
	}
	foreign := false
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 &&
				exprDependsOnVariable(n.Args[0], variable) {
				if isRadicand(n.Args[0]) {
					return cloneExprAST(carrier)
				}
				foreign = true
				return e
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && exprDependsOnVariable(n.Left, variable) {
				k, isLit := rationalLiteralValue(n.Right)
				if !isLit {
					foreign = true
					return e
				}
				if !k.IsInt() {
					if k.Denom().Cmp(big.NewInt(2)) == 0 && isRadicand(n.Left) {
						return &ast.BinaryExpr{Op: ast.BinaryPow, Left: cloneExprAST(carrier),
							Right: ast.NewNumberLiteral(new(big.Rat).SetInt(k.Num()))}
					}
					foreign = true
					return e
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		}
		return e
	}
	out := walk(parsed)
	if foreign {
		return nil, false
	}
	return out, true
}
