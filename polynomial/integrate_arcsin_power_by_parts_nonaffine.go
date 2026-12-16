package polynomial

// x^m * (a + b*arcsin(u)) and the arccos mirror with u = c*x^n or u = c + d*x^N, by parts against V = x^(m+1)/(m+1)
// (RUBI batch 24: x^2*(a+b*arcsin(c*x^n)), (a+b*arcsin(c*x^2))/x^4, x^4*(a+b*arcsin(c+d*x^2)), ...).
//
//	int x^m W = x^(m+1) W/(m+1) - s/(m+1) int x^(m+1) u'/sqrt(1-u^2),   W' = s u'/sqrt(1-u^2),  s = +1 (arcsin), -1 (arccos).
//
// u = c*x^n (n symbolic or a nonzero rational): the remainder is c*n*x^(m+n) (1 - c^2 x^(2n))^(-1/2), and with
// q = m+n, termwise differentiation of the binomial series (NIST Handbook 16.2.1, DLMF 15.2.1, 15.4.6) gives
//
//	d/dx [ x^(q+1)/(q+1) 2F1(1/2, (q+1)/(2n); (q+1)/(2n)+1; c^2 x^(2n)) ] = x^q (1 - c^2 x^(2n))^(-1/2),
//
// because ((q+1)/(2n))_k/((q+1)/(2n)+1)_k = (q+1)/(q+1+2nk). (x^n)^2 = x^(2n) exactly for principal powers.
//
// u = c + d*x^N (N a nonzero integer): 1 - u^2 = (1-c-d x^N)(1+c+d x^N), so the remainder is the product of two
// binomials in x^N times the locally constant unit eps = sqrt(1-c-d x^N) sqrt(1+c+d x^N)/sqrt(1-u^2) (zero
// logarithmic derivative; Corless-Jeffrey, The Unwinding Number, Thm 5 p.31), written out in the answer. The
// product of two binomials is integrated by the Appell F1 builder of integrate_binomial_hypergeometric.go (NIST
// Handbook 16.13.1) and its answer carries its own certificate.
//
// ACCEPTANCE as in integrate_arcsin_power_by_parts.go: complex-AD certificate against the ORIGINAL integrand plus
// the real-axis check. Only degree <= 1 in W; m + 1 = 0 (a logarithm) declines.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// asbpNonAffine is the decomposition K * x^m * (c0 + c1 W) with the argument split as u = alpha0 + alpha1*x^N.
type asbpNonAffine struct {
	k      []ast.Expr
	c0, c1 string
	w      *ast.CallExpr
	canon  string
	m      asbpExp
	u      ast.Expr
	alpha0 ast.Expr // nil for the monomial argument
	alpha1 ast.Expr
	n      asbpExp
}

// asbpSplitArgument writes u = alpha0 + alpha1*x^N with x-free alpha's.
func asbpSplitArgument(u ast.Expr, variable string) (a0, a1 ast.Expr, n asbpExp, ok bool) {
	var terms []appellSignedTerm
	appellCollectSignedTerms(u, false, &terms)
	for _, t := range terms {
		if !exprDependsOnVariable(t.expr, variable) {
			a0 = appellAccumulate(a0, t.neg, cloneExprAST(t.expr))
			continue
		}
		if a1 != nil {
			return nil, nil, n, false
		}
		var coef []ast.Expr
		var pw ast.Expr
		for _, f := range flattenMulFactors(t.expr) {
			if exprDependsOnVariable(f, variable) {
				if pw != nil {
					return nil, nil, n, false
				}
				pw = f
				continue
			}
			coef = append(coef, f)
		}
		base, ex, okp := asbpPowerOf(pw, variable)
		if pw == nil || !okp || !isSymbolNamed(base, variable) {
			return nil, nil, n, false
		}
		n = ex
		if len(coef) == 0 {
			a1 = ast.NewNumberLiteral(big.NewRat(1, 1))
		} else {
			a1 = buildMulFromFactors(coef)
		}
		if t.neg {
			a1 = negateExprAST(a1)
		}
	}
	if a1 == nil || (n.rat != nil && n.rat.Sign() == 0) {
		return nil, nil, n, false
	}
	return a0, a1, n, true
}

func asbpDecomposeNonAffine(expr ast.Expr, variable string) (*asbpNonAffine, bool) {
	calls := collectNonSqrtCalls(expr)
	if len(calls) == 0 || calls[0].Callee == nil || len(calls[0].Args) != 1 {
		return nil, false
	}
	w := calls[0]
	canon := asbpCanon(w.Callee.Name)
	wKey := formatExpr(w)
	if canon == "" {
		return nil, false
	}
	for _, c := range calls {
		if formatExpr(c) != wKey {
			return nil, false
		}
	}
	out := &asbpNonAffine{w: w, canon: canon, u: w.Args[0], m: asbpExpOfRat(new(big.Rat))}
	var lin ast.Expr
	havePower := false
	for _, f := range flattenMulFactors(expr) {
		switch {
		case exprMentionsSubexpr(f, wKey):
			if lin != nil {
				return nil, false
			}
			lin = f
		case !exprDependsOnVariable(f, variable):
			out.k = append(out.k, f)
		default:
			base, ex, ok := asbpPowerOf(f, variable)
			if !ok || havePower || !isSymbolNamed(base, variable) {
				return nil, false
			}
			havePower = true
			out.m = ex
		}
	}
	if lin == nil {
		return nil, false
	}
	poly, ok := asbpPolyInW(lin, wKey, variable)
	if !ok || poly[2] != nil {
		return nil, false
	}
	t := asbpPolyTexts(poly)
	out.c0, out.c1 = t[0], t[1]
	if out.c1 == "" {
		return nil, false
	}
	a0, a1, n, ok := asbpSplitArgument(out.u, variable)
	if !ok {
		return nil, false
	}
	out.alpha0, out.alpha1, out.n = a0, a1, n
	return out, true
}

// asbpComputeNonAffine assembles the answer text; ok = false is a decline.
func asbpComputeNonAffine(sh *asbpNonAffine, variable string) (string, bool) {
	m1 := sh.m.plus(1)
	if m1.rat != nil && m1.rat.Sign() == 0 {
		return "", false
	}
	s := "1"
	if sh.canon == "arccos" {
		s = "(-1)"
	}
	x := variable
	wText := formatExpr(sh.w)
	var remainder string
	switch {
	case sh.alpha0 == nil || radicalStringIsZero(formatExpr(sh.alpha0)):
		// u = c*x^n.
		n := sh.n
		q1 := asbpExp{rat: nil, txt: ""}
		if sh.m.rat != nil && n.rat != nil {
			q1 = asbpExpOfRat(new(big.Rat).Add(m1.rat, n.rat))
		} else {
			q1 = asbpExp{txt: fmt.Sprintf("(%s+%s)", m1.txt, n.txt)}
		}
		if q1.rat != nil && q1.rat.Sign() == 0 {
			return "", false
		}
		var arg asbpExp
		if q1.rat != nil && n.rat != nil {
			arg = asbpExpOfRat(new(big.Rat).Quo(q1.rat, new(big.Rat).Mul(n.rat, big.NewRat(2, 1))))
			if asbpNonPositiveInt(new(big.Rat).Add(arg.rat, big.NewRat(1, 1))) {
				return "", false
			}
		} else {
			arg = asbpExp{txt: fmt.Sprintf("(%s/(2*%s))", q1.txt, n.txt)}
		}
		remainder = fmt.Sprintf("(%s)*%s*(%s)^%s*Hypergeometric2F1(1/2,%s,%s+1,(%s)^2)/(%s*%s)",
			formatExpr(sh.alpha1), n.txt, x, q1.txt, arg.txt, arg.txt, formatExpr(sh.u), m1.txt, q1.txt)
		remainder = fmt.Sprintf("%s*%s", s, remainder)
	default:
		// u = c + d*x^N, N a nonzero integer.
		if sh.n.rat == nil || !sh.n.rat.IsInt() {
			return "", false
		}
		nInt := sh.n.rat.Num().Int64()
		if nInt == 0 || nInt > 8 || nInt < -8 {
			return "", false
		}
		c, d := formatExpr(sh.alpha0), formatExpr(sh.alpha1)
		mN := sh.m.plus(nInt)
		g0Src := fmt.Sprintf("(%s)^%s*(1-(%s)-(%s)*(%s)^%d)^(-1/2)*(1+(%s)+(%s)*(%s)^%d)^(-1/2)", x, mN.txt, c, d, x, nInt, c, d, x, nInt)
		g0AST := mustParseOrNil(g0Src)
		if g0AST == nil {
			return "", false
		}
		g0Text, _, okG := appellF1BinomialProductCandidate(g0AST, variable)
		if !okG || strings.TrimSpace(g0Text) == "" {
			return "", false
		}
		eps := fmt.Sprintf("(1-(%s)-(%s)*(%s)^%d)^(1/2)*(1+(%s)+(%s)*(%s)^%d)^(1/2)/(1-(%s)^2)^(1/2)", c, d, x, nInt, c, d, x, nInt, formatExpr(sh.u))
		remainder = fmt.Sprintf("%s*(%s)*%d*(%s)*(%s)/%s", s, d, nInt, eps, g0Text, m1.txt)
	}
	pre := fmt.Sprintf("(%s)^%s/%s", x, m1.txt, m1.txt)
	var parts []string
	if sh.c0 != "" {
		parts = append(parts, fmt.Sprintf("(%s)*%s", sh.c0, pre))
	}
	parts = append(parts, fmt.Sprintf("(%s)*(%s*%s - %s)", sh.c1, pre, wText, remainder))
	body := strings.Join(parts, " + ")
	if len(sh.k) > 0 {
		body = fmt.Sprintf("(%s)*(%s)", formatExpr(buildMulFromFactors(sh.k)), body)
	}
	return body, true
}
