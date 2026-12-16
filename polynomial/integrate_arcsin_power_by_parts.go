package polynomial

// Powers of an affine form times a polynomial in arcsin / arccos of an affine argument: post-failure route
// (RUBI batch 24, 5.1/5.2 "Special" tables):
//
//	(b*x)^m*arcsin(a*x)^2,  (d*x)^(5/2)*(a+b*arcsin(c*x)),  (a+b*arccos(c*x))^2/(d*x)^(1/2),
//	(c*e+d*e*x)^(7/2)*(a+b*arcsin(c+d*x))^2,  x^m*(d-c^2*d*x^2)^2*(a+b*arcsin(c*x))^2,
//	(f*x)^(3/2)*(a+b*arcsin(c*x))/sqrt(d-c^2*d*x^2).
//
// SETTING. W = arcsin(u) or arccos(u) with u = alpha*x + beta, W' = s*alpha/sqrt(1-u^2) (s = +1, -1; NIST
// Handbook 4.24.1-4.24.2), and B = b1*x + b0 an affine base proportional to u (B = lambda*u, decided EXACTLY by
// the zero test b1*beta - b0*alpha = 0 over Q(params)). The integrand is K * B^m * R^q * P(W) with K free of x,
// P a polynomial of degree <= 2 in W, and R^q either absent, or R = rho*(1-u^2) with q = -1/2, or an integer
// power q = p >= 0 of such an R, or (degree P <= 1) a half-odd power q = p - 1/2 (HALF-ODD POWERS below).
//
// LEMMA 1 (the binomial primitive). With n any parameter, n + 1 not in {0,-1,-2,...} and (n+3)/2 not in
// {0,-1,-2,...},
//
//	d/dt [ t^(n+1)/(n+1) * 2F1(1/2, (n+1)/2; (n+3)/2; t^2) ] = t^n / sqrt(1-t^2).
//
// Termwise (NIST Handbook 16.2.1 for the series, DLMF 15.2.1 for 2F1): the coefficient of t^(2k+n) is
// (1/2)_k/k! (the series of (1-t^2)^(-1/2), DLMF 15.4.6) because ((n+1)/2)_k/((n+3)/2)_k = (n+1)/(n+1+2k).
//
// LEMMA 2 (the 3F2 primitive of w/sqrt). With the same hypotheses and n + 2 != 0, and w = arcsin,
//
//	d/dt [ t^(n+1) arcsin(t) G1/(n+1) - t^(n+2) G3/((n+1)(n+2)) ] = t^n arcsin(t)/sqrt(1-t^2),
//	G1 = 2F1(1/2,(n+1)/2;(n+3)/2;t^2),  G3 = 3F2(1, 1+n/2, 1+n/2; 3/2+n/2, 2+n/2; t^2)
//
// (NIST Handbook 16.2.1, 16.3.1: the derivative of pFq is a shifted pFq). The arccos case has the same
// formula with the sign s: arccos = pi/2 - arcsin and Lemma 1 absorbs the constant, so the 3F2 term carries -s.
// Both lemmas are verified numerically by the unit test of this route, and the assembled answer is certified
// against the ORIGINAL integrand.
//
// BY PARTS. V = B^(m+1)/(b1*(m+1)) is an exact antiderivative of B^m (principal powers, chain rule). Then
//
//	int B^m W   = V W   - s*alpha*int V/sqrt(1-u^2)         (the remainder is Lemma 1 at t = u),
//	int B^m W^2 = V W^2 - 2 s*alpha*int V W/sqrt(1-u^2)     (the remainder is Lemma 2 at t = u).
//
// The unit (B^n)/(lambda^n u^n) of the principal powers has zero logarithmic derivative (Corless-Jeffrey, The
// Unwinding Number, SIGSAM Bulletin 30(2) (1996), Thm 1 p.30), so the Lemmas apply to B^n u^(...) as written
// with the power taken of B itself, and no unit is dropped. A radical R^(-1/2) = unit * rho^(-1/2) (1-u^2)^(-1/2)
// is carried as the explicit locally constant factor sqrt(1-u^2)/sqrt(R). An integer power R^p is the exact
// expansion (rho (1-u^2))^p = rho^p sum C(p,k) (-1)^k u^(2k), u = B/lambda, each term a power of B.
//
// HALF-ODD POWERS (RUBI batch 24, 5.1.1 x^m*(d-c^2*d*x^2)^(k/2)*(a+b*arcsin(c*x)), k = 1, 3, 5, -3, -5). For
// principal powers z^a z^b = z^(a+b), so R^q = R^(q+1/2) R^(-1/2) with q + 1/2 an integer, and R^(q+1/2) =
// rho^(q+1/2) (1-u^2)^(q+1/2); with the unit above, R^q = rho^(q+1/2) * unit * (1-u^2)^q. Write
// I(n, q) = int B^n (1-u^2)^q P(W) dx, P = c0 + c1 W.
//   - q = -1/2: Lemma 2 (termRadical).
//   - q = p - 1/2 with p >= 1: (1-u^2)^p = sum_j C(p,j) (-1)^j (alpha/b1)^(2j) B^(2j) (u = (alpha/b1) B), so
//     I(n, q) = sum_j C(p,j) (-1)^j (alpha/b1)^(2j) I(n+2j, -1/2).
//   - q <= -3/2: with s = q + 1 and F = B^n u (1-u^2)^s, the chain rule (in t = u, B^n = lambda^n t^n up to a
//     locally constant unit) gives F' = alpha [(n+1+2s) B^n (1-u^2)^s - 2s B^n (1-u^2)^(s-1)]. By parts against
//     P(W), with W' = s_W alpha (1-u^2)^(-1/2),
//       I(n, s-1) = ( (n+1+2s) I(n, s) - F P(W)/alpha + c1 s_W J ) / (2s),   J = int B^n u (1-u^2)^(s-1/2) dx,
//     and J = B^n u^2 2F1(j, (n+2)/2; (n+4)/2; u^2)/(alpha (n+2)) with j = 1/2 - s a positive integer, by the
//     termwise derivative of the Gauss series (NIST Handbook 15.2.1; ((n+2)/2)_k/((n+4)/2)_k = (n+2)/(n+2+2k)
//     leaves sum_k (j)_k t^(2k+n+1)/k! = t^(n+1) (1-t^2)^(-j)). The recursion ends at s = -1/2.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand plus lpRealAxisAccept
// decide. A decline is "not handled", never a verdict. This route is a post-failure fallback of the outermost
// request only. A parameter named e is renamed for the whole computation (as appellByPartsAnswer does).

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const asbpMaxRadicalPower = 4

// asbpExp is an exponent: a rational, or a symbolic x-free expression kept as text.
type asbpExp struct {
	rat *big.Rat
	txt string
}

func asbpRat(r *big.Rat) string {
	if r.IsInt() {
		if r.Sign() < 0 {
			return "(" + r.String() + ")"
		}
		return r.String()
	}
	return "(" + r.String() + ")"
}

func asbpExpOfRat(r *big.Rat) asbpExp { return asbpExp{rat: new(big.Rat).Set(r), txt: asbpRat(r)} }

func asbpExpOfAST(e ast.Expr) asbpExp {
	if r, ok := evalNumericRationalConstant(e); ok {
		return asbpExpOfRat(r)
	}
	return asbpExp{txt: "(" + formatExpr(e) + ")"}
}

func (e asbpExp) plus(c int64) asbpExp {
	if c == 0 {
		return e
	}
	if e.rat != nil {
		return asbpExpOfRat(new(big.Rat).Add(e.rat, big.NewRat(c, 1)))
	}
	return asbpExp{txt: fmt.Sprintf("(%s+%s)", e.txt, asbpRat(big.NewRat(c, 1)))}
}

func (e asbpExp) times(c *big.Rat) asbpExp {
	if e.rat != nil {
		return asbpExpOfRat(new(big.Rat).Mul(e.rat, c))
	}
	return asbpExp{txt: fmt.Sprintf("(%s*%s)", e.txt, asbpRat(c))}
}

func asbpHalf() *big.Rat { return big.NewRat(1, 2) }

// asbpNonPositiveInt reports a rational that is 0, -1, -2, ....
func asbpNonPositiveInt(r *big.Rat) bool { return r.IsInt() && r.Sign() <= 0 }

// asbpExpsOK reports whether every denominator and hypergeometric lower parameter used by the term at
// n = m+1 (class A) or n = m (class D) is admissible, for a rational exponent; a symbolic exponent is
// generic and passes.
func asbpExpsOK(n asbpExp, degree int, radical bool) bool {
	if n.rat == nil {
		return true
	}
	r := n.rat
	if !radical && r.Sign() == 0 {
		return false
	}
	if degree == 0 {
		if radical {
			return !asbpNonPositiveInt(new(big.Rat).Add(r, big.NewRat(1, 1))) && !asbpNonPositiveInt(new(big.Rat).Mul(new(big.Rat).Add(r, big.NewRat(3, 1)), asbpHalf()))
		}
		return true
	}
	if asbpNonPositiveInt(new(big.Rat).Add(r, big.NewRat(1, 1))) {
		return false
	}
	if asbpNonPositiveInt(new(big.Rat).Mul(new(big.Rat).Add(r, big.NewRat(3, 1)), asbpHalf())) {
		return false
	}
	if degree >= 2 || radical {
		if asbpNonPositiveInt(new(big.Rat).Add(r, big.NewRat(2, 1))) ||
			asbpNonPositiveInt(new(big.Rat).Mul(new(big.Rat).Add(r, big.NewRat(4, 1)), asbpHalf())) {
			return false
		}
	}
	return true
}

// asbpPoly is a polynomial of degree <= 2 in W with x-free coefficients (nil = 0).
type asbpPoly [3]ast.Expr

func asbpPolyMul(p, q asbpPoly) (asbpPoly, bool) {
	var out asbpPoly
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			if p[i] == nil || q[j] == nil {
				continue
			}
			if i+j > 2 {
				return out, false
			}
			t := ast.Expr(ast.NewMul(cloneExprAST(p[i]), cloneExprAST(q[j])))
			if out[i+j] == nil {
				out[i+j] = t
			} else {
				out[i+j] = ast.NewAdd(out[i+j], t)
			}
		}
	}
	return out, true
}

func asbpPolyAdd(p, q asbpPoly, neg bool) asbpPoly {
	var out asbpPoly
	for i := 0; i < 3; i++ {
		switch {
		case p[i] != nil && q[i] != nil && neg:
			out[i] = ast.NewSub(cloneExprAST(p[i]), cloneExprAST(q[i]))
		case p[i] != nil && q[i] != nil:
			out[i] = ast.NewAdd(cloneExprAST(p[i]), cloneExprAST(q[i]))
		case p[i] != nil:
			out[i] = cloneExprAST(p[i])
		case q[i] != nil && neg:
			out[i] = negateExprAST(cloneExprAST(q[i]))
		case q[i] != nil:
			out[i] = cloneExprAST(q[i])
		}
	}
	return out
}

// asbpPolyInW reads e as a polynomial of degree <= 2 in the call whose text is wKey, coefficients free of x.
func asbpPolyInW(e ast.Expr, wKey, variable string) (asbpPoly, bool) {
	var zero asbpPoly
	if !exprMentionsSubexpr(e, wKey) {
		if exprDependsOnVariable(e, variable) {
			return zero, false
		}
		var p asbpPoly
		p[0] = cloneExprAST(e)
		return p, true
	}
	if formatExpr(e) == wKey {
		var p asbpPoly
		p[1] = ast.NewNumberLiteral(big.NewRat(1, 1))
		return p, true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			inner, ok := asbpPolyInW(n.Expr, wKey, variable)
			if !ok {
				return zero, false
			}
			return asbpPolyAdd(zero, inner, true), true
		}
		if n.Op == ast.UnaryPlus {
			return asbpPolyInW(n.Expr, wKey, variable)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, ok1 := asbpPolyInW(n.Left, wKey, variable)
			r, ok2 := asbpPolyInW(n.Right, wKey, variable)
			if !ok1 || !ok2 {
				return zero, false
			}
			return asbpPolyAdd(l, r, n.Op == ast.BinarySub), true
		case ast.BinaryMul:
			l, ok1 := asbpPolyInW(n.Left, wKey, variable)
			r, ok2 := asbpPolyInW(n.Right, wKey, variable)
			if !ok1 || !ok2 {
				return zero, false
			}
			return asbpPolyMul(l, r)
		case ast.BinaryDiv:
			if exprMentionsSubexpr(n.Right, wKey) || exprDependsOnVariable(n.Right, variable) {
				return zero, false
			}
			l, ok := asbpPolyInW(n.Left, wKey, variable)
			if !ok {
				return zero, false
			}
			inv := ast.Expr(ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(n.Right)))
			var c asbpPoly
			c[0] = inv
			return asbpPolyMul(l, c)
		case ast.BinaryPow:
			k, ok := evalNumericRationalConstant(n.Right)
			if !ok || !k.IsInt() || k.Sign() <= 0 || k.Cmp(big.NewRat(2, 1)) > 0 {
				return zero, false
			}
			base, ok := asbpPolyInW(n.Left, wKey, variable)
			if !ok {
				return zero, false
			}
			if k.Cmp(big.NewRat(1, 1)) == 0 {
				return base, true
			}
			return asbpPolyMul(base, base)
		}
	}
	return zero, false
}

// asbpPowerOf reads a factor as base^exponent with an x-free exponent.
func asbpPowerOf(f ast.Expr, variable string) (ast.Expr, asbpExp, bool) {
	switch n := f.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return f, asbpExpOfRat(big.NewRat(1, 1)), true
		}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 {
			return n.Args[0], asbpExpOfRat(asbpHalf()), true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !exprDependsOnVariable(n.Right, variable) {
			inner, innerExp, ok := asbpPowerOf(n.Left, variable)
			if ok && !isSymbolNamed(n.Left, variable) && innerExp.rat != nil && innerExp.rat.Cmp(big.NewRat(1, 1)) == 0 && formatExpr(inner) == formatExpr(n.Left) {
				return n.Left, asbpExpOfAST(n.Right), true
			}
			if ok && !isSymbolNamed(n.Left, variable) {
				// (base^e1)^e2 and (sqrt(base))^e2.
				e2 := asbpExpOfAST(n.Right)
				if e2.rat != nil {
					return inner, innerExp.times(e2.rat), true
				}
				return inner, asbpExp{txt: "(" + innerExp.txt + "*" + e2.txt + ")"}, true
			}
			return n.Left, asbpExpOfAST(n.Right), true
		}
	}
	return f, asbpExpOfRat(big.NewRat(1, 1)), true
}

// asbpShape is the decomposition of the integrand.
type asbpShape struct {
	k       []ast.Expr // x-free factors
	poly    asbpPoly
	w       *ast.CallExpr
	canon   string
	baseB   ast.Expr // nil when absent
	expB    asbpExp
	radR    ast.Expr // nil when absent
	radExp  *big.Rat
	u       ast.Expr
	alpha   ast.Expr
	beta    ast.Expr
	b1, b0  ast.Expr
	lambdaK bool
}

func asbpCanon(name string) string {
	switch strings.ToLower(name) {
	case "arcsin", "asin":
		return "arcsin"
	case "arccos", "acos":
		return "arccos"
	}
	return ""
}

func asbpAffine(e ast.Expr, variable string) (coef, cst ast.Expr, ok bool) {
	c, k, ok := symbolicAffine(e, variable)
	if !ok || c == nil || radicalStringIsZero(formatExpr(c)) {
		return nil, nil, false
	}
	return c, k, true
}

// asbpDecompose reads expr = K * B^m * R^q * P(W) (see the file comment).
func asbpDecompose(expr ast.Expr, variable string) (*asbpShape, bool) {
	calls := collectNonSqrtCalls(expr)
	if len(calls) == 0 {
		return nil, false
	}
	w := calls[0]
	if w.Callee == nil || len(w.Args) != 1 {
		return nil, false
	}
	canon := asbpCanon(w.Callee.Name)
	if canon == "" {
		return nil, false
	}
	wKey := formatExpr(w)
	for _, c := range calls {
		if formatExpr(c) != wKey {
			return nil, false
		}
	}
	sh := &asbpShape{w: w, canon: canon, u: w.Args[0]}
	var lin ast.Expr
	var powers []ast.Expr
	for _, f := range flattenMulFactors(expr) {
		switch {
		case exprMentionsSubexpr(f, wKey):
			if lin != nil {
				return nil, false
			}
			lin = f
		case !exprDependsOnVariable(f, variable):
			sh.k = append(sh.k, f)
		default:
			powers = append(powers, f)
		}
	}
	if lin == nil {
		return nil, false
	}
	poly, ok := asbpPolyInW(lin, wKey, variable)
	if !ok {
		return nil, false
	}
	sh.poly = poly
	alpha, beta, ok := asbpAffine(sh.u, variable)
	if !ok {
		return nil, false
	}
	sh.alpha, sh.beta = alpha, beta
	for _, f := range powers {
		base, ex, ok := asbpPowerOf(f, variable)
		if !ok {
			return nil, false
		}
		if _, _, affine := asbpAffine(base, variable); affine {
			if sh.baseB != nil {
				return nil, false
			}
			sh.baseB, sh.expB = base, ex
			continue
		}
		if sh.radR != nil || ex.rat == nil {
			return nil, false
		}
		sh.radR, sh.radExp = base, ex.rat
	}
	if sh.baseB == nil {
		// No power of the variable: B = u, m = 0.
		sh.baseB, sh.expB = sh.u, asbpExpOfRat(new(big.Rat))
	}
	b1, b0, ok := asbpAffine(sh.baseB, variable)
	if !ok {
		return nil, false
	}
	sh.b1, sh.b0 = b1, b0
	// B proportional to u: b1*beta - b0*alpha = 0 exactly.
	diff := fmt.Sprintf("(%s)*(%s)-(%s)*(%s)", formatExpr(b1), formatExpr(beta), formatExpr(b0), formatExpr(alpha))
	if !radicalStringIsZero(diff) {
		return nil, false
	}
	return sh, true
}

// asbpRadicalRho checks R = rho*(1-u^2) exactly and returns rho (R at x = 0).
func asbpRadicalRho(sh *asbpShape, variable string) (ast.Expr, bool) {
	zero := ast.Expr(ast.NewNumberLiteral(new(big.Rat)))
	rho := substituteSymbolAST(cloneExprAST(sh.radR), variable, zero)
	diff := fmt.Sprintf("(%s)-(%s)*(1-(%s)^2)", formatExpr(sh.radR), formatExpr(rho), formatExpr(sh.u))
	if radicalStringIsZero(formatExpr(rho)) || !radicalStringIsZero(diff) {
		return nil, false
	}
	return rho, true
}

// asbpCtx carries the texts of one computation.
type asbpCtx struct {
	b, u, w, b1, alpha string
	s                  int
}

func (c asbpCtx) sgn() string {
	if c.s < 0 {
		return "(-1)"
	}
	return "1"
}

func (c asbpCtx) g1(n asbpExp) string {
	return fmt.Sprintf("Hypergeometric2F1(1/2,%s,%s,(%s)^2)", n.plus(1).times(asbpHalf()).txt, n.plus(3).times(asbpHalf()).txt, c.u)
}

func (c asbpCtx) g3(n asbpExp) string {
	a := n.times(asbpHalf()).plus(1).txt
	return fmt.Sprintf("HypergeometricPFQ([1,%s,%s],[%s,%s],(%s)^2)", a, a,
		n.plus(3).times(asbpHalf()).txt, n.plus(4).times(asbpHalf()).txt, c.u)
}

// termPlain is int B^m * P(W) dx with n = m+1, coefficient texts cs (empty = 0), scalar multiplier scal.
func (c asbpCtx) termPlain(n asbpExp, cs [3]string, scal string) string {
	var parts []string
	pre := fmt.Sprintf("(%s)^%s/((%s)*%s)", c.b, n.txt, c.b1, n.txt)
	n1, n2 := n.plus(1), n.plus(2)
	if cs[0] != "" {
		parts = append(parts, fmt.Sprintf("(%s)*%s", cs[0], pre))
	}
	if cs[1] != "" {
		t := fmt.Sprintf("%s*(%s - %s*(%s)*%s/%s)", pre, c.w, c.sgn(), c.u, c.g1(n), n1.txt)
		parts = append(parts, fmt.Sprintf("(%s)*%s", cs[1], t))
	}
	if cs[2] != "" {
		t := fmt.Sprintf("%s*((%s)^2 - 2*%s*(%s)*%s*%s/%s + 2*(%s)^2*%s/(%s*%s))", pre, c.w, c.sgn(), c.u, c.g1(n), c.w, n1.txt,
			c.u, c.g3(n), n1.txt, n2.txt)
		parts = append(parts, fmt.Sprintf("(%s)*%s", cs[2], t))
	}
	return fmt.Sprintf("(%s)*(%s)", scal, strings.Join(parts, " + "))
}

// termRadical is int B^n/sqrt(1-u^2) * P(W) dx for degree P <= 1.
func (c asbpCtx) termRadical(n asbpExp, cs [3]string, scal string) string {
	var parts []string
	pre := fmt.Sprintf("(%s)^%s/(%s)", c.b, n.txt, c.alpha)
	n1, n2 := n.plus(1), n.plus(2)
	if cs[0] != "" {
		parts = append(parts, fmt.Sprintf("(%s)*%s*(%s)*%s/%s", cs[0], pre, c.u, c.g1(n), n1.txt))
	}
	if cs[1] != "" {
		t := fmt.Sprintf("%s*((%s)*%s*%s/%s - %s*(%s)^2*%s/(%s*%s))", pre, c.u, c.g1(n), c.w, n1.txt, c.sgn(), c.u, c.g3(n), n1.txt, n2.txt)
		parts = append(parts, fmt.Sprintf("(%s)*%s", cs[1], t))
	}
	return fmt.Sprintf("(%s)*(%s)", scal, strings.Join(parts, " + "))
}

// halfRadical is I(n, q) = int B^n (1-u^2)^q P(W) dx for a half-odd q and degree P <= 1 (HALF-ODD POWERS in the
// file comment); ok = false is a decline (an inadmissible rational exponent).
func (c asbpCtx) halfRadical(n asbpExp, q *big.Rat, cs [3]string) (string, bool) {
	minusHalf := big.NewRat(-1, 2)
	switch q.Cmp(minusHalf) {
	case 0:
		if !asbpExpsOK(n, asbpDegree(cs), true) {
			return "", false
		}
		return c.termRadical(n, cs, "1"), true
	case 1:
		p := new(big.Rat).Add(q, asbpHalf())
		if !p.IsInt() {
			return "", false
		}
		pi := int(p.Num().Int64())
		var terms []string
		for j := 0; j <= pi; j++ {
			nj := n.plus(int64(2 * j))
			if !asbpExpsOK(nj, asbpDegree(cs), true) {
				return "", false
			}
			sign := "1"
			if j%2 == 1 {
				sign = "(-1)"
			}
			scal := fmt.Sprintf("%d*%s*((%s)/(%s))^%d", asbpBinomial(pi, j), sign, c.alpha, c.b1, 2*j)
			terms = append(terms, c.termRadical(nj, cs, scal))
		}
		return strings.Join(terms, " + "), true
	}
	sRat := new(big.Rat).Add(q, big.NewRat(1, 1))
	inner, ok := c.halfRadical(n, sRat, cs)
	if !ok {
		return "", false
	}
	if n.rat != nil && (asbpNonPositiveInt(new(big.Rat).Add(n.rat, big.NewRat(2, 1))) ||
		asbpNonPositiveInt(new(big.Rat).Mul(new(big.Rat).Add(n.rat, big.NewRat(4, 1)), asbpHalf()))) {
		return "", false
	}
	s, twoS := asbpRat(sRat), asbpRat(new(big.Rat).Mul(sRat, big.NewRat(2, 1)))
	coefN := n.plus(1).txt + "+" + twoS
	pw := "(0)"
	switch {
	case cs[0] != "" && cs[1] != "":
		pw = fmt.Sprintf("((%s) + (%s)*(%s))", cs[0], cs[1], c.w)
	case cs[0] != "":
		pw = "(" + cs[0] + ")"
	case cs[1] != "":
		pw = fmt.Sprintf("((%s)*(%s))", cs[1], c.w)
	}
	f := fmt.Sprintf("(%s)^%s*(%s)*(1-(%s)^2)^%s", c.b, n.txt, c.u, c.u, s)
	parts := []string{fmt.Sprintf("(%s)*(%s)", coefN, inner), fmt.Sprintf("(-1)*%s*%s/(%s)", f, pw, c.alpha)}
	if cs[1] != "" {
		j := asbpRat(new(big.Rat).Sub(asbpHalf(), sRat))
		n2 := n.plus(2)
		g := fmt.Sprintf("Hypergeometric2F1(%s,%s,%s,(%s)^2)", j, n2.times(asbpHalf()).txt, n.plus(4).times(asbpHalf()).txt, c.u)
		parts = append(parts, fmt.Sprintf("(%s)*%s*(%s)^%s*(%s)^2*%s/((%s)*%s)", cs[1], c.sgn(), c.b, n.txt, c.u, g, c.alpha, n2.txt))
	}
	return fmt.Sprintf("(%s)/(%s)", strings.Join(parts, " + "), twoS), true
}

// asbpDegree is the degree in W of the coefficient texts (0 when only the constant term is present).
func asbpDegree(cs [3]string) int {
	deg := 0
	for i := range cs {
		if cs[i] != "" {
			deg = i
		}
	}
	return deg
}

func asbpPolyTexts(p asbpPoly) (out [3]string) {
	for i := range p {
		if p[i] != nil {
			out[i] = formatExpr(p[i])
		}
	}
	return out
}

func asbpBinomial(n, k int) int64 {
	r := big.NewInt(1)
	r.Binomial(int64(n), int64(k))
	return r.Int64()
}

// asbpCompute assembles the antiderivative text for the decomposition; ok = false is a decline.
func asbpCompute(sh *asbpShape, variable string) (string, bool) {
	ctx := asbpCtx{
		b: formatExpr(sh.baseB), u: formatExpr(sh.u), w: formatExpr(sh.w),
		b1: formatExpr(sh.b1), alpha: formatExpr(sh.alpha), s: 1,
	}
	if sh.canon == "arccos" {
		ctx.s = -1
	}
	deg := 0
	for i := range sh.poly {
		if sh.poly[i] != nil {
			deg = i
		}
	}
	cs := asbpPolyTexts(sh.poly)
	var body string
	switch {
	case sh.radR == nil:
		n := sh.expB.plus(1)
		if !asbpExpsOK(n, deg, false) {
			return "", false
		}
		body = ctx.termPlain(n, cs, "1")
	case sh.radExp.Cmp(big.NewRat(-1, 2)) == 0:
		if deg > 1 {
			return "", false
		}
		if _, ok := asbpRadicalRho(sh, variable); !ok {
			return "", false
		}
		n := sh.expB
		if !asbpExpsOK(n, deg, true) {
			return "", false
		}
		unit := fmt.Sprintf("(1-(%s)^2)^(1/2)/(%s)^(1/2)", ctx.u, formatExpr(sh.radR))
		body = fmt.Sprintf("%s*(%s)", unit, ctx.termRadical(n, cs, "1"))
	case sh.radExp.IsInt() && sh.radExp.Sign() > 0 && sh.radExp.Cmp(big.NewRat(asbpMaxRadicalPower, 1)) <= 0:
		rho, ok := asbpRadicalRho(sh, variable)
		if !ok {
			return "", false
		}
		p := int(sh.radExp.Num().Int64())
		var terms []string
		for k := 0; k <= p; k++ {
			n := sh.expB.plus(int64(2*k + 1))
			if !asbpExpsOK(n, deg, false) {
				return "", false
			}
			sign := "1"
			if k%2 == 1 {
				sign = "(-1)"
			}
			scal := fmt.Sprintf("(%s)^%d*%d*%s*((%s)/(%s))^%d", formatExpr(rho), p, asbpBinomial(p, k), sign, ctx.alpha, ctx.b1, 2*k)
			terms = append(terms, ctx.termPlain(n, cs, scal))
		}
		body = strings.Join(terms, " + ")
	case new(big.Rat).Mul(sh.radExp, big.NewRat(2, 1)).IsInt() && !sh.radExp.IsInt() &&
		new(big.Rat).Abs(sh.radExp).Cmp(big.NewRat(asbpMaxRadicalPower, 1)) <= 0:
		// HALF-ODD POWERS (the case q = -1/2 is above)
		if deg > 1 {
			return "", false
		}
		rho, ok := asbpRadicalRho(sh, variable)
		if !ok {
			return "", false
		}
		half, ok := ctx.halfRadical(sh.expB, sh.radExp, cs)
		if !ok {
			return "", false
		}
		unit := fmt.Sprintf("(1-(%s)^2)^(1/2)/(%s)^(1/2)", ctx.u, formatExpr(sh.radR))
		rhoPow := asbpRat(new(big.Rat).Add(sh.radExp, asbpHalf()))
		body = fmt.Sprintf("(%s)^%s*%s*(%s)", formatExpr(rho), rhoPow, unit, half)
	default:
		return "", false
	}
	if len(sh.k) > 0 {
		body = fmt.Sprintf("(%s)*(%s)", formatExpr(buildMulFromFactors(sh.k)), body)
	}
	return body, true
}

// asbpAnswer decomposes, computes and certifies the answer for one spelling (e already renamed).
func asbpAnswer(expr ast.Expr, variable string) (string, bool) {
	sh, ok := asbpDecompose(expr, variable)
	if !ok {
		na, okN := asbpDecomposeNonAffine(expr, variable)
		if !okN {
			return "", false
		}
		return asbpComputeNonAffine(na, variable)
	}
	answer, ok := asbpCompute(sh, variable)
	if !ok {
		return "", false
	}
	return answer, true
}

// asbpCertified runs the route for expr with a parameter named e renamed to a fresh symbol, certifies the
// answer against the original integrand and returns it in the original spelling.
func asbpCertified(expr ast.Expr, variable string) (string, *VerificationResult, bool) {
	work := expr
	fresh := ""
	if exprMentionsSymbol(expr, "e") {
		fresh = freshVariableName("eQ", expr)
		work = substituteSymbolAST(cloneExprAST(expr), "e", ast.NewVar(fresh))
	}
	answer, ok := asbpAnswer(work, variable)
	if !ok {
		return "", nil, false
	}
	workText := formatExpr(work)
	ver := verifyHypergeometricAnswerByComplexAD(workText, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "arcsin-power-by-parts not certified on %q: %s (%s)\n", workText, answer, ver.Details)
		}
		return "", nil, false
	}
	if real, why := lpRealAxisAccept(workText, answer, variable); !real && why != lpNoRealSample {
		return "", nil, false
	}
	if fresh != "" {
		parsed := mustParseOrNil(answer)
		if parsed == nil {
			return "", nil, false
		}
		answer = formatExpr(substituteSymbolAST(parsed, fresh, ast.NewVar("e")))
	}
	return answer, ver, true
}

// arcsinPowerByPartsFallbackOutcome is the post-failure route of integrateExprPipeline.
func arcsinPowerByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ver, ok := func() (a string, v *VerificationResult, ok bool) {
		defer func() {
			if rec := recover(); rec != nil {
				a, v, ok = "", nil, false
			}
		}()
		return asbpCertified(parsed, variable)
	}()
	if !ok || strings.TrimSpace(answer) == "" || ver == nil || !ver.Certifies() {
		return nil, false
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): integration by parts " +
		"against the exact antiderivative B^(m+1)/(b1*(m+1)) of the affine power B^m; the remainders int B^n/sqrt(1-u^2) and " +
		"int B^n*arcsin(u)/sqrt(1-u^2) are the Gauss 2F1 and the 3F2 of NIST Handbook 16.2.1/16.3.1 (termwise differentiation, " +
		"unit-free by Corless-Jeffrey Thm 1). The answer was checked against the original integrand by branch-aware complex-AD " +
		"differentiation and on the real axis."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "arcsin-power-by-parts", "Affine Power times Inverse Sine by Parts", reason), true
}
