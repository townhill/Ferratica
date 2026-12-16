package polynomial

// An EVEN polynomial radicand that splits into factors linear in x^2 over Q, rewritten as the product of the
// quadratic radicals of the quadratic-radical route (RUBI batch 21: sqrt(a+b*x^2)/sqrt(1-x^4), the rational quartic
// 1/((7+5*x^2)^3*(2+3*x^2+x^4)^(3/2))).
//
// THE MATH. g(x) = G(u), u = x^2, G = c (u - u_1)...(u - u_m) = c' prod (1 - u/u_j) with rational roots u_j (rational
// root test and exact deflation; a repeated or zero root declines) and c' = c prod(-u_j). Then B^r = c'^r prod (1-x^2/u_j)^r
// up to the factor rho = sqrt(g)/(sqrt(c') prod sqrt(1-x^2/u_j)) for odd 2r, rho^2 = 1 identically, so LOCALLY CONSTANT
// (Corless-Jeffrey, Thm 1, p.30); integer powers need no unit (an exact polynomial identity). With the image
// integrand a product of radicals sqrt(p_i+q_i x^2) and a rational function of x^2, the quadratic-radical route
// (integrate_quadrad_elliptic.go: NIST Handbook 19.2.4, 19.2.5, 19.2.7, 19.29) applies, and F_user = prod rho_i F_image.
// The answer is certified against the ORIGINAL integrand (complex AD, radical-relation check, real-axis check);
// a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"

	"ferratica/ast"
	"ferratica/parser"
)

// qsBase is one radicand split into rational factors.
type qsBase struct {
	key   string
	base  ast.Expr
	lead  *big.Rat   // c' = c prod(-u_j)
	roots []*big.Rat // roots u_j in u = x^2
}

func quadradSplitFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (out *IntegrationOutcome, ok bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	defer func() {
		if r := recover(); r != nil {
			out, ok = nil, false
		}
	}()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	params := qebParams(parsed, variable, opts)
	bases, okR := qsReadBases(parsed, variable, params)
	if !okR {
		return nil, false
	}
	img := qsTransform(parsed, variable, bases)
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	for _, cand := range quadradImageCandidates(sfbpKey(img), variable, params) {
		ans, okP := sfbpParse(cand)
		if !okP {
			continue
		}
		for _, b := range bases {
			ans = ast.NewMul(qsUnit(b, variable), ans)
		}
		answer := formatExpr(ans)
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			continue
		}
		if _, bad := radicalRelationDefect(answer, variable, params); bad {
			continue
		}
		if okReal, why := lpRealAxisAccept(expr, answer, variable); !okReal && why != lpNoRealSample {
			if debug {
				fmt.Fprintf(os.Stderr, "quadrad-split: real axis refused: %s\n", why)
			}
			continue
		}
		if opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
			continue
		}
		reason := "An even polynomial radicand that splits into factors linear in x^2 over Q was rewritten as the product of the quadratic radicals " +
			"sqrt(p+q*x^2) up to a locally constant unit (NIST Handbook 19.2.4, 19.2.5, 19.2.7, 19.29 by the quadratic-radical route); " +
			"the unit is kept as written. The answer was checked against the original integrand."
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		return sfbpOutcome(expr, variable, opts, user, answer, ver, "quadrad-radical-split", "Even Radicand Split into Quadratic Radicals", reason), true
	}
	return nil, false
}

// qsReadBases reads every x-dependent radical base; at least one must split (degree >= 4 in x, rational roots in x^2).
func qsReadBases(parsed ast.Expr, variable string, params []string) ([]*qsBase, bool) {
	found := map[string]ast.Expr{}
	qebRadicalBases(parsed, variable, found)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	var out []*qsBase
	for key, base := range found {
		coeffs, deg, ok := sharedFactorCoefficients(base, variable, eng)
		if !ok || deg < 4 || deg%2 != 0 {
			continue // quadratic atoms stay as they are
		}
		rats := make([]*big.Rat, 0, deg/2+1)
		for k := 0; k <= deg; k++ {
			r, isRat := ratOfExpr(coeffs[k])
			if k%2 == 1 {
				if !isRat || r.Sign() != 0 {
					return nil, false
				}
				continue
			}
			if !isRat {
				return nil, false
			}
			rats = append(rats, r)
		}
		lead, roots, okF := qsRationalRoots(rats)
		if !okF {
			return nil, false
		}
		// G(u) = c prod (u - u_j) = c' prod (1 - u/u_j) with c' = c prod (-u_j): atoms with constant term 1.
		norm := new(big.Rat).Set(lead)
		for _, u := range roots {
			norm.Mul(norm, new(big.Rat).Neg(u))
		}
		out = append(out, &qsBase{key: key, base: base, lead: norm, roots: roots})
	}
	return out, len(out) > 0
}

// qsRationalRoots finds all roots of G(u) = sum g_k u^k (rational coefficients) by the rational root test and exact
// deflation; the roots must be nonzero and distinct. It returns the leading coefficient and the roots.
func qsRationalRoots(g []*big.Rat) (*big.Rat, []*big.Rat, bool) {
	cur := append([]*big.Rat{}, g...)
	lead := new(big.Rat).Set(cur[len(cur)-1])
	var roots []*big.Rat
	for len(cur) > 1 {
		root, ok := qsOneRationalRoot(cur)
		if !ok || root.Sign() == 0 {
			return nil, nil, false
		}
		for _, r := range roots {
			if r.Cmp(root) == 0 {
				return nil, nil, false
			}
		}
		roots = append(roots, root)
		cur = qsDeflate(cur, root)
	}
	return lead, roots, true
}

func qsOneRationalRoot(g []*big.Rat) (*big.Rat, bool) {
	den := big.NewInt(1)
	for _, c := range g {
		den = new(big.Int).Mul(den, new(big.Int).Div(c.Denom(), new(big.Int).GCD(nil, nil, den, c.Denom())))
	}
	ints := make([]*big.Int, len(g))
	for i, c := range g {
		ints[i] = new(big.Int).Div(new(big.Int).Mul(c.Num(), den), c.Denom())
	}
	a0, an := new(big.Int).Abs(ints[0]), new(big.Int).Abs(ints[len(ints)-1])
	if a0.Sign() == 0 || !a0.IsInt64() || !an.IsInt64() || a0.Int64() > 1<<20 || an.Int64() > 1<<20 {
		return nil, false
	}
	for p := int64(1); p <= a0.Int64(); p++ {
		if a0.Int64()%p != 0 {
			continue
		}
		for q := int64(1); q <= an.Int64(); q++ {
			if an.Int64()%q != 0 {
				continue
			}
			for _, sgn := range []int64{1, -1} {
				cand := big.NewRat(sgn*p, q)
				if qsEval(g, cand).Sign() == 0 {
					return cand, true
				}
			}
		}
	}
	return nil, false
}

func qsEval(g []*big.Rat, x *big.Rat) *big.Rat {
	acc := new(big.Rat)
	for i := len(g) - 1; i >= 0; i-- {
		acc.Mul(acc, x)
		acc.Add(acc, g[i])
	}
	return acc
}

// qsDeflate divides G by (u - root) (synthetic division, exact).
func qsDeflate(g []*big.Rat, root *big.Rat) []*big.Rat {
	n := len(g) - 1
	q := make([]*big.Rat, n)
	carry := new(big.Rat)
	for i := n; i >= 1; i-- {
		carry = new(big.Rat).Add(g[i], new(big.Rat).Mul(carry, root))
		q[i-1] = carry
	}
	return q
}

// qsAtom is 1 - x^2/u_j, written without the double sign of a negative coefficient.
func qsAtom(variable string, u *big.Rat) ast.Expr {
	x2 := ast.NewPower(ast.NewVar(variable), qebInt(2))
	q := new(big.Rat).Neg(new(big.Rat).Inv(u)) // 1 + q x^2
	switch {
	case q.Cmp(big.NewRat(1, 1)) == 0:
		return ast.NewAdd(sfbpOne(), x2)
	case q.Cmp(big.NewRat(-1, 1)) == 0:
		return ast.NewSub(sfbpOne(), x2)
	case q.Sign() < 0:
		return ast.NewSub(sfbpOne(), ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Neg(q)), x2))
	}
	return ast.NewAdd(sfbpOne(), ast.NewMul(ast.NewNumberLiteral(q), x2))
}

// qsImagePower is c'^r prod (1 - x^2/u_j)^r.
func qsImagePower(b *qsBase, variable string, r ast.Expr) ast.Expr {
	var acc ast.Expr
	if b.lead.Cmp(big.NewRat(1, 1)) != 0 {
		acc = ast.NewPower(ast.NewNumberLiteral(new(big.Rat).Set(b.lead)), cloneExprAST(r))
	}
	for _, u := range b.roots {
		atom := ast.NewPower(qsAtom(variable, u), cloneExprAST(r))
		if acc == nil {
			acc = atom
		} else {
			acc = ast.NewMul(acc, atom)
		}
	}
	return acc
}

// qsTransform replaces every power of a split base by its image.
func qsTransform(e ast.Expr, variable string, bases []*qsBase) ast.Expr {
	find := func(n ast.Expr) *qsBase {
		for _, b := range bases {
			if sfbpKey(n) == b.key {
				return b
			}
		}
		return nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: qsTransform(n.Expr, variable, bases)}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 {
			if b := find(n.Args[0]); b != nil {
				return qsImagePower(b, variable, ast.NewNumberLiteral(big.NewRat(1, 2)))
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = qsTransform(a, variable, bases)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if b := find(n.Left); b != nil {
				if r, ok := ratOfExpr(n.Right); ok && !r.IsInt() {
					return qsImagePower(b, variable, n.Right)
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: qsTransform(n.Left, variable, bases), Right: qsTransform(n.Right, variable, bases)}
	}
	return e
}

// qsUnit is rho = sqrt(g)/(sqrt(c') prod sqrt(1 - x^2/u_j)).
func qsUnit(b *qsBase, variable string) ast.Expr {
	den := ast.Expr(ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).Set(b.lead))))
	for _, u := range b.roots {
		den = ast.NewMul(den, ast.NewCall("sqrt", qsAtom(variable, u)))
	}
	return ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(b.base)), den)
}
