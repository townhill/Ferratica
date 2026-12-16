package polynomial

// The elliptic remainder of a by-parts step over asec(c*x) or acsc(c*x) (RUBI 5.5, 5.6, batch 25):
//
//	(d+e*x)^(3/2)*(a+b*asec(c*x)),   (a+b*acsc(c*x))*sqrt(d+e*x^2)/x^4,   x^2*(a+b*acsc(c*x))/(d+e*x)^(3/2).
//
// For f = A + B*theta (theta = asec(u) or acsc(u)) and G an antiderivative of B,
//
//	int f dx = int A dx + theta*G - int G dtheta,
//
// and the remainder needs no derivative formula at all once x is written through theta. The principal
// values satisfy asec(u) = pi/2 - acsc(u) for every u (NIST Handbook 4.23.16 with 4.23.7, 4.23.8: acos z =
// pi/2 - asin z), so dtheta = -dv for asec and dtheta = dv for acsc, with v = acsc(u) = asin(1/u) and
// sin(v) = 1/u exactly (a right inverse, NIST 4.23.19). With u = c*x the chart is x = 1/(c*sin(v)).
//
// A half-integer power of d + e*x or d + e*x^2 in G becomes a power of
//
//	d + e/(c*S)         = (c*d*S + e)/(c*S),            S = sin(v),
//	d + e/(c^2*S^2)     = (c^2*d*S^2 + e)/(c*S)^2,
//
// whose numerator is linear in sin(v), resp. in sin(v)^2: the first is the class of two radicals sqrt(c*d*S+e)
// and sqrt(c*S) (integrate_trig_elliptic_tworad.go, a quartic in S), the second a single radical in Legendre
// form (integrate_trig_elliptic.go; NIST 19.2.4, 19.2.5, 19.2.7). The quotient of radicals differs from the
// radical of the quotient by a locally constant eps = +-1 (Corless-Jeffrey 1996, Thm 5), the same for every
// half-integer power of one radicand, since eps^n = eps for odd n. Here the chart is applied with the
// radical of the quotient written as the quotient of radicals, and the answer is multiplied by the explicit
// ratio eps(x) = (principal radical of the user's G)/(chart radical at v = acsc(u)); it is never rewritten
// to 1. Only the check of the assembled answer against the ORIGINAL integrand decides; a decline is "not
// handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
)

// bppfChartRadical describes the single radicand Q = d + e*x or d + e*x^2 found in G.
type bppfChartRadical struct {
	base  ast.Expr // Q(x)
	even  bool     // Q = d + e*x^2
	d, e  ast.Expr
	found bool
}

// bppfChartReplace rewrites every half-integer power of Q in g as a power of the chart quotient and
// reports the radicand. ok=false when a second radicand occurs or a half-integer power has another base.
func bppfChartReplace(g ast.Expr, c ast.Expr, s *sfbpEngine, sv ast.Expr, rad *bppfChartRadical) (ast.Expr, bool) {
	ok := true
	var walk func(n ast.Expr) ast.Expr
	replace := func(base ast.Expr, num, den int64) ast.Expr {
		// base^(num/den) with den = 2.
		if !rad.found {
			if d, e, isEven := bppfEvenQuadratic(base, s); isEven {
				rad.base, rad.even, rad.d, rad.e, rad.found = cloneExprAST(base), true, d, e, true
			} else {
				d0 := s.tidy(substituteSymbolAST(cloneExprAST(base), s.variable, sfbpZero()))
				e0 := s.tidy(computeDerivativeAST(base, s.variable))
				check := ast.NewAdd(cloneExprAST(d0), ast.NewMul(cloneExprAST(e0), ast.NewVar(s.variable)))
				diff := s.tidy(ast.NewSub(cloneExprAST(base), check))
				if containsVariable(e0, s.variable) || sfbpIsZero(e0) || !sfbpIsZero(diff) {
					ok = false
					return base
				}
				rad.base, rad.even, rad.d, rad.e, rad.found = cloneExprAST(base), false, d0, e0, true
			}
		} else if sfbpKey(rad.base) != sfbpKey(base) {
			ok = false
			return base
		}
		two := ast.NewInteger(big.NewInt(2))
		var numer, denom ast.Expr
		cc := cloneExprAST(c)
		if rad.even {
			numer = ast.NewAdd(ast.NewMul(ast.NewMul(ast.NewPower(cc, two), cloneExprAST(rad.d)), ast.NewPower(cloneExprAST(sv), two)), cloneExprAST(rad.e))
			denom = ast.NewMul(cloneExprAST(c), cloneExprAST(sv))
		} else {
			numer = ast.NewAdd(ast.NewMul(ast.NewMul(cloneExprAST(c), cloneExprAST(rad.d)), cloneExprAST(sv)), cloneExprAST(rad.e))
			denom = ast.NewMul(cloneExprAST(c), cloneExprAST(sv))
		}
		h := ast.NewNumberLiteral(big.NewRat(num, den))
		if rad.even {
			// (numer/denom^2)^(n/2) = numer^(n/2)/denom^n
			return ast.NewDiv(ast.NewPower(numer, h), ast.NewPower(denom, ast.NewInteger(big.NewInt(num))))
		}
		return ast.NewDiv(ast.NewPower(numer, h), ast.NewPower(denom, cloneExprAST(h)))
	}
	walk = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, s.variable) {
				if r, isRat := ratOfExpr(v.Right); isRat && !r.IsInt() && r.Denom().Cmp(big.NewInt(2)) == 0 && r.Num().IsInt64() {
					return replace(v.Left, r.Num().Int64(), 2)
				}
			}
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 && containsVariable(v.Args[0], s.variable) {
				return replace(v.Args[0], 1, 2)
			}
		}
		return cloneExprAST(n)
	}
	out := walk(g)
	return out, ok && rad.found
}

// bppfCircularEllipticRemainder integrates G*dtheta for u = c*x by the chart above and returns the
// antiderivative as an expression of x (v replaced by acsc(u)), to be subtracted from theta*G.
func bppfCircularEllipticRemainder(g, u, dU ast.Expr, csc bool, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	c := s.tidy(cloneExprAST(dU))
	if containsVariable(c, variable) || sfbpIsZero(c) || !sfbpIsZero(s.tidy(substituteSymbolAST(cloneExprAST(u), variable, sfbpZero()))) {
		return "", false
	}
	v := freshVariableName("v", ast.NewMul(cloneExprAST(g), cloneExprAST(u)))
	V := ast.NewVar(v)
	sv := ast.NewCall("sin", V)
	rad := &bppfChartRadical{}
	gChart, okR := bppfChartReplace(g, c, s, sv, rad)
	if !okR {
		return "", false
	}
	xOfV := ast.NewDiv(sfbpOne(), ast.NewMul(cloneExprAST(c), cloneExprAST(sv)))
	image := substituteSymbolAST(gChart, variable, xOfV)
	terms := sfbpDistribute(image)
	if len(terms) == 0 || len(terms) > bppfMaxTerms {
		return "", false
	}
	pieces, okP := bppfChartIntegrateTerms(terms, v, rad.even, params, opts)
	if !okP {
		return "", false
	}
	j, okJ := sfbpParse(strings.Join(pieces, "+"))
	if !okJ {
		return "", false
	}
	vOfX := ast.NewCall("acsc", cloneExprAST(u))
	// eps = (principal radical of Q)/(chart radical at v = acsc(u)), with sin(v) = 1/u.
	w := ast.NewDiv(sfbpOne(), cloneExprAST(u))
	cNum := ast.Expr(ast.NewAdd(ast.NewMul(ast.NewMul(cloneExprAST(c), cloneExprAST(rad.d)), cloneExprAST(w)), cloneExprAST(rad.e)))
	cDen := ast.Expr(ast.NewMul(cloneExprAST(c), cloneExprAST(w)))
	if rad.even {
		two := ast.NewInteger(big.NewInt(2))
		cNum = ast.NewAdd(ast.NewMul(ast.NewMul(ast.NewPower(cloneExprAST(c), two), cloneExprAST(rad.d)), ast.NewPower(cloneExprAST(w), two)), cloneExprAST(rad.e))
		chartRadical := ast.NewDiv(ast.NewCall("sqrt", cNum), cDen)
		eps := ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(rad.base)), chartRadical)
		return sfbpKey(ast.NewMul(eps, substituteSymbolAST(j, v, vOfX))), true
	}
	chartRadical := ast.NewDiv(ast.NewCall("sqrt", cNum), ast.NewCall("sqrt", cDen))
	eps := ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(rad.base)), chartRadical)
	return sfbpKey(ast.NewMul(eps, substituteSymbolAST(j, v, vOfX))), true
}

// bppfChartIntegrateTerms integrates the terms in v: Legendre form for the single radical in sin(v)^2, the
// quartic route for the two radicals in sin(v). Terms are integrated one at a time (the reduction reads one
// product), every term by the same tworad assignment.
func bppfChartIntegrateTerms(terms []ast.Expr, v string, even bool, params []string, opts *IntegrateOptions) ([]string, bool) {
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	if even {
		var pieces []string
		for _, term := range terms {
			piece, ok := ellipticAnswer(term, v, params, opts)
			if debug {
				fmt.Fprintf(os.Stderr, "circular-chart elliptic term %q: ok %v\n", sfbpKey(term), ok)
			}
			if !ok {
				return nil, false
			}
			pieces = append(pieces, "("+piece+")")
		}
		return pieces, true
	}
	for assignment := 0; assignment < tworadAssignments; assignment++ {
		var pieces []string
		all := true
		for _, term := range terms {
			piece, ok := tworadAnswer(tworadRewriteEven(term), v, params, opts, assignment)
			if debug {
				fmt.Fprintf(os.Stderr, "circular-chart two-radical term %q (assignment %d): ok %v\n", sfbpKey(term), assignment, ok)
			}
			if !ok {
				all = false
				break
			}
			pieces = append(pieces, "("+piece+")")
		}
		if all {
			return pieces, true
		}
	}
	return nil, false
}

// bppfHasLinearHalfPower reports a half-integer power (or sqrt) of d + e*x with d, e free of x and nonzero.
func bppfHasLinearHalfPower(e ast.Expr, variable string, params []string) bool {
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	isLinear := func(base ast.Expr) bool {
		if !containsVariable(base, variable) || !sfbpIsRationalIn(base, variable) {
			return false
		}
		d0 := s.tidy(substituteSymbolAST(cloneExprAST(base), variable, sfbpZero()))
		e0 := s.tidy(computeDerivativeAST(base, variable))
		diff := s.tidy(ast.NewSub(cloneExprAST(base), ast.NewAdd(cloneExprAST(d0), ast.NewMul(cloneExprAST(e0), ast.NewVar(variable)))))
		return !containsVariable(e0, variable) && !sfbpIsZero(e0) && !sfbpIsZero(d0) && sfbpIsZero(diff)
	}
	found := false
	var walk func(n ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() && r.Denom().Cmp(big.NewInt(2)) == 0 && isLinear(v.Left) {
					found = true
					return
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 && isLinear(v.Args[0]) {
				found = true
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}
