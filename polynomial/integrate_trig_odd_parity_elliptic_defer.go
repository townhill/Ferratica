package polynomial

import (
	"strings"

	"ferratica/ast"
)

// oddParityEllipticOwned reports that the integrand's only radical is a half-integer power of
//
//	T = A + B*t,  t = sin(theta) or cos(theta),
//
// with A, B free of the integration variable, at least one of them carrying a symbolic parameter, and
// B, A+B, A-B all nonzero in Q(parameters). That is class E1 of the trigonometric elliptic reduction
// (integrate_trig_elliptic.go) in its nondegenerate case: the half-angle form is T0*(1 - m*w) with
// m = 2B/(A+B) different from 0, 1 and infinity, so w*(1-w)*(1-m*w) has three distinct roots and the
// image curve of every kappa or shifted chart has genus 1 (Stichtenoth, Algebraic Function Fields and
// Codes, 2nd ed., Cor 3.7.4 with n = 2).
//
// For such an integrand a kappa or shifted chart of the odd-parity chain is accepted only when its
// answer is ELEMENTARY (tryIntegrateTrigOddParityChain), and deciding that for the genus-1 image means
// a torsion decision over Q(parameters) in the exact core: RUBI 4.2.3.1 rows
// (a+b*cos)^(k/2)*(A+B*cos)*sec^n ran past ten minutes there (Ferratica-adqxn). The pre-exact
// route therefore leaves these charts to the post-failure chain, where they run AFTER the elliptic
// reduction (trigOddParityMergedFallbackOutcome). The elliptic reduction returns the elementary answer
// itself whenever its F, E and Pi coefficients vanish, so an elementary member is still found; and
// a decline there still reaches the deferred charts. Nothing is decided here: false only means the
// charts run where they always did.
func oddParityEllipticOwned(expr ast.Expr, variable string) bool {
	var bases []ast.Expr
	seen := map[string]bool{}
	ok := true
	add := func(base ast.Expr) {
		key := formatExpr(base)
		if !seen[key] {
			seen[key] = true
			bases = append(bases, base)
		}
	}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if !ok || n == nil {
			return
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow && containsVariable(t.Left, variable) {
				if q, isNum := extractNumericConstant(t.Right); !isNum {
					ok = false
					return
				} else if !q.IsInt() {
					add(t.Left)
					return
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		case *ast.CallExpr:
			if t.Callee != nil && strings.EqualFold(t.Callee.Name, "sqrt") && len(t.Args) == 1 &&
				containsVariable(t.Args[0], variable) {
				add(t.Args[0])
				return
			}
			for _, a := range t.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	if !ok || len(bases) != 1 {
		return false
	}
	return oddParityNondegenerateLinearTrigRadicand(bases[0], variable)
}

// oddParityNondegenerateLinearTrigRadicand reads base = A + B*t, t one sin or cos call, over
// Q(parameters) and checks the conditions of oddParityEllipticOwned on A and B.
func oddParityNondegenerateLinearTrigRadicand(base ast.Expr, variable string) bool {
	var call *ast.CallExpr
	single := true
	var find func(ast.Expr)
	find = func(n ast.Expr) {
		switch t := n.(type) {
		case *ast.BinaryExpr:
			find(t.Left)
			find(t.Right)
		case *ast.UnaryExpr:
			find(t.Expr)
		case *ast.CallExpr:
			if !containsVariable(t, variable) {
				return
			}
			name := ""
			if t.Callee != nil {
				name = strings.ToLower(t.Callee.Name)
			}
			if name != "sin" && name != "cos" || call != nil && formatExpr(call) != formatExpr(t) {
				single = false
				return
			}
			call = t
		case *ast.Symbol:
			if t.Name == variable {
				single = false // the variable outside the trig call
			}
		}
	}
	find(base)
	if !single || call == nil {
		return false
	}
	z := freshVariableName("z", base)
	image, replaced := substituteSubexpressionAST(cloneExprAST(base), call, ast.NewVariable(z))
	if !replaced || containsVariable(image, variable) {
		return false
	}
	params := collectFreeParams(image, z)
	if len(params) == 0 {
		return false // numeric radicands keep their pinned behaviour
	}
	builder := NewFieldBuilderWithParams(z, params)
	rf, err := builder.BuildNormalized(image)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 || polyHasVariable(rf.Den, z) {
		return false
	}
	a := substituteVarInRationalFunc(rf, z, rationalZero)
	atOne := substituteVarInRationalFunc(rf, z, rationalOne)
	if a == nil || atOne == nil {
		return false
	}
	b := atOne.Sub(a).Simplify()
	zVar := NewRationalFunc(NewPolyVar(z), polyOne)
	if b == nil || b.IsZero() || !rf.Sub(a.Add(b.Mul(zVar))).Simplify().IsZero() {
		return false
	}
	return !a.Add(b).Simplify().IsZero() && !a.Sub(b).Simplify().IsZero()
}
