package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateHyperbolicOddCofactorSubstitution is the hyperbolic mirror of the trig
// odd-cofactor route: for integrands F(sinh θ, cosh θ) of a single common affine
// argument θ = a + b·x, the exact carrier substitutions
//
//	u = sinh θ:  ∫F dx = (1/b)·∫ F(u, √(1+u²)) / √(1+u²) du     (cosh θ = +√(1+u²), GLOBAL)
//	u = cosh θ:  ∫F dx = (1/b)·∫ F(√(u²−1), u) / √(u²−1) du     (branch-local: sinh sign)
//	u = tanh θ:  ∫F dx = (1/b)·∫ F(u/√(1−u²), 1/√(1−u²)) / (1−u²) du
//
// reduce the problem to an algebraic integral the pipeline already decides — e.g.
// sech^(3/4)·tanh⁵ becomes −∫u^(−1/4)(1−u²)² du under u = sech (via the cosh mode), and
// sinh/(−9+4cosh²)^(5/2) is the exact hyperbolic sibling of the trig 2mpi sqrt-quadratic
// family (RUBI Timofeev c14–c19; Ferratica-0gk6). The exp-rewrite tower the core
// uses for these grinds or declines; the carrier images are small.
//
// Scope: parameter-free, hyperbolic-only (sech/csch/tanh/coth first rewritten to
// sinh/cosh), single common affine argument with rational slope. Every emission must
// pass the branch-safe numeric derivative check — cosh-mode images carry the √(u²−1)
// branch, and the honest gate rejects any branch-broken back-substitution.
func tryIntegrateHyperbolicOddCofactorSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if exprHasSymbolsOtherThan(expr, variable) {
		return "", false
	}
	if !exprContainsHyperbolicCallOfVar(expr, variable) {
		return "", false
	}
	integrandStr := strings.TrimSpace(formatExpr(expr))
	if integrandStr == "" {
		return "", false
	}

	rewritten := rewriteHypToSinhCosh(cloneExprAST(expr))
	rewritten, expanded := expandHyperbolicMultipleAngles(rewritten, variable)

	theta, ok := commonHyperbolicArgument(rewritten)
	if !ok || theta == nil || !containsVariable(theta, variable) {
		return "", false
	}
	thetaStr := strings.TrimSpace(formatExpr(theta))
	dTheta, derr := DifferentiateString(thetaStr, variable)
	if derr != nil {
		return "", false
	}
	dAST, perr := parseStandaloneExpr(dTheta)
	if perr != nil || dAST == nil {
		return "", false
	}
	b, isRat := extractNumericConstant(dAST)
	if !isRat || b.Sign() == 0 {
		return "", false
	}

	uVar := "u"
	for i := 0; containsVariable(rewritten, uVar) || uVar == variable; i++ {
		uVar = fmt.Sprintf("u%d", i)
	}

	modes := []string{"sinh", "cosh", "tanh"}
	if expanded {
		// A tangent chart keeps homogeneous mixed-angle expressions rational.
		// An odd cosh cofactor instead cancels the sinh chart's Jacobian root.
		modes = []string{"tanh", "sinh", "cosh"}
		if hyperbolicCarrierParity(rewritten, thetaStr, variable, "cos") == trigCarrierParityOdd {
			modes = []string{"sinh", "tanh", "cosh"}
		}
	}
	for _, mode := range modes {
		image, okSub := substituteHyperbolicPair(rewritten, thetaStr, mode, uVar)
		if !okSub {
			continue
		}
		var hU string
		switch mode {
		case "sinh":
			hU = "(" + image + ")/((" + ratLit(b) + ")*sqrt(1+" + uVar + "^2))"
		case "cosh":
			hU = "(" + image + ")/((" + ratLit(b) + ")*sqrt(" + uVar + "^2-1))"
		case "tanh":
			hU = "(" + image + ")/((" + ratLit(b) + ")*(1-" + uVar + "^2))"
		}
		quadratic := "1+" + uVar + "^2"
		if mode == "cosh" {
			quadratic = uVar + "^2-1"
		} else if mode == "tanh" {
			quadratic = "1-" + uVar + "^2"
		}
		if expanded {
			hU = normalizeHyperbolicCarrierImage(hU, uVar, quadratic)
		}
		candidates := []string{hU}
		if simp, serr := SimplifyString(hU, uVar); serr == nil && strings.TrimSpace(simp) != "" &&
			strings.TrimSpace(simp) != strings.TrimSpace(hU) {
			candidates = append(candidates, strings.TrimSpace(simp))
		}
		for _, cand := range candidates {
			candAST, cerr := parseStandaloneExpr(cand)
			if cerr != nil || candAST == nil || containsVariable(candAST, variable) ||
				exprContainsHyperbolicCallOfVar(candAST, uVar) {
				continue
			}
			G, gerr := integrateStringSentinel(cand, uVar)
			if gerr != nil || strings.TrimSpace(G) == "" || strings.Contains(G, "Non-elementary") ||
				containsNamedSpecialFunction(G) {
				continue
			}
			gAST, gperr := parseStandaloneExpr(G)
			if gperr != nil || gAST == nil {
				continue
			}
			backAST, berr := parseStandaloneExpr(mode + "(" + thetaStr + ")")
			if berr != nil || backAST == nil {
				continue
			}
			// Candidates: plain image, and the sign-carrying image with each
			// u-dependent sqrt(R) rewritten sqrt(u²·R)/u (the trig route's global-branch
			// rescue for the cosh mode's √(u²−1)).
			gCandidates := []ast.Expr{gAST}
			if signCarried, changed := oddSignCarrySqrts(gAST, uVar); changed {
				gCandidates = append(gCandidates, signCarried)
			}
			for _, gc := range gCandidates {
				out := strings.TrimSpace(formatExpr(substituteSymbolAST(cloneExprAST(gc), uVar, backAST)))
				if out == "" {
					continue
				}
				if verifyAntiderivativeNumeric(integrandStr, out, variable, nil) {
					return out, true
				}
			}
		}
	}
	return "", false
}

// tryIntegratePrimitiveHyperbolicCarrier applies the exact carrier reduction before the
// generic primitive/exp tower only when an inverse-trig, inverse-hyperbolic, or logarithmic
// primitive generator is composed with the hyperbolic field. Plain sinh/cosh/sech/csch
// integrands remain with the established core routes, which preserve their canonical output.
//
// Mathematically this is a field-presentation choice, not a special integration rule:
// K(sinh(theta),cosh(theta)) is replaced by K(u,sqrt(1+u^2)) (or the corresponding
// cosh/tanh chart) with the exact Jacobian constructed by
// tryIntegrateHyperbolicOddCofactorSubstitution. The restriction prevents an unverified
// primitive-tower presentation from pre-empting that certified genus-zero reduction.
func tryIntegratePrimitiveHyperbolicCarrier(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || !exprContainsCallIn(expr, inverseTrigLogFuncNames) {
		return "", false
	}
	return tryIntegrateHyperbolicOddCofactorSubstitution(expr, variable)
}

// Mixed-angle algebraic integrands must choose their carrier before the core
// builds the radical tower. Rebuilding from the substituted AST transports all
// defining radical relations, instead of treating their generators as constants.
func tryIntegrateMixedHyperbolicCarrier(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || (!exprContainsFractionalPower(expr) && !exprContainsCallIn(expr, map[string]bool{"sqrt": true})) {
		return "", false
	}
	if _, changed := expandHyperbolicMultipleAngles(rewriteHypToSinhCosh(cloneExprAST(expr)), variable); !changed {
		return "", false
	}
	return tryIntegrateHyperbolicOddCofactorSubstitution(expr, variable)
}

func hyperbolicCarrierParity(expr ast.Expr, theta, variable, target string) trigCarrierParity {
	var rename func(ast.Expr) ast.Expr
	rename = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				args[i] = rename(arg)
			}
			if n.Callee != nil {
				name := n.Callee.Name
				if name == "sinh" {
					name = "sin"
				}
				if name == "cosh" {
					name = "cos"
				}
				return ast.NewCall(name, args...)
			}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: rename(n.Left), Right: rename(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rename(n.Expr)}
		}
		return e
	}
	return exactTrigCarrierParity(rename(expr), theta, variable, target)
}

func normalizeHyperbolicCarrierImage(source, variable, quadratic string) string {
	e, err := parseStandaloneExpr(source)
	if err != nil {
		return source
	}
	var powers func(ast.Expr) ast.Expr
	powers = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				args[i] = powers(arg)
			}
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(args) == 1 {
				return ast.NewPower(args[0], ast.NewNumberLiteral(big.NewRat(1, 2)))
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: powers(n.Left), Right: powers(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: powers(n.Expr)}
		}
		return e
	}
	out, _ := normalizeTrigCarrierAlgebraicImage(formatExpr(powers(e)), variable, quadratic)
	return out
}

// exprContainsHyperbolicCallOfVar reports whether expr contains a hyperbolic call
// depending on the variable.
func exprContainsHyperbolicCallOfVar(expr ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				switch strings.ToLower(n.Callee.Name) {
				case "sinh", "cosh", "tanh", "coth", "sech", "csch":
					if containsVariable(n.Args[0], variable) {
						found = true
						return
					}
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(expr)
	return found
}

// rewriteHypToSinhCosh rewrites tanh/coth/sech/csch calls in terms of sinh and cosh so
// the carrier substitution sees only the two primary generators.
func rewriteHypToSinhCosh(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = rewriteHypToSinhCosh(a)
		}
		if n.Callee != nil && len(args) == 1 {
			arg := args[0]
			mk := func(name string) ast.Expr { return ast.NewCall(name, cloneExprAST(arg)) }
			switch strings.ToLower(n.Callee.Name) {
			case "tanh":
				return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: mk("sinh"), Right: mk("cosh")}
			case "coth":
				return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: mk("cosh"), Right: mk("sinh")}
			case "sech":
				return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: ast.NewNumberLiteral(big.NewRat(1, 1)), Right: mk("cosh")}
			case "csch":
				return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: ast.NewNumberLiteral(big.NewRat(1, 1)), Right: mk("sinh")}
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: rewriteHypToSinhCosh(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: rewriteHypToSinhCosh(n.Left), Right: rewriteHypToSinhCosh(n.Right)}
	default:
		return e
	}
}

// commonHyperbolicArgument returns the shared argument of every sinh/cosh call, or
// ok=false when arguments differ or none exist.
func commonHyperbolicArgument(e ast.Expr) (ast.Expr, bool) {
	var theta ast.Expr
	okAll := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || !okAll {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 {
				switch strings.ToLower(v.Callee.Name) {
				case "sinh", "cosh":
					if theta == nil {
						theta = v.Args[0]
					} else if strings.TrimSpace(formatExpr(theta)) != strings.TrimSpace(formatExpr(v.Args[0])) {
						okAll = false
					}
					return
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		}
	}
	walk(e)
	return theta, okAll && theta != nil
}

// substituteHyperbolicPair rewrites sinh(θ)/cosh(θ) in terms of the chosen carrier u.
func substituteHyperbolicPair(e ast.Expr, thetaStr, mode, uVar string) (string, bool) {
	var repSinh, repCosh string
	switch mode {
	case "sinh":
		repSinh = uVar
		repCosh = "sqrt(1+" + uVar + "^2)"
	case "cosh":
		repSinh = "sqrt(" + uVar + "^2-1)"
		repCosh = uVar
	case "tanh":
		repSinh = "(" + uVar + "/sqrt(1-" + uVar + "^2))"
		repCosh = "(1/sqrt(1-" + uVar + "^2))"
	default:
		return "", false
	}
	sinhAST, e1 := parser.Parse(repSinh)
	coshAST, e2 := parser.Parse(repCosh)
	if len(e1) > 0 || len(e2) > 0 || sinhAST == nil || coshAST == nil {
		return "", false
	}
	okAll := true
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 &&
				strings.TrimSpace(formatExpr(v.Args[0])) == thetaStr {
				switch strings.ToLower(v.Callee.Name) {
				case "sinh":
					return cloneExprAST(sinhAST)
				case "cosh":
					return cloneExprAST(coshAST)
				}
			}
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		default:
			return n
		}
	}
	out := walk(cloneExprAST(e))
	if !okAll || out == nil {
		return "", false
	}
	s := strings.TrimSpace(formatExpr(out))
	if s == "" || strings.Contains(s, "sinh(") || strings.Contains(s, "cosh(") {
		return "", false
	}
	return s, true
}
