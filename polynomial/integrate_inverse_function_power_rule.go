package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateInverseFunctionPowerRule applies the reverse power rule
// ∫ g^k · g' dx = g^(k+1)/(k+1) for a base g that is an inverse trig/hyperbolic (or log)
// function of an expression in the variable. It is the general chain rule that the
// differential-field construction misses when g's derivative surd is written in a form
// the field does not recognize as g' — e.g. g = arcsin(x/a) has g' = 1/√(a²−x²), but the
// field represents √(a²−x²) and arcsin's own √(1−x²/a²) as distinct algebraic elements,
// so ∫ arcsin(x/a)^(3/2)/√(a²−x²) dx not only misses this cancellation but grinds on the
// symbolic tower. This recognizer settles it before that construction.
//
// The candidate antiderivative g^(k+1)/(k+1) is accepted ONLY when the numeric derivative
// certificate confirms d/dx[g^(k+1)/(k+1)] = integrand — i.e. only when the integrand is
// exactly g^k·g'. A false base simply fails that check and declines, so the recognizer is
// sound by construction regardless of how the base is found.
//
// Ferratica-m0bs case 2: arcsin(x/a)^(3/2)/√(a²−x²) -> (2/5)·arcsin(x/a)^(5/2).
func tryIntegrateInverseFunctionPowerRule(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	params := collectFreeParams(expr, variable)
	integrandStr := formatExpr(expr)

	seen := map[string]bool{}
	tryCandidate := func(base ast.Expr, exp *big.Rat) (string, bool) {
		if base == nil || exp == nil {
			return "", false
		}
		newExp := new(big.Rat).Add(exp, big.NewRat(1, 1))
		if newExp.Sign() == 0 { // k = -1: this is the log case, not the power rule.
			return "", false
		}
		// The integrand is ± g^k·g' for the two inverse-function branches whose
		// derivative surds coincide (arcsin' = +1/√(1−u²), arccos' = −1/√(1−u²)), so the
		// closed form is ±g^(k+1)/(k+1). Try both signs; the numeric certificate keeps
		// only the one whose derivative equals the integrand. A general x-free constant
		// (e.g. 1/a) is deliberately out of scope here — those forms already integrate by
		// other routes; this recognizer targets the ±1 cases the field surds miss.
		for _, sign := range []int64{1, -1} {
			// Coefficient-first form (1/(k+1))·g^(k+1), matching the package's canonical
			// presentation for these primitives (e.g. (1/2)·log(x)^2, 2/5·arcsin(x/a)^(5/2))
			// rather than g^(k+1)/(k+1).
			coeff := new(big.Rat).Quo(big.NewRat(sign, 1), newExp)
			powPart := ast.Expr(&ast.BinaryExpr{
				Op:    ast.BinaryPow,
				Left:  cloneExprAST(base),
				Right: ast.NewNumberLiteral(new(big.Rat).Set(newExp)),
			})
			cand := ast.Expr(&ast.BinaryExpr{
				Op:    ast.BinaryMul,
				Left:  ast.NewNumberLiteral(coeff),
				Right: powPart,
			})
			candStr := formatExpr(cand)
			if seen[candStr] {
				continue
			}
			seen[candStr] = true
			// The certificate samples off the cuts, where log(1/x) = -log(x). For x < 0 log(x)+log(1/x) is 2*pi*i, and an
			// answer must hold there too (Ferratica-55txl).
			if verifyAntiderivativeNumericVerdict(integrandStr, candStr, variable, params) == numericDerivativePass &&
				!b21RealAxisRefutes("inverse-function-power-rule", integrandStr, candStr, variable, params) {
				return candStr, true
			}
		}
		return "", false
	}

	for _, bx := range collectInverseFnPowerBases(expr, variable) {
		if res, ok := tryCandidate(bx.base, bx.exp); ok {
			return res, true
		}
	}
	return "", false
}

type inverseFnPowerBase struct {
	base ast.Expr
	exp  *big.Rat
}

// collectInverseFnPowerBases finds candidate (base, exponent) pairs where base is a call
// to an inverse trig/hyperbolic/log function whose argument contains the variable. A
// power node Pow(call, r) with rational r yields (call, r); every such call also
// contributes an implicit exponent 1 (covering a bare g·g' integrand).
func collectInverseFnPowerBases(expr ast.Expr, variable string) []inverseFnPowerBase {
	var out []inverseFnPowerBase
	seen := map[string]bool{}
	add := func(call ast.Expr, exp *big.Rat) {
		key := formatExpr(call) + "^" + exp.RatString()
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, inverseFnPowerBase{base: call, exp: exp})
	}
	isInvCall := func(e ast.Expr) bool {
		c, ok := e.(*ast.CallExpr)
		if !ok || c == nil || c.Callee == nil || len(c.Args) != 1 {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(c.Callee.Name))
		if !inverseTrigLogFuncNames[name] {
			return false
		}
		return containsVariable(c.Args[0], variable)
	}
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if isInvCall(n.Left) {
					if r, ok := extractNumericConstant(n.Right); ok && r != nil {
						add(n.Left, r)
					}
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if isInvCall(n) {
				add(n, big.NewRat(1, 1))
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	return out
}
