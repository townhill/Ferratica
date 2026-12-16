package polynomial

// Pre-core entry of the Mobius-radical route (integrate_trig_elliptic_mobius.go) for hyperbolic integrands
// c * R * (alpha + beta*sech U)^(k/2) (RUBI 6.5.2 special parametric rows).

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// hyperbolicMobiusShape reports a single product c * R * (alpha + beta*sech U)^(k/2), k odd, where R is a product
// of integer powers of hyperbolic calls of the same argument U, and alpha, beta both carry a symbolic
// parameter, and the exponents of sinh, tanh, coth, csch sum to an even number. Then with t = sech U the integrand is a
// rational function of t times (alpha + beta*t)^(k/2)/sqrt(1 - t^2): a differential on the genus-1 curve
// y^2 = (alpha + beta*t)(1 - t^2) (alpha != +-beta for generic parameters), the class of RUBI 6.5.2 whose reference
// answers are Legendre integrals and which the core only decides after minutes of work.
func hyperbolicMobiusShape(parsed ast.Expr, variable string) bool {
	if b, ok := parsed.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
		return false
	}
	var num, den []ast.Expr
	epFlattenMul(parsed, &num, &den)
	radicals := 0
	var U ast.Expr
	sameArg := func(c *ast.CallExpr) bool {
		if U == nil {
			U = c.Args[0]
			return true
		}
		return sfbpKey(U) == sfbpKey(c.Args[0])
	}
	// oddCalls sums the exponents of sinh, tanh, coth and csch: with t = sech U each carries sqrt(1 - t^2), as does
	// dU = -dt/(t*sqrt(1 - t^2)). An ODD sum cancels that root, leaving a rational function of t times (alpha + beta*t)^(k/2):
	// genus 0 and elementary (sech*tanh*sqrt(a+b*sech) is an exact derivative), so only an EVEN sum is claimed here.
	oddCalls := 0
	for _, f := range append(append([]ast.Expr(nil), num...), den...) {
		if !containsVariable(f, variable) {
			continue
		}
		if base, r, ok := mobiusRadicalBase(f, variable); ok {
			if r.Denom().Cmp(big.NewInt(2)) != 0 || radicals > 0 {
				return false
			}
			radicals++
			csc := mobiusRenameCalls(base, "sech", "csc")
			var call *ast.CallExpr
			var find func(ast.Expr)
			find = func(n ast.Expr) {
				switch v := n.(type) {
				case *ast.BinaryExpr:
					find(v.Left)
					find(v.Right)
				case *ast.UnaryExpr:
					find(v.Expr)
				case *ast.CallExpr:
					if v.Callee != nil && strings.EqualFold(v.Callee.Name, "csc") && len(v.Args) == 1 {
						call = v
					}
				}
			}
			find(csc)
			if call == nil || !sameArg(call) {
				return false
			}
			alpha, beta, okS := mobiusSplitBase(csc, call.Args[0], variable)
			if !okS || len(extractSymbolicParams(alpha, variable)) == 0 || len(extractSymbolicParams(beta, variable)) == 0 {
				return false
			}
			continue
		}
		pw := f
		exponent := int64(1)
		if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
			r, okR := ratOfExpr(b.Right)
			if !okR || !r.IsInt() {
				return false
			}
			pw, exponent = b.Left, r.Num().Int64()
		}
		c, ok := pw.(*ast.CallExpr)
		if !ok || c.Callee == nil || len(c.Args) != 1 || !isHyperbolicName(c.Callee.Name) || !sameArg(c) {
			return false
		}
		switch strings.ToLower(c.Callee.Name) {
		case "sinh", "tanh", "coth", "csch":
			oddCalls += int(exponent)
		}
	}
	return radicals == 1 && U != nil && oddCalls%2 == 0
}

// mobiusRenameCalls renames every call of the function from to to.
func mobiusRenameCalls(e ast.Expr, from, to string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: mobiusRenameCalls(n.Left, from, to), Right: mobiusRenameCalls(n.Right, from, to)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: mobiusRenameCalls(n.Expr, from, to)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = mobiusRenameCalls(a, from, to)
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, from) {
			return ast.NewCall(to, args...)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// hyperbolicMobiusPreCoreOutcome runs the rotation before the core for the class of hyperbolicMobiusShape.
// The answer is accepted only by the complex-AD certificate against the original integrand.
// CLAUDE.md section 7 note: non-elementarity is the generic-parameter statement above (the reference answers of
// RUBI 6.5.2 are elliptic); it is not proved for every R. The route therefore claims only a CERTIFIED
// antiderivative, and a decline falls through to the core unchanged.
func hyperbolicMobiusPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork {
		return nil, false
	}
	parsed := mustParseOrNil(expr)
	if parsed == nil || !hyperbolicMobiusShape(parsed, variable) {
		return nil, false
	}
	return hyperbolicCircularRotationFallbackOutcome(expr, variable, nil, opts, user)
}
