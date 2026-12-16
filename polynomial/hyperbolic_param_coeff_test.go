package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"math/big"
	"strings"
	"testing"
)

func TestHyperbolicWithSymbolicConstantCoefficient(t *testing.T) {
	type tc struct {
		name string
		expr string
	}
	tests := []tc{
		{"sinh_ax", "sinh(a*x)"},
		{"cosh_ax", "cosh(a*x)"},
		{"tanh_ax", "tanh(a*x)"},
	}

	// Verify correctness by substituting a -> 2 and rewriting hyperbolics to exponentials,
	// so we can reuse the existing exp/log verifier.
	aSub := ast.NewNumberLiteral(big.NewRat(2, 1))

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			anti, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if IsNoElementaryAnswerOutput(anti) {
				t.Fatalf("unexpected Non-elementary result for %s", tt.expr)
			}

			inAst, inErrs := parser.Parse(tt.expr)
			antiAst, antiErrs := parser.Parse(anti)
			if len(inErrs) > 0 || len(antiErrs) > 0 || inAst == nil || antiAst == nil {
				t.Fatalf("parse failed for verification: integrand errs=%v anti errs=%v", inErrs, antiErrs)
			}

			inSub := substituteSymbolAST(inAst, "a", aSub)
			antiSub := substituteSymbolAST(antiAst, "a", aSub)

			inExp := rewriteHyperbolicToExponentialAST(inSub)
			antiExp := rewriteHyperbolicToExponentialAST(antiSub)

			inStr := formatExpr(inExp)
			antiStr := formatExpr(antiExp)

			ver := VerifyByDifferentiation(inStr, antiStr, "x")
			if !ver.Valid {
				t.Fatalf("verification failed after a->2 substitution: %s\nanti=%s", ver.Details, antiStr)
			}
		})
	}
}

func rewriteHyperbolicToExponentialAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}

	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteHyperbolicToExponentialAST(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteHyperbolicToExponentialAST(e.Left),
			Right: rewriteHyperbolicToExponentialAST(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		if len(e.Args) != 1 {
			args := make([]ast.Expr, len(e.Args))
			for i, a := range e.Args {
				args[i] = rewriteHyperbolicToExponentialAST(a)
			}
			return &ast.CallExpr{Callee: e.Callee, Args: args}
		}

		name := strings.ToLower(e.Callee.Name)
		u := rewriteHyperbolicToExponentialAST(e.Args[0])

		expU := ast.NewCall("exp", u)
		expNegU := ast.NewCall("exp", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: u})
		two := ast.NewNumberLiteral(big.NewRat(2, 1))

		switch name {
		case "sinh":
			return ast.NewDiv(ast.NewSub(expU, expNegU), two)
		case "cosh":
			return ast.NewDiv(ast.NewAdd(expU, expNegU), two)
		case "tanh":
			num := ast.NewSub(expU, expNegU)
			den := ast.NewAdd(expU, expNegU)
			return ast.NewDiv(num, den)
		default:
			return &ast.CallExpr{Callee: e.Callee, Args: []ast.Expr{u}}
		}
	default:
		return expr
	}
}
