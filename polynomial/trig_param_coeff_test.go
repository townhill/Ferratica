package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"math/big"
	"testing"
)

func TestTrigWithSymbolicConstantCoefficient(t *testing.T) {
	type tc struct {
		name string
		expr string
	}
	tests := []tc{
		{"sin_ax", "sin(a*x)"},
		{"cos_ax", "cos(a*x)"},
		{"tan_ax", "tan(a*x)"},
	}

	// Verify correctness by substituting a -> 2 and differentiating.
	aSub := ast.NewNumberLiteral(bigRat(2, 1))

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

			inStr := formatExpr(inSub)
			antiStr := formatExpr(antiSub)

			ver := VerifyByDifferentiation(inStr, antiStr, "x")
			if !ver.Valid {
				t.Fatalf("verification failed after a->2 substitution: %s\nanti=%s", ver.Details, antiStr)
			}
		})
	}
}

func bigRat(p, q int64) *big.Rat {
	return big.NewRat(p, q)
}
