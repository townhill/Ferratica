package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"math/big"
	"testing"
)

func TestExpTrigWithSymbolicConstantCoefficients(t *testing.T) {
	type tc struct {
		name string
		expr string
	}
	tests := []tc{
		{"two_param_sin", "exp(a*x)*sin(b*x)"},
		{"two_param_cos", "exp(a*x)*cos(b*x)"},
		{"one_param_exp_sin", "exp(a*x)*sin(x)"},
		{"one_param_exp_cos", "exp(a*x)*cos(x)"},
		{"one_param_trig_sin", "exp(x)*sin(b*x)"},
		{"one_param_trig_cos", "exp(x)*cos(b*x)"},
		{"swapped_order_sin", "sin(b*x)*exp(a*x)"},
		{"swapped_order_cos", "cos(b*x)*exp(a*x)"},
	}

	aSub := ast.NewNumberLiteral(big.NewRat(2, 1))
	bSub := ast.NewNumberLiteral(big.NewRat(3, 1))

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
				t.Fatalf("parse failed for verification: integrand errs=%v anti errs=%v anti=%q", inErrs, antiErrs, anti)
			}

			inSub := substituteSymbolAST(substituteSymbolAST(inAst, "a", aSub), "b", bSub)
			antiSub := substituteSymbolAST(substituteSymbolAST(antiAst, "a", aSub), "b", bSub)

			ver := VerifyByDifferentiation(formatExpr(inSub), formatExpr(antiSub), "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed after a->2, b->3 substitution: %v anti=%s", ver, formatExpr(antiSub))
			}
		})
	}
}
