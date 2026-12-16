package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
)

func assertRationalizeEquivalent(t *testing.T, got, want, variable string) {
	t.Helper()
	diff, err := SimplifyString("(("+got+")-("+want+"))", variable)
	if err == nil && strings.TrimSpace(diff) == "0" {
		return
	}
	gotAST, gotErr := parseStandaloneExpr(got)
	wantAST, wantErr := parseStandaloneExpr(want)
	if gotErr == nil && wantErr == nil {
		if ast.FormatS(gotAST) == ast.FormatS(wantAST) {
			return
		}
		if standaloneExprEqual(gotAST, wantAST) {
			return
		}
		gotNorm := normalizeStandaloneExpr(gotAST, variable)
		wantNorm := normalizeStandaloneExpr(wantAST, variable)
		if ast.FormatS(gotNorm) == ast.FormatS(wantNorm) {
			return
		}
		if standaloneExprEqual(gotNorm, wantNorm) {
			return
		}
	}
	if err != nil {
		t.Fatalf("failed to compare %q and %q: %v", got, want, err)
	}
	if strings.TrimSpace(diff) != "0" {
		t.Fatalf("expected %q equivalent to %q, diff %q", got, want, diff)
	}
}

func TestRationalizeString(t *testing.T) {
	cases := []struct {
		name           string
		expr           string
		want           string
		wantLiteral    bool
		variable       string
		noRadicalDen   bool
		noImaginaryDen bool
	}{
		{
			name:         "SimpleSquareRoot",
			expr:         "1/sqrt(x)",
			want:         "sqrt(x)/x",
			variable:     "x",
			noRadicalDen: true,
		},
		{
			name:         "BinomialSquareRoot",
			expr:         "1/(1+sqrt(x))",
			want:         "(1-sqrt(x))/(1-x)",
			variable:     "x",
			noRadicalDen: true,
		},
		{
			name:         "TwoSquareRoots",
			expr:         "1/(sqrt(x)+sqrt(y))",
			want:         "(sqrt(x)-sqrt(y))/(x-y)",
			variable:     "x",
			noRadicalDen: true,
		},
		{
			name:         "CubeRootPower",
			expr:         "1/cbrt(x)",
			want:         "cbrt(x^2)/x",
			variable:     "x",
			noRadicalDen: true,
		},
		{
			name:           "ComplexConjugate",
			expr:           "1/(x+i)",
			want:           "(x-i)/(x^2+1)",
			variable:       "x",
			noImaginaryDen: true,
		},
		{
			name:         "NestedQuotientDenominator",
			expr:         "1/(1/sqrt(x))",
			want:         "sqrt(x)",
			variable:     "x",
			noRadicalDen: true,
		},
	}

	for _, tc := range cases {
		got, err := RationalizeString(tc.expr, tc.variable)
		if err != nil {
			t.Fatalf("RationalizeString(%q) returned error: %v", tc.expr, err)
		}
		if tc.wantLiteral {
			if strings.ReplaceAll(got, " ", "") != strings.ReplaceAll(tc.want, " ", "") {
				t.Fatalf("expected %q, got %q", tc.want, got)
			}
		} else {
			assertRationalizeEquivalent(t, got, tc.want, tc.variable)
		}
		if tc.noRadicalDen && hasRadicalInAnyDenominatorText(t, got, tc.variable) {
			t.Fatalf("expected rationalized denominator for %q, got %q", tc.expr, got)
		}
		if tc.noImaginaryDen && hasImaginaryUnitInAnyDenominatorText(t, got, tc.variable) {
			t.Fatalf("expected real denominator for %q, got %q", tc.expr, got)
		}
	}
}

func hasRadicalInAnyDenominatorText(t *testing.T, expr, variable string) bool {
	t.Helper()
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		t.Fatalf("parse error for %q: %v", expr, err)
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	return denominatorContains(parsed, containsStandaloneRadical)
}

func hasImaginaryUnitInAnyDenominatorText(t *testing.T, expr, variable string) bool {
	t.Helper()
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		t.Fatalf("parse error for %q: %v", expr, err)
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	return denominatorContains(parsed, func(e ast.Expr) bool {
		return exprContainsImaginaryUnit(e)
	})
}

func denominatorContains(expr ast.Expr, pred func(ast.Expr) bool) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return false
		}
		return denominatorContains(n.Expr, pred)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if n.Op == ast.BinaryDiv && pred(n.Right) {
			return true
		}
		return denominatorContains(n.Left, pred) || denominatorContains(n.Right, pred)
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		for _, arg := range n.Args {
			if denominatorContains(arg, pred) {
				return true
			}
		}
	}
	return false
}

func exprContainsImaginaryUnit(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		return n != nil && strings.EqualFold(strings.TrimSpace(n.Name), "i")
	case *ast.UnaryExpr:
		if n == nil {
			return false
		}
		return exprContainsImaginaryUnit(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		return exprContainsImaginaryUnit(n.Left) || exprContainsImaginaryUnit(n.Right)
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		for _, arg := range n.Args {
			if exprContainsImaginaryUnit(arg) {
				return true
			}
		}
	}
	return false
}
