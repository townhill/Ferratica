package ast_test

import (
	"ferratica/ast"
	"ferratica/parser"
	"strings"
	"testing"
)

func mustParseExpr(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) failed: %v", s, errs[0])
	}
	return e
}

func TestFormatLaTeX_BasicRational(t *testing.T) {
	e := mustParseExpr(t, "1/(x^2+1)")
	got := ast.FormatLaTeX(e)
	if !strings.Contains(got, `\frac{1}{`) {
		t.Fatalf("expected fraction latex, got %q", got)
	}
	if !strings.Contains(got, `x^{2}`) {
		t.Fatalf("expected power latex, got %q", got)
	}
}

func TestFormatLaTeX_Functions(t *testing.T) {
	e := mustParseExpr(t, "exp(x)*sin(x)")
	got := ast.FormatLaTeX(e)
	if !strings.Contains(got, `e^{x}`) {
		t.Fatalf("expected exp latex, got %q", got)
	}
	if !strings.Contains(got, `\sin\left(x\right)`) {
		t.Fatalf("expected sin latex, got %q", got)
	}
}
