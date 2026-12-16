package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestAlgebraicTraceParenthesizesAdditiveRadicands(t *testing.T) {
	parsed, errs := parser.Parse("sqrt(x^3+sqrt(x^5+1))")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs)
	}

	builder := NewFieldBuilder("x")
	if _, _, err := builder.BuildFraction(parsed); err != nil {
		t.Fatalf("BuildFraction failed: %v", err)
	}
	if len(builder.Field.Extensions) < 2 {
		t.Fatalf("expected nested algebraic extensions, got %#v", builder.Field.Extensions)
	}

	first := describeExtension(builder.Field.Extensions[0])
	second := describeExtension(builder.Field.Extensions[1])
	if !strings.Contains(first, "y1² - (x^5 + 1) = 0") {
		t.Fatalf("first algebraic extension lost additive radicand grouping: %q", first)
	}
	if !strings.Contains(second, "y2² - (x^3 + y1) = 0") {
		t.Fatalf("second algebraic extension lost additive radicand grouping: %q", second)
	}
	for _, desc := range []string{first, second} {
		if strings.Contains(desc, "y1² - x^5 + 1") || strings.Contains(desc, "y2² - x^3 + y1") {
			t.Fatalf("algebraic extension still has sign-changing unparenthesized form: %q", desc)
		}
	}
}

func TestIntegrateExprAlgebraicMissIsUnsupportedNotCertifiedNonElementary(t *testing.T) {
	opts := DefaultIntegrateOptions()
	opts.CollectTrace = true

	outcome, err := IntegrateExpr("sqrt(x^3+sqrt(x^5+1))", "x", opts)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil {
		t.Fatal("IntegrateExpr returned nil outcome")
	}
	if outcome.Formatted != "Non-elementary integral" {
		t.Fatalf("expected public placeholder to remain stable, got %q", outcome.Formatted)
	}
	if outcome.Status != IntegrationStatusUnsupported {
		t.Fatalf("expected uncertified algebraic miss to be unsupported, got %q", outcome.Status)
	}
	if outcome.Semantics != IntegrationSemanticUnsupported {
		t.Fatalf("expected unsupported semantics, got %q", outcome.Semantics)
	}

	var sawFirst, sawSecond bool
	for _, entry := range outcome.Trace {
		if entry.Type != IntegrationTraceStep || entry.Title != "Extension" {
			continue
		}
		if strings.Contains(entry.Description, "y1² - (x^5 + 1) = 0") {
			sawFirst = true
		}
		if strings.Contains(entry.Description, "y2² - (x^3 + y1) = 0") {
			sawSecond = true
		}
		if strings.Contains(entry.Description, "y1² - x^5 + 1") || strings.Contains(entry.Description, "y2² - x^3 + y1") {
			t.Fatalf("trace contains sign-changing unparenthesized algebraic extension: %q", entry.Description)
		}
	}
	if !sawFirst || !sawSecond {
		t.Fatalf("trace did not include correctly parenthesized nested radical extensions: sawFirst=%v sawSecond=%v trace=%#v", sawFirst, sawSecond, outcome.Trace)
	}
}
