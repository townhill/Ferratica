package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestExpTrigTowerOrdering(t *testing.T) {
	parsed, errs := parser.Parse("exp(x)*sin(x^2)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %v", errs[0])
	}

	builder := NewFieldBuilder("x")
	_, _, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build error: %v", err)
	}

	tanIdx := -1
	expIdx := -1
	for i, ext := range builder.Field.Extensions {
		if ext == nil {
			continue
		}
		switch ext.Type {
		case ExtensionTan:
			if tanIdx == -1 {
				tanIdx = i
			}
		case ExtensionExp:
			if expIdx == -1 {
				expIdx = i
			}
		}
	}

	if tanIdx == -1 || expIdx == -1 {
		t.Fatalf("expected tan and exp extensions, got tanIdx=%d expIdx=%d", tanIdx, expIdx)
	}
	if tanIdx > expIdx {
		t.Fatalf("expected tan extension before exp extension, got tanIdx=%d expIdx=%d", tanIdx, expIdx)
	}
	if builder.Field.GetTopExtension() == nil || builder.Field.GetTopExtension().Type != ExtensionExp {
		t.Fatalf("expected exp extension to be top of tower")
	}
}
