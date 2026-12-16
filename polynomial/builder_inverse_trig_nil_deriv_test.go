package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestFieldBuilder_InverseTrigRejectsNilDerivOp(t *testing.T) {
	cases := []string{
		"arctan(x)",
		"arccot(x)",
		"arcsin(x)",
		"arccos(x)",
		"arcsec(x)",
		"arccsc(x)",
	}

	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			builder := NewFieldBuilder("x")
			builder.Field.DerivOp = nil

			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse(%q) failed: %v", expr, errs[0])
			}

			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("build panicked with nil DerivOp: %v", r)
				}
			}()

			_, err := builder.BuildNormalized(parsed)
			if err == nil {
				t.Fatalf("expected error for nil DerivOp")
			}
			if !strings.Contains(err.Error(), "differential operator is nil") {
				t.Fatalf("unexpected error: %v", err)
			}
		})
	}
}
