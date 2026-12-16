package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestBuildInverseHyperbolicFunctions(t *testing.T) {
	for _, expr := range []string{
		"atanh(x)",
		"asinh(x)",
		"acosh(x)",
	} {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse %q error: %v", expr, errs[0])
			}
			builder := NewFieldBuilder("x")
			_, _, err := builder.BuildFraction(parsed)
			if err != nil {
				t.Fatalf("build %q error: %v", expr, err)
			}
		})
	}
}
