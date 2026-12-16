package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestTryIntegrateChainRule_DeepNestedTrig(t *testing.T) {
	parsed, errs := parser.Parse("cos(sin(sin(x)))*cos(sin(x))*cos(x)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateChainRule(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateChainRule did not match deep nested trig product")
	}
	if !strings.Contains(got, "sin(sin(sin(x)))") {
		t.Fatalf("unexpected primitive: %s", got)
	}
}
