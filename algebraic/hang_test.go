package algebraic

import (
	"ferratica/polynomial"
	"testing"
)

func TestHangIntegrate(t *testing.T) {
	_, err := polynomial.IntegrateStringWithRenderMode("sqrt(1+exp(-x))/sinh(x)", "x", polynomial.AlgebraicLogDisplayExplicit, polynomial.OutputSyntaxText, polynomial.NewConsoleTracer())
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}
}
