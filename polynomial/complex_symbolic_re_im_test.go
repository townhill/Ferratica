package polynomial

import (
	"strings"
	"testing"
)

func normalizeComplexPartString(s string) string {
	s = strings.ReplaceAll(s, " ", "")
	s = strings.ReplaceAll(s, "(", "")
	s = strings.ReplaceAll(s, ")", "")
	return s
}

func TestComplexRealImagPartString_Exp(t *testing.T) {
	rePart, err := ComplexRealPartString("exp(x+i*y)")
	if err != nil {
		t.Fatalf("ComplexRealPartString error: %v", err)
	}
	if normalizeComplexPartString(rePart) != normalizeComplexPartString("exp(x)*cos(y)") {
		t.Fatalf("re(exp(x+i*y)) = %q, want %q", rePart, "exp(x)*cos(y)")
	}

	imPart, err := ComplexImagPartString("exp(x+i*y)")
	if err != nil {
		t.Fatalf("ComplexImagPartString error: %v", err)
	}
	if normalizeComplexPartString(imPart) != normalizeComplexPartString("exp(x)*sin(y)") {
		t.Fatalf("im(exp(x+i*y)) = %q, want %q", imPart, "exp(x)*sin(y)")
	}
}

func TestComplexRealImagPartString_TrigAndHyperbolic(t *testing.T) {
	tests := []struct {
		expr   string
		wantRe string
		wantIm string
	}{
		{"sin(x+i*y)", "sin(x)*cosh(y)", "cos(x)*sinh(y)"},
		{"cos(x+i*y)", "cos(x)*cosh(y)", "-sin(x)*sinh(y)"},
		{"sinh(x+i*y)", "sinh(x)*cos(y)", "cosh(x)*sin(y)"},
		{"cosh(x+i*y)", "cosh(x)*cos(y)", "sinh(x)*sin(y)"},
	}
	for _, tt := range tests {
		gotRe, err := ComplexRealPartString(tt.expr)
		if err != nil {
			t.Fatalf("%s: ComplexRealPartString error: %v", tt.expr, err)
		}
		if normalizeComplexPartString(gotRe) != normalizeComplexPartString(tt.wantRe) {
			t.Fatalf("%s: re = %q, want %q", tt.expr, gotRe, tt.wantRe)
		}
		gotIm, err := ComplexImagPartString(tt.expr)
		if err != nil {
			t.Fatalf("%s: ComplexImagPartString error: %v", tt.expr, err)
		}
		if normalizeComplexPartString(gotIm) != normalizeComplexPartString(tt.wantIm) {
			t.Fatalf("%s: im = %q, want %q", tt.expr, gotIm, tt.wantIm)
		}
	}
}
