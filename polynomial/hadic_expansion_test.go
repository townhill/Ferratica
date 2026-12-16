package polynomial

import "testing"

func TestGeneralizedTaylorHAdicExpansion_ConstantCoefficientCase(t *testing.T) {
	f, err := parseStandalonePoly("x^6 + 3*x^5 + 3*x^4 + x^3 + 2*x^2 + 2*x + 1", "x")
	if err != nil {
		t.Fatalf("parse f failed: %v", err)
	}
	h, err := parseStandalonePoly("x^2 + x", "x")
	if err != nil {
		t.Fatalf("parse h failed: %v", err)
	}

	coeffs, err := GeneralizedTaylorHAdicExpansion(f, h)
	if err != nil {
		t.Fatalf("GeneralizedTaylorHAdicExpansion failed: %v", err)
	}
	if len(coeffs) != 4 {
		t.Fatalf("expected 4 coefficients, got %d", len(coeffs))
	}

	want := []string{"1", "2", "0", "1"}
	for i := range want {
		got := normalizePolyOverFieldInput(coeffs[i]).String()
		if got != want[i] {
			t.Fatalf("coefficient g_%d mismatch: want %s, got %s", i, want[i], got)
		}
	}

	reconstructed := reconstructFromHAdic(coeffs, h, "x")
	if !reconstructed.Sub(f).IsZero() {
		t.Fatalf("reconstruction mismatch: got %s, want %s", reconstructed, f)
	}
}

func TestGeneralizedTaylorHAdicExpansion_GeneralCase(t *testing.T) {
	f, err := parseStandalonePoly("x^5 + 2*x^4 + 3*x^3 + 5*x^2 + 7*x + 11", "x")
	if err != nil {
		t.Fatalf("parse f failed: %v", err)
	}
	h, err := parseStandalonePoly("x^2 + x + 1", "x")
	if err != nil {
		t.Fatalf("parse h failed: %v", err)
	}

	coeffs, err := GeneralizedTaylorHAdicExpansion(f, h)
	if err != nil {
		t.Fatalf("GeneralizedTaylorHAdicExpansion failed: %v", err)
	}
	degH := h.Degree()
	for i, c := range coeffs {
		c = normalizePolyOverFieldInput(c)
		if !c.IsZero() && c.Degree() >= degH {
			t.Fatalf("coefficient g_%d has degree %d >= deg(h)=%d", i, c.Degree(), degH)
		}
	}

	reconstructed := reconstructFromHAdic(coeffs, h, "x")
	if !reconstructed.Sub(f).IsZero() {
		t.Fatalf("reconstruction mismatch: got %s, want %s", reconstructed, f)
	}
}

func reconstructFromHAdic(coeffs []*PolyOverField, h *PolyOverField, varName string) *PolyOverField {
	acc := NewPolyOverFieldZero()
	for i := len(coeffs) - 1; i >= 0; i-- {
		acc = acc.Mul(h)
		acc = acc.Add(normalizePolyOverFieldInput(coeffs[i]))
	}
	if acc.Var == "" {
		acc.Var = varName
	}
	return normalizePolyOverFieldInput(acc)
}
