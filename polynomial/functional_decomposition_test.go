package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestFunctionalDecomposePolyOverField_Composed(t *testing.T) {
	f, err := parseStandalonePoly("x^6 + 3*x^5 + 3*x^4 + x^3 + 2*x^2 + 2*x + 1", "x")
	if err != nil {
		t.Fatalf("parse f failed: %v", err)
	}

	decomp, ok, err := FunctionalDecomposePolyOverField(f, 3, "x")
	if err != nil {
		t.Fatalf("FunctionalDecomposePolyOverField failed: %v", err)
	}
	if !ok || decomp == nil {
		t.Fatalf("expected decomposition")
	}

	expectedG, err := parseStandalonePoly("x^3 + 2*x + 1", "x")
	if err != nil {
		t.Fatalf("parse expected g failed: %v", err)
	}
	expectedH, err := parseStandalonePoly("x^2 + x", "x")
	if err != nil {
		t.Fatalf("parse expected h failed: %v", err)
	}

	if !decomp.G.Sub(expectedG).IsZero() {
		t.Fatalf("unexpected g\nwant: %s\ngot:  %s", expectedG, decomp.G)
	}
	if !decomp.H.Sub(expectedH).IsZero() {
		t.Fatalf("unexpected h\nwant: %s\ngot:  %s", expectedH, decomp.H)
	}
	if !composePolyOverField(decomp.G, decomp.H, "x").Sub(f).IsZero() {
		t.Fatalf("composition check failed: g(h) != f")
	}
}

func TestFunctionalDecomposePolyOverField_Indecomposable(t *testing.T) {
	f, err := parseStandalonePoly("x^4 + x + 1", "x")
	if err != nil {
		t.Fatalf("parse f failed: %v", err)
	}

	decomp, ok, err := FunctionalDecomposePolyOverField(f, 2, "x")
	if err != nil {
		t.Fatalf("FunctionalDecomposePolyOverField failed: %v", err)
	}
	if ok || decomp != nil {
		t.Fatalf("expected no decomposition, got %+v", decomp)
	}
}

func TestFunctionalDecomposeModP_MCAExercise203v(t *testing.T) {
	p := big.NewInt(5)
	// f = x^6 + x^5 + 2*x^4 + 3*x^3 + 3*x^2 + x + 1 over F_5.
	f := NewPolyModP([]*big.Int{
		big.NewInt(1),
		big.NewInt(1),
		big.NewInt(3),
		big.NewInt(3),
		big.NewInt(2),
		big.NewInt(1),
		big.NewInt(1),
	}, p)

	g, h, ok, err := FunctionalDecomposeModP(f, 2)
	if err != nil {
		t.Fatalf("FunctionalDecomposeModP failed: %v", err)
	}
	if !ok {
		t.Fatalf("expected decomposition over F_5")
	}

	expectedG := NewPolyModP([]*big.Int{big.NewInt(1), big.NewInt(4), big.NewInt(1)}, p)
	expectedH := NewPolyModP([]*big.Int{big.NewInt(0), big.NewInt(4), big.NewInt(3), big.NewInt(1)}, p)
	if !functionalPolyModPEqual(g, expectedG) {
		t.Fatalf("unexpected g\nwant: %v\ngot:  %v", expectedG, g)
	}
	if !functionalPolyModPEqual(h, expectedH) {
		t.Fatalf("unexpected h\nwant: %v\ngot:  %v", expectedH, h)
	}
	if !functionalPolyModPEqual(composePolyModP(g, h), f) {
		t.Fatalf("composition check failed over F_5")
	}
}

func TestDecomposeString_Composed(t *testing.T) {
	out, err := DecomposeString("x^6 + 3*x^5 + 3*x^4 + x^3 + 2*x^2 + 2*x + 1", "3", "x")
	if err != nil {
		t.Fatalf("DecomposeString failed: %v", err)
	}
	if !strings.Contains(out, "g = x^3 + 2*x + 1") || !strings.Contains(out, "h = x^2 + x") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestDecomposeString_NoDecomposition(t *testing.T) {
	out, err := DecomposeString("x^4 + x + 1", "2", "x")
	if err != nil {
		t.Fatalf("DecomposeString failed: %v", err)
	}
	if out != "no decomposition" {
		t.Fatalf("expected no decomposition, got %q", out)
	}
}
