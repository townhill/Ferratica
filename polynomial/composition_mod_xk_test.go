package polynomial

import (
	"math/big"
	"testing"
)

func TestComposeModXk_Qx(t *testing.T) {
	g, err := parseStandalonePoly("1 + 2*x + 3*x^2 + x^4", "x")
	if err != nil {
		t.Fatalf("parse g failed: %v", err)
	}
	h, err := parseStandalonePoly("x + x^2", "x")
	if err != nil {
		t.Fatalf("parse h failed: %v", err)
	}
	got, err := ComposeModXk(g, h, 6, "x")
	if err != nil {
		t.Fatalf("ComposeModXk failed: %v", err)
	}
	want := polyTruncateXk(composePolyOverField(g, h, "x"), 6, "x")
	if !got.Sub(want).IsZero() {
		t.Fatalf("compose mod x^k mismatch\nwant: %s\ngot:  %s", want, got)
	}
}

func TestComposeModXk_ModP(t *testing.T) {
	p := big.NewInt(7)
	g := NewPolyModP([]*big.Int{
		big.NewInt(3),
		big.NewInt(5),
		big.NewInt(2),
		big.NewInt(1),
	}, p)
	h := NewPolyModP([]*big.Int{
		big.NewInt(0),
		big.NewInt(1),
		big.NewInt(4),
	}, p)

	got, err := ComposeModXkModP(g, h, 5)
	if err != nil {
		t.Fatalf("ComposeModXkModP failed: %v", err)
	}
	want := polyModPTruncateXk(composePolyModP(g, h), 5)
	if !functionalPolyModPEqual(got, want) {
		t.Fatalf("compose mod x^k mod p mismatch\nwant: %v\ngot:  %v", want, got)
	}
}
