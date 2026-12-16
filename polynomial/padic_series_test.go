package polynomial

import (
	"math/big"
	"testing"
)

func TestPAdicInverseModXk_Qx(t *testing.T) {
	f, err := parseStandalonePoly("1 + x + x^2", "x")
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	inv, err := PAdicInverseModXk(f, 6, "x")
	if err != nil {
		t.Fatalf("PAdicInverseModXk failed: %v", err)
	}

	prod := polyTruncateXk(f.Mul(inv), 6, "x")
	if !prod.Sub(NewPolyOverFieldConst(rationalOne)).IsZero() {
		t.Fatalf("inverse verification failed: f*inv mod x^6 = %s", prod)
	}
}

func TestPAdicRootModXk_Qx(t *testing.T) {
	h, err := parseStandalonePoly("1 + x", "x")
	if err != nil {
		t.Fatalf("parse h failed: %v", err)
	}
	fPow, err := polyPow(h, 3)
	if err != nil {
		t.Fatalf("polyPow failed: %v", err)
	}
	f := polyTruncateXk(fPow, 6, "x")

	root, err := PAdicRootModXk(f, 3, 6, "x")
	if err != nil {
		t.Fatalf("PAdicRootModXk failed: %v", err)
	}
	rootPow, err := polyPow(root, 3)
	if err != nil {
		t.Fatalf("polyPow(root,3) failed: %v", err)
	}
	if !polyTruncateXk(rootPow.Sub(f), 6, "x").IsZero() {
		t.Fatalf("root verification failed: root^3 != f mod x^6")
	}
}

func TestPAdicInverseModXk_ModP(t *testing.T) {
	p := big.NewInt(5)
	f := NewPolyModP([]*big.Int{big.NewInt(2), big.NewInt(1), big.NewInt(1)}, p)
	inv, err := PAdicInverseModXkModP(f, 5)
	if err != nil {
		t.Fatalf("PAdicInverseModXkModP failed: %v", err)
	}
	prod, _ := f.Mul(inv)
	prod = polyModPTruncateXk(prod, 5)
	one := NewPolyModP([]*big.Int{big.NewInt(1)}, p)
	if !functionalPolyModPEqual(prod, one) {
		t.Fatalf("inverse verification failed over F_5: f*inv mod x^5 = %v", prod)
	}
}

func TestPAdicRootModXk_ModP(t *testing.T) {
	p := big.NewInt(5)
	h := NewPolyModP([]*big.Int{big.NewInt(1), big.NewInt(2), big.NewInt(1)}, p)
	f := polyModPPowTrunc(h, 2, 6)

	root, err := PAdicRootModXkModP(f, 2, 6)
	if err != nil {
		t.Fatalf("PAdicRootModXkModP failed: %v", err)
	}
	rootPow := polyModPPowTrunc(root, 2, 6)
	if !functionalPolyModPEqual(rootPow, polyModPTruncateXk(f, 6)) {
		t.Fatalf("root verification failed over F_5")
	}
}
