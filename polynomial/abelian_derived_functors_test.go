package polynomial

import (
	"strings"
	"testing"
)

func TestParseAbelianGroupStringCanonicalizesTorsion(t *testing.T) {
	group, err := ParseAbelianGroupString("Z^2 + Z/2Z + Z/3Z")
	if err != nil {
		t.Fatalf("ParseAbelianGroupString returned error: %v", err)
	}
	if got := formatAbelianGroup(group); got != "Z^2 + Z/6Z" {
		t.Fatalf("group = %s, want Z^2 + Z/6Z", got)
	}
}

func TestAbelianTensorAndTorCyclicFormulas(t *testing.T) {
	tensor, err := AbelianTensorString("Z/6Z", "Z/10Z")
	if err != nil {
		t.Fatalf("AbelianTensorString returned error: %v", err)
	}
	if !strings.Contains(tensor, "tensor = Z/2Z") {
		t.Fatalf("unexpected tensor output: %s", tensor)
	}
	tor, err := AbelianTorString("Z/6Z", "Z/10Z")
	if err != nil {
		t.Fatalf("AbelianTorString returned error: %v", err)
	}
	if !strings.Contains(tor, "Tor_1 = Z/2Z") {
		t.Fatalf("unexpected Tor output: %s", tor)
	}
}

func TestAbelianExtAndHomFormulas(t *testing.T) {
	ext, err := AbelianExtString("Z/4Z", "Z^2 + Z/6Z")
	if err != nil {
		t.Fatalf("AbelianExtString returned error: %v", err)
	}
	if !strings.Contains(ext, "Ext^1 = Z/2Z + Z/4Z + Z/4Z") {
		t.Fatalf("unexpected Ext output: %s", ext)
	}
	hom, err := AbelianHomString("Z + Z/4Z", "Z/6Z")
	if err != nil {
		t.Fatalf("AbelianHomString returned error: %v", err)
	}
	if !strings.Contains(hom, "Hom = Z/2Z + Z/6Z") {
		t.Fatalf("unexpected Hom output: %s", hom)
	}
}

func TestAbelianDerivedDataIncludesAllOperations(t *testing.T) {
	got, err := AbelianDerivedDataString("Z/2Z", "Z/4Z")
	if err != nil {
		t.Fatalf("AbelianDerivedDataString returned error: %v", err)
	}
	for _, want := range []string{"tensor = Z/2Z", "Tor_1 = Z/2Z", "Ext^1(A,B) = Z/2Z", "Hom(A,B) = Z/2Z"} {
		if !strings.Contains(got, want) {
			t.Fatalf("output %q missing %q", got, want)
		}
	}
}
