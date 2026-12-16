package polynomial

import "testing"

func TestConstructibleNgonString(t *testing.T) {
	got, err := ConstructibleNgonString("15")
	if err != nil {
		t.Fatalf("ConstructibleNgonString returned error: %v", err)
	}
	want := "true (n = 2^0 * 3 * 5 and phi(n) = 8 is a power of two)"
	if got != want {
		t.Fatalf("ConstructibleNgonString returned %q, want %q", got, want)
	}

	notConstructible, err := IsConstructiblePolygonString("9")
	if err != nil {
		t.Fatalf("IsConstructiblePolygonString returned error: %v", err)
	}
	wantFalse := "false (odd prime factor 3 appears with exponent 2, so n is not 2^k times a product of distinct Fermat primes)"
	if notConstructible != wantFalse {
		t.Fatalf("IsConstructiblePolygonString returned %q, want %q", notConstructible, wantFalse)
	}
}

func TestConstructiblePolygonDataString(t *testing.T) {
	got, err := ConstructiblePolygonDataString("15")
	if err != nil {
		t.Fatalf("ConstructiblePolygonDataString returned error: %v", err)
	}
	want := "constructible=true; factorization=3 * 5; fermat_primes=[3, 5]; phi(n)=8; phi_power_of_two=true; certificate=n = 2^0 * 3 * 5 and phi(n) = 8 is a power of two"
	if got != want {
		t.Fatalf("ConstructiblePolygonDataString returned %q, want %q", got, want)
	}
}
