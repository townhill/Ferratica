package polynomial

import "testing"

func TestZeroOrderString_FiniteOrders(t *testing.T) {
	got, err := ZeroOrderString("sin(z)-z", "z", "0")
	if err != nil {
		t.Fatalf("ZeroOrderString returned error: %v", err)
	}
	if got != "3" {
		t.Fatalf("unexpected zero order: %q", got)
	}

	removable, err := ZeroOrderString("sin(z)/z", "z", "0")
	if err != nil {
		t.Fatalf("ZeroOrderString removable case returned error: %v", err)
	}
	if removable != "0" {
		t.Fatalf("unexpected removable zero order: %q", removable)
	}
}

func TestZeroOrderString_InfiniteAndPole(t *testing.T) {
	got, err := ZeroOrderString("0", "z", "0")
	if err != nil {
		t.Fatalf("ZeroOrderString zero germ returned error: %v", err)
	}
	if got != "infinity" {
		t.Fatalf("unexpected infinite zero-order result: %q", got)
	}

	if _, err := ZeroOrderString("1/z", "z", "0"); err == nil {
		t.Fatalf("expected pole input to be rejected")
	}
}
