package polynomial

import "testing"

func TestPolyMVPrimitiveGCD_NilInputs_NoPanic(t *testing.T) {
	t.Run("nil_and_poly", func(t *testing.T) {
		defer func() {
			if r := recover(); r != nil {
				t.Fatalf("polyMVPrimitiveGCD panicked on nil input: %v", r)
			}
		}()
		g := polyMVPrimitiveGCD(nil, NewPolyVar("x"))
		if g == nil {
			t.Fatalf("expected non-nil gcd")
		}
	})

	t.Run("both_nil", func(t *testing.T) {
		defer func() {
			if r := recover(); r != nil {
				t.Fatalf("polyMVPrimitiveGCD panicked on both nil inputs: %v", r)
			}
		}()
		g := polyMVPrimitiveGCD(nil, nil)
		if g == nil || !g.IsOne() {
			t.Fatalf("expected gcd( nil, nil ) = 1, got %v", g)
		}
	})
}
