package polynomial

import (
	"math/big"
	"testing"
)

func TestInterpolatePolyOverField_DeduplicatesPointerEquivalentX(t *testing.T) {
	// Two distinct pointers representing x=1, both with y=2, plus point (2,3).
	x1a := big.NewRat(1, 1)
	x1b := new(big.Rat).Set(x1a)
	x2 := big.NewRat(2, 1)

	points := map[*big.Rat]*big.Rat{
		x1a: big.NewRat(2, 1),
		x1b: big.NewRat(2, 1),
		x2:  big.NewRat(3, 1),
	}

	got, err := InterpolatePolyOverField(points, "z")
	if err != nil {
		t.Fatalf("InterpolatePolyOverField returned error: %v", err)
	}

	// Expected line through (1,2), (2,3): z + 1
	want := NewPolyOverFieldMonomial("z", rationalOne, 1).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

	if !got.Sub(want).IsZero() {
		t.Fatalf("unexpected interpolation polynomial:\n got: %v\nwant: %v", got, want)
	}
}

func TestInterpolatePolyOverField_ConflictingDuplicateXErrors(t *testing.T) {
	x1a := big.NewRat(1, 1)
	x1b := new(big.Rat).Set(x1a)

	points := map[*big.Rat]*big.Rat{
		x1a: big.NewRat(2, 1),
		x1b: big.NewRat(5, 1), // same x value, conflicting y value
	}

	_, err := InterpolatePolyOverField(points, "z")
	if err == nil {
		t.Fatalf("expected error for conflicting duplicate x-values, got nil")
	}
}
