package polynomial

import (
	"math/cmplx"
	"testing"
)

// 3F2(1,1,1; 3/2, 2; t^2) = arcsin(t)^2/t^2 (the n = 0 case of Lemma 2 in integrate_arcsin_power_by_parts.go),
// compared outside the unit disc against the principal arcsin.
func TestPFQContinuationArcsinSquaredB24(t *testing.T) {
	for _, tt := range []complex128{1.3 + 0.4i, 0.8 + 0.7i, -1.1 + 0.9i, 0.3 - 1.6i, 2.5 + 0.2i, 0.1 + 0.97i} {
		z := tt * tt
		if cmplx.Abs(z) <= pfqUnitRadius {
			t.Fatalf("test point %v is inside the direct-series disc", tt)
		}
		got, ok := cmplxHypergeometricPFQ([]complex128{1, 1, 1}, []complex128{1.5, 2}, z)
		if !ok {
			t.Errorf("t=%v: declined", tt)
			continue
		}
		want := cmplx.Asin(tt) * cmplx.Asin(tt) / z
		if cmplx.Abs(got-want) > 1e-9*cmplx.Abs(want) {
			t.Errorf("t=%v: got %v want %v", tt, got, want)
		}
	}
}

// n = 1 of Lemma 2: t^2 arcsin(t) G1/2 - t^3 G3/6 = t - sqrt(1-t^2) arcsin(t), with G1 = 2F1(1/2,1;2;t^2),
// G3 = 3F2(1,3/2,3/2; 2, 5/2; t^2); the 2F1 side uses the independent 2F1 continuation.
func TestPFQContinuationLemma2N1B24(t *testing.T) {
	for _, tt := range []complex128{1.3 + 0.4i, 0.8 + 0.7i, -1.1 + 0.9i, 0.3 - 1.6i} {
		z := tt * tt
		g1, ok := cmplxHypergeometricPFQ([]complex128{0.5, 1}, []complex128{2}, z)
		if !ok {
			t.Fatalf("t=%v: 2F1 declined", tt)
		}
		as := cmplx.Asin(tt)
		want := (tt*tt*as*g1/2 - (tt - cmplx.Sqrt(1-tt*tt)*as)) * 6 / (tt * tt * tt)
		got, ok := cmplxHypergeometricPFQ([]complex128{1, 1.5, 1.5}, []complex128{2, 2.5}, z)
		if !ok {
			t.Errorf("t=%v: declined", tt)
			continue
		}
		if cmplx.Abs(got-want) > 1e-8*cmplx.Abs(want) {
			t.Errorf("t=%v: got %v want %v", tt, got, want)
		}
	}
}
