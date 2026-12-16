package polynomial

import "testing"

func TestPolyHalfGCDKernel_DegreeDropAndInvariant(t *testing.T) {
	const x = "x"
	g := polyFromIntCoeffs(x, 3, -2, 1) // x^2-2x+3
	f1 := polyFromIntCoeffs(x, 5, 0, -7, 2, 0, 1, -1, 0, 3, 0, 1)
	f2 := polyFromIntCoeffs(x, -4, 6, 0, -5, 1, 0, 2, -1, 1)

	a := g.Mul(f1).Mul(f1)
	b := g.Mul(f2).Mul(f2)
	if b.Degree() > a.Degree() {
		a, b = b, a
	}

	drop := 12
	state, err := PolyHalfGCDKernel(a, b, drop)
	if err != nil {
		t.Fatalf("PolyHalfGCDKernel failed: %v", err)
	}
	if state == nil || state.R0 == nil || state.R1 == nil {
		t.Fatalf("expected non-nil kernel result")
	}
	if len(state.Quotients) == 0 {
		t.Fatalf("expected at least one quotient from kernel")
	}

	// Verify Bézout row invariants.
	checkR0 := state.S0.Mul(a).Add(state.T0.Mul(b))
	if !checkR0.Sub(state.R0).IsZero() {
		t.Fatalf("kernel invariant failed for r0")
	}
	checkR1 := state.S1.Mul(a).Add(state.T1.Mul(b))
	if !checkR1.Sub(state.R1).IsZero() {
		t.Fatalf("kernel invariant failed for r1")
	}

	if !state.R1.IsZero() {
		if a.Degree()-state.R1.Degree() < drop {
			t.Fatalf("expected degree drop >= %d, got %d", drop, a.Degree()-state.R1.Degree())
		}
	}
}

func TestPolyExtendedGCDFast_ParityWithClassical(t *testing.T) {
	const x = "x"
	g := polyFromIntCoeffs(x, 2, -1, 0, 1, -3, 0, 0, 1)
	f1 := polyFromIntCoeffs(x, 1, 0, 3, -2, 0, 5, -1, 2, 0, 0, 3, 0, 1)
	f2 := polyFromIntCoeffs(x, -1, 4, 0, 0, -3, 1, 0, 2, -2, 1, 0, 1)

	// Raise degrees to exercise the fast recursive path.
	a := g.Mul(f1)
	b := g.Mul(f2)
	for i := 0; i < 3; i++ {
		a = a.Mul(f1)
		b = b.Mul(f2)
	}

	t.Setenv("BRONSTEIN_EXTGCD_BACKEND", "classic")
	sClassic, tClassic, gClassic, err := PolyExtendedGCD(a, b)
	if err != nil {
		t.Fatalf("classic PolyExtendedGCD failed: %v", err)
	}
	if !sClassic.Mul(a).Add(tClassic.Mul(b)).Sub(gClassic).IsZero() {
		t.Fatalf("classic bezout identity failed")
	}

	t.Setenv("BRONSTEIN_EXTGCD_BACKEND", "fast")
	sFast, tFast, gFast, err := PolyExtendedGCD(a, b)
	if err != nil {
		t.Fatalf("fast PolyExtendedGCD failed: %v", err)
	}
	if !sFast.Mul(a).Add(tFast.Mul(b)).Sub(gFast).IsZero() {
		t.Fatalf("fast bezout identity failed")
	}

	gClassicMonic := monicNormalizedForTest(gClassic)
	gFastMonic := monicNormalizedForTest(gFast)
	if !gClassicMonic.Sub(gFastMonic).IsZero() {
		t.Fatalf("fast/classic gcd mismatch\nclassic: %s\nfast:    %s", gClassicMonic, gFastMonic)
	}
}

func TestPolyExtendedGCDFast_HighDegreeRegression(t *testing.T) {
	const x = "x"
	base1 := polyFromIntCoeffs(x, 3, -1, 0, 2, -4, 0, 1)
	base2 := polyFromIntCoeffs(x, 5, 0, -2, 0, 1, -1, 1)
	common := polyFromIntCoeffs(x, -2, 1, 0, 0, 1)

	a := common
	b := common
	for i := 0; i < 8; i++ {
		a = a.Mul(base1)
		b = b.Mul(base2)
	}

	s, tCoeff, g, err := PolyExtendedGCDFast(a, b)
	if err != nil {
		t.Fatalf("PolyExtendedGCDFast failed on high-degree input: %v", err)
	}
	if s == nil || tCoeff == nil || g == nil {
		t.Fatalf("expected non-nil outputs")
	}
	if !s.Mul(a).Add(tCoeff.Mul(b)).Sub(g).IsZero() {
		t.Fatalf("high-degree bezout identity failed")
	}
}
