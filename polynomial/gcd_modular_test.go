package polynomial

import (
	"math/big"
	"testing"
)

func polyFromIntCoeffs(varName string, coeffs ...int64) *PolyOverField {
	p := NewPolyOverFieldZero()
	for exp, c := range coeffs {
		if c == 0 {
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial(varName, NewRationalConst(big.NewRat(c, 1)), exp))
	}
	if p.Var == "" {
		return NewPolyOverFieldConst(rationalZero)
	}
	return p
}

func monicNormalizedForTest(p *PolyOverField) *PolyOverField {
	if p == nil || p.IsZero() || p.Degree() <= 0 {
		return p
	}
	lc := p.LeadingCoeff()
	return p.Mul(NewPolyOverFieldConst(rationalOne.Div(lc)))
}

func TestPolyGCDTuned_ModularMatchesEuclidean(t *testing.T) {
	const x = "x"
	g := polyFromIntCoeffs(x, 11, 7, -5, 1) // x^3 - 5x^2 + 7x + 11
	f1 := polyFromIntCoeffs(x, 1299709, -999983, 271828, -314159, 424242, 77777, -55555, 3333, 1)
	f2 := polyFromIntCoeffs(x, -104729, 65537, -50021, 40009, -30011, 20003, -1009, 1)

	a := g.Mul(f1)
	b := g.Mul(f2)

	SetPolyGCDBackend(PolyGCDBackendEuclidean)
	want, err := PolyGCDTuned(a, b)
	if err != nil {
		t.Fatalf("euclidean tuned gcd failed: %v", err)
	}

	SetPolyGCDBackend(PolyGCDBackendModular)
	defer SetPolyGCDBackend(PolyGCDBackendAuto)
	got, err := PolyGCDTuned(a, b)
	if err != nil {
		t.Fatalf("modular tuned gcd failed: %v", err)
	}

	wantMonic := monicNormalizedForTest(want)
	gotMonic := monicNormalizedForTest(got)
	if !wantMonic.Sub(gotMonic).IsZero() {
		t.Fatalf("modular gcd mismatch\nwant: %s\ngot:  %s", wantMonic.String(), gotMonic.String())
	}
}

func TestPolyGCDTuned_ModularFallbackForNonIntegralMonic(t *testing.T) {
	const x = "x"
	// gcd is 2x+1, whose monic version x+1/2 is not integral.
	g := polyFromIntCoeffs(x, 1, 2)
	f1 := polyFromIntCoeffs(x, 13, -9, 5, 1)
	f2 := polyFromIntCoeffs(x, -3, 8, -2, 1)

	a := g.Mul(f1)
	b := g.Mul(f2)

	SetPolyGCDBackend(PolyGCDBackendEuclidean)
	want, err := PolyGCDTuned(a, b)
	if err != nil {
		t.Fatalf("euclidean tuned gcd failed: %v", err)
	}

	SetPolyGCDBackend(PolyGCDBackendModular)
	defer SetPolyGCDBackend(PolyGCDBackendAuto)
	got, err := PolyGCDTuned(a, b)
	if err != nil {
		t.Fatalf("modular tuned gcd failed: %v", err)
	}

	wantMonic := monicNormalizedForTest(want)
	gotMonic := monicNormalizedForTest(got)
	if !wantMonic.Sub(gotMonic).IsZero() {
		t.Fatalf("modular fallback gcd mismatch\nwant: %s\ngot:  %s", wantMonic.String(), gotMonic.String())
	}
}
