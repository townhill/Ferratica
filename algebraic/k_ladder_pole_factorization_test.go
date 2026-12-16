package algebraic

import (
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// TestPoleDenominatorFactorsOverConstantField pins that the k-ladder factors the pole
// denominator over the represented coefficient field K, not over Q.
//
// With algebraic constants present the pole denominator genuinely lives in K[x], and
// FactorUnivariateQ cannot see it at all — it fails outright with "coefficients must be
// constant", which made kResiduePlaces bail before examining a single place. For
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) the denominator is (x^3+1)(x^3+10+6*sqrt(3)) and
// must split over K = Q(sqrt(3)) into the linear prime x+1+sqrt(3) (the place over
// x = -(1+sqrt(3))), its quadratic cofactor x^2-(1+sqrt(3))x+(4+2*sqrt(3)), and the two
// factors of x^3+1.
func TestPoleDenominatorFactorsOverConstantField(t *testing.T) {
	parsed, errs := parser.Parse("x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	top := builder.Field.GetTopExtension()
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("convert: %v", err)
	}
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		t.Fatalf("coords: %v", err)
	}
	coords, err = normalizeCoordinatesOverField(coords, "x", builder.Field)
	if err != nil {
		t.Fatalf("normalize: %v", err)
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c == nil || c.IsZero() {
			continue
		}
		d, ok, derr := polynomial.CancelledDenominatorModuloField(c, "x", builder.Field)
		if derr != nil || !ok || d == nil {
			continue
		}
		denoms = append(denoms, d)
	}
	poleDenom, err := polynomial.PolyLCMList(denoms)
	if err != nil {
		t.Fatalf("pole denominator: %v", err)
	}

	// Over Q this is not even representable.
	if _, qerr := polynomial.FactorUnivariateQ(poleDenom); qerr == nil {
		t.Fatalf("expected FactorUnivariateQ to reject the K[x] pole denominator %v", poleDenom)
	}

	k := &kArith{P: polynomial.NewPolyOverFieldVar("z"), zVar: "z", constField: builder.Field}
	facs, err := factorPoleDenominatorOverK(poleDenom, k)
	if err != nil {
		t.Fatalf("factoring the pole denominator over K failed: %v", err)
	}
	if len(facs) != 4 {
		t.Fatalf("expected 4 primes over K, got %d: %v", len(facs), facs)
	}
	degrees := map[int]int{}
	for _, q := range facs {
		if q == nil {
			t.Fatalf("nil factor in %v", facs)
		}
		degrees[q.Degree()]++
	}
	if degrees[1] != 2 || degrees[2] != 2 {
		t.Fatalf("expected two linear and two quadratic primes over K, got %v from %v", degrees, facs)
	}
}
