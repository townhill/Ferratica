package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// Ferratica-imitx. IntegrateWithFieldTraced reruns the whole integrator with the
// infinite-place reduction enabled when the first pass is inconclusive. The rerun differs from
// the first pass only at that reduction, so it is skipped when the reduction cannot run on the
// curve and derivation at all.
func TestInfinitePlaceReductionCouldRun(t *testing.T) {
	quadratic := tyCurve(t, 2, 1, 0, 1) // y^2 = 1 + x^2
	cubic := tyCurve(t, 3, 2, 0, 0, 1)  // y^3 = 2 + x^3
	basisOf := func(ext *AlgebraicExtension) *IntegralBasis {
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatal(err)
		}
		return basis
	}
	// D(x) = 1/(1 + x^2): x stands for a monomial of a tower, as arctan(a*x) does in RUBI 5.3.2.
	towerD := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalFunc(tyPolyX(1), tyPolyX(1, 0, 1)),
	}}
	onQuadratic := tyElem(quadratic, nil, tyPolyX(0, 1)) // x*y
	cases := []struct {
		name  string
		f     *AlgebraicFunction
		basis *IntegralBasis
		D     *polynomial.DiffOperator
		want  bool
	}{
		{"quadratic, d/dx", nil, basisOf(quadratic), polynomial.CreateBaseDiffOperator("x"), true},
		{"cubic, d/dx", nil, basisOf(cubic), polynomial.CreateBaseDiffOperator("x"), true},
		{"quadratic, implicit d/dx", nil, basisOf(quadratic), nil, true},
		{"quadratic, tower derivation", nil, basisOf(quadratic), towerD, false},
		{"cubic, tower derivation", nil, basisOf(cubic), towerD, false},
		{"derivation of another variable", nil, basisOf(quadratic), polynomial.CreateBaseDiffOperator("t"), false},
		{"no basis: read off the integrand's curve", onQuadratic, nil, polynomial.CreateBaseDiffOperator("x"), true},
		{"no basis, tower derivation", onQuadratic, nil, towerD, false},
		{"no basis, no integrand", nil, nil, polynomial.CreateBaseDiffOperator("x"), false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := infinitePlaceReductionCouldRun(tc.f, tc.basis, tc.D); got != tc.want {
				t.Fatalf("infinitePlaceReductionCouldRun = %v, want %v", got, tc.want)
			}
		})
	}
}

// The skip agrees with the reduction itself: where the predicate says no, the reduction declines
// on the derivation alone, whatever the integrand.
func TestInfinitePlaceReductionDeclinesWhereTheRetryIsSkipped(t *testing.T) {
	ext := tyCurve(t, 2, 1, 0, 1)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	towerD := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalFunc(tyPolyX(1), tyPolyX(1, 0, 1)),
	}}
	if infinitePlaceReductionCouldRun(nil, basis, towerD) {
		t.Fatal("fixture drifted: the predicate admits the tower derivation")
	}
	for _, h := range []*AlgebraicFunction{
		tyElem(ext, nil, tyPolyX(0, 0, 1)),     // x^2*y
		tyElem(ext, tyPolyX(1), tyPolyX(0, 1)), // 1 + x*y
	} {
		if _, status, why := reduceInfinitePlacePoles(h, basis, towerD, nil); status != infinitePlaceReductionDeclined {
			t.Fatalf("%s: reduction status %v (%s), want declined", h, status, why)
		}
	}
}
