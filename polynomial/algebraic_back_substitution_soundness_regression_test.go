package polynomial

import "testing"

func TestAlgebraicBackSubstitutionSoundnessAuditFamily(t *testing.T) {
	cases := []struct {
		integrand string
		points    []float64
	}{
		{"x/sqrt(1+x^2+(1+x^2)^(3/2))", []float64{0.4, 0.8, 1.2}},
		{"1/(x*sqrt(-1+x^2-x^4))", []float64{0.4, 0.8, 1.2}},
		{"1/((-1+x^4)*sqrt(2+x^2))", []float64{0.2, 0.5, 0.8}},
		{"1/((-1+x^2)*sqrt(2*x+x^2))", []float64{0.2, 0.5, 0.8}},
		{"x/((-1+x^2)*sqrt(1+2*x^4))", []float64{0.2, 0.5, 0.8}},
		{"x^2/((-1+x^3)*sqrt(1+2*x^6))", []float64{0.2, 0.5, 0.8}},
		{"x^3/((-1+x^4)*sqrt(1+2*x^8))", []float64{0.3, 0.6, 0.9}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			assertParametricComplexPrimitive(t, tc.integrand, nil, tc.points)
		})
	}
}
