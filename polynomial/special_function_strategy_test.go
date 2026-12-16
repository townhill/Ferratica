package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionStrategyString(t *testing.T) {
	got, err := SpecialFunctionStrategyString()
	if err != nil {
		t.Fatalf("SpecialFunctionStrategyString returned error: %v", err)
	}
	for _, want := range []string{"strategy_registry", "exact identities", "ContinuedFractionMethods", "AsymptoticMethods"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in strategy summary:\n%s", want, got)
		}
	}
}

func TestSpecialFunctionStrategyLookupByRegisteredFunction(t *testing.T) {
	cases := []struct {
		query string
		want  []string
	}{
		{"GammaInc", []string{"canonical = IncompleteGamma", "continued_fraction", "P(a,z)+Q(a,z)=1", "Stokes"}},
		{"ExpIntegralE", []string{"canonical = IncompleteGamma", "E_p(z)", "connection formula"}},
		{"erfc", []string{"canonical = ErrorFresnelVoigt", "Faddeeva", "avoid complement subtraction"}},
		{"BesselJ", []string{"canonical = BesselCylinder", "Miller backward recurrence", "quotient continued fractions"}},
		{"Hypergeometric2F1", []string{"canonical = HypergeometricMeijer", "Euler/Pfaff", "cut [1,+infinity)"}},
		{"qd", []string{"canonical = ContinuedFractionMethods", "quotient-difference", "Steed"}},
	}
	for _, tc := range cases {
		got, err := SpecialFunctionStrategyString(tc.query)
		if err != nil {
			t.Fatalf("SpecialFunctionStrategyString(%s) returned error: %v", tc.query, err)
		}
		for _, want := range tc.want {
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q in %s strategy:\n%s", want, tc.query, got)
			}
		}
	}
}
