package polynomial

import (
	"strings"
	"testing"
)

func TestProbabilityIntegralAndNormalSimulationTransforms(t *testing.T) {
	pit, err := ProbabilityIntegralTransformString("(x^2-1)/3", "x", "8165/10000")
	if err != nil {
		t.Fatalf("ProbabilityIntegralTransformString returned error: %v", err)
	}
	for _, want := range []string{"equation = (x^2-1)/3 = 1633/2000", "simulated_value = solve((x^2-1)/3 = 1633/2000, x)"} {
		if !strings.Contains(pit, want) {
			t.Fatalf("expected %q in %q", want, pit)
		}
	}

	normal, err := NormalSimulationTransformString("20", "10", "-12968/10000")
	if err != nil {
		t.Fatalf("NormalSimulationTransformString returned error: %v", err)
	}
	if !strings.Contains(normal, "x = 879/125") {
		t.Fatalf("unexpected normal transform: %q", normal)
	}

	exp, err := ExponentialTableTransformString("1/5", "12891/10000")
	if err != nil {
		t.Fatalf("ExponentialTableTransformString returned error: %v", err)
	}
	if !strings.Contains(exp, "x = 12891/2000") {
		t.Fatalf("unexpected exponential table transform: %q", exp)
	}
}

func TestDiscreteInverseCDFSimulation(t *testing.T) {
	out, err := DiscreteInverseCDFString("[0,1,2,3,4]", "[576/10000,1977/10000,2965/10000,2541/10000,1941/10000]", "48579/100000")
	if err != nil {
		t.Fatalf("DiscreteInverseCDFString returned error: %v", err)
	}
	for _, want := range []string{"selected_value = 2", "2553/10000 < 48579/100000 <= 2759/5000"} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}
}

func TestBinomialInverseCDFSimulation(t *testing.T) {
	out, err := BinomialInverseCDFString("8", "3/10", "74346/100000")
	if err != nil {
		t.Fatalf("BinomialInverseCDFString returned error: %v", err)
	}
	if !strings.Contains(out, "selected_value = 3") {
		t.Fatalf("unexpected binomial inverse-CDF output: %q", out)
	}
}
