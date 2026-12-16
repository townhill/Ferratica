package polynomial

import (
	"strings"
	"testing"
)

func TestStandardDiscreteDistributionData(t *testing.T) {
	tests := []struct {
		name string
		fn   func() (string, error)
		want []string
	}{
		{
			name: "binomial",
			fn:   func() (string, error) { return BinomialDataString("5", "1/3") },
			want: []string{"distribution = Binomial(5, 1/3)", "pgf = (2/3 + 1/3*s)^5", "mean = 5/3", "variance = 10/9"},
		},
		{
			name: "geometric_g1",
			fn:   func() (string, error) { return GeometricG1DataString("3/10") },
			want: []string{"distribution = GeometricG1(3/10)", "tail = P(X>=k)=q^(k-1)", "mean = 10/3", "variance = 70/9"},
		},
		{
			name: "poisson",
			fn:   func() (string, error) { return PoissonDataString("5/2") },
			want: []string{"distribution = Poisson(5/2)", "pgf = exp(-5/2*(1-s))", "mean = 5/2", "variance = 5/2"},
		},
	}
	for _, tt := range tests {
		out, err := tt.fn()
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tt.name, err)
		}
		for _, want := range tt.want {
			if !strings.Contains(out, want) {
				t.Fatalf("%s: expected %q in %q", tt.name, want, out)
			}
		}
	}
}

func TestDiscretePMFsExact(t *testing.T) {
	binom, err := BinomialPMFString("5", "1/3", "2")
	if err != nil {
		t.Fatalf("BinomialPMFString returned error: %v", err)
	}
	if binom != "80/243" {
		t.Fatalf("binomial pmf = %q, want 80/243", binom)
	}

	g1, err := GeometricG1PMFString("3/10", "3")
	if err != nil {
		t.Fatalf("GeometricG1PMFString returned error: %v", err)
	}
	if g1 != "147/1000" {
		t.Fatalf("G1 pmf = %q, want 147/1000", g1)
	}

	nb, err := NegativeBinomialG1PMFString("3", "3/10", "7")
	if err != nil {
		t.Fatalf("NegativeBinomialG1PMFString returned error: %v", err)
	}
	if nb != "194481/2000000" {
		t.Fatalf("negative binomial pmf = %q, want 194481/2000000", nb)
	}

	poisson, err := PoissonPMFString("5/2", "0")
	if err != nil {
		t.Fatalf("PoissonPMFString returned error: %v", err)
	}
	if poisson != "exp(-5/2)" {
		t.Fatalf("poisson pmf = %q, want exp(-5/2)", poisson)
	}
}

func TestPGFFromPMFCoeffAndMoments(t *testing.T) {
	pgf, err := PGFFromPMFString("[0,1,2]", "[1/4,1/2,1/4]", "s")
	if err != nil {
		t.Fatalf("PGFFromPMFString returned error: %v", err)
	}
	if pgf != "1/4 + 1/2*s + 1/4*s^2" {
		t.Fatalf("pgf = %q", pgf)
	}

	coeff, err := PGFCoeffString("1/4 + 1/2*s + 1/4*s^2", "s", "1")
	if err != nil {
		t.Fatalf("PGFCoeffString returned error: %v", err)
	}
	if coeff != "1/2" {
		t.Fatalf("coefficient = %q, want 1/2", coeff)
	}

	moments, err := PGFMeanVarianceString("1/4 + 1/2*s + 1/4*s^2", "s")
	if err != nil {
		t.Fatalf("PGFMeanVarianceString returned error: %v", err)
	}
	for _, want := range []string{"mean = 1", "variance = 1/2"} {
		if !strings.Contains(moments, want) {
			t.Fatalf("expected %q in %q", want, moments)
		}
	}
}

func TestPGFSumScaleAndIdentify(t *testing.T) {
	sum, err := PGFSumIndependentString("[1/2 + 1/2*s, 1/2 + 1/2*s]", "s")
	if err != nil {
		t.Fatalf("PGFSumIndependentString returned error: %v", err)
	}
	if !strings.Contains(sum, "1/4") || !strings.Contains(sum, "s^2") {
		t.Fatalf("unexpected sum pgf: %q", sum)
	}

	scaled, err := PGFScaleString("3/10*s/(1 - 7/10*s)", "s", "2")
	if err != nil {
		t.Fatalf("PGFScaleString returned error: %v", err)
	}
	if !strings.Contains(scaled, "s^2") {
		t.Fatalf("unexpected scaled pgf: %q", scaled)
	}

	identified, err := PGFIdentifyString("3*s/(4-s)", "s")
	if err != nil {
		t.Fatalf("PGFIdentifyString returned error: %v", err)
	}
	if !strings.Contains(identified, "GeometricG1(3/4)") {
		t.Fatalf("unexpected identification: %q", identified)
	}
}

func TestPoissonRareEventData(t *testing.T) {
	out, err := PoissonRareEventDataString("100", "0.04")
	if err != nil {
		t.Fatalf("PoissonRareEventDataString returned error: %v", err)
	}
	for _, want := range []string{"exact = Binomial(100, 1/25)", "approximation = Poisson(4)", "rough_rule_satisfied = true"} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}
}
