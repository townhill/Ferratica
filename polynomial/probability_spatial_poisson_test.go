package polynomial

import (
	"strings"
	"testing"
)

func TestSpatialPoissonCountSourceExample(t *testing.T) {
	out, err := SpatialPoissonCountDataString("16/10", "9/4")
	if err != nil {
		t.Fatalf("SpatialPoissonCountDataString returned error: %v", err)
	}
	for _, want := range []string{
		"distribution = Poisson(18/5)",
		"mean = 18/5",
		"variance = 18/5",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}

	p0, err := SpatialPoissonCountPMFString("16/10", "9/4", "0")
	if err != nil {
		t.Fatalf("SpatialPoissonCountPMFString returned error: %v", err)
	}
	if p0 != "exp(-18/5)" {
		t.Fatalf("unexpected P(N=0): got %q", p0)
	}

	cdf2, err := SpatialPoissonCountCDFString("16/10", "9/4", "2")
	if err != nil {
		t.Fatalf("SpatialPoissonCountCDFString returned error: %v", err)
	}
	if cdf2 != "277/25*exp(-18/5)" {
		t.Fatalf("unexpected P(N<=2): got %q", cdf2)
	}

	atLeast3, err := SpatialPoissonCountAtLeastString("16/10", "9/4", "3")
	if err != nil {
		t.Fatalf("SpatialPoissonCountAtLeastString returned error: %v", err)
	}
	if atLeast3 != "1 - 277/25*exp(-18/5)" {
		t.Fatalf("unexpected P(N>=3): got %q", atLeast3)
	}
}

func TestSpatialRectanglePointsSourceExample(t *testing.T) {
	out, err := SpatialRectanglePointsString("20", "20", "[463/1000,230/1000]", "[4/1000,567/1000]")
	if err != nil {
		t.Fatalf("SpatialRectanglePointsString returned error: %v", err)
	}
	for _, want := range []string{
		"(463/50, 2/25)",
		"(23/5, 567/50)",
		"source = M343 Book 2 lines 2020-2042",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestRayleighNearestSourceFormulas(t *testing.T) {
	out, err := RayleighNearestDataString("60")
	if err != nil {
		t.Fatalf("RayleighNearestDataString returned error: %v", err)
	}
	for _, want := range []string{
		"cdf = 1 - exp(-60*pi",
		"mean = 1/(2*sqrt(60))",
		"variance = (4 - pi)/(240*pi)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}

	survival, err := RayleighNearestSurvivalString("60", "1/10")
	if err != nil {
		t.Fatalf("RayleighNearestSurvivalString returned error: %v", err)
	}
	if survival != "exp(-3/5*pi)" {
		t.Fatalf("unexpected survival: got %q", survival)
	}

	cdf, err := RayleighNearestCDFString("60", "1/20")
	if err != nil {
		t.Fatalf("RayleighNearestCDFString returned error: %v", err)
	}
	if cdf != "1 - exp(-3/20*pi)" {
		t.Fatalf("unexpected cdf: got %q", cdf)
	}
}

func TestNearestNeighborDimensionVariants(t *testing.T) {
	oneD, err := NearestNeighbor1DDataString("lambda")
	if err != nil {
		t.Fatalf("NearestNeighbor1DDataString returned error: %v", err)
	}
	for _, want := range []string{
		"distribution = Exponential(2*lambda)",
		"cdf = 1 - exp(-2*lambda*x)",
		"mean = 1/(2*lambda)",
	} {
		if !strings.Contains(oneD, want) {
			t.Fatalf("1D output %q missing %q", oneD, want)
		}
	}

	threeD, err := NearestNeighbor3DDataString("lambda")
	if err != nil {
		t.Fatalf("NearestNeighbor3DDataString returned error: %v", err)
	}
	for _, want := range []string{
		"cdf = 1 - exp(-4/3*pi*lambda",
		"survival = exp(-4/3*pi*lambda",
		"median = ((3*log(2))/(4*pi*lambda))^(1/3)",
	} {
		if !strings.Contains(threeD, want) {
			t.Fatalf("3D output %q missing %q", threeD, want)
		}
	}
}

func TestSpatialPoissonValidationFailures(t *testing.T) {
	if _, err := SpatialPoissonCountDataString("0", "1"); err == nil {
		t.Fatalf("expected zero density to fail")
	}
	if _, err := SpatialPoissonCountPMFString("1", "1", "-1"); err == nil {
		t.Fatalf("expected negative count to fail")
	}
	if _, err := SpatialRectanglePointsString("20", "20", "[1/2]", "[1/2,1/3]"); err == nil {
		t.Fatalf("expected mismatched uniform vectors to fail")
	}
	if _, err := RayleighNearestBetweenString("60", "2", "1"); err == nil {
		t.Fatalf("expected reversed exact distance interval to fail")
	}
}
