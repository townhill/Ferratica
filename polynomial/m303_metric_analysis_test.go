package polynomial

import (
	"strings"
	"testing"
)

func TestM303Chapter15FunctionSpaceTools(t *testing.T) {
	got, err := SupNormString("x", "0", "1")
	if err != nil {
		t.Fatalf("SupNormString returned error: %v", err)
	}
	if !strings.Contains(got, "1") {
		t.Fatalf("SupNormString = %q", got)
	}

	got, err = MaxMetricString("x", "0", "0", "1")
	if err != nil {
		t.Fatalf("MaxMetricString returned error: %v", err)
	}
	if !strings.Contains(got, "1") {
		t.Fatalf("MaxMetricString = %q", got)
	}

	got, err = MaxMetricString("x/n", "0", "0", "1")
	if err != nil {
		t.Fatalf("MaxMetricString(x/n) returned error: %v", err)
	}
	if !strings.Contains(got, "abs(1 / n)") {
		t.Fatalf("MaxMetricString(x/n) = %q", got)
	}

	got, err = PointwiseLimitDataString("x^n", "n", "0", "1")
	if err != nil {
		t.Fatalf("PointwiseLimitDataString returned error: %v", err)
	}
	if !strings.Contains(got, "pointwise = true") || !strings.Contains(got, "and 1 at x = 1") {
		t.Fatalf("PointwiseLimitDataString = %q", got)
	}

	got, err = UniformConvergenceDataString("x/n", "0", "n", "0", "1")
	if err != nil {
		t.Fatalf("UniformConvergenceDataString returned error: %v", err)
	}
	if !strings.Contains(got, "uniform = true") || !strings.Contains(got, "sup_distance = 1/n") {
		t.Fatalf("UniformConvergenceDataString = %q", got)
	}

	got, err = UniformConvergenceDataString("x^n", "0", "n", "0", "1")
	if err != nil {
		t.Fatalf("UniformConvergenceDataString(x^n) returned error: %v", err)
	}
	if !strings.Contains(got, "uniform = false") || !strings.Contains(got, "not even pointwise to 0") {
		t.Fatalf("UniformConvergenceDataString(x^n) = %q", got)
	}

	got, err = FunctionSpaceLimitDataString("x/n", "0", "dmax", "0", "1", "n")
	if err != nil {
		t.Fatalf("FunctionSpaceLimitDataString returned error: %v", err)
	}
	if !strings.Contains(got, "uniform = true") || !strings.Contains(got, "sup_distance = 1/n") {
		t.Fatalf("FunctionSpaceLimitDataString = %q", got)
	}

	got, err = IVTCertifyString("x^3-x-1", "1", "2", "0")
	if err != nil {
		t.Fatalf("IVTCertifyString returned error: %v", err)
	}
	if !strings.Contains(got, "certified = true") || !strings.Contains(got, "there exists c in [1, 2]") {
		t.Fatalf("IVTCertifyString = %q", got)
	}

	got, err = FixedPointTheoremString("1-x/2", "0", "2")
	if err != nil {
		t.Fatalf("FixedPointTheoremString returned error: %v", err)
	}
	if !strings.Contains(got, "certified = true") || !strings.Contains(got, "f(c) = c") {
		t.Fatalf("FixedPointTheoremString = %q", got)
	}

	got, err = BoundednessTheoremString("1/(x^2+1)", "-1", "1")
	if err != nil {
		t.Fatalf("BoundednessTheoremString returned error: %v", err)
	}
	if !strings.Contains(got, "Boundedness Theorem") || !strings.Contains(got, "certified = true") {
		t.Fatalf("BoundednessTheoremString = %q", got)
	}

	got, err = ExtremeValueTheoremString("sqrt(x)", "0", "1")
	if err != nil {
		t.Fatalf("ExtremeValueTheoremString returned error: %v", err)
	}
	if !strings.Contains(got, "Extreme Value Theorem") || !strings.Contains(got, "certified = true") {
		t.Fatalf("ExtremeValueTheoremString = %q", got)
	}
}

func TestM303Chapter15MetricHelpers(t *testing.T) {
	got, err := Distance2DString("[0,0]", "[3,4]")
	if err != nil {
		t.Fatalf("Distance2DString returned error: %v", err)
	}
	if got != "5" {
		t.Fatalf("Distance2DString = %q, want %q", got, "5")
	}

	got, err = Norm2DString("[3,4]")
	if err != nil {
		t.Fatalf("Norm2DString returned error: %v", err)
	}
	if got != "5" {
		t.Fatalf("Norm2DString = %q, want %q", got, "5")
	}

	got, err = DistanceNDString("[0,0,0]", "[1,2,2]")
	if err != nil {
		t.Fatalf("DistanceNDString returned error: %v", err)
	}
	if got != "3" {
		t.Fatalf("DistanceNDString = %q, want %q", got, "3")
	}

	got, err = TaxicabDistanceString("[0,0]", "[3,4]")
	if err != nil {
		t.Fatalf("TaxicabDistanceString returned error: %v", err)
	}
	if got != "7" {
		t.Fatalf("TaxicabDistanceString = %q, want %q", got, "7")
	}

	got, err = DiscreteMetricString("2", "5")
	if err != nil {
		t.Fatalf("DiscreteMetricString returned error: %v", err)
	}
	if got != "1" {
		t.Fatalf("DiscreteMetricString = %q, want %q", got, "1")
	}

	got, err = MixedMetric2DString("[0,0]", "[3,4]")
	if err != nil {
		t.Fatalf("MixedMetric2DString returned error: %v", err)
	}
	if got != "4" {
		t.Fatalf("MixedMetric2DString = %q, want %q", got, "4")
	}

	got, err = OpenBallString("euclidean2", "[0,0]", "1")
	if err != nil {
		t.Fatalf("OpenBallString returned error: %v", err)
	}
	if !strings.Contains(got, "(x-(0))^2 + (y-(0))^2 < (1)^2") {
		t.Fatalf("OpenBallString = %q", got)
	}

	got, err = ClosedBallString("taxicab", "[1,1]", "2")
	if err != nil {
		t.Fatalf("ClosedBallString returned error: %v", err)
	}
	if !strings.Contains(got, "abs(x-(1)) + abs(y-(1)) <= 2") {
		t.Fatalf("ClosedBallString = %q", got)
	}

	got, err = PullbackMetricDataString("2*x+1", "discrete", "[0,1]", "x")
	if err != nil {
		t.Fatalf("PullbackMetricDataString returned error: %v", err)
	}
	if !strings.Contains(got, "certified one-one") {
		t.Fatalf("PullbackMetricDataString = %q", got)
	}

	got, err = ProductMetricDataString("e2")
	if err != nil {
		t.Fatalf("ProductMetricDataString returned error: %v", err)
	}
	if !strings.Contains(got, "sqrt(d1(x1,y1)^2 + d2(x2,y2)^2)") {
		t.Fatalf("ProductMetricDataString = %q", got)
	}
}
