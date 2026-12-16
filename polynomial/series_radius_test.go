package polynomial

import (
	"strings"
	"testing"
)

func TestSeriesRadiusString_RationalLinearSingularity(t *testing.T) {
	got, err := SeriesRadiusString("1/(1-x)", "x", "0")
	if err != nil {
		t.Fatalf("SeriesRadiusString returned error: %v", err)
	}
	if !strings.Contains(got, "radius = 1") {
		t.Fatalf("missing radius in %q", got)
	}
	if !strings.Contains(got, "nearest singularities = [1]") {
		t.Fatalf("missing singularity list in %q", got)
	}
}

func TestSeriesRadiusString_RationalQuadraticSingularity(t *testing.T) {
	got, err := SeriesRadiusString("1/(1+x^2)", "x", "0")
	if err != nil {
		t.Fatalf("SeriesRadiusString returned error: %v", err)
	}
	if !strings.Contains(got, "radius = 1") {
		t.Fatalf("missing quadratic radius in %q", got)
	}
}

func TestSeriesRadiusCoefficientsString_Ratio(t *testing.T) {
	got, err := SeriesRadiusCoefficientsString("[1,2,4,8]")
	if err != nil {
		t.Fatalf("SeriesRadiusCoefficientsString returned error: %v", err)
	}
	if !strings.Contains(got, "radius = 1/2") {
		t.Fatalf("missing ratio-test radius in %q", got)
	}
}

func TestSeriesRadiusString_LogBranchPoint(t *testing.T) {
	got, err := SeriesRadiusString("log(1+x)", "x", "0")
	if err != nil {
		t.Fatalf("SeriesRadiusString log branch returned error: %v", err)
	}
	if !strings.Contains(got, "radius = 1") {
		t.Fatalf("missing log branch radius in %q", got)
	}
	if !strings.Contains(got, "nearest singularities = [-1]") {
		t.Fatalf("missing log branch singularity in %q", got)
	}
}

func TestSeriesRadiusString_TanCentered(t *testing.T) {
	got, err := SeriesRadiusString("tan(x)", "x", "0")
	if err != nil {
		t.Fatalf("SeriesRadiusString tan returned error: %v", err)
	}
	if !strings.Contains(got, "radius = pi/(2)") {
		t.Fatalf("missing tan radius in %q", got)
	}
	if !strings.Contains(got, "pi/(2)") {
		t.Fatalf("missing tan singularities in %q", got)
	}
}

func TestSeriesRadiusString_EntireTimesLog(t *testing.T) {
	got, err := SeriesRadiusString("exp(x)*log(1+x)", "x", "0")
	if err != nil {
		t.Fatalf("SeriesRadiusString entire-times-log returned error: %v", err)
	}
	if !strings.Contains(got, "radius = 1") {
		t.Fatalf("missing combined radius in %q", got)
	}
}
