package polynomial

import (
	"strings"
	"testing"
)

func TestLaurentSeriesString_RationalPole(t *testing.T) {
	got, err := LaurentSeriesString("z/(z-1)^2", "z", "1", "2", "2")
	if err != nil {
		t.Fatalf("LaurentSeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"1/(z-1)^2",
		"1/(z-1)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in Laurent series: %q", want, got)
		}
	}
}

func TestLaurentSeriesString_FinitePoleNonRational(t *testing.T) {
	got, err := LaurentSeriesString("exp(z)/z^2", "z", "0", "2", "2")
	if err != nil {
		t.Fatalf("LaurentSeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"1/z^2",
		"1/z",
		"1/2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in Laurent series: %q", want, got)
		}
	}
}

func TestLaurentSeriesString_FinitePoleNonRational_ComplexCenter(t *testing.T) {
	got, err := LaurentSeriesString("exp(z-i)/(z-i)^2", "z", "i", "2", "2")
	if err != nil {
		t.Fatalf("LaurentSeriesString returned error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"1/(z-i)^2",
		"1/(z-i)",
		"1/2",
	} {
		if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("missing %q in Laurent series: %q", want, got)
		}
	}

	order, err := PoleOrderString("exp(z)/(z-i)^2", "z", "i")
	if err != nil {
		t.Fatalf("PoleOrderString returned error: %v", err)
	}
	if order != "2" {
		t.Fatalf("unexpected complex-center pole order: %q", order)
	}

	singularity, err := SingularityTypeString("exp(z)/(z-i)^2", "z", "i")
	if err != nil {
		t.Fatalf("SingularityTypeString returned error: %v", err)
	}
	if singularity != "pole of order 2" {
		t.Fatalf("unexpected complex-center singularity type: %q", singularity)
	}
}

func TestPoleOrderString_FinitePoleNonRational_ComplexCenter_NonRealValue(t *testing.T) {
	order, err := PoleOrderString("exp(z)/(z-i)^2", "z", "i")
	if err != nil {
		t.Fatalf("PoleOrderString returned error: %v", err)
	}
	if order != "2" {
		t.Fatalf("unexpected complex-center pole order for exp(z)/(z-i)^2: %q", order)
	}
}

func TestResidueAndPoleOrderString(t *testing.T) {
	residue, err := ResidueString("exp(z)/z^2", "z", "0")
	if err != nil {
		t.Fatalf("ResidueString returned error: %v", err)
	}
	if residue != "1" {
		t.Fatalf("unexpected residue: %q", residue)
	}

	order, err := PoleOrderString("exp(z)/z^2", "z", "0")
	if err != nil {
		t.Fatalf("PoleOrderString returned error: %v", err)
	}
	if order != "2" {
		t.Fatalf("unexpected pole order: %q", order)
	}
}

func TestSingularityTypeString_Removable(t *testing.T) {
	got, err := SingularityTypeString("sin(z)/z", "z", "0")
	if err != nil {
		t.Fatalf("SingularityTypeString returned error: %v", err)
	}
	if got != "removable" {
		t.Fatalf("unexpected singularity type: %q", got)
	}
}

func TestLaurentSeriesString_RemovableZeroLimit(t *testing.T) {
	got, err := LaurentSeriesString("(1-cos(z))/z", "z", "0", "1", "3")
	if err != nil {
		t.Fatalf("LaurentSeriesString returned error: %v", err)
	}
	if strings.Contains(got, "/(z") {
		t.Fatalf("expected no principal part for removable zero-limit family, got %q", got)
	}
	if !strings.Contains(got, "1/2*z") {
		t.Fatalf("missing removable-series leading term in %q", got)
	}
}

func TestPrincipalPartString(t *testing.T) {
	got, err := PrincipalPartString("exp(z)/z^2", "z", "0", "2")
	if err != nil {
		t.Fatalf("PrincipalPartString returned error: %v", err)
	}
	for _, want := range []string{
		"1/z^2",
		"1/z",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in principal part: %q", want, got)
		}
	}
	if strings.Contains(got, "1/2") {
		t.Fatalf("principal part should not include nonnegative powers: %q", got)
	}
}

func TestLaurentAnnuliString_RationalExample(t *testing.T) {
	got, err := LaurentAnnuliString("1/((z-1)*(z-2))", "z", "0")
	if err != nil {
		t.Fatalf("LaurentAnnuliString returned error: %v", err)
	}
	for _, want := range []string{
		"0 < |z| < 1",
		"1 < |z| < 2",
		"2 < |z| < infinity",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing annulus %q in %q", want, got)
		}
	}
}

func TestLaurentSeriesOnString_MiddleAnnulus(t *testing.T) {
	got, err := LaurentSeriesOnString("1/((z-1)*(z-2))", "z", "0", "1", "2", "2", "2")
	if err != nil {
		t.Fatalf("LaurentSeriesOnString returned error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"annulus=1<|z|<2",
		"-1/z",
		"-1/z^2",
		"-1/2",
		"-1/4*z",
	} {
		if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("missing %q in %q", want, got)
		}
	}
}

func TestLaurentSeriesOnString_OuterQuadraticAnnulus(t *testing.T) {
	got, err := LaurentSeriesOnString("1/(1+z^2)", "z", "0", "1", "infinity", "4", "0")
	if err != nil {
		t.Fatalf("LaurentSeriesOnString returned error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"annulus=1<|z|<infinity",
		"1/z^2",
		"-1/z^4",
	} {
		if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("missing %q in %q", want, got)
		}
	}
}

func TestSeriesAndLaurentCoeffCommands(t *testing.T) {
	got, err := SeriesCoeffString("(1-cos(z))/z", "z", "0", "1")
	if err != nil {
		t.Fatalf("SeriesCoeffString returned error: %v", err)
	}
	if got != "1/2" {
		t.Fatalf("unexpected Taylor coefficient: %q", got)
	}

	laurentCoeff, err := LaurentCoeffString("exp(z)/z^2", "z", "0", "-1")
	if err != nil {
		t.Fatalf("LaurentCoeffString returned error: %v", err)
	}
	if laurentCoeff != "1" {
		t.Fatalf("unexpected Laurent coefficient: %q", laurentCoeff)
	}
}

func TestAnalyticAndSingularPartCommands(t *testing.T) {
	analytic, err := AnalyticPartString("exp(z)/z^2", "z", "0", "2")
	if err != nil {
		t.Fatalf("AnalyticPartString returned error: %v", err)
	}
	if strings.Contains(analytic, "/(z") {
		t.Fatalf("analytic part should not contain negative powers: %q", analytic)
	}
	if !strings.Contains(analytic, "1/2") {
		t.Fatalf("analytic part missing regular tail: %q", analytic)
	}

	singular, err := SingularPartString("exp(z)/z^2", "z", "0", "2")
	if err != nil {
		t.Fatalf("SingularPartString returned error: %v", err)
	}
	if !strings.Contains(singular, "1/z^2") || !strings.Contains(singular, "1/z") {
		t.Fatalf("unexpected singular part: %q", singular)
	}
}
