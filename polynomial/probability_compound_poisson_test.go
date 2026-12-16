package polynomial

import (
	"strings"
	"testing"
)

func TestCompoundPoissonGeometricG1SourceExample(t *testing.T) {
	out, err := CompoundPoissonGeometricG1DataString("15", "2", "2/5")
	if err != nil {
		t.Fatalf("CompoundPoissonGeometricG1DataString returned error: %v", err)
	}
	for _, want := range []string{
		"event_size_distribution = GeometricG1(2/5)",
		"event_size_mean_mu = 5/2",
		"event_size_variance_sigma2 = 15/4",
		"mean = 75",
		"variance = 300",
		"index = 4",
		"classification = overdispersed_more_variable_than_poisson",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestCompoundPoissonFromTableSourceActivity(t *testing.T) {
	out, err := CompoundPoissonFromTableString("12", "3", "[0,1,2,3]", "[1/5,3/10,2/5,1/10]")
	if err != nil {
		t.Fatalf("CompoundPoissonFromTableString returned error: %v", err)
	}
	for _, want := range []string{
		"event_size_mean = 7/5",
		"event_size_variance = 21/25",
		"mean = 252/5",
		"variance = 504/5",
		"index = 2",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestCompoundPoissonBernoulliThinningIsPoissonLike(t *testing.T) {
	out, err := CompoundPoissonBernoulliDataString("10", "3", "2/5")
	if err != nil {
		t.Fatalf("CompoundPoissonBernoulliDataString returned error: %v", err)
	}
	for _, want := range []string{
		"event_size_distribution = Bernoulli(2/5)",
		"mean = 12",
		"variance = 12",
		"index = 1",
		"classification = poisson_like_random_reference",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestCompoundPoissonPoissonSizeSourceExercise(t *testing.T) {
	out, err := CompoundPoissonPoissonSizeDataString("60", "4", "4/5")
	if err != nil {
		t.Fatalf("CompoundPoissonPoissonSizeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"event_size_distribution = Poisson(4/5)",
		"mean = 192",
		"variance = 1728/5",
		"index = 9/5",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestPointProcessDispersionSourceExercise(t *testing.T) {
	out, err := PointProcessDispersionString("3996/10", "5076/10")
	if err != nil {
		t.Fatalf("PointProcessDispersionString returned error: %v", err)
	}
	for _, want := range []string{
		"index = 47/37",
		"classification = overdispersed_more_variable_than_poisson",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestCompoundPoissonValidationFailures(t *testing.T) {
	if _, err := EventSizeMomentsString("[0,1]", "[1/4,1/4]"); err == nil {
		t.Fatalf("expected invalid probability sum to fail")
	}
	if _, err := CompoundPoissonDataString("0", "1", "1", "1"); err == nil {
		t.Fatalf("expected zero rate to fail")
	}
	if _, err := CompoundPoissonIndexString("0", "1"); err == nil {
		t.Fatalf("expected zero event-size mean to fail")
	}
}
