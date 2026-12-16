package polynomial

import (
	"strings"
	"testing"
)

func TestDiffusionProcessDataStringBrownianFamily(t *testing.T) {
	cases := []struct {
		process string
		class   string
		extra   string
	}{
		{"brownian", "process_class = brownian", "implemented_transform = identity"},
		{"drifted_brownian", "process_class = drifted_brownian", "affine drift transform"},
		{"geometric_brownian", "process_class = geometric_brownian", "continuous exponential transform"},
	}
	for _, tc := range cases {
		got, err := DiffusionProcessDataString(tc.process)
		if err != nil {
			t.Fatalf("DiffusionProcessDataString(%q) returned error: %v", tc.process, err)
		}
		for _, want := range []string{
			tc.class,
			"continuous_time = true",
			"continuous_paths = true",
			"strong_markov = true",
			"diffusion_process = true",
			tc.extra,
		} {
			if !strings.Contains(got, want) {
				t.Fatalf("DiffusionProcessDataString(%q) missing %q in %q", tc.process, want, got)
			}
		}
	}
}

func TestStoppingTimeDataStringAcceptedAndRejected(t *testing.T) {
	hit, err := StoppingTimeDataString("hit(a)", "brownian")
	if err != nil {
		t.Fatalf("StoppingTimeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"stopping_time = true",
		"future_dependent = false",
		"depends_only_on_past = true",
		"identified_at_occurrence = true",
		"certificate_kind = first_hitting_time",
		"first attainment time is identified",
	} {
		if !strings.Contains(hit, want) {
			t.Fatalf("accepted stopping time missing %q in %q", want, hit)
		}
	}

	lastZero, err := StoppingTimeDataString("last_zero_before_hit(1)", "brownian")
	if err != nil {
		t.Fatalf("StoppingTimeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"stopping_time = false",
		"future_dependent = true",
		"depends_only_on_past = false",
		"identified_at_occurrence = false",
		"certificate_kind = future_dependent_time",
		"requires future path information",
	} {
		if !strings.Contains(lastZero, want) {
			t.Fatalf("future-dependent time missing %q in %q", want, lastZero)
		}
	}
}

func TestStrongMarkovDataStringStoppingTimeGate(t *testing.T) {
	got, err := StrongMarkovDataString("brownian", "W_a")
	if err != nil {
		t.Fatalf("StrongMarkovDataString returned error: %v", err)
	}
	for _, want := range []string{
		"stopping_time = true",
		"strong_markov_applicable = true",
		"post_time_law = brownian_from_stopped_state",
		"independent_of_past_before_time = true",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("strong Markov accepted case missing %q in %q", want, got)
		}
	}

	rejected, err := StrongMarkovDataString("brownian", "last_zero_before_hit(1)")
	if err != nil {
		t.Fatalf("StrongMarkovDataString returned error: %v", err)
	}
	for _, want := range []string{
		"stopping_time = false",
		"strong_markov_applicable = false",
		"post_time_law = constrained_by_future_event",
	} {
		if !strings.Contains(rejected, want) {
			t.Fatalf("strong Markov rejected case missing %q in %q", want, rejected)
		}
	}
}
