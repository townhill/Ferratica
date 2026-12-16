package polynomial

import (
	"strings"
	"testing"
)

func TestSimpleEpidemicRatesAndWaitingMoments(t *testing.T) {
	rate, err := SimpleEpidemicRateString("2", "5", "3")
	if err != nil {
		t.Fatalf("SimpleEpidemicRateString returned error: %v", err)
	}
	for _, want := range []string{
		"beta = 2",
		"total_size = 5",
		"beta_y = 3",
	} {
		if !strings.Contains(rate, want) {
			t.Fatalf("expected %q in simple epidemic rate output:\n%s", want, rate)
		}
	}

	waiting, err := SimpleEpidemicWaitingMomentsString("2", "5", "3", "2")
	if err != nil {
		t.Fatalf("SimpleEpidemicWaitingMomentsString returned error: %v", err)
	}
	for _, want := range []string{
		"rates = [beta_3=3, beta_4=2]",
		"mean_waiting_time = 5/6",
		"variance_waiting_time = 13/36",
	} {
		if !strings.Contains(waiting, want) {
			t.Fatalf("expected %q in simple epidemic waiting output:\n%s", want, waiting)
		}
	}

	duration, err := SimpleEpidemicDurationString("2", "5", "3")
	if err != nil {
		t.Fatalf("SimpleEpidemicDurationString returned error: %v", err)
	}
	if !strings.Contains(duration, "mean_waiting_time = 5/6") || !strings.Contains(duration, "variance_waiting_time = 13/36") {
		t.Fatalf("unexpected simple epidemic duration output:\n%s", duration)
	}
}

func TestSimpleEpidemicDeterministicAndStatePMF(t *testing.T) {
	deterministic, err := SimpleEpidemicDeterministicString("4", "112", "1", "t")
	if err != nil {
		t.Fatalf("SimpleEpidemicDeterministicString returned error: %v", err)
	}
	for _, want := range []string{
		"differential_equation = dy/dt = beta*y*(n+1-y)/n",
		"solution = y(t) = 112/(1 + 111*exp(-(448/111)*t))",
		"limit = 112",
	} {
		if !strings.Contains(deterministic, want) {
			t.Fatalf("expected %q in simple epidemic deterministic output:\n%s", want, deterministic)
		}
	}

	pmf, err := SimpleEpidemicStatePMFString("2", "5", "3", "t")
	if err != nil {
		t.Fatalf("SimpleEpidemicStatePMFString returned error: %v", err)
	}
	for _, want := range []string{
		"p_3(t)=exp(-3*t)",
		"p_4(t)=3*exp(-2*t) - 3*exp(-3*t)",
		"p_5(t)=1 - 3*exp(-2*t) + 2*exp(-3*t)",
		"P(W<=t) = 1 - 3*exp(-2*t) + 2*exp(-3*t)",
	} {
		if !strings.Contains(pmf, want) {
			t.Fatalf("expected %q in simple epidemic pmf output:\n%s", want, pmf)
		}
	}

	repeated, err := SimpleEpidemicStatePMFString("3/2", "3", "1", "t")
	if err != nil {
		t.Fatalf("SimpleEpidemicStatePMFString repeated-rate case returned error: %v", err)
	}
	for _, want := range []string{
		"p_1(t)=exp(-(3/2)*t)",
		"p_2(t)=3/2*t*exp(-(3/2)*t)",
		"p_3(t)=1 - exp(-(3/2)*t) - 3/2*t*exp(-(3/2)*t)",
	} {
		if !strings.Contains(repeated, want) {
			t.Fatalf("expected %q in repeated-rate pmf output:\n%s", want, repeated)
		}
	}
}

func TestGeneralEpidemicToolkit(t *testing.T) {
	param, err := GeneralEpidemicParameterString("3", "6/5", "31")
	if err != nil {
		t.Fatalf("GeneralEpidemicParameterString returned error: %v", err)
	}
	for _, want := range []string{
		"beta = 3",
		"gamma = 6/5",
		"rho = 12",
	} {
		if !strings.Contains(param, want) {
			t.Fatalf("expected %q in general epidemic parameter output:\n%s", want, param)
		}
	}

	deterministic, err := GeneralEpidemicDeterministicString("3", "6/5", "31", "29", "2", "4")
	if err != nil {
		t.Fatalf("GeneralEpidemicDeterministicString returned error: %v", err)
	}
	for _, want := range []string{
		"trajectory = y - y0 = x0 - x - rho*log(x0/x)",
		"y_max = 31 - 12 - 12*log(29/12)",
		"survivor_equation = x = 29*exp((x - 31)/12)",
		"survivor_iteration_from_0 = x_1~=2.1901",
	} {
		if !strings.Contains(deterministic, want) {
			t.Fatalf("expected %q in general epidemic deterministic output:\n%s", want, deterministic)
		}
	}

	transition, err := GeneralEpidemicTransitionString("3", "4", "2")
	if err != nil {
		t.Fatalf("GeneralEpidemicTransitionString returned error: %v", err)
	}
	for _, want := range []string{
		"P(infection_next) = 4/7",
		"P(removal_next) = 3/7",
	} {
		if !strings.Contains(transition, want) {
			t.Fatalf("expected %q in general epidemic transition output:\n%s", want, transition)
		}
	}

	path, err := GeneralEpidemicPathProbabilityString("3", "4", "2", "IRRR")
	if err != nil {
		t.Fatalf("GeneralEpidemicPathProbabilityString returned error: %v", err)
	}
	for _, want := range []string{
		"path = IRRR",
		"path_probability = 1/14",
		"final_state = (3,0)",
	} {
		if !strings.Contains(path, want) {
			t.Fatalf("expected %q in general epidemic path output:\n%s", want, path)
		}
	}

	survivors, err := GeneralEpidemicSurvivorDistributionString("2", "3", "1")
	if err != nil {
		t.Fatalf("GeneralEpidemicSurvivorDistributionString returned error: %v", err)
	}
	for _, want := range []string{
		"survivor_distribution = [0=53/180, 1=7/45, 2=3/20, 3=2/5]",
		"expected_survivors = 149/90",
	} {
		if !strings.Contains(survivors, want) {
			t.Fatalf("expected %q in general epidemic survivor output:\n%s", want, survivors)
		}
	}

	outbreak, err := GeneralEpidemicOutbreakApproxString("15", "33", "3")
	if err != nil {
		t.Fatalf("GeneralEpidemicOutbreakApproxString returned error: %v", err)
	}
	for _, want := range []string{
		"threshold = threshold-exceeding regime x0>rho",
		"minor_outbreak_probability_approx = 125/1331",
		"major_outbreak_probability_approx = 1206/1331",
	} {
		if !strings.Contains(outbreak, want) {
			t.Fatalf("expected %q in general epidemic outbreak output:\n%s", want, outbreak)
		}
	}
}
