package polynomial

import (
	"strings"
	"testing"
)

func TestWatsonLemmaString(t *testing.T) {
	got, err := WatsonLemmaString("exp(-x)", "x", "1", "0", "z", "2")
	if err != nil {
		t.Fatalf("WatsonLemmaString returned error: %v", err)
	}
	for _, want := range []string{"1/z", "-1/z^2", "1/z^3", "remainder = O(1/((z)^(4)))"} {
		if !strings.Contains(strings.ReplaceAll(got, " ", ""), strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("expected Watson expansion to contain %q, got %q", want, got)
		}
	}
}

func TestAsymptoticString_AiryAi(t *testing.T) {
	got, err := AsymptoticString("airy_ai(x)", "x", "inf", "1")
	if err != nil {
		t.Fatalf("AsymptoticString airy_ai returned error: %v", err)
	}
	for _, want := range []string{"exp(-((2/3)*((x)^(3/2))))", "2*sqrt(pi)", "(5/48)", "remainder = O(1/((x)^(3)))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected airy asymptotic to contain %q, got %q", want, got)
		}
	}
}

func TestAsymptoticString_AiryBi(t *testing.T) {
	got, err := AsymptoticString("AiryBi(x)", "x", "inf", "1")
	if err != nil {
		t.Fatalf("AsymptoticString AiryBi returned error: %v", err)
	}
	for _, want := range []string{"exp((2/3)*((", "sqrt(pi)", "(5/48)", "remainder = O(1/((x)^(3)))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected airy Bi asymptotic to contain %q, got %q", want, got)
		}
	}
}

func TestAsymptoticString_FresnelC(t *testing.T) {
	got, err := AsymptoticString("FresnelC(x)", "x", "inf", "1")
	if err != nil {
		t.Fatalf("AsymptoticString FresnelC returned error: %v", err)
	}
	for _, want := range []string{"sqrt(pi/8)", "sin((x)^2)", "cos((x)^2)", "remainder = O(1/((x)^(9)))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected FresnelC asymptotic to contain %q, got %q", want, got)
		}
	}
}

func TestAsymptoticString_FresnelS(t *testing.T) {
	got, err := AsymptoticString("fresnel_s(x)", "x", "inf", "1")
	if err != nil {
		t.Fatalf("AsymptoticString fresnel_s returned error: %v", err)
	}
	for _, want := range []string{"sqrt(pi/8)", "-(1/2)*cos((x)^2)", "-(1/4)*sin((x)^2)", "remainder = O(1/((x)^(9)))"} {
		if !strings.Contains(strings.ReplaceAll(got, " ", ""), strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("expected FresnelS asymptotic to contain %q, got %q", want, got)
		}
	}
}

func TestAiryAndFresnelSummaryCommands(t *testing.T) {
	airy, err := AiryAiString("x", "1")
	if err != nil {
		t.Fatalf("AiryAiString returned error: %v", err)
	}
	for _, want := range []string{"function = AiryAi(x)", "ode = y'' - z*y = 0", "sector = |arg z| <= pi/3 - delta"} {
		if !strings.Contains(airy, want) {
			t.Fatalf("expected airy summary to contain %q, got %q", want, airy)
		}
	}

	fresnel, err := FresnelCString("x", "1")
	if err != nil {
		t.Fatalf("FresnelCString returned error: %v", err)
	}
	for _, want := range []string{"function = FresnelC(x)", "definition = integral_0^(x) cos(t^2) dt", "regime = x -> +infinity (real)"} {
		if !strings.Contains(fresnel, want) {
			t.Fatalf("expected fresnel summary to contain %q, got %q", want, fresnel)
		}
	}
}

func TestSteepestDescentString(t *testing.T) {
	got, err := SteepestDescentString("1", "-t^2", "t", "0", "z")
	if err != nil {
		t.Fatalf("SteepestDescentString returned error: %v", err)
	}
	for _, want := range []string{"method = steepest descent", "h'(point) = 0", "h''(point) = -2", "leading = (1)*exp((z)*(0))*sqrt(pi/(-2*(z)*(-2)))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected steepest descent output to contain %q, got %q", want, got)
		}
	}
}

func TestStationaryPhaseString(t *testing.T) {
	got, err := StationaryPhaseString("1", "t^2", "t", "0", "x")
	if err != nil {
		t.Fatalf("StationaryPhaseString returned error: %v", err)
	}
	for _, want := range []string{"method = stationary phase", "h'(point) = 0", "h''(point) = 2", "exp(i*pi/4)", "sqrt(2*(x)*(2))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected stationary phase output to contain %q, got %q", want, got)
		}
	}
}

func TestStationaryPhaseRejectsNonstationaryPoint(t *testing.T) {
	if _, err := StationaryPhaseString("1", "t", "t", "0", "x"); err == nil {
		t.Fatalf("StationaryPhaseString accepted a nonstationary point")
	}
}

func TestBesselJStationaryPhaseString(t *testing.T) {
	got, err := BesselJStationaryPhaseString("n", "x")
	if err != nil {
		t.Fatalf("BesselJStationaryPhaseString returned error: %v", err)
	}
	for _, want := range []string{"function = BesselJ(n, x)", "stationary_point = pi/2", "sqrt(2/(pi*(x)))*cos((x) - ((n)*pi)/2 - pi/4)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Bessel stationary-phase output to contain %q, got %q", want, got)
		}
	}
}
