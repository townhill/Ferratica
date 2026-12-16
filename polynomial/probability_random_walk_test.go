package polynomial

import (
	"strings"
	"testing"
)

func TestGamblerRuinAndDuration(t *testing.T) {
	got, err := GamblerRuinProbabilityString("2/5", "2", "5")
	if err != nil {
		t.Fatalf("GamblerRuinProbabilityString error: %v", err)
	}
	for _, want := range []string{"ruin_probability = 171/211", "win_probability = 40/211"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}

	fair, err := GamblerRuinProbabilityString("1/2", "3", "10")
	if err != nil {
		t.Fatalf("fair ruin error: %v", err)
	}
	if !strings.Contains(fair, "ruin_probability = 7/10") {
		t.Fatalf("unexpected fair ruin result:\n%s", fair)
	}

	duration, err := GamblerDurationString("2/5", "2", "5")
	if err != nil {
		t.Fatalf("GamblerDurationString error: %v", err)
	}
	if !strings.Contains(duration, "expected_duration = 1110/211") {
		t.Fatalf("unexpected duration:\n%s", duration)
	}

	fairDuration, err := GamblerDurationString("1/2", "3", "10")
	if err != nil {
		t.Fatalf("fair duration error: %v", err)
	}
	if !strings.Contains(fairDuration, "expected_duration = 21") {
		t.Fatalf("unexpected fair duration:\n%s", fairDuration)
	}
}

func TestCasinoRuinAndDuration(t *testing.T) {
	advantage, err := CasinoRuinProbabilityString("3/5", "3")
	if err != nil {
		t.Fatalf("CasinoRuinProbabilityString error: %v", err)
	}
	if !strings.Contains(advantage, "ruin_probability = 8/27") {
		t.Fatalf("unexpected casino ruin:\n%s", advantage)
	}

	disadvantage, err := CasinoRuinProbabilityString("2/5", "3")
	if err != nil {
		t.Fatalf("casino disadvantage error: %v", err)
	}
	if !strings.Contains(disadvantage, "ruin_probability = 1") {
		t.Fatalf("unexpected casino disadvantage:\n%s", disadvantage)
	}

	duration, err := CasinoDurationString("2/5", "3")
	if err != nil {
		t.Fatalf("CasinoDurationString error: %v", err)
	}
	if !strings.Contains(duration, "expected_duration = 15") {
		t.Fatalf("unexpected casino duration:\n%s", duration)
	}

	fair, err := CasinoDurationString("1/2", "3")
	if err != nil {
		t.Fatalf("CasinoDurationString fair error: %v", err)
	}
	if !strings.Contains(fair, "expected_duration = infinity") {
		t.Fatalf("unexpected fair casino duration:\n%s", fair)
	}
}

func TestSimpleRandomWalkPMFMomentsAndReturns(t *testing.T) {
	pmf, err := SimpleRandomWalkPMFString("3/5", "7", "3")
	if err != nil {
		t.Fatalf("SimpleRandomWalkPMFString error: %v", err)
	}
	if !strings.Contains(pmf, "probability = 20412/78125") {
		t.Fatalf("unexpected walk pmf:\n%s", pmf)
	}

	outOfSupport, err := SimpleRandomWalkPMFString("3/5", "7", "-2")
	if err != nil {
		t.Fatalf("SimpleRandomWalkPMFString support error: %v", err)
	}
	if !strings.Contains(outOfSupport, "probability = 0") {
		t.Fatalf("unexpected off-support pmf:\n%s", outOfSupport)
	}

	data, err := SimpleRandomWalkDataString("3/5", "10")
	if err != nil {
		t.Fatalf("SimpleRandomWalkDataString error: %v", err)
	}
	for _, want := range []string{"mean = 2", "variance = 48/5"} {
		if !strings.Contains(data, want) {
			t.Fatalf("expected %q in\n%s", want, data)
		}
	}

	ret, err := SimpleRandomWalkReturnProbabilityString("3/5")
	if err != nil {
		t.Fatalf("SimpleRandomWalkReturnProbabilityString error: %v", err)
	}
	if !strings.Contains(ret, "eventual_return_probability = 4/5") || !strings.Contains(ret, "recurrent = false") {
		t.Fatalf("unexpected eventual return:\n%s", ret)
	}

	u4, err := SimpleRandomWalkReturnProbabilityNString("3/5", "4")
	if err != nil {
		t.Fatalf("SimpleRandomWalkReturnProbabilityNString error: %v", err)
	}
	if !strings.Contains(u4, "u_n = 216/625") {
		t.Fatalf("unexpected u4:\n%s", u4)
	}

	f4, err := SimpleRandomWalkFirstReturnProbabilityString("3/5", "4")
	if err != nil {
		t.Fatalf("SimpleRandomWalkFirstReturnProbabilityString error: %v", err)
	}
	if !strings.Contains(f4, "f_n = 72/625") {
		t.Fatalf("unexpected f4:\n%s", f4)
	}
}

func TestReflectingWalkLimitingDistribution(t *testing.T) {
	got, err := ReflectingWalkLimitingDistributionString("3/5", "5")
	if err != nil {
		t.Fatalf("ReflectingWalkLimitingDistributionString error: %v", err)
	}
	if !strings.Contains(got, "limiting_distribution = [8/65, 12/65, 18/65, 27/65]") {
		t.Fatalf("unexpected reflecting distribution:\n%s", got)
	}

	fair, err := ReflectingWalkLimitingDistributionString("1/2", "5")
	if err != nil {
		t.Fatalf("fair reflecting error: %v", err)
	}
	if !strings.Contains(fair, "limiting_distribution = [1/4, 1/4, 1/4, 1/4]") {
		t.Fatalf("unexpected fair reflecting distribution:\n%s", fair)
	}
}
