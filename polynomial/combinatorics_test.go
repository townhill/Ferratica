package polynomial

import (
	"strings"
	"testing"
)

func TestExactCombinatoricsNumbers(t *testing.T) {
	tests := []struct {
		name string
		run  func() (string, error)
		want string
	}{
		{"factorial", func() (string, error) { return FactorialString("10") }, "3628800"},
		{"choose", func() (string, error) { return ChooseString("10", "3") }, "120"},
		{"binomial alias", func() (string, error) { return BinomialString("10", "7") }, "120"},
		{"permutation count", func() (string, error) { return PermutationCountString("10", "3") }, "720"},
		{"combination count", func() (string, error) { return CombinationCountString("10", "3") }, "120"},
		{"partition number", func() (string, error) { return PartitionNumberString("10") }, "42"},
		{"bell", func() (string, error) { return BellNumberString("6") }, "203"},
		{"catalan", func() (string, error) { return CatalanNumberString("5") }, "42"},
		{"signed stirling first", func() (string, error) { return Stirling1String("5", "2") }, "-50"},
		{"unsigned stirling first", func() (string, error) { return Stirling1UnsignedString("5", "2") }, "50"},
		{"stirling second", func() (string, error) { return Stirling2String("5", "2") }, "15"},
		{"derangements", func() (string, error) { return DerangementsString("6") }, "265"},
		{"out of range choose", func() (string, error) { return ChooseString("4", "7") }, "0"},
		{"out of range stirling", func() (string, error) { return Stirling2String("4", "7") }, "0"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.run()
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("got %q, want %q", got, tc.want)
			}
		})
	}
}

func TestIntegerPartitionsAndCombinatoricsData(t *testing.T) {
	got, err := IntegerPartitionsString("8")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(got, "count = 22") || !strings.Contains(got, "product_{m>=1}") {
		t.Fatalf("unexpected integer partitions output: %q", got)
	}

	data, err := CombinatoricsDataString("bell")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{"object = Bell numbers", "B_{n+1}=sum", "exp(exp(x)-1)"} {
		if !strings.Contains(data, want) {
			t.Fatalf("combinatorics_data missing %q in %q", want, data)
		}
	}
}

func TestCombinatoricsRejectsInvalidInputs(t *testing.T) {
	if _, err := FactorialString("-1"); err == nil {
		t.Fatalf("expected negative factorial input to be rejected")
	}
	if _, err := ChooseString("5", "1/2"); err == nil {
		t.Fatalf("expected non-integer choose input to be rejected")
	}
	if _, err := CombinatoricsDataString("unknown"); err == nil {
		t.Fatalf("expected unknown combinatorics topic to be rejected")
	}
}
