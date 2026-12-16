package polynomial

import "testing"

func TestBernoulliNumber_ExactValues(t *testing.T) {
	tests := []struct {
		n    int
		want string
	}{
		{0, "1"},
		{1, "-1/2"},
		{2, "1/6"},
		{4, "-1/30"},
		{6, "1/42"},
		{10, "5/66"},
		{11, "0"},
	}

	for _, tc := range tests {
		got, err := BernoulliNumber(tc.n)
		if err != nil {
			t.Fatalf("BernoulliNumber(%d) error: %v", tc.n, err)
		}
		if got.RatString() != tc.want {
			t.Fatalf("BernoulliNumber(%d) = %s, want %s", tc.n, got.RatString(), tc.want)
		}
	}
}

func TestBernoulliNumber_RejectsNegativeIndex(t *testing.T) {
	_, err := BernoulliNumber(-1)
	if err == nil {
		t.Fatalf("expected error for negative Bernoulli index")
	}
}

func TestBernoulliString_IntegerExpression(t *testing.T) {
	got, err := BernoulliString("2+8")
	if err != nil {
		t.Fatalf("BernoulliString returned error: %v", err)
	}
	if got != "5/66" {
		t.Fatalf("BernoulliString(2+8) = %s, want 5/66", got)
	}
}

func TestBernoulliString_RejectsNonInteger(t *testing.T) {
	_, err := BernoulliString("1/2")
	if err == nil {
		t.Fatalf("expected error for non-integer Bernoulli index")
	}
}

func TestBernoulliRangeString_FirstSixFromOne(t *testing.T) {
	got, err := BernoulliRangeString("1", "6")
	if err != nil {
		t.Fatalf("BernoulliRangeString returned error: %v", err)
	}
	want := "[-1/2, 1/6, 0, -1/30, 0, 1/42]"
	if got != want {
		t.Fatalf("BernoulliRangeString(1,6) = %s, want %s", got, want)
	}
}

func TestBernoulliRangeString_RejectsDescendingRange(t *testing.T) {
	_, err := BernoulliRangeString("6", "1")
	if err == nil {
		t.Fatalf("expected error for descending Bernoulli range")
	}
}
