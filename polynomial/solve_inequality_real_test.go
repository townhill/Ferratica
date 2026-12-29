package polynomial

import (
	"reflect"
	"strings"
	"testing"
)

func TestSolveRealInequalitiesOfTheTable(t *testing.T) {
	for _, c := range []struct {
		condition string
		want      []string
	}{
		{"exp(x) > 2", []string{"x > log(2)"}},
		{"log(x) < 1", []string{"0 < x < e"}},
		{"sqrt(x) < x - 2", []string{"x > 4"}},
		{"abs(x-1) < 2", []string{"-1 < x < 3"}},
		{"exp(x) > x + 2", []string{"x < -2 - lambertw(-exp(-2))", "x > -2 - lambertw(-1, -exp(-2))"}},
		// The ends by themselves.
		{"exp(x) >= 2", []string{"x >= log(2)"}},
		{"exp(x) <= 2", []string{"x <= log(2)"}},
		{"log(x) <= 1", []string{"0 < x <= e"}},
		{"log(x) > 1", []string{"x > e"}},
		{"log(x) < 0", []string{"0 < x < 1"}},
		{"sqrt(x) <= x - 2", []string{"x >= 4"}},
		{"sqrt(x) > x - 2", []string{"0 <= x < 4"}},
		{"sqrt(x) >= x - 2", []string{"0 <= x <= 4"}},
		{"sqrt(x) >= 0", []string{"x >= 0"}},
		{"sqrt(x) > 0", []string{"x > 0"}},
		{"sqrt(x) < 0", []string{}},
		{"sqrt(x) <= 0", []string{"x = 0"}},
		{"abs(x-1) <= 2", []string{"-1 <= x <= 3"}},
		{"abs(x-1) > 2", []string{"x < -1", "x > 3"}},
		{"abs(x-1) != 2", []string{"x < -1", "-1 < x < 3", "x > 3"}},
		{"exp(x) <= x + 2", []string{"-2 - lambertw(-exp(-2)) <= x <= -2 - lambertw(-1, -exp(-2))"}},
		// Variations.
		{"2^x > 8", []string{"x > 3"}},
		{"log(x - 1) < log(3)", []string{"1 < x < 4"}},
		{"1/log(x) > 0", []string{"x > 1"}},
		{"sqrt(x - 1) < 2", []string{"1 <= x < 5"}},
		{"x*exp(x) > 3", []string{"x > lambertw(3)"}},
		{"sqrt(2)*x > 1", []string{"x > sqrt(2)/2"}},
		{"log(x) < 1 and x > 1", []string{"1 < x < e"}},
		{"exp(x) > 2 or x < 0", []string{"x < 0", "x > log(2)"}},
	} {
		got, err := SolveInequalitiesString([]string{c.condition}, "x")
		if err != nil {
			t.Errorf("%s: %v", c.condition, err)
			continue
		}
		if !solveTestSamePieces(t, got, c.want, nil) {
			t.Errorf("%s: %q, want %q", c.condition, got, c.want)
		}
	}
	// The spellings of the specification.
	for condition, want := range map[string]string{
		"exp(x) > 2": "x > log(2)", "log(x) < 1": "0 < x < e", "sqrt(x) < x - 2": "x > 4", "abs(x-1) < 2": "-1 < x < 3",
	} {
		if got, err := SolveInequalitiesString([]string{condition}, "x"); err != nil || len(got) != 1 || got[0] != want {
			t.Errorf("%s: %q, %v, want %s", condition, got, err, want)
		}
	}
	// Several conditions hold together.
	got, err := SolveInequalitiesString([]string{"exp(x) > 2", "x^2 < 4"}, "x")
	if err != nil || !solveTestSamePieces(t, got, []string{"log(2) < x < 2"}, nil) {
		t.Errorf("exp(x) > 2 and x^2 < 4: %q, %v", got, err)
	}
}

func TestSolveRealInequalitiesPeriodic(t *testing.T) {
	for _, c := range []struct {
		condition string
		want      []string
	}{
		{"sin(x) > 1/2", []string{"2*n*pi + pi/6 < x < 2*n*pi + 5*pi/6"}},
		{"sin(x) >= 1/2", []string{"2*n*pi + pi/6 <= x <= 2*n*pi + 5*pi/6"}},
		{"cos(x) < 0", []string{"2*n*pi + pi/2 < x < 2*n*pi + 3*pi/2"}},
		{"sin(2*x) > 0", []string{"n*pi < x < n*pi + pi/2"}},
		{"tan(x) > 1", []string{"n*pi + pi/4 < x < n*pi + pi/2"}},
		{"sin(x) >= 1", []string{"x = 2*n*pi + pi/2"}},
	} {
		found, err := SolveRealInequalities([]string{c.condition}, "x")
		if err != nil {
			t.Errorf("%s: %v", c.condition, err)
			continue
		}
		if !reflect.DeepEqual(found.Parameters, []string{"n"}) {
			t.Errorf("%s: parameters %q, want n", c.condition, found.Parameters)
			continue
		}
		// The window may begin elsewhere: compare one member up to a whole number of periods.
		ok := false
		for _, shift := range []string{"3", "2", "4"} {
			ok = ok || solveTestSamePieces(t, found.Solutions, substituteAll(c.want, "n", shift), map[string]string{"n": "3"})
		}
		if !ok {
			t.Errorf("%s: %q, want %q", c.condition, found.Solutions, c.want)
		}
	}
	for condition, want := range map[string][]string{
		"sin(x) > 2":   {},
		"sin(x) < 2":   {"x real"},
		"cos(x) >= -1": {"x real"},
	} {
		found, err := SolveRealInequalities([]string{condition}, "x")
		if err != nil || !reflect.DeepEqual(found.Solutions, want) || len(found.Parameters) != 0 {
			t.Errorf("%s: %v, %v, want %q", condition, found, err, want)
		}
	}
}

// substituteAll writes value for the whole word name in every text.
func substituteAll(texts []string, name, value string) []string {
	out := make([]string, len(texts))
	for i, text := range texts {
		words := strings.Fields(text)
		for j, w := range words {
			words[j] = strings.ReplaceAll(strings.ReplaceAll(w, name+"*pi", value+"*pi"), "*"+name, "*"+value)
		}
		out[i] = strings.Join(words, " ")
	}
	return out
}

func TestSolveRealInequalitiesKeepTheRationalAnswers(t *testing.T) {
	for condition, want := range map[string][]string{
		"x^2 < 4":           {"-2 < x < 2"},
		"(x-1)/(x+2) > 0":   {"x < -2", "x > 1"},
		"x^2 >= 2":          {"x <= -sqrt(2)", "x >= sqrt(2)"},
		"x^2 < 0":           {},
		"x^2 + 1 > 0":       {"x real"},
		"(x-3)^2 <= 0":      {"x = 3"},
		"1/x > 0 and x < 5": {"0 < x < 5"},
	} {
		got, err := SolveInequalitiesString([]string{condition}, "x")
		if err != nil || len(got) != len(want) {
			t.Errorf("%s: %q, %v, want %q", condition, got, err, want)
			continue
		}
		for i := range want {
			if got[i] != want[i] {
				t.Errorf("%s: %q, want %q", condition, got, want)
			}
		}
	}
}

func TestSolveRealInequalitiesDecline(t *testing.T) {
	for _, condition := range []string{
		"x > cos(x)",       // the zero is not found exactly
		"x*sin(x) > 0",     // infinitely many zeros without a period
		"x^x > 2",          // the unknown in base and exponent
		"gamma(x) > 1",     // a function that is not compared
		"2^x + 3^x > 7",    // one zero, and not a rational one
		"x^(1/3) > sin(x)", // mixed
		"exp(x)*a > 1",     // a symbol outside a polynomial
	} {
		got, err := SolveInequalitiesString([]string{condition}, "x")
		if err == nil || !IsDeclined(err) {
			t.Errorf("%s: %q, %v, want it declined", condition, got, err)
		}
	}
}
