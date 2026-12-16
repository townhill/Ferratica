package polynomial

import (
	"strings"
	"testing"
)

func TestEdgeCasesFactorization(t *testing.T) {
	cases := []struct {
		expr string
		want []string
	}{
		// 1. Classical splits
		{"x^4 - 1", []string{"x-1", "x+1", "x^2+1"}},

		// 2. Non-monic and scaled
		{"4*x^2 - 9", []string{"2*x-3", "2*x+3"}},

		// 3. Dense/Sparse factorization (Cyclotomic)
		{"x^6 - 1", []string{"x-1", "x+1", "x^2-x+1", "x^2+x+1"}},

		// 4. Repeated factors (needs to handle powers cleanly)
		{"(x^2 - 1)^2", []string{"(x-1)^2", "(x+1)^2"}},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := FactorString(tc.expr, "x")
			if err != nil {
				t.Fatalf("FactorString(%q) failed: %v", tc.expr, err)
			}
			gotClean := strings.ReplaceAll(got, " ", "")
			for _, term := range tc.want {
				wantTerm := strings.ReplaceAll(term, " ", "")
				if !strings.Contains(gotClean, wantTerm) {
					t.Errorf("FactorString(%q) = %q, expected to contain %q", tc.expr, got, term)
				}
			}
		})
	}
}

func TestFactorString_ScaledSplitOutputReparses(t *testing.T) {
	got, err := FactorString("4*x^2 - 9", "x")
	if err != nil {
		t.Fatalf("FactorString failed: %v", err)
	}
	if !strings.Contains(got, "(") {
		t.Fatalf("expected grouped factor output, got %q", got)
	}

	gotPoly, err := parseStandalonePoly(got, "x")
	if err != nil {
		t.Fatalf("factored output did not reparse as a polynomial: %v", err)
	}
	wantPoly, err := parseStandalonePoly("4*x^2 - 9", "x")
	if err != nil {
		t.Fatalf("failed to parse expected polynomial: %v", err)
	}
	if !gotPoly.Sub(wantPoly).IsZero() {
		t.Fatalf("factored output reparsed to %q, want %q", gotPoly.String(), wantPoly.String())
	}
}

func TestEdgeCasesGroebner(t *testing.T) {
	cases := []struct {
		polys string
		vars  string
		order string
		want  string // checking presence of specific polynomials in the basis
	}{
		// 1. Simple intersection (circle and line)
		{"[x^2 + y^2 - 1, x - y]", "[x, y]", "lex", "2*y^2-1"},

		// 2. Inconsistent system (no solution)
		{"[x + 1, x + 2]", "[x]", "lex", "[1]"},

		// 3. Trivially zero polynomial list
		{"[0, 0]", "[x, y]", "lex", "[]"},

		// 4. Higher degrees / variable order impact
		{"[x*y - 1, x^2 + y^2 - 4]", "[x, y]", "lex", "y^4-4*y^2+1"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.polys, func(t *testing.T) {
			got, err := GroebnerString(tc.polys, tc.vars, tc.order)
			if err != nil {
				t.Fatalf("GroebnerString failed: %v", err)
			}
			gotClean := strings.ReplaceAll(got, " ", "")
			wantClean := strings.ReplaceAll(tc.want, " ", "")
			if !strings.Contains(gotClean, wantClean) {
				t.Errorf("Groebner basis for %q = %q, expected to contain %q", tc.polys, got, tc.want)
			}
		})
	}
}

func TestGroebnerString_ClearsDisplayDenominators(t *testing.T) {
	got, err := GroebnerString("[x^2 + y^2 - 1, x - y]", "[x, y]", "lex")
	if err != nil {
		t.Fatalf("GroebnerString failed: %v", err)
	}
	gotClean := strings.ReplaceAll(got, " ", "")
	if !strings.Contains(gotClean, "2*y^2-1") {
		t.Fatalf("expected primitive integer display in %q", got)
	}
	if strings.Contains(gotClean, "y^2-1/2") {
		t.Fatalf("unexpected raw reduced-basis denominator display in %q", got)
	}
}

func TestEdgeCasesNumberTheory(t *testing.T) {
	cases := []struct {
		name string
		fn   func() (string, error)
		want string
	}{
		{"IsPrime_Small", func() (string, error) { return IsPrimeString("97") }, "true"},
		{"IsPrime_Negative_Error", func() (string, error) { return IsPrimeString("-5") }, "error"},
		{"FactorInt_Large", func() (string, error) { return FactorIntString("30") }, "2 * 3 * 5"},
		{"Bernoulli_1", func() (string, error) { return BernoulliString("1") }, "1/2"}, // Actually B_1 is -1/2 or +1/2 depending on convention
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if tc.want == "error" {
				if err == nil {
					t.Errorf("expected error, got %q", got)
				}
				return
			}
			if err != nil {
				t.Fatalf("failed: %v", err)
			}
			if !strings.Contains(strings.ReplaceAll(got, " ", ""), strings.ReplaceAll(tc.want, " ", "")) {
				t.Errorf("got %q, want %q", got, tc.want)
			}
		})
	}
}
