package polynomial

import "testing"

// Ferratica-xx7q: sqf() printed Squarefree's factors with String() and no parentheses, so
// the multiplicity-1 layer and the content were not delimited:
//
//	sqf(-(x-1)^2*(x-2))      printed "x - 2 * (-x + 1)^2"      (parses as x - 2*(-x+1)^2)
//	sqf((x+1/2)^2*(x-1/3))   printed "x - 1/3 * (x + 1/2)^2"
//	sqf((a+1)*(x-1)^2)       would print "a + 1 * (x - 1)^2"   (a content that is not a rational)
//
// and, because Squarefree's constant lost the leftover unit (Ferratica-ol8n), the printed
// product was not even equal to the input: sqf((2*x+1)^2*(3*x+1)^2) printed
// "(36*x^2 + 30*x + 6)^2" = 36 times the input. The formatter now collects every rational scalar
// into one leading constant, parenthesizes every non-bare factor, and prints a parametric constant
// as its own parenthesized factor, so the string re-parses to the input.

// The printed string, parsed back, is exactly the input polynomial.
func TestSquarefreeStringReparsesToInput(t *testing.T) {
	for _, src := range []string{
		"-(x-1)^2*(x-2)",
		"(2*x+1)^2*(3*x+1)^2",
		"(x-1)^3*(x+2)",
		"x^8+6*x^6+12*x^4+8*x^2",
		"-(1/2)*(x-1)^2*(x+3)",
		"(2*x+1)^3",
		"6*x^2+5*x+1",
		"-x^3+2",
		// More members of the family: rational layers, a leading scalar, several multiplicities,
		// a constant, zero, a pure power of x.
		"(x+1/2)^2*(x-1/3)",
		"(2*x+1)*(3*x+1)*(x-18)^2",
		"(2*x+1)^2*(3*x+1)^3*(x-5)",
		"-(2*x+1)^2",
		"(1/2)*(x-1)^2",
		"4*(x-1)^2*(x+2)",
		"2*x^2",
		"-x",
		"x",
		"5",
		"-7",
		"0",
		// Symbolic parameter: a rational-function unit, and a content that is not a rational number.
		"(a*x+1)^2*(x-1)",
		"(a*x+1)^2",
		"-(a*x-1)^2*(x+a)",
		"((a^2+1)*x^2-2*a)^2*(x-1)",
		"(a+1)*(x-1)^2",
		"(a+1)*x^2+2*(a+1)*x+(a+1)",
	} {
		src := src
		t.Run(src, func(t *testing.T) {
			want, err := parseStandalonePoly(src, "x")
			if err != nil {
				t.Fatalf("parse input: %v", err)
			}
			out, err := SquarefreeString(src, "x")
			if err != nil {
				t.Fatalf("SquarefreeString: %v", err)
			}
			got, err := parseStandalonePoly(out, "x")
			if err != nil {
				t.Fatalf("the printed form %q does not parse: %v", out, err)
			}
			if diff := got.Sub(want); !diff.IsZero() {
				t.Errorf("printed form %q parses to %v, want %v (difference %v)", out, got, want, diff)
			}
		})
	}
}

// Exact strings. The first four are the cases of the bead; the rest pin the conventions: bare
// lone factor, rational constant first, parametric constant parenthesized, scalars of the layers
// moved into the constant.
func TestSquarefreeStringPinned(t *testing.T) {
	for src, want := range map[string]string{
		"-(x-1)^2*(x-2)":           "-1 * (x - 2) * (x - 1)^2",
		"(2*x+1)^2*(3*x+1)^2":      "(6*x^2 + 5*x + 1)^2",
		"(x-1)^3*(x+2)":            "(x + 2) * (x - 1)^3",
		"x^8+6*x^6+12*x^4+8*x^2":   "x^2 * (x^2 + 2)^3",
		"(2*x+1)^3":                "(2*x + 1)^3",
		"6*x^2+5*x+1":              "6*x^2 + 5*x + 1",
		"(1/2)*(x-1)^2":            "1/2 * (x - 1)^2",
		"-(1/2)*(x-1)^2*(x+3)":     "-1/2 * (x + 3) * (x - 1)^2",
		"(x+1/2)^2*(x-1/3)":        "1/12 * (3*x - 1) * (2*x + 1)^2",
		"(a+1)*(x-1)^2":            "(a + 1) * (x - 1)^2",
		"(a*x+1)^2*(x-1)":          "(1 / a^2) * (x - 1) * (a^2*x + a)^2",
		"x":                        "x",
		"-7":                       "-7",
		"0":                        "0",
		"(2*x+1)*(3*x+1)*(x-18)^2": "(6*x^2 + 5*x + 1) * (x - 18)^2",
	} {
		got, err := SquarefreeString(src, "x")
		if err != nil {
			t.Errorf("SquarefreeString(%q): %v", src, err)
			continue
		}
		if got != want {
			t.Errorf("SquarefreeString(%q) = %q, want %q", src, got, want)
		}
	}
}
