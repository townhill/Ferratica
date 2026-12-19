package polynomial

import (
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// The display pass evaluates numbers with bounded work (Codex review of PR 486): diff
// "x/(1^1000000000)" x returned at once, and the display of its derivative,
// 1^1000000000/(1^1000000000)^2, took a billion multiplications in evalNumericRationalConstant.

// TestTidyNumericValueAgreesWithSharedEvaluator: within the bounds, tidyNumericValue computes what
// evalNumericRationalConstant computes, and declines what it declines.
func TestTidyNumericValueAgreesWithSharedEvaluator(t *testing.T) {
	for _, text := range []string{
		"2^10", "(1/2)^-3", "-(3)^2", "-3^2", "0^0", "0^5", "(-1)^4095", "3^4096", "2^-4096",
		"(2+3)*(4-1)/5", "+7 - -2", "2^(1/2)", "1/0", "0^(-1)", "(1-1)^-2", "2*x", "x^2", "sin(1)",
		"2^99999999999999999999",
	} {
		e, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("cannot parse %q: %v", text, errs)
		}
		want, wantOK := evalNumericRationalConstant(e)
		got, kind := tidyNumericValue(e)
		if (kind == tidyNumericSmall) != wantOK || kind == tidyNumericLarge {
			t.Errorf("%s: kind %d, shared evaluator ok %v", text, kind, wantOK)
			continue
		}
		if wantOK && got.Cmp(want) != 0 {
			t.Errorf("%s = %s, shared evaluator %s", text, got.RatString(), want.RatString())
		}
	}
}

// TestTidyNumericValueBounds: the edges of the exponent and size bounds, and a power past them
// anywhere in the tree, call arguments and symbolic powers included.
func TestTidyNumericValueBounds(t *testing.T) {
	for _, tc := range []struct {
		text string
		want tidyNumericKind
	}{
		{"2^4096", tidyNumericSmall},
		{"2^-4096", tidyNumericSmall},
		{"2^4097", tidyNumericLarge},
		{"2^-4097", tidyNumericLarge},
		{"3^4096", tidyNumericSmall},     // 2 bits * 4096
		{"256^4096", tidyNumericLarge},   // 9 bits * 4096
		{"(2^4096)^2", tidyNumericSmall}, // 4097 bits * 2
		{"(2^4096)^4", tidyNumericLarge}, // 4097 bits * 4
		{"(1/3)^5000", tidyNumericLarge},
		{"1^1000000000", tidyNumericLarge},
		{"(-1)^1000000000", tidyNumericLarge},
		{"0^1000000000", tidyNumericLarge},
		{"x^(1^1000000000)", tidyNumericLarge},
		{"x^1000000000", tidyNotNumeric}, // a power of a symbol is never multiplied out
		{"f(y, 1^1000000000)", tidyNumericLarge},
		{"y + 2*(1^1000000000)", tidyNumericLarge},
		{"2^(1/2)", tidyNotNumeric},
		{"0^(-1)", tidyNotNumeric},
	} {
		e, errs := parser.Parse(tc.text)
		if len(errs) > 0 {
			t.Fatalf("cannot parse %q: %v", tc.text, errs)
		}
		if _, kind := tidyNumericValue(e); kind != tc.want {
			t.Errorf("%s: kind %d, want %d", tc.text, kind, tc.want)
		}
	}
}

// TestTidyDisplayStringBoundsNumericWork: text with a power of a number past the bounds comes back
// as computed, at once; within the bounds it is tidied as before.
func TestTidyDisplayStringBoundsNumericWork(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"1^1000000000/(1^1000000000)^2", "1^1000000000/(1^1000000000)^2"}, // diff "x/(1^1000000000)" x
		{"2*x^1*(y/(1^1000000000))", "2*x^1*(y/(1^1000000000))"},           // a quotient in a product
		{"x^(1^1000000000) + -1", "x^(1^1000000000) + -1"},                 // an exponent
		{"sqrt(1^1000000000)*1", "sqrt(1^1000000000)*1"},                   // a sqrt argument
		{"f(2^100000)*1", "f(2^100000)*1"},
		{"256^4096*x^1", "256^4096*x^1"},
		{"1*x/(2^10)", "x/2^10"},
		{"3^4096*0 + x^1", "x"},
		{"x/(y/(1 - 1))", "x/(y/(1 - 1))"}, // a zero divisor is not moved to the numerator
	} {
		done := make(chan string, 1)
		go func() { done <- TidyDisplayString(tc.in) }()
		select {
		case got := <-done:
			if got != tc.want {
				t.Errorf("TidyDisplayString(%q) = %q, want %q", tc.in, got, tc.want)
			}
		case <-time.After(loadbudget.Scale(5 * time.Second)):
			t.Fatalf("TidyDisplayString(%q) did not return", tc.in)
		}
	}
}
