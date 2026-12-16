package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

// Regression for Ferratica-1rli: a RUBI hang on
//
//	1/((1+x)^2*sqrt(2)*sqrt(-i+x^2)) + 1/((1+x)^2*sqrt(2)*sqrt(i+x^2))
//
// Two independent compositum blow-ups, each fixed by applying an exact identity BEFORE the
// exact core. Both have to run pre-core because the core HANGS rather than returning, so the
// equivalent post-failure machinery (extractConstantFactor and tryIntegrateSumFallback, both in
// the string route) is never reached.
//
//  1. ∫c·f = c·∫f — an algebraic constant (√2) alongside a constant-field extension or a
//     symbolic parameter makes a degree-4 constant field beneath a radical tower.
//  2. ∫(f+g) = ∫f + ∫g — summands over DIFFERENT radicands force the compositum of two
//     quadratic extensions.
//
// Measured before the fix: each summand integrated in ~0.3s while the sum hung indefinitely.
func TestConstantFieldCompositumSplits(t *testing.T) {
	for _, tc := range []struct{ name, integrand string }{
		{"reported-sum", "1/((1+x)^2*sqrt(2)*sqrt(-i+x^2))+1/((1+x)^2*sqrt(2)*sqrt(i+x^2))"},
		{"sum-without-constant", "1/((1+x)^2*sqrt(-i+x^2))+1/((1+x)^2*sqrt(i+x^2))"},
		{"constant-plus-imaginary", "1/((1+x)^2*sqrt(2)*sqrt(-i+x^2))"},
		{"constant-plus-parameter", "1/((1+x)^2*sqrt(2)*sqrt(a+x^2))"},
		{"sum-of-parameters", "1/((1+x)^2*sqrt(2)*sqrt(a+x^2))+1/((1+x)^2*sqrt(2)*sqrt(b+x^2))"},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := integrateWithin(t, tc.integrand, 60*time.Second)
			if got == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary primitive, got %q", tc.integrand, got)
			}
			if containsExposedInternalVar(got, "x") {
				t.Fatalf("%s: primitive leaks an internal tower variable: %.200s", tc.integrand, got)
			}
		})
	}
}

// TestConstantFieldCompositumGateScope pins WHICH shapes the pre-core sum split accepts. It must
// not fire on sums that share one radical, nor when a single term already carries the whole
// compositum (splitting would gain nothing) — those keep their existing route and presentation.
func TestConstantFieldCompositumGateScope(t *testing.T) {
	cases := []struct {
		expr string
		want bool
	}{
		{"1/((1+x)^2*sqrt(-i+x^2))+1/((1+x)^2*sqrt(i+x^2))", true},
		{"1/sqrt(a+x^2)+1/sqrt(b+x^2)", true},
		// Plain rational radicands must NOT split: the dedicated radical-compositum route
		// owns those and returns the canonical logarithmic form its own tests pin. Splitting
		// produced the equivalent arcsinh(x)+arcsinh(x/2) instead and broke three of them.
		{"1/sqrt(x^2+1)+1/sqrt(x^2+4)", false},
		{"1/sqrt(1+x^2)+x/sqrt(1+x^2)", false}, // one shared radicand
		{"x^2+sin(x)", false},                  // no radicals at all
		{"sqrt(x+1)*sqrt(x+2)", false},         // not a sum
		{"sqrt(x+1)*sqrt(x+2)+1", false},       // compositum sits inside one term
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			terms := collectAddTerms(parsed)
			whole := distinctRadicandKeys(parsed, "x")
			// Mirror integrateBySplittingDistinctRadicalSum's gate exactly, including the
			// extended-constant-field requirement.
			fires := len(terms) >= 2 && mentionsSymbolicParameter(parsed, "x") && len(whole) >= 2
			if fires {
				for _, tm := range terms {
					if len(distinctRadicandKeys(tm, "x")) >= len(whole) {
						fires = false
						break
					}
				}
			}
			if fires != tc.want {
				t.Fatalf("%s: gate fires=%v want %v (terms=%d radicands=%d)", tc.expr, fires, tc.want, len(terms), len(whole))
			}
		})
	}
}
