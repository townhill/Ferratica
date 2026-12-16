package polynomial

import "testing"

// Ferratica-5md6u: u = c/x is taken only when it makes a kernel argument polynomial.
func TestDerivativeDividesReciprocalSubstitutionVacuous(t *testing.T) {
	cases := []struct {
		name    string
		f, g    string
		params  []string
		vacuous bool
	}{
		// By-parts remainders of K/s^2*acsc(c*(s^2-d)/e): the rational radicand stays rational.
		{"acsc remainder, scaled", "(b/x)/(x*(x^2-d)*sqrt(1-1/(c*(x^2-d)/e)^2))", "b/x", []string{"b", "c", "d", "e"}, true},
		{"acsc remainder, parametric scale", "(((-2)*e)/d^2/x)/(x*(x^2-d)*sqrt(1-1/(c*(x^2-d)/e)^2))", "((-2)*e)/d^2/x", []string{"c", "d", "e"}, true},
		{"acsc remainder, literal power", "x^(-1)/(x*(x^2-d)*sqrt(1-1/(c*(x^2-d)/e)^2))", "x^(-1)", []string{"c", "d", "e"}, true},
		{"polynomial radicand becomes rational", "sqrt(x^2+a)*(b/x)/x", "b/x", []string{"a", "b"}, true},
		{"exp of a polynomial", "exp(x^2)*(b/x)/x", "b/x", []string{"b"}, true},
		// Real reductions: a kernel argument becomes a polynomial in u.
		{"sinh of a+b/x", "sinh(a+b/x)/x^2", "b/x", []string{"a", "b"}, false},
		{"exp of b/x", "exp(b/x)/x^3", "b/x", []string{"b"}, false},
		{"rational radicand becomes polynomial", "x^(-1)/(x*sqrt(1-1/x^2))", "x^(-1)", nil, false},
		{"rational radicand, scaled", "(c/x)/(x*sqrt(1-a/x^2))", "c/x", []string{"a", "c"}, false},
		// Not a reciprocal monomial: never vacuous by this test.
		{"square", "x*exp(x^2)", "x^2", nil, false},
		{"inverse square", "sqrt(a+b/x^2)/x^3", "x^(-2)", []string{"a", "b"}, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f, g := mustParseOrNil(tc.f), mustParseOrNil(tc.g)
			if f == nil || g == nil {
				t.Fatalf("parse failed")
			}
			h, unit, ok := derivativeDividesImageWithUnit(f, g, "x", "u", "K")
			if !ok || unit != nil {
				t.Fatalf("no image for u = %s (ok %v, unit %v)", tc.g, ok, unit != nil)
			}
			got := ddReciprocalSubstitutionIsVacuous(f, g, h, "x", "u", tc.params, tc.params)
			if got != tc.vacuous {
				t.Fatalf("vacuous = %v, want %v (image %s; defect %d -> %d)", got, tc.vacuous, formatExpr(h),
					ddKernelDefect(f, "x", tc.params), ddKernelDefect(h, "u", tc.params))
			}
		})
	}
}

func TestDerivativeDividesKernelDefect(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
		want   int
	}{
		{"sqrt(x^2+a)/x^3", []string{"a"}, 0},
		{"sqrt(1-1/x^2)", nil, 1},
		{"sqrt(1-1/(1/x)^2)", nil, 0}, // polynomial only after normalization
		{"sinh(a+b/x)*exp(x)", []string{"a", "b"}, 1},
		{"(a+b/x)^p*x^(1/2)", []string{"a", "b", "p"}, 1},
		{"log(sqrt(1+1/x))", nil, 2},
		{"a*x^2+1/x", []string{"a"}, 0},
	}
	for _, tc := range cases {
		e := mustParseOrNil(tc.expr)
		if e == nil {
			t.Fatalf("parse %q", tc.expr)
		}
		if got := ddKernelDefect(e, "x", tc.params); got != tc.want {
			t.Errorf("ddKernelDefect(%q) = %d, want %d", tc.expr, got, tc.want)
		}
	}
}
