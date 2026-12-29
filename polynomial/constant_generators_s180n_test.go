package polynomial

import (
	"testing"
	"time"
)

// Ferratica-s180n: a proof must not treat tan(c) or arctan(c), c a constant, as an indeterminate. The builder
// adjoins them as generators of the tower with derivative 0.

func s180nOutcome(t *testing.T, expr string, params ...string) *IntegrationOutcome {
	t.Helper()
	opts := DefaultIntegrateOptions()
	opts.Params = params
	opts.TimeLimit = 60 * time.Second
	outcome, err := IntegrateExpr(expr, "x", opts)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	return outcome
}

// Each constant is 0, and at 0 the integral is elementary.
func TestNoProofAtARelationBetweenConstantGenerators(t *testing.T) {
	zeros := []struct {
		text   string
		params []string
		slow   bool // the last integrand takes 25 s and more with it
	}{
		{"(sin(2)-2*sin(1)*cos(1))", nil, true},
		{"(tan(2)*(1-tan(1)^2)-2*tan(1))", nil, false},
		{"(2*arctan(1/2)-arctan(4/3))", nil, false},
		{"(sin(2*a)-2*sin(a)*cos(a))", []string{"a"}, true},
		{"(sin(a+b)-sin(a)*cos(b)-cos(a)*sin(b))", []string{"a", "b"}, true},
	}
	// One integrand for each case of the core that proves: primitive, hyperexponential, mixed algebraic.
	integrands := []func(k string) string{
		func(k string) string { return "1/(" + k + "+x*log(x))" },
		func(k string) string { return "1/(x+" + k + "*exp(x))" },
		func(k string) string { return "1/(1+exp(x))+" + k + "/(x+exp(x))" },
		func(k string) string { return "sqrt(x+" + k + "*log(x))" },
		func(k string) string { return "exp(x^3+" + k + "*x)*3*x^2" },
	}
	for _, zero := range zeros {
		for i, integrand := range integrands {
			if zero.slow && i == len(integrands)-1 {
				continue
			}
			expr := integrand(zero.text)
			t.Run(expr, func(t *testing.T) {
				outcome := s180nOutcome(t, expr, zero.params...)
				if outcome.Status == IntegrationStatusNonElementary || outcomeProvesNonElementary(outcome) {
					t.Fatalf("%s was reported non-elementary; its constant is 0 and the integral is elementary", expr)
				}
			})
		}
	}
}

// sqrt(a^2) is a or -a, by the sign of a. A proof for one of them says nothing about the other (radical_components.go).
func TestNoProofWhereAParameterPicksTheComponent(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"1/(sqrt(a^2)-a+x*log(x))", []string{"a"}},
		{"1/(sqrt(a^2)+a+x*log(x))", []string{"a"}},
		{"1/(sqrt(4*a^2)-2*a+x*log(x))", nil},
		{"1/(x+(sqrt(a^2)-a)*exp(x))", []string{"a"}},
		{"exp(x^2)*(2*x+sqrt(a^2)-a)", []string{"a"}},
		{"1/(sqrt(a*b)-sqrt(a)*sqrt(b)+x*log(x))", []string{"a", "b"}},
		{"1/(sqrt(a^2*b)-a*sqrt(b)+x*log(x))", []string{"a", "b"}},
	} {
		if outcome := s180nOutcome(t, tc.expr, tc.params...); outcome.Status == IntegrationStatusNonElementary {
			t.Errorf("%s was reported non-elementary; for some parameters it is elementary", tc.expr)
		}
	}
	// Both signs are proved here, so the proof stands. In the second one the sign depends on x, not on a parameter.
	for _, expr := range []string{"exp(x^2+sqrt(a^2)*x)/x^2*log(x)", "1/(sqrt(x^2)-x+x*log(x)+1)"} {
		if outcome := s180nOutcome(t, expr, "a"); outcome.Status != IntegrationStatusNonElementary {
			t.Errorf("%s: status %v, want a proof that it is not elementary", expr, outcome.Status)
		}
	}
}

// A part that the core did not integrate is a verdict only with a reason. With two tangents of constants above the
// radical, the method was not called "algebraic" and the bare remainder passed as a proof.
func TestRemainderWithoutReasonIsNoProof(t *testing.T) {
	for _, expr := range []string{
		"(sin(2)-2*sin(1)*cos(1))*sqrt(x^5+x+1)",
		"(sin(2*a)-2*sin(a)*cos(a))*sqrt(x^5+x+1)",
	} {
		if outcome := s180nOutcome(t, expr, "a"); outcomeProvesNonElementary(outcome) || outcome.Status == IntegrationStatusNonElementary {
			t.Errorf("%s was reported non-elementary; its constant is 0", expr)
		}
	}
	for _, method := range []string{"algebraic", "primitive-risch", "hyperexponential-risch", "hypertangent-risch"} {
		bare := &IntegrationOutcome{Certificate: &IntegrationCertificate{Engine: "exact-core", Method: method}}
		if !isRemainderWithoutProof(bare) {
			t.Errorf("%s: a result without a reason counts as a proof", method)
		}
		bare.Certificate.Reason = "a reason"
		if isRemainderWithoutProof(bare) {
			t.Errorf("%s: a result with a reason does not count as a proof", method)
		}
	}
}

// A single value that is known to be transcendental, or tangents of independent angles, are indeterminates at their
// values, so the proof stands.
func TestProofStandsAtIndependentConstantGenerators(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"1/(sin(1)+x*log(x))", nil},
		{"1/(arctan(2)+x*log(x))", nil},
		{"1/(sin(a)+x*log(x))", []string{"a"}},
		{"1/(sin(a)*sin(b)+x*log(x))", []string{"a", "b"}},
		{"1/(pi+x*log(x))", nil},
		{"1/(pi*sin(a)+x*log(x))", []string{"a"}},
		{"1/(x+sin(1)*exp(x))", nil},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			if outcome := s180nOutcome(t, tc.expr, tc.params...); outcome.Status != IntegrationStatusNonElementary {
				t.Fatalf("%s: status %v, want a proof that it is not elementary", tc.expr, outcome.Status)
			}
		})
	}
}

// The independence rule itself, on the constants of the field the builder makes.
func TestConstantGeneratorsAtTheirValues(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
		count  int // constant generators expected
		want   bool
	}{
		{"x*tan(1)", nil, 1, true},
		{"x*tan(0)", nil, -1, true}, // no constant left, or one that is not classified
		{"x*tan(1)+tan(2)", nil, 2, false},
		{"x*tan(1)+pi", nil, 1, false}, // tan(1) and pi are not known to be independent
		{"x*tan(1)+arctan(2)", nil, 2, false},
		{"x*arcsin(1/3)", nil, 1, true},
		{"x*arccos(1/3)+arcsin(1/3)", nil, -1, false},
		{"x*erf(1)", nil, 1, false},       // nothing is recorded about erf(1)
		{"x*tan(sqrt(2))", nil, 1, false}, // CLAUDE.md §7 scope: an algebraic argument is not classified
		{"x*tan(pi/7)", nil, 1, false},    // algebraic
		{"x*tan(a)", []string{"a"}, 1, true},
		{"x*tan(a)+tan(b)", []string{"a", "b"}, 2, true},
		{"x*tan(a)+tan(2*a)", []string{"a"}, 2, false},
		{"x*tan(a)+tan(a+1)", []string{"a"}, 2, false}, // tan(a+1) is rational in tan(a) and tan(1)
		{"x*tan(a)+tan(a^2)", []string{"a"}, 2, true},
		{"x*tan(a)+tan(1/a)", []string{"a"}, 2, true},
		{"x*tan(a/(a+b))+tan(b/(a+b))", []string{"a", "b"}, 2, false}, // the angles add up to 1
		{"x*tan(a)+tan(b)+tan(a+b)", []string{"a", "b"}, 3, false},
		{"x*tan(a)+tan(b)+pi", []string{"a", "b"}, 2, true},
		{"x*tan(a)+tan(1)", []string{"a"}, 2, true},
		{"x*tan(a)+tan(1)+pi", []string{"a"}, 2, false},
		{"x*arctan(a)", []string{"a"}, 1, true},
		{"x*arctan(a)+tan(a)", []string{"a"}, 2, false}, // CLAUDE.md §7 scope: independent, but not covered
	} {
		t.Run(tc.expr, func(t *testing.T) {
			fb := NewFieldBuilderWithParams("x", tc.params)
			fb.UseTanDirectExtension = true
			value, err := fb.Build(k4jxtParse(t, tc.expr))
			if err != nil {
				t.Fatalf("build: %v", err)
			}
			generators := constantGenerators(fb.Field, fb.Field.DerivOp)
			if tc.count >= 0 && len(generators) != tc.count {
				t.Fatalf("%d constant generators, want %d", len(generators), tc.count)
			}
			vars := map[string]bool{}
			addRationalFuncVariables(value, vars)
			delete(vars, "x")
			var names []string
			for v := range vars {
				names = append(names, v)
			}
			if got := fb.Field.indeterminatesAtTheirValues(names); got != tc.want {
				t.Fatalf("indeterminatesAtTheirValues(%v) = %v, want %v", names, got, tc.want)
			}
		})
	}
}

// The derivative of a generator that is not a constant is not 0, and the symbol of a function whose derivative is not in
// the field only looks like one.
func TestConstantGeneratorsAreTheOnesWithDerivativeZero(t *testing.T) {
	fb := NewFieldBuilderWithParams("x", []string{"a"})
	if _, err := fb.Build(k4jxtParse(t, "log(x)+tan(a/2)+exp(x)+sqrt(2)")); err != nil {
		t.Fatal(err)
	}
	got := constantGenerators(fb.Field, fb.Field.DerivOp)
	if len(got) != 1 {
		t.Fatalf("constant generators %v, want the tangent alone", got)
	}
	for _, ext := range got {
		if ext.Type != ExtensionTan {
			t.Fatalf("constant generator of type %v, want a tangent", ext.Type)
		}
		ext.OpenDerivative = true
	}
	if got := constantGenerators(fb.Field, fb.Field.DerivOp); len(got) != 0 {
		t.Fatalf("a generator with an open derivative was read as a constant: %v", got)
	}
}
