package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-ouwe9. tan(cosh(x)) adjoins exp(x) when it is built. These tests pin what
// rewriteExpWithHyperbolicArguments does about it before the build, and that a request loses nothing
// by it: not its answer, not its verified label, not its time.

func integrateHyperbolicForTest(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	opts := DefaultIntegrateOptions()
	outcome, err := IntegrateExpr(expr, "x", opts)
	if err != nil {
		t.Fatalf("IntegrateExpr(%s): %v", expr, err)
	}
	return outcome
}

// One exponential generator, whatever the order and the spelling.
func TestExponentialsOfHyperbolicCallsShareOneGenerator(t *testing.T) {
	for _, tc := range []struct {
		expr    string
		operand string
	}{
		{"tan(cosh(x))*exp(x/2)", "(1/2)*x"},
		{"exp(x/2)*tan(cosh(x))", "(1/2)*x"},
		{"sin(cosh(x))*cosh(x/2)", "(1/2)*x"},
		{"cosh(x/2)*sin(cosh(x))", "(1/2)*x"},
		{"tan(cosh(x/3))*sinh(x/2)", "(1/6)*x"},
		{"log(x)*cos(tanh(x))", "x"},
		{"FresnelS(cosh(x))*exp(x/2)", "(1/2)*x"},
		// A written exponential beside a finer hyperbolic call, no function of a hyperbolic call.
		{"sin(exp(x))*cosh(x/2)*exp(x)", "(1/2)*x"},
		{"log(x)*exp(2*x)*sinh(x/2)", "(1/2)*x"},
		{"log(x)*exp(x^2)*cosh(x^2/3)", "(1/3)*x^2"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			fb := NewFieldBuilder("x")
			if _, err := fb.BuildNormalized(parsed); err != nil {
				t.Fatalf("build: %v", err)
			}
			var exponentials []*Extension
			for _, ext := range fb.Field.Extensions {
				if ext.Type == ExtensionExp {
					exponentials = append(exponentials, ext)
				}
			}
			if len(exponentials) != 1 {
				t.Fatalf("%d exponentials, want one:\n%s", len(exponentials), towerDescription(fb.Field))
			}
			want, _ := builtRationalForHyperbolicTest(t, tc.operand)
			if got := exponentials[0].Operand; !got.Sub(want).Simplify().IsZero() {
				t.Fatalf("exp(%v), want exp(%s)", got, tc.operand)
			}
		})
	}
}

// An integrand whose hyperbolic calls the hyperbolic phase handles alone gets the field that Build
// makes: no exponential is adjoined for it early.
func TestHyperbolicCallsAloneAdjoinNothingEarly(t *testing.T) {
	for _, expr := range []string{"cosh(x)", "x*sinh(x)*cosh(2*x)", "sqrt(cosh(x))", "x/tanh(x/2)", "exp(x)*cosh(2*x)", "log(x)*tanh(x)"} {
		_, normalized := builtNormalizedForHyperbolicTest(t, expr)
		_, built := builtRationalForHyperbolicTest(t, expr)
		if got, want := towerDescription(normalized.Field), towerDescription(built.Field); got != want {
			t.Errorf("%s:\n%s\nwant\n%s", expr, got, want)
		}
	}
}

func builtNormalizedForHyperbolicTest(t *testing.T, expr string) (*RationalFunc, *FieldBuilder) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", expr, errs)
	}
	fb := NewFieldBuilder("x")
	rf, err := fb.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("build %s: %v", expr, err)
	}
	return rf, fb
}

func TestHyperbolicCallsRefineExponentials(t *testing.T) {
	for _, tc := range []struct {
		expr    string
		refines bool
	}{
		{"exp(x)*cosh(x/2)", true},
		{"exp(2*x)*cosh(3*x)", true},
		{"exp(a*x)*sinh(a*x/3)", true},
		{"exp(x)*exp(x^2)*cosh((x+x^2)/2)", true},
		{"exp(-x)*sinh(x)", false},
		{"sqrt(1+exp(-x))/sinh(x)", false},
		{"exp(x)*cosh(2*x)", false},
		{"exp(x/2)*tanh(x)", false},
		{"exp(x+1)*cosh(x)", false},
		{"exp(x^2)*cosh(x)", false},
		{"exp(a*x)*sinh(b*x)", false},
		{"exp(3)*cosh(x/2)", false},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		var definitions ast.Expr
		visitHyperbolicCalls(parsed, "x", func(definition ast.Expr) { definitions = definition })
		fb := NewFieldBuilderWithParams("x", []string{"a", "b"})
		if got := fb.hyperbolicCallsRefineExponentials(parsed, definitions); got != tc.refines {
			t.Errorf("%s: refines = %v, want %v", tc.expr, got, tc.refines)
		}
		if len(fb.Field.Extensions) != 0 {
			t.Errorf("%s: the test adjoined generators:\n%s", tc.expr, towerDescription(fb.Field))
		}
	}
}

// tan(cosh(2*x)) is built first and tan(cosh(x)^2) needs it re-based on half its angle. The early
// exponentials return no value, so they do not forbid that.
func TestEarlyExponentialsDoNotForbidRebasingATangent(t *testing.T) {
	_, fb := builtNormalizedForHyperbolicTest(t, "tan(cosh(2*x)) + tan(cosh(x)^2)")
	tangents := 0
	for _, ext := range fb.Field.Extensions {
		if ext.Type == ExtensionTan {
			tangents++
		}
	}
	if tangents != 1 {
		t.Fatalf("want one tangent:\n%s", towerDescription(fb.Field))
	}
}

// Exact derivatives that were verified on main, or stopped there with an error. Each must be answered
// with a certificate and in a few seconds.
func TestFunctionsOfHyperbolicCallsKeepTheirCertificate(t *testing.T) {
	for _, tc := range []struct{ expr, primitive string }{
		// Derivative-divides runs before the hyperbolic substitution that checks nothing.
		{"sinh(x)*sin(cosh(x)/2)", "-2*cos(cosh(x)/2)"},
		{"sin(cosh(x))*cos(cosh(x))*sinh(x)", "sin(cosh(x))^2/2"},
		{"cosh(x)*cos(sinh(x)/2)/2", "sin(sinh(x)/2)"},
		{"sech(x)^2*sin(tanh(x)/2)", "-2*cos(tanh(x)/2)"},
		// The exponentials are adjoined before log(x) and the other generators.
		{"(1 - tanh(x)^2)*log(x)*cos(tanh(x)) + sin(tanh(x))/x", "log(x)*sin(tanh(x))"},
		{"2*log(x)*cos(cosh(x)^2)*sinh(x)*cosh(x) + sin(cosh(x)^2)/x", "log(x)*sin(cosh(x)^2)"},
		{"log(log(x))*sin(sech(x))*tanh(x)*sech(x) + cos(sech(x))/(x*log(x))", "log(log(x))*cos(sech(x))"},
		// A finer exponential beside a function of a hyperbolic call, written or hyperbolic.
		{"(tan(cosh(x))^2+1)*sinh(x)*exp(x/2) + tan(cosh(x))*exp(x/2)/2", "exp(x/2)*tan(cosh(x))"},
		{"sin(cosh(x))*sinh(x/2)/2 + cos(cosh(x))*sinh(x)*cosh(x/2)", "sin(cosh(x))*cosh(x/2)"},
		{"(2*exp(2*x)*sinh(x/2)+exp(2*x)*cosh(x/2)/2)*log(x)+exp(2*x)*sinh(x/2)/x", "log(x)*exp(2*x)*sinh(x/2)"},
		// The tower search runs over the exponentials after the core has declined.
		{"(1 - tanh(x)^2)*exp(x/2)*cos(tanh(x)) + exp(x/2)*sin(tanh(x))/2", "exp(x/2)*sin(tanh(x))"},
		{"(1 - tanh(x)^2)*exp(x)*cos(tanh(x)) + exp(x)*sin(tanh(x))", "exp(x)*sin(tanh(x))"},
		// The core's answer is checked as printed (hyperbolic_answer_certificate.go).
		{"(tan(exp(x))^2 + 1)*exp(x) + (tan(cosh(x))^2 + 1)*sinh(x)", "tan(exp(x)) + tan(cosh(x))"},
		{"(cos(x) + sinh(x))*(tan(sin(x) + cosh(x))^2 + 1)", "tan(sin(x) + cosh(x))"},
		// The rewritten tower keeps two independent arctangents.
		{"cosh(x)*atan(x)*atan(2*x) + sinh(x)*atan(2*x)/(1+x^2) + 2*sinh(x)*atan(x)/(1+4*x^2)", "sinh(x)*atan(x)*atan(2*x)"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			o := integrateHyperbolicForTest(t, tc.expr)
			if outcomeHasNoAntiderivative(o) {
				t.Fatalf("no answer: %s", o.Formatted)
			}
			if o.Semantics != IntegrationSemanticProvedElementary || !o.Certificate.Verified {
				t.Errorf("%s/%s, not verified: %s", o.Status, o.Semantics, o.Formatted)
			}
			if !RubiResultEquivalent(tc.expr, "x", o.Formatted, tc.primitive) {
				t.Errorf("answer %s, want %s up to a constant", o.Formatted, tc.primitive)
			}
		})
	}
}

// The builder stopped at these with "exp((1/2)*x) is algebraically dependent on existing extension".
// The request ends undecided, never with an error.
func TestDependentExponentialsOfHyperbolicCallsAreNotAnError(t *testing.T) {
	for _, expr := range []string{"tan(cosh(x))*exp(x/2)", "exp(x)*tanh(x/2)*tan(x)", "sin(cosh(x))*cosh(x/2)"} {
		if o := integrateHyperbolicForTest(t, expr); strings.TrimSpace(o.Formatted) == "" {
			t.Errorf("%s: no verdict: %+v", expr, o)
		}
	}
}
