package polynomial

import (
	"strings"
	"testing"
	"time"
)

// The slow secondary rows of the d+e*x / quadratic family (RUBI 2103, 2105):
// a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2 = (d+e*x)*(a*e+c*d*x), so the integrand is elementary and the exact
// pipeline finds the answer in seconds -- but only after tryIntegrateEiPhase3Direct had spent 200-260 s
// verifying speculative Ei candidates. The gate hasExplicitEiPhase3Trigger took the a*e^2 term for an
// exponential (the builder reads the parameter e as Euler's number, e^2 = exp(2)), though the argument 2
// is free of x, and normalizeForVerification then supplied exp(p*log(...)) carriers from the symbolic
// powers. collectEiPhase3DirectIngredients already ignores variable-free exp arguments
// (TestEiPhase3IgnoresConstantExpArguments, Ferratica-egohk); the gate now agrees with it.

func TestEiPhase3Trigger_RequiresAVariableDependentExponential(t *testing.T) {
	cases := []struct {
		integrand string
		want      bool
	}{
		// no exponential or logarithm of x: the parameter e is not Euler's number here
		{"(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^p/(d+e*x)^p", false},
		{"(d+e*x)^(-5-2*p)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^p", false},
		{"a*e^2*x^3/(x+1)", false},
		{"exp(3)/(x+1)", false},
		{"(a+b*x+c*x^2)^p/(d+e*x)", false},
		// a genuine carrier exp(v(x)) or a logarithm stays a trigger
		{"exp(x)/x", true},
		{"e^(x/y)/x", true},
		{"a*e^2*exp(x)/x", true},
		{"log(x)/(x+1)", true},
		{"(d+e*x)^p*exp(x)", true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			if got := hasExplicitEiPhase3Trigger(mustParseExpr(t, tc.integrand), "x"); got != tc.want {
				t.Errorf("hasExplicitEiPhase3Trigger(%q) = %v, want %v", tc.integrand, got, tc.want)
			}
		})
	}
}

// The Ei generator must decline these at once. The bound is far below the pre-fix 200+ s; it is
// load-scaled like the other wall-clock guards, and a hung attempt fails the test instead of the run.
func TestEiPhase3Direct_DeclinesParameterEIntegrandsImmediately(t *testing.T) {
	for _, integrand := range []string{
		"(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^p/(d+e*x)^p",
		"(d+e*x)^(-5-2*p)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^p",
		"(d+e*x)^(-3-2*q)*(k*d*e+(l*d^2+k*e^2)*x+l*d*e*x^2)^q",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed := mustParseExpr(t, integrand)
			done := make(chan bool, 1)
			go func() {
				_, ok := tryIntegrateEiPhase3Direct(parsed, "x")
				done <- ok
			}()
			select {
			case ok := <-done:
				if ok {
					t.Fatalf("the Ei route claimed %s", integrand)
				}
			case <-time.After(parallelLoadTimeout(10 * time.Second)):
				t.Fatalf("tryIntegrateEiPhase3Direct still verifying Ei candidates for %s", integrand)
			}
		})
	}
}

// End to end: row 2105 is elementary, (u v)^p/u^p = v^p up to a locally constant unit with
// v = a*e+c*d*x, and must come back as an elementary answer RUBI's equivalence accepts, not as an
// AppellF1 one and not after minutes.
func TestEiPhase3Direct_Row2105IsElementaryAndFast(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the whole exact pipeline")
	}
	const integrand = "(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^p/(d+e*x)^p"
	const rubi = "(d+e*x)^(-1-p)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^(1+p)/(c*d*(1+p))"
	type result struct {
		got string
		err error
	}
	ch := make(chan result, 1)
	go func() {
		got, err := IntegrateStringWithParams(integrand, "x", []string{"a", "c", "d", "e", "p"})
		ch <- result{got, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateStringWithParams: %v", r.err)
		}
		if strings.Contains(r.got, "AppellF1(") || IsNoElementaryAnswerOutput(r.got) {
			t.Fatalf("expected an elementary answer, got %q", r.got)
		}
		if !RubiResultEquivalent(integrand, "x", r.got, rubi) {
			t.Errorf("RubiResultEquivalent rejected %q against RUBI's %q", r.got, rubi)
		}
	case <-time.After(parallelLoadTimeout(90 * time.Second)):
		t.Fatalf("%s did not finish: the Ei detour is back", integrand)
	}
}
