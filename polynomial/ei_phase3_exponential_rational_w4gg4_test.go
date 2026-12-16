package polynomial

import (
	"testing"
	"time"
)

func TestIsRationalInOneExponential(t *testing.T) {
	for integrand, want := range map[string]bool{
		"1/((a+b*exp(x))*(c+d*exp(x)))":        true,
		"exp(x)/(1+exp(2*x))":                  true,
		"1/e^(x/y)":                            true,
		"a^(1/3)*exp(b+c*x)/(d+exp(-3*c*x/2))": true,
		"(1+exp(x))^(-2)":                      true,
		"x/(1+exp(x))":                         false, // a bare x: polylogarithms
		"exp(x)/x":                             false, // Ei
		"1/(a+exp(x)+exp(sqrt(2)*x))":          false,
		"1/(a+exp(b*x)+exp(c*x))":              false, // two independent slopes
		"exp(x)/(1+exp(x^2))":                  false,
		"exp(1/x)/(1+exp(1/x))":                false,
		"sqrt(1+exp(x))":                       false,
		"(1+exp(x))^n":                         false,
		"log(x)*exp(x)":                        false,
		"e^2/(1+x)":                            false, // e^2 is a constant here
		"a/b":                                  false, // no exponential of x
	} {
		if got := isRationalInOneExponential(mustParseExpr(t, integrand), "x"); got != want {
			t.Errorf("isRationalInOneExponential(%s) = %v, want %v", integrand, got, want)
		}
	}
}

// Three symbolic factors did not finish in the Ei route's constant-scale inference (Ferratica-w4gg4).
func TestExponentialSymbolicPolesFinish(t *testing.T) {
	const limit = 2 * time.Minute // about a second alone; the gate runs eight shards at once
	xs := []complex128{complex(0.37, 0.21), complex(0.83, -0.16), complex(-0.6, 0.3)}
	for _, tc := range []qxosgCase{
		{"1/((a+b*exp(x))*(c+d*exp(x)))", []string{"a", "b", "c", "d"}},
		{"1/((a+b*exp(x))*(c+d*exp(x))*(e1+f*exp(x)))", []string{"a", "b", "c", "d", "e1", "f"}},
		{"exp(2*x)/((a+b*exp(x))*(c+d*exp(x))*(e1+f*exp(x)))", []string{"a", "b", "c", "d", "e1", "f"}},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			done := make(chan *IntegrationOutcome, 1)
			go func() {
				out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true, Params: tc.params})
				if err != nil {
					t.Error(err)
				}
				done <- out
			}()
			var out *IntegrationOutcome
			select {
			case out = <-done:
			case <-time.After(parallelLoadTimeout(limit)):
				t.Fatal("not finished")
			}
			if out == nil || out.Formatted == "" {
				t.Fatalf("no answer: %+v", out)
			}
			worst, checked := rootSumBigAgreement(t, tc.integrand, out.Formatted, xs)
			if checked < 3 || worst > 1e-12 {
				t.Fatalf("relative error %g over %d samples: %s", worst, checked, out.Formatted)
			}
			t.Logf("status %s, worst relative error %g over %d samples", out.Status, worst, checked)
		})
	}
}
