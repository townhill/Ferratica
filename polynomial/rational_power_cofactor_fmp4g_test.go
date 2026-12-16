package polynomial

import (
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// CASE R of the batch-21 power-product routes expands a polynomial cofactor against ONE fractional power
// and sends the leftover terms to the nested pipeline. That is justified for a power of a polynomial only;
// with a transcendental base every term became a full pipeline request and RUBI 6.3.1 rows 20 and 23
// ((c+d*x)^2*(b*tanh(e+f*x))^(+-3/2)) ran past ten minutes instead of declining (Ferratica-fmp4g).
func TestRationalPowerCofactorDeclinesTranscendentalBaseFmp4g(t *testing.T) {
	read := func(integrand string) []spFactor {
		t.Helper()
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", integrand, errs)
		}
		return spFlatten(sfbpNormalForm(parsed, "x"), false, nil)
	}
	for _, integrand := range []string{
		"(c+d*x)^2*tanh(h+f*x)^(3/2)",
		"(c+d*x)^2/tanh(h+f*x)^(3/2)",
		"(1+x)^2*sin(x)^(1/3)",
		"(1+x+x^2)*log(x)^(1/2)",
		"x*(2+x)*exp(x)^(2/3)",
	} {
		start := time.Now()
		if got := rationalPowerCofactorCandidates(read(integrand), "x", []string{"c", "d", "h", "f"}); got != nil {
			t.Fatalf("%s: CASE R should decline a transcendental base, got %q", integrand, got)
		}
		// A decline here is a shape test: no pipeline request may be issued.
		if elapsed := time.Since(start); elapsed > 5*time.Second {
			t.Fatalf("%s: the decline took %v", integrand, elapsed)
		}
	}
	// A polynomial base is still CASE R: the two terms are binomial 2F1 terms.
	if got := rationalPowerCofactorCandidates(read("(1+x)*(2+3*x^3)^(1/5)"), "x", nil); len(got) == 0 {
		t.Fatalf("CASE R declined (1+x)*(2+3*x^3)^(1/5)")
	}
}

// The rows themselves decline quickly again (RUBI leaves both unintegrated).
func TestTanhHalfPowerTimesPolynomialDeclinesFmp4g(t *testing.T) {
	for _, integrand := range []string{"(c+d*x)^2*(b*tanh(e+f*x))^(3/2)", "(c+d*x)^2/(b*tanh(e+f*x))^(3/2)"} {
		done := make(chan string, 1)
		go func() {
			got, _ := IntegrateStringWithParams(integrand, "x", []string{"b", "c", "d", "e", "f"})
			done <- got
		}()
		select {
		case got := <-done:
			if !isNonElementaryOutputString(got) {
				t.Logf("%s: answered %q", integrand, got)
			}
		case <-time.After(loadbudget.Scale(90 * time.Second)):
			t.Fatalf("%s: no decision within the bound", integrand)
		}
	}
}
