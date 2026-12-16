package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-wo81h: FactorUnivariateQ converts f to Z[x] before the squarefree gcd, because
// every successful return of factorUnivariateQCore goes through constantFactor, which makes that
// conversion of the whole of f. A coefficient that is not a rational number is therefore a certain
// error, and it used to be reported only after gcd(f, f') over Q(params): 8-11 s per call on the
// degree-12 residue polynomial of RUBI 4.2.4.2 line 1432, 18 calls in one request.
//
// The squarefree step announces itself with tracer.Progress, which is how these tests see whether
// it ran, without a clock.

// wo81hProgressTracer records the progress messages of one factorization.
type wo81hProgressTracer struct {
	NoOpTracer
	messages []string
}

func (t *wo81hProgressTracer) Progress(message string) {
	t.messages = append(t.messages, message)
}

func (t *wo81hProgressTracer) ranSquarefree() bool {
	for _, m := range t.messages {
		if strings.Contains(m, "squarefree decomposition") {
			return true
		}
	}
	return false
}

// TestFactorUnivariateQRejectsCoefficientsOutsideQBeforeSquarefreeWo81h: a coefficient outside Q is
// reported with toIntPoly's own error and the squarefree gcd is not run. Scalar multiples of a
// polynomial over Q are included: constantFactor rejects them as well, so they could not succeed.
func TestFactorUnivariateQRejectsCoefficientsOutsideQBeforeSquarefreeWo81h(t *testing.T) {
	for _, expr := range []string{
		"z^3 + a*z + 1",           // monic, one parametric coefficient
		"b*z^3 - a",               // parametric leading coefficient
		"a*z^3 + a*z + b",         // two coefficients proportional to lc, the third not
		"z^4 + (a/(b+1))*z + 2",   // rational-function coefficient
		"2*z^2 - a",               // degree 2 that the quadratic fast path does not split
		"(d^2*(a-b)^2*z^2 - a)^3", // the shape of a residue polynomial: a power over Q(a, b, d)
		"(d^2*(a-b)^2*b^3*z^2 - a^3)^6",
		"(d^2*(a-b)^2*z^2 - a)^3*(b*z^2 - 1)^2*(z - d)",
		"(a^2+b)*(z^2-1)^2*(z-3)", // a content in Q(a, b) times a polynomial over Q
		"(3*a)*(z^3 - 2)",
		"(a/(b+1))*(z^2-2)^2",
		"a^3*(z-1)^3*(z+2)^3",
	} {
		f := mustBuildPolyOverFieldForTest(t, expr, "z")
		_, _, want := toIntPoly(normalizePolyOverFieldInput(f))
		if want == nil {
			t.Fatalf("%s: toIntPoly accepts the input; it does not test the coefficient check", expr)
		}
		tracer := &wo81hProgressTracer{}
		factors, err := FactorUnivariateQWithTracer(f, tracer)
		if err == nil {
			t.Errorf("%s: FactorUnivariateQ returned %d factors for a polynomial with a coefficient outside Q", expr, len(factors))
			continue
		}
		if err.Error() != want.Error() {
			t.Errorf("%s: error %q, want toIntPoly's %q", expr, err, want)
		}
		if tracer.ranSquarefree() {
			t.Errorf("%s: the squarefree gcd ran before the coefficients were checked (progress: %q)", expr, tracer.messages)
		}
		if _, _, cerr := FactorUnivariateQCertified(f); cerr == nil || cerr.Error() != want.Error() {
			t.Errorf("%s: FactorUnivariateQCertified returned %v, want %q", expr, cerr, want)
		}
	}
}

// TestFactorUnivariateQSuccessesUnchangedWo81h pins outputs the coefficient check must not touch:
// polynomials over Q still go through the squarefree step, and the inputs with a parameter that
// succeeded before still do (degree 1 is returned as it is, and the quadratic fast path splits a
// content times a quadratic over Q; both run before the check).
func TestFactorUnivariateQSuccessesUnchangedWo81h(t *testing.T) {
	for _, tc := range []struct {
		expr       string
		want       []string
		squarefree bool
	}{
		{"z^4 - 5*z^2 + 6", []string{"z^2 - 3", "z^2 - 2"}, true},
		{"(z^2 - 2)^2*(z - 3)", []string{"z - 3", "z^2 - 2", "z^2 - 2"}, true},
		{"z^3 - 2", []string{"z^3 - 2"}, true},
		{"a*z^2 - a", []string{"a", "z - 1", "z + 1"}, false},
		{"a*z^2 - 4*a", []string{"a", "z - 2", "z + 2"}, false},
		{"a*z - b", []string{"a*z - b"}, false},
	} {
		f := mustBuildPolyOverFieldForTest(t, tc.expr, "z")
		tracer := &wo81hProgressTracer{}
		factors, err := FactorUnivariateQWithTracer(f, tracer)
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		got := make([]string, len(factors))
		for i, g := range factors {
			got[i] = g.String()
		}
		if strings.Join(got, " | ") != strings.Join(tc.want, " | ") {
			t.Errorf("%s: factors %q, want %q", tc.expr, got, tc.want)
		}
		if tracer.ranSquarefree() != tc.squarefree {
			t.Errorf("%s: squarefree step ran = %v, want %v", tc.expr, tracer.ranSquarefree(), tc.squarefree)
		}
	}
}
