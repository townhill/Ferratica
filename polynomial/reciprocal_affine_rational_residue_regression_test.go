package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Ferratica-o8gwx: the conic chart makes these integrals rational,
// but the squarefree rational residue resultant exceeded its coefficient-work
// budget and fell back to a much larger algebraic resultant. The alternative
// pole-root primitive is Bronstein Chapter 2, Theorem 2.7.1 (pp.54-55).
var reciprocalAffineResidueCases = []struct{ name, integrand string }{
	{"reported", "1/((a+b/x)^(5/2)*(c+d/x)^3)"},
	{"half-power", "1/((a+b/x)^(3/2)*(c+d/x)^3)"},
	{"double-affine-pole", "1/((a+b/x)^(5/2)*(c+d/x)^2)"},
	{"numeric", "1/((2+5/x)^(5/2)*(3+2/x)^3)"},
	{"zero-a", "1/((b/x)^(5/2)*(c+d/x)^3)"},
	{"zero-d", "1/((a+b/x)^(5/2)*c^3)"},
	{"zero-c", "1/((a+b/x)^(5/2)*(d/x)^3)"},
	{"coincident-poles", "1/((a+b/x)^(5/2)*(a+b/x)^3)"},
}

func init() {
	for _, tc := range reciprocalAffineResidueCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("reciprocal-affine-residue", tc.name), func(t *testing.T) {
			var got string
			var err error
			if tc.name == "reported" {
				opts := DefaultIntegrateOptions()
				opts.CollectTrace = true
				opts.Params = []string{"a", "b", "c", "d"}
				out, integrationErr := IntegrateExpr(tc.integrand, "x", opts)
				if integrationErr != nil {
					t.Fatal(integrationErr)
				}
				// The service's existing algebraic display guard can leave the
				// certificate skipped; verify the emitted answer independently below.
				if out == nil || out.ExactResult == nil || !out.ExactResult.IsElementary || len(out.Residuals) != 0 {
					t.Fatal("reported case did not return a complete elementary exact result")
				}
				found := false
				for _, step := range out.Trace {
					if step.Title == "Pole-root Logarithms" {
						found = true
					}
				}
				if !found {
					t.Fatal("reported case did not exercise the rational residue fallback")
				}
				got = out.Formatted
			} else {
				got, err = IntegrateString(tc.integrand, "x")
			}
			if err != nil {
				t.Fatal(err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) || strings.Contains(got, "∫") {
				t.Fatalf("expected an elementary primitive for %s, got %.300s", tc.integrand, got)
			}
			// Differentiate the printed sum independently in 256-bit arithmetic,
			// including negative parameter bindings and both sides of the radical.
			xs := []complex128{
				complex(0.7, 0.13), complex(1.9, 0.17), complex(-0.6, 0.19),
			}
			var worst float64
			var checked int
			if strings.Contains(got, "Σ_{") {
				worst, checked = rootSumBigAgreement(t, tc.integrand, got, xs)
			} else {
				for _, params := range rationalRadicandParamSets {
					v, err := verifyByComplexADAt(got, tc.integrand, "x", params, xs)
					if err != nil {
						t.Fatal(err)
					}
					checked += v.checked
					if v.worst > worst {
						worst = v.worst
					}
				}
			}
			if checked < 3 || worst > 1e-10 {
				t.Fatalf("rendered derivative disagrees: checked=%d, relative error=%g; answer %.300s", checked, worst, got)
			}
		})
	}
}

func TestReciprocalAffineRationalResidueFamily(t *testing.T) {
	for _, tc := range reciprocalAffineResidueCases {
		t.Run(tc.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("reciprocal-affine-residue", tc.name), parallelLoadTimeout(120*time.Second))
		})
	}
}
