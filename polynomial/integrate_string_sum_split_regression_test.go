package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestIntegrateString_SumSplitFallback_RecoversMultipleAlgebraicTerms(t *testing.T) {
	expr := "1/sqrt(x^2+1)+1/sqrt(x^2+2)"

	got, err := integrateStringInternal(expr, "x", nil, true, AlgebraicLogDisplayExplicit, time.Time{})
	if err != nil {
		t.Fatalf("integrateStringInternal(%q, allowSplit=true) error: %v", expr, err)
	}
	if got == "Non-elementary integral" {
		t.Fatalf("expected elementary result with split fallback, got %q", got)
	}
	if containsExposedInternalVar(got, "x") {
		t.Fatalf("unexpected exposed internal variable in result: %q", got)
	}
}

// TestIntegrateString_SumSplitFallback_DisabledCoreIntegratesIsotypicSum used to be
// "...DisabledRemainsNonElementary": a contrast pin asserting that WITHOUT the sum-split
// fallback the exact core reported this integrand as "Non-elementary integral". That verdict
// was false (the integral is asinh(x) + log(x+sqrt(x^2+2))): the core handed only the top
// radical of the tower Q(x)(y1)(y2) to Trager's integrator and left the non-constant y1 in the
// coefficient field. Since Ferratica-27ri/hr3o the core splits a compositum of square
// roots into isotypic terms (Trager App. A.1, printed p.290) and integrates each in its own
// simple radical field, so it now answers this without the split fallback. Pin the truth: an
// elementary answer that verifies by complex AD off the branch cuts.
func TestIntegrateString_SumSplitFallback_DisabledCoreIntegratesIsotypicSum(t *testing.T) {
	expr := "1/sqrt(x^2+1)+1/sqrt(x^2+2)"

	got, err := integrateStringInternal(expr, "x", nil, false, AlgebraicLogDisplayExplicit, time.Time{})
	if err != nil {
		t.Fatalf("integrateStringInternal(%q, allowSplit=false) error: %v", expr, err)
	}
	if strings.TrimSpace(got) == "Non-elementary integral" {
		t.Fatalf("the integral is elementary; the core must not report %q", got)
	}
	xs := []complex128{complex(0.7, 0.1), complex(1.9, 0.1), complex(-0.6, 0.1), complex(3.1, 0.1)}
	v, verr := verifyByComplexADAt(got, expr, "x", map[string]complex128{}, xs)
	if verr != nil {
		t.Fatalf("answer %q could not be verified: %v", got, verr)
	}
	if v.checked == 0 || v.worst > 1e-9 {
		t.Fatalf("answer %q does not differentiate to the integrand: worst=%.3e over %d points", got, v.worst, v.checked)
	}
}
