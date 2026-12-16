package algebraic_test

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-zoqh1 (review finding A1), service level: these integrands are ELEMENTARY
// (each primitive below was differentiated modulo y² = P(x) independently of the integrator), but
// the public service reported status=non_elementary, semantics=certified_abelian_integral with a
// "first/second-kind obstruction" certificate, because the obstruction's "second-kind"
// representatives carried residues at the two places over x = ∞.
//
// The assertions are on the semantic outcome (status, semantics, certificate reason), not on
// wording: no witness may carry a non-elementary verdict, and any answer the service prints must
// differentiate back to the integrand (complex automatic differentiation of the re-parsed answer,
// sampled off the real axis; the gaqc harness shares no code with the integrator).
var zoqh1ServiceWitnesses = []struct{ integrand, primitive string }{
	{"(3*x^4+4*x)/sqrt(x^4+2*x)", "x*y + log(x^3+1+x*y)/3"},
	{"(x^4+3*x^3+2*x^2+1)/((x+1)^2*sqrt(x^4+2*x))", "y/(x+1) + log(x^3+1+x*y)/3"},
	{"(3*x^4-2*x)/sqrt(x^4-2*x)", "x*y + log(x^3-1+x*y)/3"},
	{"(3*x^4+10*x^3+12*x^2+12*x+6)/sqrt(x^4+4*x^3+6*x^2+6*x+3)", "x*y + log((x+1)^3+1+(x+1)*y)"},
	{"(4*x^6+7*x^5+3*x^4+3*x^2+2*x-1)/sqrt(x^6+2*x^5+x^4-1)", "x*y + log(x^3+x^2+y)"},
	{"x*(2*x^4*(x-1)-x*(x^4+1)+2*(x-1)^2+2*(x-1)*(x^4+1))/((x-1)^2*sqrt(x^4+1))", "x^2*y/(x-1) + log(x^2+y)"},
	// Variants: sign flip and a pure third-kind member of the same family.
	{"-(3*x^4+4*x)/sqrt(x^4+2*x)", "-(x*y + log(x^3+1+x*y)/3)"},
	{"x/sqrt(x^4+2*x)", "log(x^3+1+x*y)/3"},
}

var zoqh1Samples = []complex128{
	complex(2.3, 0.21), complex(3.1, -0.18), complex(1.7, 0.33),
	complex(5.0, -0.22), complex(2.6, 0.4), complex(4.2, 0.15),
	complex(3.4, -0.31),
}

func TestA1ServiceWitnessesAreNotCertifiedNonElementary(t *testing.T) {
	for _, w := range zoqh1ServiceWitnesses {
		w := w
		t.Run(w.integrand, func(t *testing.T) {
			res, err := polynomial.IntegrateExpr(w.integrand, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if res == nil {
				t.Fatalf("nil outcome")
			}
			reason := ""
			if res.Certificate != nil {
				reason = res.Certificate.Reason
			}
			if res.Status == polynomial.IntegrationStatusNonElementary ||
				res.Semantics == polynomial.IntegrationSemanticCertifiedAbelianIntegral ||
				res.Semantics == polynomial.IntegrationSemanticProvedNonElementary ||
				strings.Contains(reason, "first/second-kind obstruction") ||
				strings.Contains(res.Formatted, "Non-elementary") {
				t.Fatalf("FALSE non-elementary verdict for an elementary integrand (primitive %s):\n"+
					"  status=%s semantics=%s\n  formatted=%s\n  reason=%s",
					w.primitive, res.Status, res.Semantics, res.Formatted, reason)
			}
			// Whatever answer is printed must differentiate back to the integrand.
			if strings.TrimSpace(res.Formatted) != "" && !strings.HasPrefix(res.Formatted, "Undecided") {
				assertRenderedPrimitive(t, w.integrand, res.Formatted, zoqh1Samples, 1e-7)
			}
		})
	}
}

// TestA1ServiceGenuineNegativeKeepsCertificate: ∫dx/√(x⁴+x+1) is a nonzero holomorphic
// differential on a genus-1 curve with two places at infinity — never exact, residue-free at every
// place — and must keep its certified Abelian-integral verdict.
func TestA1ServiceGenuineNegativeKeepsCertificate(t *testing.T) {
	res, err := polynomial.IntegrateExpr("1/sqrt(x^4+x+1)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr: %v", err)
	}
	if res.Status != polynomial.IntegrationStatusNonElementary ||
		res.Semantics != polynomial.IntegrationSemanticCertifiedAbelianIntegral {
		t.Fatalf("expected the certified Abelian-integral verdict, got status=%s semantics=%s", res.Status, res.Semantics)
	}
	if res.Certificate == nil || !strings.Contains(res.Certificate.Reason, "residue 0 at every place") {
		t.Fatalf("certificate must state the residue-freeness it proved, got %+v", res.Certificate)
	}
}
