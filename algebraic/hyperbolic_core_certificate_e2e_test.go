package algebraic_test

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-ouwe9. An integrand written with sinh and cosh is rewritten by the integrator
// through E = exp(u) before the algebraic core sees it. The rewrite is an identity, so the request
// must end as it does when it is typed with exponentials: the core's exact certificate stands, and
// a proof that needs the request's declared parameters is not withheld.

// requireCoreCertificate fails unless the outcome is verified by the algebraic core's own exact
// differentiation.
func requireCoreCertificate(t *testing.T, o *polynomial.IntegrationOutcome) {
	t.Helper()
	if o.Certificate == nil || !o.Certificate.Verified || o.Certificate.Verification == nil ||
		!strings.HasPrefix(o.Certificate.Verification.Details, polynomial.CoreCertificateDetail) {
		t.Fatalf("want the algebraic core's certificate, got %+v", o.Certificate)
	}
}

// An existing exponential next to the hyperbolic call: the rewrite reuses the field's generator
// instead of adjoining one, and the certificate must hold on that path too.
func TestHyperbolicSpellingKeepsTheCoreCertificate(t *testing.T) {
	for _, expr := range []string{
		"(x*exp(2*x)/(exp(x)*cosh(x))-2)/sqrt(x^2+exp(x)*cosh(x))",
		"(x*sinh(x)/cosh(x)-2)/sqrt(x^2+cosh(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.ExactResult == nil || o.ExactResult.WorkingNum == nil {
				t.Fatalf("the hyperbolic rewrite did not run; the test proves nothing about it")
			}
			checkRenderedPrimitiveAt(t, expr, certifiedLogarithmOf(t, o), decayingRadicandSamples)
			requireCoreCertificate(t, o)
		})
	}
}

// Each pair is one function in two spellings. The exponential mixed case proves both members
// non-elementary (a special pole: gamma' - (3/2)*gamma = -1/(2*x^3) has no solution in Q(x)); the
// hyperbolic spelling used to end undecided, because the field the rewrite built had lost the
// request's parameter registry and the proof was withheld for it.
func TestHyperbolicSpellingHasTheProofOfItsExponentialSpelling(t *testing.T) {
	for _, pair := range [][2]string{
		{"sinh(x)^(3/2)/x^3", "((exp(x)-1/exp(x))/2)^(3/2)/x^3"},
		{"cosh(x)^(3/2)/x^3", "((exp(x)+1/exp(x))/2)^(3/2)/x^3"},
	} {
		t.Run(pair[0], func(t *testing.T) {
			for _, expr := range pair {
				o := curvePresentationOutcome(t, expr)
				if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
					t.Fatalf("%s: want a proof that no elementary integral exists, got %s/%s: %s", expr, o.Status, o.Semantics, o.Formatted)
				}
			}
		})
	}
}

// Exact derivatives written with sinh and cosh. None may be called non-elementary, by whichever
// stage answers, and an answer must differentiate to the integrand.
//
// In the first five the hyperbolic call sits under a radical alone, or the rewrite reaches all of
// it. In the next three one function is under the radical and the other outside it: the rewrite
// used to write E for the outer one and leave the radical's placeholder, D(y) = 3*x^2/(2*y) for
// y^2 = x^3 + cosh(x), and once the rewritten field carried the request's parameters a proof route
// ran there and called them non-elementary. The ninth took the same road on main, through the
// field's own exp(x).
//
// The last six are 1/x (or cosh(x)/x^2 - sinh(x)/x) plus a multiple of an angle identity that is 0:
// tan(2*a) = 2*tan(a)/(1 - tan(a)^2), tan(3*a) = (3*tan(a) - tan(a)^3)/(1 - 3*tan(a)^2) and
// sin(3*a) = 3*sin(a) - 4*sin(a)^3, with a = cosh(x), sinh(x) or tanh(x). On main the builder
// adjoined tan(a) and tan(2*a) as two tangents of a constant, and a rewrite that gave both a
// derivative kept them as independent monomials: the residue criterion over that tower called each of
// the six non-elementary. The builder now builds the tangents over exp(x), where it finds the
// dependence (ensureTanExtension), and the rewritten tower is tested again
// (hyperbolic_rewrite_certificate.go).
func TestHyperbolicSpellingOfAnExactDerivativeIsNeverAProof(t *testing.T) {
	for _, expr := range []string{
		"(4*x*cosh(x)+x^2*sinh(x))/(2*sqrt(cosh(x)))",                                                                                // D(x^2*sqrt(cosh(x)))
		"(4*x*sinh(x)+x^2*cosh(x))/(2*sqrt(sinh(x)))",                                                                                // D(x^2*sqrt(sinh(x)))
		"cosh(x)^(1/3)+x*sinh(x)/(3*cosh(x)^(2/3))",                                                                                  // D(x*cosh(x)^(1/3))
		"(sinh(x)/(2*sqrt(cosh(x)))+1)/(sqrt(cosh(x))+x)",                                                                            // D(log(sqrt(cosh(x))+x))
		"(x*sinh(x)-2*cosh(x))/((cosh(x)-x^2)*sqrt(cosh(x)))",                                                                        // D(log((y-x)/(y+x))), y^2 = cosh(x)
		"2*sqrt(x^3+cosh(x))^3 - 2*x^3*sqrt(x^3+cosh(x)) + (3*x^2*sinh(x)+sinh(x)^2)/sqrt(x^3+cosh(x))",                              // D(2*sinh(x)*sqrt(x^3+cosh(x)))
		"sqrt(x^2+cosh(x))^3 - x^2*sqrt(x^2+cosh(x)) + sinh(x)*(2*x+sinh(x))/(2*sqrt(x^2+cosh(x)))",                                  // D(sinh(x)*sqrt(x^2+cosh(x)))
		"2*sqrt(x^3+sinh(x))^3 - 2*x^3*sqrt(x^3+sinh(x)) + (3*x^2*cosh(x)+cosh(x)^2)/sqrt(x^3+sinh(x))",                              // D(2*cosh(x)*sqrt(x^3+sinh(x)))
		"sqrt(x^3+cosh(x))*exp(x)*cosh(x) + sqrt(x^3+cosh(x))*exp(x)*sinh(x) + exp(x)*cosh(x)*(3*x^2+sinh(x))/(2*sqrt(x^3+cosh(x)))", // D(exp(x)*cosh(x)*sqrt(x^3+cosh(x)))
		"cosh(x)*(tan(2*cosh(x)) - 2*tan(cosh(x))/(1-tan(cosh(x))^2))/(x*log(x)) + cosh(x)/x^2 - sinh(x)/x",                          // D(-cosh(x)/x)
		"cosh(x)*(tan(2*cosh(x))*(1-tan(cosh(x))^2) - 2*tan(cosh(x)))/(x*log(x)) + cosh(x)/x^2 - sinh(x)/x",                          // the same, cleared of its denominator
		"cosh(x)*(tan(3*cosh(x)) - (3*tan(cosh(x))-tan(cosh(x))^3)/(1-3*tan(cosh(x))^2))/(x*log(x)) + cosh(x)/x^2 - sinh(x)/x",       // D(-cosh(x)/x)
		"sinh(x)*(tan(2*sinh(x)) - 2*tan(sinh(x))/(1-tan(sinh(x))^2))/(x*log(x)) + 1/x",                                              // D(log(x))
		"tanh(x)*(tan(2*tanh(x)) - 2*tan(tanh(x))/(1-tan(tanh(x))^2))/log(x) + 1/x",                                                  // D(log(x))
		"sinh(x)*(sin(3*sinh(x)) - 3*sin(sinh(x)) + 4*sin(sinh(x))^3)/(x*log(x)) + 1/x",                                              // D(log(x))
	} {
		t.Run(expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("an exact derivative was proved non-elementary: %s/%s", o.Status, o.Semantics)
			}
			if o.Status == polynomial.IntegrationStatusSuccess {
				checkRenderedPrimitive(t, expr, o.Formatted)
			}
		})
	}
}

// The rewrite does not reach every hyperbolic call (Ferratica-z8gxg): cosh under a radical
// stays a symbol with derivative 0 when the integrand has no cosh of the same argument outside it,
// and the rewrite refuses a field it cannot make consistent. The integrator declines in such a
// field, so no proof comes from it; these integrands are not known to be elementary or not, and a
// "proved non-elementary" here is a verdict drawn with cosh(x) read as a constant.
// 1/((x^2+1)*sqrt(x^3+cosh(x))) and exp(x)*cosh(x)/sqrt(x^3+cosh(x)) got that verdict on main.
// A later stage may still answer, and its answer must differentiate to the integrand; without an
// answer there is no record of a check that passed (1/(x*sqrt(cosh(x))) used to end undecided
// with a record saying "verified"). When the rewrite reaches these radicals the rows are decided
// on their merits and belong in another test.
func TestHyperbolicPlaceholderLeftInTheFieldIsNeverCertified(t *testing.T) {
	for _, expr := range []string{
		"1/(x*sqrt(cosh(x)))",
		"x/sqrt(cosh(x))",
		"1/sqrt(x^3+cosh(x))",
		"sinh(x)/sqrt(x^2+cosh(x))",
		"sinh(x)/(x*sqrt(cosh(2*x)))",
		"sinh(x)^2/sqrt(x^3+cosh(x))",
		"1/((x^2+1)*sqrt(x^3+cosh(x)))",
		"exp(x)*cosh(x)/sqrt(x^3+cosh(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("a proof was drawn in a field where a hyperbolic call has derivative 0: %s/%s", o.Status, o.Semantics)
			}
			if o.Status == polynomial.IntegrationStatusSuccess {
				checkRenderedPrimitive(t, expr, o.Formatted)
				return
			}
			if o.Certificate != nil && (o.Certificate.Verified || o.Certificate.Verification.Certifies()) {
				t.Fatalf("no answer, and a record of a check that passed: %+v", o.Certificate.Verification)
			}
		})
	}
}

// With the hyperbolic call written out the integrand lies over the logarithmic tower and
// exp(x), and the residue of its simple pole at log(x) = 0 is cosh(x), not a constant: no
// elementary integral (Bronstein, Symbolic Integration I, Thm 5.6.1). Both spellings must say so.
// The hyperbolic one used to end undecided with a record saying "verified": the fast path for
// logarithmic towers ran before the rewrite and took cosh(x) for a constant.
func TestHyperbolicSpellingOverALogarithmicTowerHasTheProofOfItsExponentialSpelling(t *testing.T) {
	for _, expr := range []string{
		"cosh(x)/(x*log(x))",
		"(exp(x)+1/exp(x))/(2*x*log(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("want a proof that no elementary integral exists, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}
