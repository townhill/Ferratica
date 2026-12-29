package algebraic_test

import (
	"regexp"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-k4jxt. The generator over θ = 0 (Bronstein 1990, Lemma 2.20 and Prop 2.24,
// pp.153-155) lives over k = K(x) for any constant field K of characteristic 0. Radicals of
// numbers, pi and free parameters must behave like the rational coefficients 2 and 3.
func TestMixedExponentialSpecialFibreOverConstantField(t *testing.T) {
	for _, expr := range []string{
		"(sqrt(2)*x-2)/sqrt(x^2+exp(sqrt(2)*x))", // the reported integral
		"(2*x-2)/sqrt(x^2+exp(2*x))",
		"(sqrt(3)*x-2)/sqrt(x^2+exp(sqrt(3)*x))",
		"(-sqrt(2)*x-2)/sqrt(x^2+exp(-sqrt(2)*x))",
		"(2^(1/3)*x-2)/sqrt(x^2+exp(2^(1/3)*x))",
		"((sqrt(2)+sqrt(3))*x-2)/sqrt(x^2+exp((sqrt(2)+sqrt(3))*x))",
		"(pi*x-2)/sqrt(x^2+exp(pi*x))",
		"(e*x-2)/sqrt(x^2+exp(e*x))",
		"(log(2)*x-2)/sqrt(x^2+exp(log(2)*x))",
		"(a*x-2)/sqrt(x^2+exp(a*x))",
		// The constant sits in the radicand only: theta = exp(x) is a monomial over Q(x).
		"(x-2)/sqrt(pi*x^2+exp(x))",
		"(x-2)/sqrt(a*x^2+exp(x))",
		"(x-2)/sqrt(sqrt(2)*x^2+exp(x))",
		// The scale of the logarithm is itself an irrational constant.
		"sqrt(2)*(sqrt(2)*x-2)/sqrt(x^2+exp(sqrt(2)*x))",
		"b*(a*x-2)/sqrt(x^2+exp(a*x))",
		// g(0) is a square only after adjoining a constant.
		"(sqrt(2)*x-2)/sqrt(3*x^2+exp(sqrt(2)*x))",
		"(a*x-2)/sqrt(b*x^2+exp(a*x))",
		// Other fibres: eta of degree two, and a cube root.
		"(2*sqrt(2)*x^2-2)/sqrt(x^2+exp(sqrt(2)*x^2))",
		"(sqrt(2)*x-3)/(x^3+exp(sqrt(2)*x))^(1/3)",
	} {
		t.Run(expr, func(t *testing.T) {
			o := constantFieldOutcome(t, expr)
			if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary ||
				o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField || !strings.Contains(o.Formatted, "log(") {
				t.Fatalf("want an exactly certified logarithm, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			checkRenderedPrimitive(t, bindConstantFieldParameters(expr), bindConstantFieldParameters(o.Formatted))
		})
	}
}

// A numerator that is not a constant multiple of eta'*x-2 has no such logarithm. No answer may be
// returned for it, and the wider route may not turn a decline into a proof.
func TestMixedExponentialConstantFieldRejectsWrongNumerator(t *testing.T) {
	for _, expr := range []string{
		"(sqrt(2)*x-1)/sqrt(x^2+exp(sqrt(2)*x))",
		"(sqrt(3)*x-2)/sqrt(x^2+exp(sqrt(2)*x))",
		"(a*x-b)/sqrt(x^2+exp(a*x))",
	} {
		t.Run(expr, func(t *testing.T) {
			if o := constantFieldOutcome(t, expr); o.Semantics == polynomial.IntegrationSemanticProvedElementary {
				t.Fatalf("accepted a wrong scale: %s", o.Formatted)
			}
		})
	}
}

// The builder carried e and exp(1), and e^2 and exp(2), as independent symbols. The logarithm
// built over the constant field divides by their difference, which is 0, and the exact check of
// D(R) = f is an identity in the symbols, so it passes: the answer came back certified as
//
//	Σ_{z: z^2 + 1/(e - exp(1)) = 0} z*log(...).
//
// The integrand is (e*x-2)*exp(-e*x/2), whose integral is -2*x*exp(-e*x/2). The differences are now
// 0 before the field is built (Ferratica-55txl), and that integral is found.
func TestMixedExponentialConstantFieldReadsZeroDifferences(t *testing.T) {
	for expr, reduced := range map[string]string{
		"(e*x-2)/sqrt((exp(1)-e)*x^2+exp(e*x))":   "(e*x-2)/sqrt(exp(e*x))",
		"(e*x-2)/sqrt((exp(2)-e^2)*x^2+exp(e*x))": "(e*x-2)/sqrt(exp(e*x))",
		"(x-2)/sqrt((exp(1)-e)*x^2+exp(x))":       "(x-2)/sqrt(exp(x))", // theta = exp(x): the monomial path
	} {
		t.Run(expr, func(t *testing.T) {
			o := constantFieldOutcome(t, expr)
			if o.Status != polynomial.IntegrationStatusSuccess || strings.Contains(o.Formatted, "log(") {
				t.Fatalf("want -2*x*exp(-e*x/2) or its like, got %s: %s", o.Status, o.Formatted)
			}
			checkRenderedPrimitive(t, reduced, o.Formatted)
		})
	}
}

// A constant other than a rational number is accepted only when the constants of the field are
// independent at their values (mixedConstantsAreIndeterminates).
func TestMixedExponentialConstantFieldDeclinesRelatedConstants(t *testing.T) {
	for _, expr := range []string{
		"(x-2)/sqrt((pi-e)*x^2+exp(x))", // nothing is known about pi and e together
		"(e*x-2)/sqrt((pi-e)*x^2+exp(e*x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := constantFieldOutcome(t, expr)
			if o.Status == polynomial.IntegrationStatusSuccess || o.Semantics == polynomial.IntegrationSemanticProvedElementary {
				t.Fatalf("answered over constants that may be related: %s", o.Formatted)
			}
			if o.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("a decline became a proof: %s", o.Formatted)
			}
		})
	}
}

// A symbolic power u^n = exp(n*log(u)) is outside the wider constant field
// (mixedExponentFreeOfLogarithms). The routes after the core answer these rows in closed form; with
// the constants of K accepted over such a tower the core answered first, with a root sum over a
// radical of the parameters: Σ_{z: z^2 - 1/(n^2*a) = 0} z*log(-n*a*z + sqrt(a + exp(log(x)*n)*b)).
func TestMixedExponentialConstantFieldLeavesSymbolicPowers(t *testing.T) {
	for _, expr := range []string{
		"1/(x*sqrt(a+b*x^n))",       // RUBI 1.1.3.2
		"1/sqrt(a*x^2+b*x^n)",       // RUBI 1.1.4.2
		"1/(x*sqrt(a+b*(c*x)^n))",   // RUBI 1.3.2
		"cot(x)/sqrt(a+b*sin(x)^n)", // RUBI 4.1.7
	} {
		t.Run(expr, func(t *testing.T) {
			o := constantFieldOutcome(t, expr)
			if o.Status != polynomial.IntegrationStatusSuccess {
				t.Fatalf("want an answer, got %s: %s", o.Status, o.Formatted)
			}
			if strings.Contains(o.Formatted, "Σ") || !strings.Contains(o.Formatted, "arctan(") {
				t.Fatalf("want the closed form of the power routes, got %s", o.Formatted)
			}
		})
	}
}

var constantFieldParameter = regexp.MustCompile(`\b[ab]\b`)

// bindConstantFieldParameters substitutes a = 6/5 and b = 7/10.
func bindConstantFieldParameters(expr string) string {
	values := map[string]string{"a": "(6/5)", "b": "(7/10)"}
	return constantFieldParameter.ReplaceAllStringFunc(expr, func(name string) string { return values[name] })
}

func constantFieldOutcome(t *testing.T, expr string) *polynomial.IntegrationOutcome {
	t.Helper()
	o, err := polynomial.IntegrateExpr(expr, "x", nil)
	if err != nil || o == nil {
		t.Fatalf("IntegrateExpr(%s): outcome %v, error %v", expr, o, err)
	}
	return o
}
