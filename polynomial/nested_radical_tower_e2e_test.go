package polynomial_test

import (
	"strings"
	"testing"

	_ "ferratica/algebraic" // register the algebraic integrator
	"ferratica/polynomial"
)

// Ferratica-6nbz4: nested radicals above a logarithm or an exponential, end to end through
// the public entry that the CLI's integrate command calls.
//
// Every integrand is the CLI's own derivative of a known primitive (diff "<F>" x, which is
// polynomial.DiffPartialString), so the expected answer exists and is elementary. The test does not
// pin the printed answer: it requires the verdict proved_elementary with a verified certificate,
// and then checks the returned answer again, independently, by exact differentiation in the
// branch-safe field (VerifyByDifferentiation must CERTIFY, which a numeric sample never does).

// nestedTowerPrimitive names a primitive F; its derivative is the integrand under test.
type nestedTowerPrimitive struct {
	name      string
	primitive string
}

// nestedTowerIntegrand is the CLI's derivative of the primitive.
func nestedTowerIntegrand(t *testing.T, primitive string) string {
	t.Helper()
	d, err := polynomial.DiffPartialString(primitive, []string{"x"})
	if err != nil {
		t.Fatalf("diff %q: %v", primitive, err)
	}
	return d.Text
}

// requireVerifiedElementary integrates and requires the verdict proved_elementary with a verified
// certificate.
func requireVerifiedElementary(t *testing.T, integrand string) *polynomial.IntegrationOutcome {
	t.Helper()
	outcome, err := polynomial.IntegrateExpr(integrand, "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(%q): %v", integrand, err)
	}
	if outcome.Semantics != polynomial.IntegrationSemanticProvedElementary {
		t.Fatalf("semantics = %q, want %q\nintegrand: %s\nanswer: %s\nreason: %s",
			outcome.Semantics, polynomial.IntegrationSemanticProvedElementary, integrand, outcome.Formatted, outcome.Certificate.Reason)
	}
	if !outcome.Certificate.Verified {
		t.Fatalf("the answer is not verified\nintegrand: %s\nanswer: %s\nreason: %s", integrand, outcome.Formatted, outcome.Certificate.Reason)
	}
	return outcome
}

// requireProvedElementary integrates and requires a proved, verified answer whose derivative is
// certified equal to the integrand a second time, by the string verifier. It returns the printed
// answer.
func requireProvedElementary(t *testing.T, integrand string) string {
	t.Helper()
	outcome := requireVerifiedElementary(t, integrand)
	if v := polynomial.VerifyByDifferentiation(integrand, outcome.Formatted, "x"); !v.Certifies() {
		t.Fatalf("exact differentiation does not certify the answer: %+v\nintegrand: %s\nanswer: %s", v, integrand, outcome.Formatted)
	}
	return outcome.Formatted
}

// nestedTowerCurveCertificate is how the service names the certificate of an answer decided on the
// re-presented curve: exact differentiation in k(theta)[Y]/(F), then the verified isomorphism back to
// the tower's own generators.
const nestedTowerCurveCertificate = "nested radical tower over a log or exp monomial"

// requireProvedElementaryOnCurve integrates and requires a proved, verified answer whose certificate
// is the re-presented curve's. The string verifier is run as well and must not refute the answer; on
// a logarithm of a large tower element it declines on cost ("explicit algebraic root expansion is too
// costly"), which is why the curve's own exact check is the certificate here (Ferratica-si7ut).
func requireProvedElementaryOnCurve(t *testing.T, integrand string) {
	t.Helper()
	outcome := requireVerifiedElementary(t, integrand)
	verification := outcome.Certificate.Verification
	if verification == nil || !strings.Contains(verification.Details, nestedTowerCurveCertificate) {
		t.Fatalf("the certificate is not the re-presented curve's: %+v\nintegrand: %s\nanswer: %s", verification, integrand, outcome.Formatted)
	}
	if v := polynomial.VerifyByDifferentiation(integrand, outcome.Formatted, "x"); v.Refuted() {
		t.Fatalf("the string verifier refutes the answer: %+v\nintegrand: %s\nanswer: %s", v, integrand, outcome.Formatted)
	}
}

// Answers that a route before the exact core already found, and that came back unverified because
// the exact certificate declined every radicand holding a lower radical. The norm criterion of
// nested_radical_field_certificate.go (Lang VI §9 Thm 9.1) now proves these towers fields, so the
// same answers are certified.
func TestNestedRadicalTowerAnswersAreCertified(t *testing.T) {
	cases := []nestedTowerPrimitive{
		{"algebraic part over exp", "x^2*sqrt(1+sqrt(x+exp(x)))"},
		{"algebraic part over log", "x*sqrt(x+sqrt(x+log(x)))"},
		{"two logarithms with coefficients 2 and -3", "2*log(sqrt(x+sqrt(x+log(x)))-x)-3*log(sqrt(x+sqrt(x+log(x)))+x)"},
		{"algebraic part and a logarithm over exp", "x^2*sqrt(x+sqrt(x+exp(x)))+log(sqrt(x+sqrt(x+exp(x)))-1)"},
		{"a logarithm of a nested radical plus x", "log(sqrt(1+sqrt(x+log(x)))+x)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			requireProvedElementary(t, nestedTowerIntegrand(t, tc.primitive))
		})
	}
}

// nestedTowerCase is an integrand given directly, or as the CLI's derivative of a primitive.
type nestedTowerCase struct {
	name      string
	integrand string
	primitive string
}

func (tc nestedTowerCase) expr(t *testing.T) string {
	t.Helper()
	if tc.primitive != "" {
		return nestedTowerIntegrand(t, tc.primitive)
	}
	return tc.integrand
}

// requireProvedNonElementary integrates and requires the verdict proved_non_elementary together with
// its proof: the resultant criterion of Bronstein 1990 (Prop. 2.9), proved on the re-presented curve.
// A decline (unsupported) fails the test, since declining is not a proof.
func requireProvedNonElementary(t *testing.T, integrand string) {
	t.Helper()
	outcome, err := polynomial.IntegrateExpr(integrand, "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(%q): %v", integrand, err)
	}
	if outcome.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("semantics = %q, want %q\nintegrand: %s\nanswer: %s\nreason: %s",
			outcome.Semantics, polynomial.IntegrationSemanticProvedNonElementary, integrand, outcome.Formatted, outcome.Certificate.Reason)
	}
	reason := outcome.Certificate.Reason
	for _, want := range []string{"Bronstein 1990 Prop 2.9", "irreducible over", "proved on the tower"} {
		if !strings.Contains(reason, want) {
			t.Fatalf("the verdict's reason does not carry %q\nintegrand: %s\nreason: %s", want, integrand, reason)
		}
	}
}

// The six targets of the bead. With y2^2 = x + theta and y3^2 = x + y2, targets 1 and 2 are
// d/dx log((y3 - x)/(y3 + x)) written as ONE fraction, over theta = log(x) and theta = exp(x); targets
// 3 to 6 are the CLI's derivative of the named primitive. Each tower is re-presented as one curve over
// the monomial (nested_tower_hook.go) and decided there by the mixed case of Bronstein 1990: Hermite
// reduction, the log part on a general curve, and the exact check on the curve. Target 5 holds
// a^(1/3) and a^(-2/3) for the nested base a = x + sqrt(x + log(x)), which the builder writes through
// one generator (builder_nested_radical_power.go); its curve has degree 6. Target 6 has two monomials,
// exp(x) below the block and log(x) inside it.
func TestNestedRadicalTowerTargets(t *testing.T) {
	cases := []nestedTowerCase{
		{name: "1 log quotient over log as one fraction",
			integrand: "(x*(1+(1+1/x)/(2*sqrt(x+log(x))))-2*(x+sqrt(x+log(x))))/(sqrt(x+sqrt(x+log(x)))*(x+sqrt(x+log(x))-x^2))"},
		{name: "2 log quotient over exp as one fraction",
			integrand: "(x*(1+(1+exp(x))/(2*sqrt(x+exp(x))))-2*(x+sqrt(x+exp(x))))/(sqrt(x+sqrt(x+exp(x)))*(x+sqrt(x+exp(x))-x^2))"},
		{name: "3 log quotient over log",
			primitive: "log((sqrt(x+sqrt(x+log(x)))-x)/(sqrt(x+sqrt(x+log(x)))+x))"},
		{name: "4 algebraic part and log quotient over a cube of log",
			primitive: "x*sqrt(x+sqrt(x+log(x)^3))+log((sqrt(x+sqrt(x+log(x)^3))-x)/(sqrt(x+sqrt(x+log(x)^3))+x))"},
		{name: "5 cube root over a square root",
			primitive: "x*(x+sqrt(x+log(x)))^(1/3)+log((x+sqrt(x+log(x)))^(1/3)-1)"},
		{name: "6 two monomials",
			primitive: "log((sqrt(exp(x)+sqrt(x+log(x)))-x)/(sqrt(exp(x)+sqrt(x+log(x)))+x))"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			requireProvedElementaryOnCurve(t, tc.expr(t))
		})
	}
}

// The family around the targets: another inner radicand, a square root over a cube root and a cube
// root over a square root (curves of degree 6, which the tower stage takes ahead of the wrapper's
// compositum hang guard), log(log(x)) and exp(exp(x)) as the monomial, two logarithms with different
// coefficients, and an algebraic part together with a logarithm.
func TestNestedRadicalTowerVariations(t *testing.T) {
	cases := []nestedTowerCase{
		{name: "inner radicand with a square of x",
			primitive: "log((sqrt(x+sqrt(x^2+log(x)))-x)/(sqrt(x+sqrt(x^2+log(x)))+x))"},
		{name: "square root over a cube root",
			primitive: "log((sqrt(x+(x+log(x))^(1/3))-x)/(sqrt(x+(x+log(x))^(1/3))+x))"},
		{name: "cube root over a square root, algebraic part only",
			primitive: "x*(x+sqrt(x+log(x)))^(1/3)"},
		{name: "cube root over a square root over exp",
			primitive: "x*(x+sqrt(x+exp(x)))^(1/3)+log((x+sqrt(x+exp(x)))^(1/3)-x)"},
		{name: "log of log as the monomial",
			primitive: "log((sqrt(x+sqrt(x+log(log(x))))-x)/(sqrt(x+sqrt(x+log(log(x))))+x))"},
		{name: "exp of exp as the monomial",
			primitive: "log((sqrt(x+sqrt(x+exp(exp(x))))-x)/(sqrt(x+sqrt(x+exp(exp(x))))+x))"},
		{name: "two logarithms with coefficients 2 and -3",
			primitive: "2*log(sqrt(x+sqrt(x+log(x)))-x)-3*log(sqrt(x+sqrt(x+log(x)))+x)"},
		{name: "algebraic part and a logarithm over exp",
			primitive: "x^2*sqrt(x+sqrt(x+exp(x)))+log(sqrt(x+sqrt(x+exp(x)))-1)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			requireProvedElementaryOnCurve(t, tc.expr(t))
		})
	}
}

// Non-elementary controls. Each integrand has a simple pole at a value of the monomial (theta = 1 or
// theta = 2) where the tower's radicals are regular and nonzero, so its residues there are algebraic
// functions of x and not constants; by Bronstein 1990, Prop. 2.9 (p.138) the integral is not
// elementary. The verdict needs the curve F certified irreducible, which the mixed case does before
// it uses the criterion. The first two are the bead's controls.
func TestNestedRadicalTowerNonElementaryControls(t *testing.T) {
	for _, integrand := range []string{
		"1/((log(x)-1)*sqrt(x+sqrt(x+log(x))))",
		"1/((exp(x)-1)*sqrt(x+sqrt(x+exp(x))))",
		"1/((log(x)-2)*sqrt(x+sqrt(x+log(x))))",
		"x/((exp(x)-1)*sqrt(x+sqrt(x+exp(x))))",
		"1/((log(x)-1)*(x+sqrt(x+log(x)))^(1/3))",
	} {
		t.Run(integrand, func(t *testing.T) {
			requireProvedNonElementary(t, integrand)
		})
	}
}

// The curve's certificate is an identity in the tower. It is a statement about the integrand only
// when the tower was read from the input with identifications that are exact on principal branches
// (nested_tower_branch_reading.go). With a = sqrt(x+log(x)) - 1/100 the integrand below is
//
//	D(x*(a^2)^(1/3)) * ((a^2)^(1/3)*a^(1/3)/a),
//
// whose last factor is 1 in a tower that reads (a^2)^(1/3) as a^(2/3), and a cube root of unity
// where the unwinding number of 2*ln(a) is not 0 (Corless and Jeffrey 1996, Theorem 5(c), p.31).
// Before the reading gate the stage returned cbrt(a^2)*x as verified; at x = 0.3+0.001i its
// derivative is the integrand times exp(2*pi*i/3). Whatever the other routes make of the input, it
// must not carry the curve's certificate.
func TestNestedRadicalTowerCurveCertificateNeedsExactReading(t *testing.T) {
	const a = "(sqrt(x+log(x))-1/100)"
	const root = "((" + a + "^2)^(1/3))"
	for _, tc := range []struct{ name, tail string }{
		{"the root of the base beside a root of its square", root + "*" + a + "^(1/3)/" + a},
		{"the 2/3 power beside a root of the square", root + "/" + a + "^(2/3)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			integrand := "(" + root + " + x*(2/3)*" + a + "*((1+1/x)/(2*sqrt(x+log(x))))/" + root + "^2) * (" + tc.tail + ")"
			outcome, err := polynomial.IntegrateExpr(integrand, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q): %v", integrand, err)
			}
			if v := outcome.Certificate.Verification; v != nil && strings.Contains(v.Details, nestedTowerCurveCertificate) {
				t.Fatalf("the curve's certificate was given to a reading that is not exact on principal branches\nintegrand: %s\nanswer: %s", integrand, outcome.Formatted)
			}
			if outcome.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("a decline was reported as a proof\nintegrand: %s\nreason: %s", integrand, outcome.Certificate.Reason)
			}
		})
	}
	// The same primitive written with the powers of a themselves is read exactly, and is decided.
	requireVerifiedElementary(t, a+"^(2/3) + x*(2/3)*((1+1/x)/(2*sqrt(x+log(x))))/"+a+"^(1/3)")
}

// A constant symbol in the integrand keeps the mixed case off the curve (CLAUDE.md §7 override,
// nestedTowerConstantSymbols). These two were verified before the stage existed, in about 2 s, and
// with the stage ahead of the existing call they ran past a 60 s limit undecided. S is
// sqrt(x+sqrt(x+log(x))) and the integrand is D(S)/((S-2c)(S-c)).
func TestNestedRadicalTowerConstantSymbolsAreDecidedAsBefore(t *testing.T) {
	const s = "sqrt(x+sqrt(x+log(x)))"
	const ds = "((1+(1+1/x)/(2*sqrt(x+log(x))))/(2*" + s + "))"
	for _, c := range []string{"a", "log(2)"} {
		t.Run(c, func(t *testing.T) {
			requireVerifiedElementary(t, ds+"/(("+s+"-2*"+c+")*("+s+"-"+c+"))")
		})
	}
}

// Three nested square roots give a curve of degree 8, which stays behind the wrapper's compositum hang
// guard (CLAUDE.md §7 override, nestedTowerMaxDegreeAheadOfHangGuard): the mixed case does not run on
// it. Whatever the other routes make of the integrand, a tower the stage did not look at is never
// reported non-elementary.
func TestNestedRadicalTowerTripleNestingIsNeverADeclineTurnedVerdict(t *testing.T) {
	for _, tc := range []nestedTowerCase{
		{name: "bare triple nesting", integrand: "sqrt(x+sqrt(x+sqrt(x+log(x))))"},
		{name: "log quotient on a triple nesting",
			primitive: "log((sqrt(x+sqrt(x+sqrt(x+log(x))))-x)/(sqrt(x+sqrt(x+sqrt(x+log(x))))+x))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			integrand := tc.expr(t)
			outcome, err := polynomial.IntegrateExpr(integrand, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q): %v", integrand, err)
			}
			if outcome.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("a decline was reported as a proof\nintegrand: %s\nreason: %s", integrand, outcome.Certificate.Reason)
			}
		})
	}
}
