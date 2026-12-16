package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-e852d: the nested branch of integrateByLinearRadicalReparametrization pulls a
// purely algebraic integrand back to K(u), u = L^(1/n), and pushes the image antiderivative forward.
// When the image answer is a special function (the Hypergeometric2F1 of a non-elementary Chebyshev
// binomial), the branch labelled it Success / proved_elementary. It must ship as a certified special
// function instead, the way the other special-function routes label theirs, or decline.
//
// Every case is a differential binomial x^m (A + B x^n)^p (up to an affine shift), so Chebyshev's
// theorem decides elementarity: elementary iff p, (m+1)/n or (m+1)/n + p is an integer (Boyadzhiev,
// Special Techniques for Solving Integrals §1.4 p.13).

type e852dCase struct {
	expr    string
	params  []string
	m, n, p string // the binomial's exponents, for Chebyshev's criterion
}

var e852dAB = []string{"a", "b"}

// e852dSpecialCases are non-elementary by Chebyshev; the nested route answers each with a 2F1.
var e852dSpecialCases = []e852dCase{
	{"(a+b/x^(3/2))^(4/3)", e852dAB, "0", "-3/2", "4/3"}, // the report
	{"(a+b/x^(3/2))^(1/2)", e852dAB, "0", "-3/2", "1/2"},
	{"(a+b/x^(3/2))^(1/3)", e852dAB, "0", "-3/2", "1/3"},
	{"(a+b*x^(3/2))^(1/4)", e852dAB, "0", "3/2", "1/4"},
	{"x*(a+b*x^(3/2))^(1/2)", e852dAB, "1", "3/2", "1/2"},
	{"(a+b*x^(5/2))^(1/3)", e852dAB, "0", "5/2", "1/3"},
	// An affine innermost radicand: u = c+d*x gives (a+b*u^(3/2))^(1/2) du/d.
	{"(a+b*(c+d*x)^(3/2))^(1/2)", []string{"a", "b", "c", "d"}, "0", "3/2", "1/2"},
}

// e852dElementaryCases are elementary by Chebyshev and keep their elementary label on the same route.
var e852dElementaryCases = []e852dCase{
	{"(a+b*x^(1/3))^(1/2)/x", e852dAB, "-1", "1/3", "1/2"}, // (m+1)/n = 0
	{"(a+b*x^(2/3))^(1/2)", e852dAB, "0", "2/3", "1/2"},    // (m+1)/n + p = 2
}

// e852dChebyshevElementary is Chebyshev's criterion for x^m (A + B x^n)^p.
func e852dChebyshevElementary(t *testing.T, tc e852dCase) bool {
	t.Helper()
	rat := func(s string) *big.Rat {
		r, ok := new(big.Rat).SetString(s)
		if !ok {
			t.Fatalf("%s: bad exponent %q", tc.expr, s)
		}
		return r
	}
	m, n, p := rat(tc.m), rat(tc.n), rat(tc.p)
	s := new(big.Rat).Quo(new(big.Rat).Add(m, big.NewRat(1, 1)), n)
	return p.IsInt() || s.IsInt() || new(big.Rat).Add(s, p).IsInt()
}

// TestE852dChebyshevClassification pins that the special cases are genuinely non-elementary and the
// contrast cases genuinely elementary, so a special-function label is the only honest one for the first.
func TestE852dChebyshevClassification(t *testing.T) {
	for _, tc := range e852dSpecialCases {
		if e852dChebyshevElementary(t, tc) {
			t.Errorf("%s: Chebyshev says elementary, but it is listed as a special-function case", tc.expr)
		}
	}
	for _, tc := range e852dElementaryCases {
		if !e852dChebyshevElementary(t, tc) {
			t.Errorf("%s: Chebyshev says non-elementary, but it is listed as an elementary case", tc.expr)
		}
	}
}

// e852dComplexParamSets bind every parameter to a complex value (a radical of a symbolic parameter
// has no sign); e852dRealParamSets bind them to reals at every sign pattern of a and b, for the
// real-axis check, which reads cuts from above (verifyByComplexADAtRealAxis).
var e852dComplexParamSets = []map[string]complex128{
	{"a": complex(2.3, 0.4), "b": complex(1.7, -0.3), "c": complex(0.8, 0.3), "d": complex(1.4, -0.2)},
	{"a": complex(-1.3, 0.5), "b": complex(2.9, 0.2), "c": complex(-0.6, 0.1), "d": complex(0.9, 0.4)},
}

var e852dRealParamSets = []map[string]complex128{
	{"a": 2, "b": 3, "c": 1, "d": 2},
	{"a": 2, "b": -3, "c": 1, "d": 2},
	{"a": -2, "b": 3, "c": -1, "d": 2},
	{"a": -2, "b": -3, "c": 1, "d": -2},
}

var e852dRealXs = []complex128{0.3, 0.7, 1.9, 2.6, 5.5, -0.4, -0.7, -1.9, -3.1}

func e852dBind(params []string, set map[string]complex128) map[string]complex128 {
	bound := map[string]complex128{}
	for _, p := range params {
		bound[p] = set[p]
	}
	return bound
}

// e852dCheckAnswer checks answer against tc.expr by complex AD off the real axis (complex parameters)
// and on it (real parameters at every sign pattern), and that the checker rejects answer + x.
func e852dCheckAnswer(t *testing.T, tc e852dCase, answer string) {
	t.Helper()
	for si, set := range e852dComplexParamSets {
		bound := e852dBind(tc.params, set)
		v, err := verifyByComplexADAt(answer, tc.expr, "x", bound, nestedLinearRadicalSampleXs)
		if err != nil || v.checked < 3 || v.worst > 1e-8 {
			t.Fatalf("%s: complex parameter set %d: checked %d, worst %.3g, err %v, excluded %v\nanswer: %s",
				tc.expr, si, v.checked, v.worst, err, v.excluded, answer)
		}
		neg, err := verifyByComplexADAt("("+answer+") + x", tc.expr, "x", bound, nestedLinearRadicalSampleXs)
		if err != nil || neg.checked < 1 || neg.worst <= 1e-3 {
			t.Fatalf("%s: negative control (answer + x) not rejected: checked %d, worst %.3g, err %v", tc.expr, neg.checked, neg.worst, err)
		}
	}
	for si, set := range e852dRealParamSets {
		v, err := verifyByComplexADAtRealAxis(answer, tc.expr, "x", e852dBind(tc.params, set), e852dRealXs)
		if err != nil || v.checked < 4 || v.worst > 1e-8 {
			t.Fatalf("%s: real parameter set %d: checked %d, worst %.3g, err %v, excluded %v\nanswer: %s",
				tc.expr, si, v.checked, v.worst, err, v.excluded, answer)
		}
	}
}

func init() {
	BLRegisterSubprocCase("e852d/route-labels-special-function", func(t *testing.T) {
		for _, tc := range e852dSpecialCases {
			out, ok := integrateByLinearRadicalReparametrization(tc.expr, "x", nestedLinearRadicalRouteOpts(tc.params))
			if !ok || out == nil {
				t.Fatalf("%s: the nested route declined; it answered this case with a certified 2F1", tc.expr)
			}
			if !answerHasSpecialFunction(out.Formatted) {
				t.Fatalf("%s: expected a special-function answer for a non-elementary binomial, got %q", tc.expr, out.Formatted)
			}
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("%s: status %q semantics %q, want success / %q (answer %q)",
					tc.expr, out.Status, out.Semantics, IntegrationSemanticCertifiedSpecialFunction, out.Formatted)
			}
			if got := classifyIntegrationOutcomeSemantics(out); got != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("%s: the service would classify this outcome as %q", tc.expr, got)
			}
			c := out.Certificate
			if c == nil || c.Engine != "linear-radical-reparametrization" || c.Method != "nested-linear-radical-reparametrization" ||
				!c.Verified || !c.Verification.Certifies() {
				t.Fatalf("%s: the label needs a certificate of the shipped string: %+v", tc.expr, c)
			}
			for _, want := range []string{"NOT a proof that no elementary antiderivative exists", "complex AD", "e852d"} {
				if !strings.Contains(c.Reason, want) {
					t.Fatalf("%s: reason must contain %q: %s", tc.expr, want, c.Reason)
				}
			}
			// The elementary outcome's claim (an antiderivative of the image found in Trager's setting,
			// bead 4lhz4) must not be borrowed; the image certificate summary it embeds is the image's own.
			if strings.Contains(c.Reason, "the setting of Trager's thesis") || strings.Contains(c.Reason, "4lhz4") {
				t.Fatalf("%s: a special-function outcome must not cite the elementary setting: %s", tc.expr, c.Reason)
			}
			if !out.UsedHeuristics {
				t.Fatalf("%s: a special-function candidate is a heuristic route result, like appellF1FallbackOutcome", tc.expr)
			}
			e852dCheckAnswer(t, tc, out.Formatted)
		}
	})

	BLRegisterSubprocCase("e852d/route-keeps-elementary", func(t *testing.T) {
		for _, tc := range e852dElementaryCases {
			out, ok := integrateByLinearRadicalReparametrization(tc.expr, "x", nestedLinearRadicalRouteOpts(tc.params))
			if !ok || out == nil {
				t.Fatalf("%s: the nested route declined", tc.expr)
			}
			if answerHasSpecialFunction(out.Formatted) {
				t.Fatalf("%s: elementary by Chebyshev, but the route answered with a special function: %q", tc.expr, out.Formatted)
			}
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("%s: status %q semantics %q, want success / proved_elementary", tc.expr, out.Status, out.Semantics)
			}
			if c := out.Certificate; c == nil || c.Method != "nested-linear-radical-reparametrization" || !strings.Contains(c.Reason, "Trager") {
				t.Fatalf("%s: the elementary outcome keeps its method and its Trager reason: %+v", tc.expr, c)
			}
		}
	})

	// End to end, through the string API's outcome: no special-function answer under an elementary
	// label, for every case of the family.
	BLRegisterSubprocCase("e852d/end-to-end-labels", func(t *testing.T) {
		for _, tc := range append(append([]e852dCase(nil), e852dSpecialCases...), e852dElementaryCases...) {
			out, err := integrateStringOutcome(tc.expr, "x", tc.params, AlgebraicLogDisplayExplicit)
			if err != nil || out == nil {
				t.Fatalf("%s: error %v", tc.expr, err)
			}
			special := answerHasSpecialFunction(out.Formatted)
			switch out.Semantics {
			case IntegrationSemanticProvedElementary, IntegrationSemanticElementaryPendingReview:
				if special {
					t.Fatalf("%s: special-function answer %q shipped as %q", tc.expr, out.Formatted, out.Semantics)
				}
			}
			if e852dChebyshevElementary(t, tc) {
				if special || out.Semantics != IntegrationSemanticProvedElementary {
					t.Fatalf("%s: elementary case shipped %q as %q", tc.expr, out.Formatted, out.Semantics)
				}
				continue
			}
			if !special || out.Semantics != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("%s: non-elementary case shipped %q as %q, want a certified special function", tc.expr, out.Formatted, out.Semantics)
			}
		}
	})
}

func TestE852dNestedRouteLabelsSpecialFunction(t *testing.T) {
	BLRunBounded(t, "e852d/route-labels-special-function", parallelLoadTimeout(180*time.Second))
}

func TestE852dNestedRouteKeepsElementary(t *testing.T) {
	BLRunBounded(t, "e852d/route-keeps-elementary", parallelLoadTimeout(180*time.Second))
}

func TestE852dEndToEndLabels(t *testing.T) {
	BLRunBounded(t, "e852d/end-to-end-labels", parallelLoadTimeout(180*time.Second))
}

// TestE852dSpecialFunctionOutcomeNeedsCertificate: with no certificate in hand, the outcome builder
// runs the complex-AD check itself and declines an answer that fails it, so the label is never
// granted on evidence about the image alone.
func TestE852dSpecialFunctionOutcomeNeedsCertificate(t *testing.T) {
	const expr = "(a+b/x^(3/2))^(4/3)"
	const answer = "(x*a*cbrt(a + b/x^(3/2))*Hypergeometric2F1(-2/3, -4/3, 1/3, (-b)/a*x^(-3/2)))/cbrt(1 + b/a*x^(-3/2))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	info, nested, ok := collectInnermostLinearRadicals(parsed, "x")
	if !ok || !nested {
		t.Fatalf("%s: expected the nested gate to accept", expr)
	}
	sub := &IntegrationOutcome{Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticCertifiedSpecialFunction}
	if out, ok := nestedLinearRadicalSpecialFunctionOutcome(expr, "x", answer, info, "u = sqrt(x)", nil, sub); !ok ||
		out.Semantics != IntegrationSemanticCertifiedSpecialFunction || !out.Certificate.Verification.Certifies() {
		t.Fatalf("the correct 2F1 answer must be certified and labelled: ok=%v %+v", ok, out)
	}
	for _, wrong := range []string{"(" + answer + ") + x", "2*(" + answer + ")"} {
		if out, ok := nestedLinearRadicalSpecialFunctionOutcome(expr, "x", wrong, info, "u = sqrt(x)", nil, sub); ok {
			t.Fatalf("an uncertified answer %q must decline, got %+v", wrong, out)
		}
	}
}

// TestAnswerHasSpecialFunction pins the union of the two spelling lists the nested branch uses.
func TestAnswerHasSpecialFunction(t *testing.T) {
	for _, text := range []string{
		"x*Hypergeometric2F1(1/2, 1/3, 4/3, -x^3)",
		"AppellF1(1, 1/2, 1/2, 2, x, -x)",
		"erf(x)", "erfc(x)", "erfi(x)", "Ei(x)", "li(x)", "Si(x)", "Ci(x)",
		"GammaInc(1/3, x)", "IncompleteBeta(x, 1/2, 1/3)", "Li_2(x)", "EllipticF(x, 1/2)",
		"FresnelS(x)", "BesselJ(0, x)",
	} {
		if !answerHasSpecialFunction(text) {
			t.Errorf("%q: special function not detected", text)
		}
	}
	for _, text := range []string{
		"log(x) + arctan(x)", "sqrt(x)*cbrt(1 + x)", "arcsin(x) + asinh(x)", "exp(x)*sin(x)",
		"Σ_{z: z^3 - 2 = 0} z*log(x - z)",
	} {
		if answerHasSpecialFunction(text) {
			t.Errorf("%q: elementary answer reported as special", text)
		}
	}
}
