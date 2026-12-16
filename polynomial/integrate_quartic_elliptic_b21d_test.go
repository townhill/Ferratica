package polynomial

import (
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// b21dCase is an integrand with its parameters.
type b21dCase struct {
	expr   string
	params []string
}

func b21dIntegrate(t *testing.T, c b21dCase) string {
	t.Helper()
	res, err := IntegrateStringWithParams(c.expr, "x", c.params)
	if err != nil {
		t.Fatalf("%q: %v", c.expr, err)
	}
	if !verifyHypergeometricAnswerByComplexAD(c.expr, res, "x").Certifies() {
		t.Fatalf("%q: not certified: %.300s", c.expr, res)
	}
	return res
}

// b21dRoute is the signature of the post-failure routes under test.
type b21dRoute func(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool)

// b21dRouteAnswer calls one post-failure route directly (as the cubic route's own tests do). These routes run only
// AFTER the exact core, so a unit test of the route must not wait for the core. When this was written the core
// could run for hours on these parametric rows; at 4a8002acb 1/((d+e*x)^2*sqrt(a+b*x^2+c*x^4)) took 20 s and
// (f+g*x)/((d+e*x)*sqrt(a+b*x^2+c*x^4)) minutes, which Ferratica-itcno cut to about 1 s. The pipeline order
// is the RUBI suites' to measure. The answer is certified here against the ORIGINAL integrand, as in b21dIntegrate.
func b21dRouteAnswer(t *testing.T, c b21dCase, route b21dRoute) string {
	t.Helper()
	out, ok := route(c.expr, "x", nil, &IntegrateOptions{Params: c.params, AllowHeuristics: true}, nil)
	if !ok || out == nil || out.Status != IntegrationStatusSuccess {
		t.Fatalf("%q: the route declined", c.expr)
	}
	if !verifyHypergeometricAnswerByComplexAD(c.expr, out.Formatted, "x").Certifies() {
		t.Fatalf("%q: not certified: %.300s", c.expr, out.Formatted)
	}
	return out.Formatted
}

// TestQuarticEvenReparamBiquadratic: a+b*x^2+c*x^4 radicands with even rational parts, and the same with parameters
// named e, A, B (the pipeline aliases e).
func TestQuarticEvenReparamBiquadratic(t *testing.T) {
	for _, c := range []b21dCase{
		{"1/((d+e*x^2)^2*sqrt(a+b*x^2+c*x^4))", []string{"a", "b", "c", "d", "e"}},
		{"(A+B*x^2)/((d+e*x^2)*sqrt(a+b*x^2+c*x^4))", []string{"A", "B", "a", "b", "c", "d", "e"}},
		{"1/((d+e*x^2)*sqrt(a+b*x^2-c*x^4))", []string{"a", "b", "c", "d", "e"}},
		{"1/(d+e*x^2)^2/sqrt(p+q*x^2+r*x^4)", []string{"p", "q", "r", "d", "e"}},
	} {
		b21dRouteAnswer(t, c, quarticEvenReparamFallbackOutcome)
	}
}

// TestQuarticEvenReparamOddPart: a linear pole splits into an even part (elliptic) and an odd part (elementary).
func TestQuarticEvenReparamOddPart(t *testing.T) {
	for _, c := range []b21dCase{
		{"1/((d+e*x)^2*sqrt(a+b*x^2+c*x^4))", []string{"a", "b", "c", "d", "e"}},
		{"(f+g*x)/((d+e*x)*sqrt(a+b*x^2+c*x^4))", []string{"a", "b", "c", "d", "e", "f", "g"}},
	} {
		b21dRouteAnswer(t, c, quarticEvenReparamFallbackOutcome)
	}
}

// TestQuarticEvenReparamShifted: a quartic whose depressed form is biquadratic (x = 1 + y).
func TestQuarticEvenReparamShifted(t *testing.T) {
	for _, c := range []b21dCase{
		{"(sqrt(a)+x^2*sqrt(c))/sqrt(-a+c*x^4)", []string{"a", "c"}}, // binomial radicand
		{"x*(a+8*x-8*x^2+4*x^3-x^4)^(1/2)", []string{"a"}},
		{"1/(a+8*x-8*x^2+4*x^3-x^4)^(3/2)", []string{"a"}},
		{"x^2*(a+8*x-8*x^2+4*x^3-x^4)^(3/2)", []string{"a"}},
	} {
		b21dRouteAnswer(t, c, quarticEvenReparamFallbackOutcome)
	}
}

// TestQuarticEvenReparamRefutesTampered: the certificate must reject 11/10 of the answer.
func TestQuarticEvenReparamRefutesTampered(t *testing.T) {
	c := b21dCase{"1/((d+e*x^2)^2*sqrt(a+b*x^2+c*x^4))", []string{"a", "b", "c", "d", "e"}}
	ans := b21dRouteAnswer(t, c, quarticEvenReparamFallbackOutcome)
	if verifyHypergeometricAnswerByComplexAD(c.expr, "(11/10)*("+ans+")", "x").Certifies() {
		t.Fatal("tampered answer was certified")
	}
}

// TestQuarticEvenReparamPlanDeclines: a quartic with a linear term in the depressed form, a cubic, a perfect
// square discriminant and two different radicands are outside the class of the route.
func TestQuarticEvenReparamPlanDeclines(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt(a+x+x^4)",
		"1/sqrt(a+b*x^3+x^2)",
		"1/(sqrt(a+b*x^2+x^4)*sqrt(a+x^2))",
		"1/sqrt((x^2-a^2)^2)",
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		if _, ok := qebReadPlan(parsed, "x", []string{"a", "b"}); ok {
			t.Errorf("%q: plan accepted", expr)
		}
	}
}

// TestQuarticEvenReparamSplitsParity: the image of a mixed-parity numerator is the sum of an even and an odd part.
func TestQuarticEvenReparamSplitsParity(t *testing.T) {
	parsed, _ := parser.Parse("(f+g*x)/((d+e*x)*sqrt(a+b*x^2+c*x^4))")
	plan, ok := qebReadPlan(parsed, "x", []string{"a", "b", "c", "d", "e", "f", "g"})
	if !ok {
		t.Fatal("plan declined")
	}
	parts, ok := qebBuildParts(parsed, plan, []string{"a", "b", "c", "d", "e", "f", "g"})
	if !ok || len(parts) != 2 || parts[0].odd || !parts[1].odd {
		t.Fatalf("parts = %+v ok=%v", parts, ok)
	}
}

// TestBinomialPoleAppellAndTermwise: a+c*x^4 with a polynomial cofactor (termwise 2F1), a linear pole (geometric-sum
// rewrite to Appell F1) and a quadratic pole (partial fractions over K(sqrt(d^2-4ce))), one subtest each.
func TestBinomialPoleAppellAndTermwise(t *testing.T) {
	for _, c := range []b21dCase{
		{"(d+e*x)^3/sqrt(a+c*x^4)", []string{"a", "c", "d", "e"}},
		{"(p+q*x)^2/(r+s*x^4)^(3/2)", []string{"p", "q", "r", "s"}},
		{"1/((d+e*x)*(a+c*x^4)^(3/2))", []string{"a", "c", "d", "e"}},
		{"1/((c+d*x+e*x^2)*sqrt(a+b*x^4))", []string{"a", "b", "c", "d", "e"}}, // about 35 s: BL_SLOW_TESTS=1
	} {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			if strings.Contains(c.expr, "e*x^2") && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("slow (about 35 s); set BL_SLOW_TESTS=1")
			}
			if c.expr == "(d+e*x)^3/sqrt(a+c*x^4)" {
				// The exact core proves this one non-elementary, and since the user decision of 2026-11-25
				// (Ferratica-d3ix8) the even-quartic route declines after a proof. From 2026-11-25 to
				// 2026-11-28 the pipeline therefore printed the verdict; since Ferratica-ukqrq (user decision
				// 2026-11-28: update this pin) the binomial power product route's second pass follows the proof with
				// a certified 2F1 answer, as its first pass always did for (d+e*x)/sqrt(a+c*x^4). The even-quartic
				// route still declines after the proof, and its own answer is still checked by calling it with none.
				opts := DefaultIntegrateOptions()
				opts.Params = c.params
				core := DefaultIntegrateOptions()
				core.Params, core.AllowHeuristics = c.params, false
				proof, err := IntegrateExpr(c.expr, "x", core)
				if err != nil || !outcomeProvesNonElementary(proof) {
					t.Fatalf("%q: core-level outcome %+v (%v), want the proof", c.expr, proof, err)
				}
				if out, ok := quarticEvenReparamFallbackOutcome(c.expr, "x", proof, opts, nil); ok {
					t.Errorf("%q: the even-quartic route answered after the proof: %.120s", c.expr, out.Formatted)
				}
				out, err := IntegrateExpr(c.expr, "x", opts)
				if err != nil || out == nil || out.Certificate == nil || out.Certificate.Method != "binomial-power-product-f1-expanded" ||
					!CertifiesSpecialFunctionAntiderivative(c.expr, out.Formatted, "x") {
					t.Errorf("%q: %+v (%v), want the certified answer of the binomial power product route's second pass", c.expr, out, err)
				}
				b21dRouteAnswer(t, c, quarticEvenReparamFallbackOutcome)
				return
			}
			res := b21dIntegrate(t, c)
			if strings.Contains(res, "Non-elementary") {
				t.Errorf("%q: %s", c.expr, res)
			}
		})
	}
}

// TestBinomialPoleRefutesTampered covers the Appell F1 answer of a linear pole.
func TestBinomialPoleRefutesTampered(t *testing.T) {
	c := b21dCase{"1/((d+e*x)*(a+c*x^4)^(3/2))", []string{"a", "c", "d", "e"}}
	ans := b21dIntegrate(t, c)
	if verifyHypergeometricAnswerByComplexAD(c.expr, "(11/10)*("+ans+")", "x").Certifies() {
		t.Fatal("tampered answer was certified")
	}
}

// TestQuadradSplitNumericEvenQuartic: a numeric even quartic with rational roots in x^2, as quadratic radicals.
func TestQuadradSplitNumericEvenQuartic(t *testing.T) {
	c := b21dCase{"1/((7+5*x^2)^3*(2+3*x^2+x^4)^(3/2))", nil}
	res := b21dIntegrate(t, c)
	if !qebHasLegendre(res) {
		t.Fatalf("no Legendre integral in %.200s", res)
	}
	if verifyHypergeometricAnswerByComplexAD(c.expr, "(11/10)*("+res+")", "x").Certifies() {
		t.Fatal("tampered answer was certified")
	}
}

// TestQuadradSplitDeclines: irrational roots in x^2, a repeated root and a zero root are outside the split.
func TestQuadradSplitDeclines(t *testing.T) {
	for _, expr := range []string{"1/sqrt(1+x^2+x^4)", "1/sqrt((x^2-1)^2*(x^2+3))", "1/sqrt(x^2*(x^2+1)*(x^2+2))", "1/sqrt(1+x^4)"} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		if _, ok := qsReadBases(parsed, "x", nil); ok {
			t.Errorf("%q: split accepted", expr)
		}
	}
}

// TestCubicParamElliptic: a cubic radicand with parameters (a linear power beside a quadratic radical) is answered
// with a Legendre integral by the post-failure cubic route, after the exact core declines.
func TestCubicParamElliptic(t *testing.T) {
	for _, c := range []b21dCase{
		{"1/((d+e*x)*(f+g*x)^(5/2)*sqrt(a+c*x^2))", []string{"a", "c", "d", "e", "f", "g"}},
		{"1/((d+e*x)*(f+g*x)^(3/2)*sqrt(a+b*x+c*x^2))", []string{"a", "b", "c", "d", "e", "f", "g"}},
		{"(A+B*x)/((e*x)^(7/2)*(a+c*x^2)^(5/2))", []string{"A", "B", "a", "c", "e"}},
	} {
		res := b21dRouteAnswer(t, c, cubicEllipticFallbackOutcome)
		if !qebHasLegendre(res) {
			t.Errorf("%q: no Legendre integral in %.200s", c.expr, res)
		}
	}
}
