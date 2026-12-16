package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-ukqrq. RUBI 1.2.2.3 lines 149-151, 156, 157, 165, 166 and 1.2.2.5 printed the core's proof
// "Non-elementary integral" where their sibling (d+e*x^2)/sqrt(a+c*x^4) printed a certified 2F1 answer: the
// binomial power product route read the sibling term by term, but not an integer power of a sum, and not the
// image of the parameter-radical reparametrization.

func ukqrqParse(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return e
}

// The expansion is the multinomial theorem, so the expanded expression minus the original is the zero polynomial.
func TestBppfExpandIntegerPowersIsExactUkqrq(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
		terms  int // additive terms after distribution
	}{
		{"(d+e*x^2)^2", []string{"d", "e"}, 3},
		{"(d+e*x^2)^4", []string{"d", "e"}, 5},
		{"(d-e*x^2)^3", []string{"d", "e"}, 4},
		{"(d+e*x^2+f*x^4)^2", []string{"d", "e", "f"}, 6},
		{"(A+B*x^2)*(d+e*x^2)^3", []string{"A", "B", "d", "e"}, 8},
		{"((1+x)^2+x^3)^2", nil, 10},
		{"x^2*(1+2*x^2)^3", nil, 4},
		// Signs, a quotient base and a product base, as sfbpDistribute hands them over.
		{"(a-x)^3", []string{"a"}, 4},
		{"-(1+x)^2", nil, 3},
		{"((1+x)/c)^2", []string{"c"}, 3},
		{"((1+x)*(2+x))^2", nil, 10},
		// The largest expansions under the term cap bppfMaxTerms = 24: C(23+1, 1) = 24 and C(5+2, 2) = 21.
		{"(1+x)^23", nil, 24},
		{"(1+x+x^2)^5", nil, 21},
	} {
		parsed := ukqrqParse(t, tc.expr)
		expanded, changed := bppfExpandIntegerPowers(parsed, "x")
		if !changed {
			t.Errorf("%s: not expanded", tc.expr)
			continue
		}
		if got := len(sfbpDistribute(expanded)); got != tc.terms {
			t.Errorf("%s: %d terms after expansion, want %d (%s)", tc.expr, got, tc.terms, formatExpr(expanded))
		}
		diff, ok := itsTidy(ast.NewSub(cloneExprAST(expanded), cloneExprAST(parsed)), "x", tc.params)
		if !ok || strings.TrimSpace(diff) != "0" {
			t.Errorf("%s: expanded - original = %q (ok=%v), want 0", tc.expr, diff, ok)
		}
	}
}

// What is not an integer power >= 2 of a sum in the variable, in a numerator, stays as written.
func TestBppfExpandIntegerPowersLeavesTheRestUkqrq(t *testing.T) {
	for _, expr := range []string{
		"x^3",
		"(e*x^2)^3",
		"(a+b)^2*x",
		"(d+e*x^2)^(1/2)",
		"(d+e*x^2)^(-2)",
		"(d+e*x^2)^n",
		"1/(d+e*x^2)^2",
		"x/((d+e*x^2)^2*sqrt(a+c*x^4))",
		"sqrt((1+x)^2+1)",
		"(1+x)^40",
		// One past the term cap: C(24+1, 1) = 25 and C(6+2, 2) = 28 terms.
		"(1+x)^24",
		"(1+x+x^2)^6",
	} {
		parsed := ukqrqParse(t, expr)
		expanded, changed := bppfExpandIntegerPowers(parsed, "x")
		if changed || formatExpr(expanded) != formatExpr(parsed) {
			t.Errorf("%s: changed=%v to %s", expr, changed, formatExpr(expanded))
		}
	}
}

func ukqrqIntegrate(t *testing.T, integrand string, params []string) *IntegrationOutcome {
	t.Helper()
	opts := DefaultIntegrateOptions()
	opts.Params = params
	out, err := IntegrateExpr(integrand, "x", opts)
	if err != nil || out == nil {
		t.Fatalf("%s: IntegrateExpr: %v", integrand, err)
	}
	return out
}

// The reported rows and their family. Each one is proved non-elementary by the exact core; the pipeline now follows
// the proof with a certified special-function antiderivative, as it already did for the first power.
func TestBppfExpandedPowersFollowTheProofUkqrq(t *testing.T) {
	const expanded, asWritten = "binomial-power-product-f1-expanded", "binomial-power-product-f1"
	for _, tc := range []struct {
		integrand string
		params    []string
		method    string
	}{
		// RUBI 1.2.2.3 lines 149-151, 156, 157.
		{"(d+e*x^2)^4/sqrt(a+c*x^4)", []string{"a", "c", "d", "e"}, expanded},
		{"(d+e*x^2)^3/sqrt(a+c*x^4)", []string{"a", "c", "d", "e"}, expanded},
		{"(d+e*x^2)^2/sqrt(a+c*x^4)", []string{"a", "c", "d", "e"}, expanded},
		{"(d+e*x^2)^3/sqrt(a-c*x^4)", []string{"a", "c", "d", "e"}, expanded},
		{"(d+e*x^2)^2/sqrt(a-c*x^4)", []string{"a", "c", "d", "e"}, expanded},
		// RUBI 1.2.2.3 lines 165, 166: the request is the image of the parameter-radical reparametrization, read as
		// written (there is no power to expand).
		{"(sqrt(a)+x^2*sqrt(c))/sqrt(-a+c*x^4)", []string{"a", "c"}, asWritten},
		{"(1+x^2*sqrt(c/a))/sqrt(-a+c*x^4)", []string{"a", "c"}, asWritten},
		// RUBI 1.2.2.5: a second polynomial cofactor. RUBI 1.3 line 212: an odd cofactor.
		{"(A+B*x^2)*(d+e*x^2)^2/sqrt(a+c*x^4)", []string{"A", "B", "a", "c", "d", "e"}, expanded},
		{"(A+B*x^2)*(d+e*x^2)^3/sqrt(a+c*x^4)", []string{"A", "B", "a", "c", "d", "e"}, expanded},
		{"(d+e*x)^2/sqrt(a+c*x^4)", []string{"a", "c", "d", "e"}, expanded},
		// The family: a monomial cofactor, a trinomial base, and a power on the image of the reparametrization. The
		// last is read as written: on the image -a+c*x^4 = -(p^2)+q^2*x^4 has the zeros +-q/p of p+q*x^2 in t = x^2,
		// two zeros in all, so the unexpanded product is in the class (Appell F1).
		{"x^2*(d+e*x^2)^2/sqrt(a+c*x^4)", []string{"a", "c", "d", "e"}, expanded},
		{"(d+e*x^2+f*x^4)^2/sqrt(a+c*x^4)", []string{"a", "c", "d", "e", "f"}, expanded},
		{"(sqrt(a)+x^2*sqrt(c))^2/sqrt(-a+c*x^4)", []string{"a", "c"}, asWritten},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			core := DefaultIntegrateOptions()
			core.Params, core.AllowHeuristics = tc.params, false
			if proof, err := IntegrateExpr(tc.integrand, "x", core); err != nil || !outcomeProvesNonElementary(proof) {
				t.Fatalf("core-level outcome %+v (%v), want the proof that no elementary antiderivative exists", proof, err)
			}
			out := ukqrqIntegrate(t, tc.integrand, tc.params)
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("status=%q semantics=%q formatted=%.120q, want a certified special-function antiderivative", out.Status, out.Semantics, out.Formatted)
			}
			if out.Certificate == nil || out.Certificate.Method != tc.method {
				t.Fatalf("certificate=%+v, want method %s", out.Certificate, tc.method)
			}
			if !CertifiesSpecialFunctionAntiderivative(tc.integrand, out.Formatted, "x") {
				t.Fatalf("the answer is not certified against the integrand: %.200s", out.Formatted)
			}
		})
	}
}

// The request rule. A direct call has no pipeline frame on its stack and counts as the outermost request; with a
// request that is not a last-resort one, or as nested work, the pass declines a row it otherwise answers.
func TestBppfExpandedPowersRequestRuleUkqrq(t *testing.T) {
	const integrand = "(d+e*x^2)^2/sqrt(a+c*x^4)"
	opts := DefaultIntegrateOptions()
	opts.Params = []string{"a", "c", "d", "e"}
	if got := bppfLastResortRequest(nil); got != lastResortOutermost {
		t.Fatalf("a direct call is classified %d, want the outermost request", got)
	}
	if out, ok := bppfExpandedPowersFallbackOutcome(integrand, "x", nil, opts, nil, lastResortOutermost); !ok || !CertifiesSpecialFunctionAntiderivative(integrand, out.Formatted, "x") {
		t.Fatalf("the pass does not answer its own row on the outermost request: %+v", out)
	}
	if out, ok := bppfExpandedPowersFallbackOutcome(integrand, "x", nil, opts, nil, lastResortNone); ok {
		t.Errorf("answered a request that is not a last-resort one: %.120s", out.Formatted)
	}
	nested := *opts
	nested.nestedWork = true
	if out, ok := bppfExpandedPowersFallbackOutcome(integrand, "x", nil, &nested, nil, lastResortOutermost); ok {
		t.Errorf("answered nested work: %.120s", out.Formatted)
	}
	// On the outermost request the first pass has read the request as written: nothing to expand, nothing to do.
	if out, ok := bppfExpandedPowersFallbackOutcome("(d+e*x^2)/sqrt(a+c*x^4)", "x", nil, opts, nil, lastResortOutermost); ok {
		t.Errorf("answered an unexpanded outermost request: %.120s", out.Formatted)
	}
	// On the parameter-radical image the first pass did not run, so the request is read as written too.
	if _, ok := bppfExpandedPowersFallbackOutcome("(d+e*x^2)/sqrt(a+c*x^4)", "x", nil, opts, nil, lastResortParameterRadicalImage); !ok {
		t.Errorf("declined the as-written request on the parameter-radical image")
	}
}

// The second pass is last in the chain: it changes no row that had an answer, and it does not touch the rows the
// d3ix8 decision keeps at their verdict (their poles are not binomials of the radicand's power of x).
func TestBppfExpandedPowersControlsUkqrq(t *testing.T) {
	t.Run("elementary member stays elementary", func(t *testing.T) {
		// u = x^2 makes it rational in u and sqrt(a+c*u^2). The core's sqrt/log answer has an antiderivative
		// (its status is "unsupported" on main too: the verifier does not certify it), so no post-failure route runs.
		const integrand = "x*(d+e*x^2)^2/sqrt(a+c*x^4)"
		out := ukqrqIntegrate(t, integrand, []string{"a", "c", "d", "e"})
		if outcomeHasNoAntiderivative(out) || containsNamedSpecialFunction(out.Formatted) || !strings.Contains(out.Formatted, "log(") {
			t.Fatalf("status=%q formatted=%.160q, want the core's elementary antiderivative", out.Status, out.Formatted)
		}
	})
	t.Run("no special answer on an unproved parameter-radical image", func(t *testing.T) {
		// (a+b/x^(3/2))^(2/3) is elementary (Chebyshev). With sqrt(a) for a the request goes through the
		// parameter-radical image, where the Chebyshev pull-back does not run and the core decides nothing: without
		// a proof the pass must not read that image, whose one binomial is in its class (the engine not finding the
		// elementary answer there is Ferratica-bo1fk, not this pass's business).
		out := ukqrqIntegrate(t, "(sqrt(a)+b/x^(3/2))^(2/3)", []string{"a", "b"})
		if containsNamedSpecialFunction(out.Formatted) {
			t.Fatalf("status=%q formatted=%.160q: a special-function answer on an elementary integrand", out.Status, out.Formatted)
		}
	})
	t.Run("first power keeps the first pass", func(t *testing.T) {
		out := ukqrqIntegrate(t, "(d+e*x^2)/sqrt(a+c*x^4)", []string{"a", "c", "d", "e"})
		if out.Certificate == nil || out.Certificate.Method != "binomial-power-product-f1" {
			t.Fatalf("certificate=%+v, want the binomial power product route itself", out.Certificate)
		}
	})
	for _, integrand := range []string{"x/((x+2)*sqrt(1+x^4))", "1/((x-1)*sqrt(x^6+1))", "(x+3)^2*x/((x+2)*sqrt(1+x^4))"} {
		t.Run("verdict kept "+integrand, func(t *testing.T) {
			out := ukqrqIntegrate(t, integrand, nil)
			if !outcomeProvesNonElementary(out) || out.Formatted != "Non-elementary integral" {
				t.Fatalf("status=%q semantics=%q formatted=%.120q, want the core's proof", out.Status, out.Semantics, out.Formatted)
			}
		})
	}
}
