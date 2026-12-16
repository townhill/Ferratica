package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-ukqrq, the shift step. RUBI 1.3 lines 787, 792 and 1001 have a radicand that is a trinomial or
// a binomial in a shifted variable, written out as a polynomial; the routes that read such a radicand need it
// written in the shifted variable (integrate_depressed_radicand.go).

// depressedForTest returns the shift and the exponents of the nonzero coefficients of the depressed radicand.
func depressedForTest(t *testing.T, cx *ekCtx, radicand string) (shift string, exponents []int, ok bool) {
	t.Helper()
	d, ok := depressRadicand(cx, ukqrqParse(t, radicand), "x")
	if !ok {
		return "", nil, false
	}
	shiftAST, err := ekToAST(d.shift)
	if err != nil {
		t.Fatalf("%s: shift to AST: %v", radicand, err)
	}
	for i, c := range d.q.trim() {
		if !c.IsZero() {
			exponents = append(exponents, i)
		}
	}
	// P(x) = Q(x + h), checked by composing back: an identity of polynomials over Q(parameters).
	w, err := qeToEkw(cx, ukqrqParse(t, radicand), "x")
	if err != nil {
		t.Fatalf("%s: %v", radicand, err)
	}
	back := ekpCompose(cx, d.q, ekPoly{d.shift, ekConst(1)})
	if diff := ekpSub(cx, back, w.num).trim(); len(diff) != 0 {
		t.Errorf("%s: Q(x + h) differs from the radicand", radicand)
	}
	return strings.ReplaceAll(formatExpr(shiftAST), " ", ""), exponents, true
}

func TestDepressRadicandFindsTheShiftUkqrq(t *testing.T) {
	for _, tc := range []struct {
		radicand  string
		shift     string
		exponents []int
	}{
		// RUBI 1.3 lines 787, 792: (a+3) - 2*(x-1)^2 - (x-1)^4.
		{"a+8*x-8*x^2+4*x^3-x^4", "-1", []int{0, 2, 4}},
		// RUBI 1.3 line 1001: a + b*d^4*(x+c/d)^4.
		{"a+b*c^4+4*b*c^3*d*x+6*b*c^2*d^2*x^2+4*b*c*d^3*x^3+b*d^4*x^4", "c/d", []int{0, 4}},
		// The family: a cubic, a sextic trinomial, a quartic written in a linear atom, a numeric quartic.
		{"a+1+3*x+3*x^2+x^3", "1", []int{0, 3}},
		{"(x+2)^6+3*(x+2)^3+5", "2", []int{0, 3, 6}},
		{"a+b*(c+d*x)^4", "c/d", []int{0, 4}},
		{"5+8*x-8*x^2+4*x^3-x^4", "-1", []int{0, 2, 4}},
	} {
		shift, exponents, ok := depressedForTest(t, &ekCtx{limit: depressedRadicandWorkLimit}, tc.radicand)
		if !ok {
			t.Errorf("%s: not depressed", tc.radicand)
			continue
		}
		if shift != tc.shift {
			t.Errorf("%s: shift %s, want %s", tc.radicand, shift, tc.shift)
		}
		if len(exponents) != len(tc.exponents) {
			t.Errorf("%s: exponents %v, want %v", tc.radicand, exponents, tc.exponents)
			continue
		}
		for i := range exponents {
			if exponents[i] != tc.exponents[i] {
				t.Errorf("%s: exponents %v, want %v", tc.radicand, exponents, tc.exponents)
				break
			}
		}
	}
}

// Not this route's shape: no shift needed, a quadratic, a depressed form with other terms, a pure power, a
// rational function.
func TestDepressRadicandDeclinesUkqrq(t *testing.T) {
	for _, radicand := range []string{
		"a+c*x^4",
		"a+b*x^2+c*x^4",
		"a+b*x+c*x^2",
		"1+x+x^4",
		"x^4+4*x^3+1",
		"(x+1)^4",
		"x^4+4*x^3+6*x^2+5*x+a",
		"(x^4+4*x^3+1)/(x+2)",
		"x^6+6*x^5+a",
	} {
		if shift, exponents, ok := depressedForTest(t, &ekCtx{limit: depressedRadicandWorkLimit}, radicand); ok {
			t.Errorf("%s: depressed with shift %s, exponents %v", radicand, shift, exponents)
		}
	}
}

// The work of finding the shift is far below the limit (CLAUDE.md section 7 override: at least 4x headroom).
func TestDepressedRadicandWorkHeadroomUkqrq(t *testing.T) {
	for _, radicand := range []string{
		"a+8*x-8*x^2+4*x^3-x^4",
		"a+b*c^4+4*b*c^3*d*x+6*b*c^2*d^2*x^2+4*b*c*d^3*x^3+b*d^4*x^4",
		"(x+2)^6+3*(x+2)^3+5",
	} {
		cx := &ekCtx{limit: depressedRadicandWorkLimit}
		if _, _, ok := depressedForTest(t, cx, radicand); !ok {
			t.Errorf("%s: not depressed", radicand)
		}
		if cx.work*4 > depressedRadicandWorkLimit {
			t.Errorf("%s: work %d leaves less than 4x headroom under %d", radicand, cx.work, depressedRadicandWorkLimit)
		}
	}
}

// The rows and their family: proved non-elementary by the core (or undecided), now followed by a certified
// special-function antiderivative.
func TestDepressedRadicandFollowsTheProofUkqrq(t *testing.T) {
	const quartic1001 = "a+b*c^4+4*b*c^3*d*x+6*b*c^2*d^2*x^2+4*b*c*d^3*x^3+b*d^4*x^4"
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		// RUBI 1.3 lines 787, 792, 1001.
		{"x/(a+8*x-8*x^2+4*x^3-x^4)^(1/2)", []string{"a"}},
		{"x^2/(a+8*x-8*x^2+4*x^3-x^4)^(1/2)", []string{"a"}},
		{"x/sqrt(" + quartic1001 + ")", []string{"a", "b", "c", "d"}},
		// The family: another cofactor power, a numeric radicand, a cube root, a cubic radicand, and the shifted
		// binomial written in its linear atom (declined by every route on main for the cofactor x^2).
		{"x^2/sqrt(" + quartic1001 + ")", []string{"a", "b", "c", "d"}},
		{"x/sqrt(5+8*x-8*x^2+4*x^3-x^4)", nil},
		{"x/(a+8*x-8*x^2+4*x^3-x^4)^(1/3)", []string{"a"}},
		{"x/sqrt(a+1+3*x+3*x^2+x^3)", []string{"a"}},
		{"x^2/sqrt(a+b*(c+d*x)^4)", []string{"a", "b", "c", "d"}},
		// A negative symbolic shift, and the parameter-radical image (proved by the core, then depressed).
		{"x^2/sqrt(a+b*(c-d*x)^4)", []string{"a", "b", "c", "d"}},
		{"x/sqrt(sqrt(a)+8*x-8*x^2+4*x^3-x^4)", []string{"a"}},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out := ukqrqIntegrate(t, tc.integrand, tc.params)
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("status=%q semantics=%q formatted=%.120q, want a certified special-function antiderivative", out.Status, out.Semantics, out.Formatted)
			}
			if out.Certificate == nil || out.Certificate.Method != "depressed-radicand-shift" {
				t.Fatalf("certificate=%+v, want the depressed-radicand route", out.Certificate)
			}
			if !CertifiesSpecialFunctionAntiderivative(tc.integrand, out.Formatted, "x") {
				t.Fatalf("the answer is not certified against the integrand: %.200s", out.Formatted)
			}
		})
	}
}

// The route is last in the chain: an elementary member of the family keeps the core's answer.
func TestDepressedRadicandKeepsElementaryAnswersUkqrq(t *testing.T) {
	// (x-1)/sqrt((a+3) - 2*(x-1)^2 - (x-1)^4): w = (x-1)^2 makes it 1/(2*sqrt(quadratic in w)).
	const integrand = "(x-1)/(a+8*x-8*x^2+4*x^3-x^4)^(1/2)"
	out := ukqrqIntegrate(t, integrand, []string{"a"})
	if outcomeHasNoAntiderivative(out) || containsNamedSpecialFunction(out.Formatted) {
		t.Fatalf("status=%q formatted=%.160q, want the core's elementary antiderivative", out.Status, out.Formatted)
	}
}

// The plan: how the shift is written, what happens beside other radicals, and the work limit.
func TestDepressedRadicandPlanUkqrq(t *testing.T) {
	plan := func(expr string, limit int64) (*depressedPlan, bool) {
		return depressedPlanWithinLimit(ukqrqParse(t, expr), "x", limit)
	}
	for _, tc := range []struct{ expr, back, image string }{
		// h = -1 and h = -c/d are written as subtractions, h = c/d as an addition.
		{"x/sqrt(a+8*x-8*x^2+4*x^3-x^4)", "x-1", "(x+1)/sqrt(a+3+(-2)*x^2+(-1)*x^4)"},
		{"x/sqrt(a+b*(c-d*x)^4)", "x-c/d", "(x+c/d)/sqrt(a+d^4*b*x^4)"},
		{"x/sqrt(a+b*(c+d*x)^4)", "x+c/d", "(x-c/d)/sqrt(a+d^4*b*x^4)"},
		// A radical that is not depressed stays, with the variable replaced in it.
		{"sqrt(x)/sqrt(a+b*(c+d*x)^4)", "x+c/d", "sqrt(x-c/d)/sqrt(a+d^4*b*x^4)"},
		// The same radicand twice is read once and replaced twice.
		{"1/(sqrt(a+(x+1)^4)*(a+(x+1)^4)^(1/3))", "x+1", "1/(sqrt(a+x^4)*(a+x^4)^(1/3))"},
	} {
		p, ok := plan(tc.expr, depressedRadicandWorkLimit)
		if !ok {
			t.Errorf("%s: no plan", tc.expr)
			continue
		}
		squeeze := func(s string) string { return strings.ReplaceAll(s, " ", "") }
		if got := squeeze(sfbpKey(p.back)); got != tc.back {
			t.Errorf("%s: back %s, want %s", tc.expr, got, tc.back)
		}
		if got := squeeze(sfbpKey(p.image)); got != tc.image {
			t.Errorf("%s: image %s, want %s", tc.expr, got, tc.image)
		}
	}
	// Two radicands with different shifts have no common change of variable.
	if p, ok := plan("1/(sqrt(a+(x+1)^4)*sqrt(b+(x+2)^4))", depressedRadicandWorkLimit); ok {
		t.Errorf("planned two different shifts: %s", sfbpKey(p.image))
	}
	// Exhausting the meter is a decline, not a panic.
	if p, ok := plan("x/sqrt(a+b*c^4+4*b*c^3*d*x+6*b*c^2*d^2*x^2+4*b*c*d^3*x^3+b*d^4*x^4)", 10); ok {
		t.Errorf("planned under a work limit of 10: %s", sfbpKey(p.image))
	}
}

// The request rule of the route, as for the expanded-powers pass.
func TestDepressedRadicandRequestRuleUkqrq(t *testing.T) {
	const integrand = "x/(a+8*x-8*x^2+4*x^3-x^4)^(1/2)"
	opts := DefaultIntegrateOptions()
	opts.Params = []string{"a"}
	if out, ok := depressedRadicandFallbackOutcome(integrand, "x", nil, opts, nil, lastResortOutermost); !ok || !CertifiesSpecialFunctionAntiderivative(integrand, out.Formatted, "x") {
		t.Fatalf("the route does not answer its own row on the outermost request: %+v", out)
	}
	if out, ok := depressedRadicandFallbackOutcome(integrand, "x", nil, opts, nil, lastResortNone); ok {
		t.Errorf("answered a request that is not a last-resort one: %.120s", out.Formatted)
	}
	nested := *opts
	nested.nestedWork = true
	if out, ok := depressedRadicandFallbackOutcome(integrand, "x", nil, &nested, nil, lastResortOutermost); ok {
		t.Errorf("answered nested work: %.120s", out.Formatted)
	}
}
