package polynomial

import (
	"fmt"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// The odd part of the nested biquadratic split (Ferratica-nc177) is integrated term by term over a genus-0
// curve. The undivided integral did not finish on the first two requests, which the pipeline had declined at once
// before the route existed.
var nrbOddPartCases = []struct {
	b09Case
	answered bool
}{
	{b09Case{"sqrt(b*x^2+sqrt(a+b^2*x^4))^11/(c+d*x)^3", "a,b,c,d"}, true},
	{b09Case{"sqrt(b*x^2+sqrt(a+b^2*x^4))/((c+d*x)*(e1+f*x)*(g+h*x))", "a,b,c,d,e1,f,g,h"}, true},
	{b09Case{"sqrt(b*x^2+sqrt(a+b^2*x^4))^3/((c+d*x)*(e1+f*x)*(g+h*x)*(k+l*x))", "a,b,c,d,e1,f,g,h,k,l"}, true},
	{b09Case{"sqrt(1-x^2+sqrt(x^4-2*x^2+5))/((c+d*x)*(e1+f*x)*(g+h*x))", "c,d,e1,f,g,h"}, true},
	{b09Case{"1/((c+d*x)^3*sqrt(b*x^2+sqrt(a+b^2*x^4)))", "a,b,c,d"}, true},
	// Genus 1: a term may be non-elementary where the sum is not, and nrbWholeMaxPoleFactors declines three poles.
	{b09Case{"sqrt(x^3+sqrt(a+x^6))/((c+d*x)*(e1+f*x)*(g+h*x))", "a,c,d,e1,f,g,h"}, false},
}

func init() {
	for i, tc := range nrbOddPartCases {
		BLRegisterSubprocCase(fmt.Sprintf("nested-radical-odd-part-nc177-%d", i), func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", tc.options())
			if err != nil {
				t.Fatal(err)
			}
			if tc.answered {
				b09CheckAnswer(t, tc.b09Case, out, nestedBiquadraticMethod)
			} else if !outcomeHasNoAntiderivative(out) || outcomeProvesNonElementary(out) {
				t.Fatalf("%s: want an undecided request, got status %s, %s", tc.integrand, out.Status, out.Formatted)
			}
		})
	}
}

func TestNestedBiquadraticOddPartTerminates(t *testing.T) {
	for i, tc := range nrbOddPartCases {
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, fmt.Sprintf("nested-radical-odd-part-nc177-%d", i), loadbudget.Scale(60*time.Second))
		})
	}
}

// A genus above 0 stays whole and keeps its answers.
func TestNestedBiquadraticOddPartGenusOne(t *testing.T) {
	b09RunRoute(t, nestedBiquadraticOutcome, nestedBiquadraticMethod, []b09Case{
		{"sqrt(x^3+sqrt(1+x^6))", ""},
		{"sqrt(x^3+sqrt(1+x^6))/x^2", ""},
		{"sqrt(x^4+sqrt(1+x^8))", ""},
	})
}

// The terms add up to the cofactor, and the poles are the displayed factors.
func TestNestedBiquadraticOddTerms(t *testing.T) {
	for _, tc := range []struct {
		integrand    string
		poles, terms int
	}{
		{"r/((c+d*x)*(e1+f*x)*(g+h*x))", 3, 3},
		{"x^5*r/((c+d*x)^2*(e1+f*x^2))", 2, 6},
		{"x^3*r/(c^2-x^2)^2", 1, 2}, // x^3 = -x*(c^2-x^2) + c^2*x
		{"r/(c*x+d*x^2)", 1, 1},
		{"r*(1+x)", 0, 0},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			e, ok := sfbpParse(tc.integrand)
			r, okR := sfbpParse("sqrt(b*x^2+sqrt(a+b^2*x^4))")
			if !ok || !okR {
				t.Fatal("parse")
			}
			e = substituteSymbolAST(e, "r", r)
			n, ok := nrbMatch(e, "x")
			if !ok {
				t.Fatal("the shape is not matched")
			}
			elem, ok := n.read(e)
			if !ok {
				t.Fatal("not read")
			}
			odd, ok := n.oddPart(elem.b)
			if !ok || !n.genusZero(odd.radicand) {
				t.Fatalf("odd part %+v", odd)
			}
			var poles nrbPoles
			if den := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(odd.cofactor.Den, "x")); den.Degree() > 0 {
				if poles, ok = nrbCoprimeFactors(den, nrbDisplayedFactors(e, "x")); !ok {
					t.Fatalf("the denominator %v is not factored", den)
				}
			}
			if len(poles.factors) != tc.poles {
				t.Fatalf("%d pole factors %v, want %d", len(poles.factors), poles.factors, tc.poles)
			}
			terms, split := n.oddTerms(odd, poles)
			if len(terms) != tc.terms || split != (tc.terms > 1) {
				t.Fatalf("%d terms (split %v), want %d", len(terms), split, tc.terms)
			}
			if len(terms) == 0 {
				return
			}
			sum := NewRationalZero()
			x := NewRationalFunc(NewPolyVar("x"), polyOne)
			for _, term := range terms {
				v := term.coeff
				for range term.power {
					v = v.Mul(x)
				}
				if term.factor != nil {
					factor, _ := pwcRationalFunc(mustParseExpr(t, term.factor.String()))
					for range term.order {
						v = v.Div(factor)
					}
				}
				sum = sum.Add(v).Simplify()
			}
			if !sum.Sub(odd.cofactor).Simplify().IsZero() {
				t.Fatalf("the terms add up to %v, the cofactor is %v", sum, odd.cofactor)
			}
		})
	}
}

// The inverse of an element with one component is reduced: the norm of D alone would leave D/D^2.
func TestNestedBiquadraticInverseIsReduced(t *testing.T) {
	const d = "((c+d*x)*(e1+f*x)*(g+h*x))"
	for _, src := range []string{"1/" + d, "r/" + d, "1/(" + d + "*r)", "1/(" + d + "*s)", "1/(" + d + "*s*r)"} {
		e, ok := sfbpParse(src)
		r, okR := sfbpParse("sqrt(b*x^2+sqrt(a+b^2*x^4))")
		s, okS := sfbpParse("sqrt(a+b^2*x^4)")
		if !ok || !okR || !okS {
			t.Fatal("parse")
		}
		n, ok := nrbMatch(r, "x")
		if !ok {
			t.Fatal("the shape is not matched")
		}
		elem, ok := n.read(substituteSymbolAST(substituteSymbolAST(e, "r", r), "s", s))
		if !ok {
			t.Fatalf("%s is not read", src)
		}
		for name, v := range map[string]*RationalFunc{"a0": elem.a.a, "a1": elem.a.b, "b0": elem.b.a, "b1": elem.b.b} {
			if v.IsZero() {
				continue
			}
			// D to the first power, beside at most the norm t^2 of degree 4.
			if deg := convertPolyMVToPolyOverField(v.Den, "x").Degree(); deg > 3+4 {
				t.Errorf("%s: %s has a denominator of degree %d in x: %v", src, name, deg, v)
			}
		}
	}
}

// The inner requests of the two routes that integrate an image keep the ABSOLUTE deadline of the request.
func TestBatch09InnerRequestsKeepTheDeadline(t *testing.T) {
	saved := innerIntegrateExprFn
	defer func() { innerIntegrateExprFn = saved }()
	for _, tc := range []struct {
		b09Case
		route b09Route
	}{
		{b09Case{"sqrt(b*x^2+sqrt(a+b^2*x^4))/(c+d*x)^2", "a,b,c,d"}, nestedBiquadraticOutcome},
		{b09Case{"((d+e1*x)^n)^m*exp(x)", "d,e1,m,n"}, powerUnitTransportOutcome},
	} {
		for _, limit := range []time.Duration{0, time.Hour} {
			opts := tc.options()
			opts.TimeLimit = limit
			opts.resolveIntegrationDeadline()
			calls := 0
			innerIntegrateExprFn = func(e, v string, inner *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
				calls++
				if inner.deadlineNano != opts.deadlineNano || (limit != 0) != (inner.deadlineNano != 0) {
					t.Errorf("%s, limit %v: the inner request has the deadline %d, the request %d", tc.integrand, limit, inner.deadlineNano, opts.deadlineNano)
				}
				return saved(e, v, inner, tracers...)
			}
			tc.route(tc.integrand, "x", nil, opts, nil, lastResortOutermost)
			if calls == 0 {
				t.Errorf("%s, limit %v: no inner request", tc.integrand, limit)
			}
		}
		expired := tc.options()
		expired.deadlineNano = 1
		if out, ok := tc.route(tc.integrand, "x", nil, expired, nil, lastResortOutermost); ok {
			t.Errorf("%s: answered after the deadline: %s", tc.integrand, out.Formatted)
		}
	}
}

// TestPowerUnitImageStopsAtTheDeadline: the polynomial-exponential fallback of powerUnitImageOutcome is a stage of the
// same request. It answered x^2*(1+x)^m*exp(x) after the request's deadline had passed.
func TestPowerUnitImageStopsAtTheDeadline(t *testing.T) {
	const image = "x^2*(1+x)^m*exp(x)"
	params := []string{"m"}
	opts := &IntegrateOptions{Params: params, AllowHeuristics: true}
	if out, ok := powerUnitImageOutcome(image, "x", params, opts); !ok || out == nil {
		t.Fatalf("%s: no answer without a deadline", image)
	}
	if out, ok := powerUnitImageOutcome(image, "x", params, nil); !ok || out == nil {
		t.Errorf("%s: no answer without a parent request", image)
	}
	expired := *opts
	expired.deadlineNano = 1
	if out, ok := powerUnitImageOutcome(image, "x", params, &expired); ok {
		t.Errorf("%s: answered after the deadline: %s", image, out.Formatted)
	}
}
