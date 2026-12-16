package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-lj7jq: a parameter in an exponent is instantiated as a prime power, and nested
// exponents multiply. The instantiated check must decline such a pair instead of expanding it.

func TestInstantiatedExpandedDegree(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want int64
	}{
		{"x", 1},
		{"7", 0},
		{"3 + 5*x", 1},
		{"(13 + 17*x)^29", 29},
		{"(11*(13 + 17*x)^29)^31", 899},
		{"log(7*(11*(13 + 17*x)^29)^31)", 899},
		{"x^101*(3 + 5*x)^59", 160},
		{"x^3/(1 + x^2)^4", 11},
		{"(1 + x)^(-7)", 7},
		{"sqrt(1 + x^2)", 2},
		{"(1 + x^2)^(5/2)", 2},
		{"2^50", 0},
		{"sin(x^4) + x^2", 4},
	} {
		e, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || e == nil {
			t.Fatalf("parse %q: %v", tc.expr, errs)
		}
		if got := instantiatedExpandedDegree(e, "x"); got != tc.want {
			t.Errorf("instantiatedExpandedDegree(%q) = %d, want %d", tc.expr, got, tc.want)
		}
	}
	// Saturation instead of overflow.
	e, _ := parser.Parse("((x^1000000000)^1000000000)^1000000000")
	if got := instantiatedExpandedDegree(e, "x"); got <= instantiatedDegreeLimit {
		t.Errorf("nested huge powers gave %d, want a saturated value above the limit", got)
	}
}

// returnsWithin runs f and fails the test when it has not returned in time (the pre-fix behaviour was
// unbounded growth of the heap, so the test must not wait for it).
func returnsWithin(t *testing.T, name string, limit time.Duration, f func()) {
	t.Helper()
	done := make(chan struct{})
	go func() {
		defer close(done)
		f()
	}()
	select {
	case <-done:
	case <-time.After(limit):
		t.Fatalf("%s did not return within %v", name, limit)
	}
}

func TestParameterInstantiationDeclinesNestedParametricExponents(t *testing.T) {
	// The pair the by-parts route handed to the check on RUBI 3 row 521, and variations of the
	// nesting. Each must come back promptly, and never as a certificate or a refutation: the check
	// did not run.
	for _, tc := range []struct{ expr, integral string }{
		{"(((a + b*1)/sqrt((g - h*x)*(g + h*x)) - (a + b*0)/sqrt((g - h*x)*(g + h*x)))*log(c*(d*(e + f*x)^p)^q))/log(c*(d*(e + f*x)^p)^q)",
			"(-b)/(2*h^2)*(-2)*h*arctan((2*sqrt(g^2 - x^2*h^2)*h)/((-2)*x*h^2))"},
		{"((d + f*x)^p)^q*((d + f*x)^p)^(-q)*a/sqrt(g^2 - h^2*x^2)", "a/h*arcsin(h*x/g)"},
		{"(((a + f*x)^m)^n)^p/(((a + f*x)^m)^n)^p", "x"},
	} {
		tc := tc
		returnsWithin(t, tc.expr, parallelLoadTimeout(60*time.Second), func() {
			ver, _ := verifyByParameterInstantiation(tc.expr, tc.integral, "x")
			if ver != nil && (ver.Certifies() || ver.Refuted()) {
				t.Errorf("%s: a declined instantiation must be neither a certificate nor a refutation, got %+v", tc.expr, ver)
			}
		})
	}
}

func TestParameterInstantiationStillChecksModestExponents(t *testing.T) {
	// One parameter exponent on a linear base stays under the limit at both tuples and is still
	// checked: a correct pair passes as a sample, a wrong one does not.
	ver, applicable := verifyByParameterInstantiation("(a + b*x)^n", "(a + b*x)^(n + 1)/(b*(n + 1))", "x")
	if !applicable || ver == nil || !ver.Sampled() {
		t.Fatalf("correct pair: applicable=%v ver=%+v, want a sampled pass", applicable, ver)
	}
	ver, _ = verifyByParameterInstantiation("(a + b*x)^n", "11/10*(a + b*x)^(n + 1)/(b*(n + 1))", "x")
	if ver != nil && ver.AcceptsUncertified() {
		t.Fatalf("tampered pair was accepted: %+v", ver)
	}
}

func TestNestedParametricExponentLogRowReturns_lj7jq(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"(a+b*log(c*(d*(e+f*x)^p)^q))/(sqrt(g-h*x)*sqrt(g+h*x))", []string{"a", "b", "c", "d", "e", "f", "g", "h", "p", "q"}},
		{"(a+b*log(c*((d+f*x)^p)^q))/sqrt(g^2-h^2*x^2)", []string{"a", "b", "c", "d", "f", "g", "h", "p", "q"}},
		{"log(c*(d*(1+f*x)^m)^n)/(sqrt(2-x)*sqrt(2+x))", []string{"c", "d", "f", "m", "n"}},
	} {
		tc := tc
		returnsWithin(t, tc.expr, parallelLoadTimeout(120*time.Second), func() {
			res, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil {
				return // an error is a decline here; the pin is that the request returns
			}
			if !IsNoElementaryAnswerOutput(res) {
				if ver := verifyHypergeometricAnswerByComplexAD(tc.expr, res, "x"); ver.Refuted() {
					t.Errorf("%s: returned a refuted answer: %s", tc.expr, res)
				}
			}
		})
	}
}
