package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// RUBI batch 09 leftovers (Ferratica-hrw3r, 1gnw8, mpedz, nc177): 26 rows that were undecided are answered by
// four routes at the very end of the post-failure chain. The route tests call a route as the pipeline does after a
// failure without an answer; TestBatch09LastResortRoutesThroughThePipeline shows that the pipeline reaches each.

type b09Route func(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool)

type b09Case struct {
	integrand string
	params    string // comma-separated
}

func (c b09Case) options() *IntegrateOptions {
	opts := &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true}
	if c.params != "" {
		opts.Params = strings.Split(c.params, ",")
	}
	return opts
}

// b09CheckAnswer requires a verified answer of the method whose derivative is the integrand, and that the same check
// refuses the answer scaled by 11/10.
func b09CheckAnswer(t *testing.T, c b09Case, out *IntegrationOutcome, method string) {
	t.Helper()
	if out == nil || out.Status != IntegrationStatusSuccess || out.Certificate == nil {
		t.Fatalf("%s: no answer: %+v", c.integrand, out)
	}
	if out.Certificate.Method != method || !out.Certificate.Verified {
		t.Fatalf("%s: method %q verified=%v, want %q verified", c.integrand, out.Certificate.Method, out.Certificate.Verified, method)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, out.Formatted, "x"); !ver.Certifies() {
		t.Fatalf("%s: the derivative check does not confirm %s: %s", c.integrand, out.Formatted, ver.Details)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, "(11/10)*("+out.Formatted+")", "x"); ver.Certifies() {
		t.Fatalf("%s: the derivative check accepts 11/10 times the answer", c.integrand)
	}
	b09CheckByDifferences(t, c, out.Formatted)
}

// b09CheckByDifferences compares a central difference of the VALUE of the answer with the integrand. The routes accept
// by the AD derivative, so this is evidence that does not pass through their own gate. Sample points are off the real
// axis; a point where a special function is not evaluated is skipped.
func b09CheckByDifferences(t *testing.T, c b09Case, answer string) {
	t.Helper()
	const h = 1e-4
	f, okF := sfbpParse(c.integrand)
	g, okG := sfbpParse(answer)
	if !okF || !okG {
		t.Fatalf("%s: %s does not parse", c.integrand, answer)
	}
	env := map[string]complex128{}
	for i, p := range c.options().Params {
		env[p] = complex(0.7+0.31*float64(i%5), 0.05*float64(i%3))
		if p == "m" || p == "n" { // exponents: GAMMA(s, z) is evaluated for real s only
			env[p] = complex(real(env[p]), 0)
		}
	}
	value := func(e ast.Expr, x complex128) (complex128, bool) {
		env["x"] = x
		d, err := cdEval(e, "x", env)
		return d.v, err == nil && !cmplx.IsNaN(d.v) && !cmplx.IsInf(d.v)
	}
	agree := 0
	for _, x := range []complex128{0.37 + 0.21i, 0.52 - 0.17i, 0.23 + 0.34i, 0.61 + 0.12i, 0.18 - 0.26i, 0.44 + 0.4i, 0.29 - 0.08i, 0.15 + 0.11i} {
		want, ok := value(f, x)
		sum := complex128(0)
		for _, node := range []struct{ shift, weight float64 }{{-2, 1}, {-1, -8}, {1, 8}, {2, -1}} {
			v, okV := value(g, x+complex(node.shift*h, 0))
			ok = ok && okV
			sum += complex(node.weight, 0) * v
		}
		if !ok {
			continue
		}
		if got := sum / complex(12*h, 0); cmplx.Abs(got-want) > 1e-5*(1+cmplx.Abs(want)) {
			t.Fatalf("%s at x = %v: the answer has the difference quotient %v, the integrand is %v", c.integrand, x, got, want)
		}
		agree++
	}
	if agree < 3 {
		t.Fatalf("%s: only %d sample points were evaluated", c.integrand, agree)
	}
}

func b09RunRoute(t *testing.T, route b09Route, method string, cases []b09Case) {
	t.Helper()
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			out, ok := route(c.integrand, "x", nil, c.options(), nil, lastResortOutermost)
			if !ok {
				t.Fatalf("%s: the route declines", c.integrand)
			}
			b09CheckAnswer(t, c, out, method)
		})
	}
}

func b09RouteDeclines(t *testing.T, route b09Route, integrands []b09Case) {
	t.Helper()
	for _, c := range integrands {
		if out, ok := route(c.integrand, "x", nil, c.options(), nil, lastResortOutermost); ok {
			t.Errorf("%s is out of scope, got %s", c.integrand, out.Formatted)
		}
	}
}

// One row per route through IntegrateExpr, each after every other route has declined.
func TestBatch09LastResortRoutesThroughThePipeline(t *testing.T) {
	for _, tc := range []struct {
		b09Case
		method string
	}{
		{b09Case{"F^(c*(a+b*x))*(d^2+2*d*e1*x+e1^2*x^2)^m", "F,a,b,c,d,e1,m"}, powerUnitMethod},
		{b09Case{"F^(a+b*(c+d*x))*x^m*(e+f*x)^2", "F,a,b,c,d,e,f,m"}, spePolynomialMethod},
		{b09Case{"x^m*(e+f*x)^n/(a+b*x^3)", "a,b,e,f,m,n"}, binomialPoleMethod},
		{b09Case{"sqrt(b*x^2+sqrt(a+b^2*x^4))", "a,b"}, nestedBiquadraticMethod},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", tc.options())
			if err != nil {
				t.Fatal(err)
			}
			b09CheckAnswer(t, tc.b09Case, out, tc.method)
		})
	}
}

// The routes displace nothing: they decline inside another request, after a proof and after a formula.
func TestBatch09LastResortRoutesDisplaceNothing(t *testing.T) {
	proof := &IntegrationOutcome{Status: IntegrationStatusNonElementary, Formatted: "Non-elementary integral"}
	if !outcomeProvesNonElementary(proof) {
		t.Fatal("the control outcome is not a proof")
	}
	formula := &IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: "x^2"}
	for _, tc := range []struct {
		b09Case
		name  string
		route b09Route
	}{
		{b09Case{"((d+e1*x)^n)^m*exp(x)", "d,e1,m,n"}, powerUnitMethod, powerUnitTransportOutcome},
		{b09Case{"x^m*(1+x)^2*exp(x)", "m"}, spePolynomialMethod, spePolynomialLastResortOutcome},
		{b09Case{"x^m*(3+x)^n/(2+x^3)", "m,n"}, binomialPoleMethod, binomialPoleSplitOutcome},
		{b09Case{"sqrt(b*x^2+sqrt(a+b^2*x^4))", "a,b"}, nestedBiquadraticMethod, nestedBiquadraticOutcome},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if _, ok := tc.route(tc.integrand, "x", nil, tc.options(), nil, lastResortOutermost); !ok {
				t.Fatal("control: the route must answer as a last resort")
			}
			nested := tc.options()
			nested.nestedWork = true
			for name, decline := range map[string]func() (*IntegrationOutcome, bool){
				"piece of another request": func() (*IntegrationOutcome, bool) {
					return tc.route(tc.integrand, "x", nil, tc.options(), nil, lastResortNone)
				},
				"parameter-radical image": func() (*IntegrationOutcome, bool) {
					return tc.route(tc.integrand, "x", nil, tc.options(), nil, lastResortParameterRadicalImage)
				},
				"after a proof": func() (*IntegrationOutcome, bool) {
					return tc.route(tc.integrand, "x", proof, tc.options(), nil, lastResortOutermost)
				},
				"after a formula": func() (*IntegrationOutcome, bool) {
					return tc.route(tc.integrand, "x", formula, tc.options(), nil, lastResortOutermost)
				},
				"nested work": func() (*IntegrationOutcome, bool) {
					return tc.route(tc.integrand, "x", nil, nested, nil, lastResortOutermost)
				},
			} {
				if out, ok := decline(); ok {
					t.Errorf("%s: got %s", name, out.Formatted)
				}
			}
		})
	}
}

// Elementary siblings keep the answers of the routes that own them.
func TestBatch09ElementarySiblingsKeepTheirAnswers(t *testing.T) {
	for _, c := range []b09Case{
		{"(x+m+1)*x^m*exp(x)", "m"},
		{"((exp(x))^n)^2*x", "n"},
		{"x*((1+x^2)^n)^m", "m,n"},
		{"(F^(a+b*x^2))^n*x", "F,a,b,n"},
		{"x^m*(1+x^(m+1))^2", "m"},
		{"2*x*sqrt(-x^2+x*sqrt(1+x^2))/sqrt(1+x^2)", ""},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(c.integrand, "x", c.options())
			if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("%v %+v", err, out)
			}
			if containsNamedSpecialFunction(out.Formatted) {
				t.Fatalf("an elementary integral became %s", out.Formatted)
			}
			for _, method := range []string{powerUnitMethod, spePolynomialMethod, binomialPoleMethod, nestedBiquadraticMethod} {
				if out.Certificate != nil && out.Certificate.Method == method {
					t.Fatalf("the last-resort route %s replaced an earlier answer", method)
				}
			}
		})
	}
}

// Powers of powers, of exponentials and of factored polynomials (families A, B, D1).
func TestPowerUnitTransportRows(t *testing.T) {
	b09RunRoute(t, powerUnitTransportOutcome, powerUnitMethod, []b09Case{
		{"F^(c*(a+b*x))*((d+e1*x)^n)^m", "F,a,b,c,d,e1,m,n"},
		{"F^(c*(a+b*x))/(d^3+3*d^2*e1*x+3*d*e1^2*x^2+e1^3*x^3)^m", "F,a,b,c,d,e1,m"},
		{"(F^(c*(a+b*x)))^n*(d+e1*x)^(4/3)", "F,a,b,c,d,e1,n"},
		{"(a+b*(F^(g*(e1+f*x)))^n)/(c+d*x)^2", "F,a,b,c,d,e1,f,g,n"},
		{"(a+b*(F^(g*(e1+f*x)))^n)^2*(c+d*x)^m", "F,a,b,c,d,e1,f,g,m,n"},
		{"(b*x+c*x^2+d*x^3)^n", "b,c,d,n"},
		// Variations: a root of an exponential, a product, a quotient, a nested power, a content x^2.
		{"sqrt(exp(x))*x^m", "m"},
		{"(exp(x)*x)^m", "m"},
		{"(x/exp(x))^m", "m"},
		{"((x^2)^n)^m*exp(x)", "m,n"},
		{"(F^(a+b*x^2))^n", "F,a,b,n"},
		{"(a*x^2+b*x^3+c*x^4)^n", "a,b,c,n"},
	})
	b09RouteDeclines(t, powerUnitTransportOutcome, []b09Case{
		{"(1+x)^m*exp(x)", "m"},       // nothing to merge
		{"(1+2*x+x^2)^3*exp(x)", ""},  // an integer power is exact as written
		{"sqrt(x^2+x^3)*x", ""},       // roots of polynomials belong to Trager's algorithm
		{"(x^2+2*x+3)^m*exp(x)", "m"}, // square-free and prime to x
	})
}

// The undetermined constant of the image avoids the names of the integrand.
func TestPowerUnitTransportFreshConstant(t *testing.T) {
	c := b09Case{"((x+kappa1)^n)^m*exp(x)", "kappa1,m,n"}
	out, ok := powerUnitTransportOutcome(c.integrand, "x", nil, c.options(), nil, lastResortOutermost)
	if !ok {
		t.Fatal("declined")
	}
	b09CheckAnswer(t, c, out, powerUnitMethod)
	if strings.Contains(out.Formatted, "kappa2") {
		t.Fatalf("the undetermined constant is exposed: %s", out.Formatted)
	}
}

// u^p*Q(x)*exponentials (family C): one incomplete Gamma function and an elementary part.
func TestSymbolicPowerPolynomialExponentialRows(t *testing.T) {
	b09RunRoute(t, spePolynomialLastResortOutcome, spePolynomialMethod, []b09Case{
		{"F^(a+b*(c+d*x))*x^m*(e1+f*x)^2", "F,a,b,c,d,e1,f,m"},
		{"x^2*(1+x)^m*exp(x)", "m"},
		{"x^2*(1+x)^m*sin(2*x)", "m"},
		{"x^2*(c+d*x)^m*cosh(a+b*x)", "a,b,c,d,m"},
		{"(x^2+x)*(1+x)^m*(1+exp(x))^2", "m"},
		// The coefficient s_0 of the Gamma function vanishes: elementary answers.
		{"(x+m+1)*x^m*exp(x)", "m"},
		{"(x^2+(m+2)*x)*x^m*exp(x)", "m"},
	})
	for _, c := range []b09Case{{"(x+m+1)*x^m*exp(x)", "m"}, {"(x^2+(m+2)*x)*x^m*exp(x)", "m"}} {
		out, ok := spePolynomialLastResortOutcome(c.integrand, "x", nil, c.options(), nil, lastResortOutermost)
		if !ok || containsNamedSpecialFunction(out.Formatted) {
			t.Errorf("%s: s_0 = 0, got %+v", c.integrand, out)
		}
	}
	b09RouteDeclines(t, spePolynomialLastResortOutcome, []b09Case{
		{"x^2*(1+x)^3*exp(x)", ""},    // an integer power
		{"(1+x)^m*exp(x^2)", "m"},     // the exponent is not affine
		{"exp(x)*(1+x)^m/(2+x)", "m"}, // a pole is not a polynomial cofactor
	})
}

// The partial fractions of 1/(1-y^d)^k over the d-th roots of unity (family D2), evaluated at one y.
func TestBinomialPoleCoefficients(t *testing.T) {
	const y = 0.37
	for d := 2; d <= 7; d++ {
		for k := 1; k <= 4; k++ {
			sum := complex(0, 0)
			for l, c := range binomialPoleCoefficients(d, k) {
				v, _ := c.Float64()
				for j := 0; j < d; j++ {
					rho := cmplx.Exp(complex(0, 2*math.Pi*float64(j)/float64(d)))
					sum += complex(v, 0) * cmplx.Pow(1-complex(y, 0)/rho, complex(float64(-l-1), 0))
				}
			}
			want := cmplx.Pow(1-cmplx.Pow(complex(y, 0), complex(float64(d), 0)), complex(float64(-k), 0))
			if cmplx.Abs(sum-want) > 1e-10*cmplx.Abs(want) {
				t.Errorf("d=%d k=%d: %v, want %v", d, k, sum, want)
			}
		}
	}
	if c := binomialPoleCoefficients(3, 1); c[0].Cmp(big.NewRat(1, 3)) != 0 {
		t.Errorf("d=3 k=1: c_1 = %s, want 1/3", c[0])
	}
}

func TestBinomialPoleSplitRows(t *testing.T) {
	b09RunRoute(t, binomialPoleSplitOutcome, binomialPoleMethod, []b09Case{
		{"x^m*(e1+f*x)^n/(a+b*x^3)", "a,b,e1,f,m,n"},
		{"x^m*(e1+f*x)^n/(a+b*x^3)^2", "a,b,e1,f,m,n"},
		{"(1+2*x)^m*(3+x)^n/(8+x^3)", "m,n"},
		{"x^m*(3+x^2)^n/(2+x^6)", "m,n"},
		{"x^m*(1+x)^n/(1+x^4)", "m,n"},
		{"x^m*(3+x)^n/(2+x^5)", "m,n"},
		{"x^m*(3+x)^(1/2)/(2+x^3)", "m"},
	})
	b09RouteDeclines(t, binomialPoleSplitOutcome, []b09Case{
		{"sqrt(x)*(3+x)^(1/3)/(2+x^3)", ""},      // algebraic: Trager's algorithm
		{"x^m*(3+x)^n/((2+x^3)*(1+x^3))", "m,n"}, // two poles
		{"x^m*(3+x)^n/(2+x+x^3)", "m,n"},         // not a binomial
		{"x^m*(3+x)^n/(2+x^7)^9", "m,n"},         // above binomialPoleMaxTerms
		{"x^m*(3+x^2)^n/(2+x^3)", "m,n"},         // x^2 and x^3 share no power
		{"x^m*(3+x)^n*(1+x^3)/(2+x^3)^2", "m,n"}, // a numerator is not a power of the shape
		{"x^m*(3+x)^n/(2+x^3)*sin(x)", "m,n"},    // a function
		{"x^m*(3+x)^n/(2*x+x^4)", "m,n"},         // a pole with the content x
		{"x^m*(3+x)^n*(2+x^3)", "m,n"},           // no pole
	})
}

// Nested square roots whose norm is a constant times a square (family E).
func TestNestedBiquadraticRows(t *testing.T) {
	b09RunRoute(t, nestedBiquadraticOutcome, nestedBiquadraticMethod, []b09Case{
		{"sqrt(b*x^2+sqrt(a+b^2*x^4))/sqrt(a+b^2*x^4)", "a,b"},
		{"sqrt(-b*x^2+sqrt(a+b^2*x^4))/sqrt(a+b^2*x^4)", "a,b"},
		{"sqrt(2*x^2+sqrt(3+4*x^4))/((c+d*x)*sqrt(3+4*x^4))", "c,d"},
		{"sqrt(2*x^2+sqrt(3+4*x^4))/((c+d*x)^2*sqrt(3+4*x^4))", "c,d"},
		{"sqrt(-x+sqrt(x)*sqrt(1+x))/sqrt(1+x)", ""},
		// Variations: parameters in the pole, a negative and a higher power of r, P written without its root, an even
		// part, a general quadratic p, nu = -a and nu = -1, and a parameter beside two inner radicals.
		{"sqrt(b*x^2+sqrt(a+b^2*x^4))/((c+d*x)*sqrt(a+b^2*x^4))", "a,b,c,d"},
		{"1/sqrt(b*x^2+sqrt(a+b^2*x^4))", "a,b"},
		{"(b*x^2+sqrt(a+b^2*x^4))^(3/2)/(a+b^2*x^4)", "a,b"},
		{"sqrt(b*x^2+sqrt(a+b^2*x^4))*(a+b^2*x^4)/x^2", "a,b"},
		{"(sqrt(b*x^2+sqrt(a+b^2*x^4))+1/x)/sqrt(a+b^2*x^4)", "a,b"},
		{"sqrt(x^2+x+sqrt((x^2+x)^2+a))/(c+x)", "a,c"},
		{"sqrt(b*x^2+sqrt(a+b^2*x^4))/(c^2-x^2)", "a,b,c"},
		{"sqrt(-x+sqrt(x)*sqrt(1+x))/(1+x)", ""},
	})
	b09RouteDeclines(t, nestedBiquadraticOutcome, []b09Case{
		{"sqrt(x^2+sqrt(1+x^3))", ""},             // the norm x^4-x^3-1 is not a constant times a square
		{"sqrt(1+x^4)/(1+x)", ""},                 // not nested
		{"sqrt(1+sqrt(1+sqrt(x)))", ""},           // three levels
		{"(x^2+sqrt(1+x^4))^(1/3)", ""},           // a cube root
		{"sqrt(x^2+sqrt(1+x^4))*sin(x)", ""},      // a function
		{"sqrt(x^2+sqrt(1+x^4))+sqrt(1+x^2)", ""}, // a second inner radical that is not linear
	})
}

// The identities behind the split, in the tower arithmetic of the route: t^2 and r^2, the inverse, and the factor P
// read through the norm.
func TestNestedBiquadraticTower(t *testing.T) {
	parse := func(s string) ast.Expr {
		e, ok := sfbpParse(s)
		if !ok {
			t.Fatalf("parse %q", s)
		}
		return e
	}
	n, ok := nrbMatch(parse("sqrt(b*x^2+sqrt(a+b^2*x^4))"), "x")
	if !ok {
		t.Fatal("the shape is not matched")
	}
	minusA, _ := pwcRationalFunc(parse("-a"))
	if !n.nu.Sub(minusA).Simplify().IsZero() || !n.m.IsOne() {
		t.Fatalf("norm = %v * (%v)^2, want -a", n.nu, n.m)
	}
	elem := func(s string) nrbElem {
		e, ok := n.read(parse(s))
		if !ok {
			t.Fatalf("read %q", s)
		}
		return e
	}
	same := func(name string, x, y nrbElem) {
		t.Helper()
		if !x.a.add(y.a.neg()).isZero() || !x.b.add(y.b.neg()).isZero() {
			t.Errorf("%s: %+v != %+v", name, x, y)
		}
	}
	same("r^2 = p+t", elem("sqrt(b*x^2+sqrt(a+b^2*x^4))^2"), elem("b*x^2+sqrt(a+b^2*x^4)"))
	same("s^2 = P", elem("sqrt(a+b^2*x^4)^2"), elem("a+b^2*x^4"))
	same("1/P", elem("1/sqrt(a+b^2*x^4)^2"), elem("1/(a+b^2*x^4)"))
	same("inverse", n.mul(elem("x+sqrt(b*x^2+sqrt(a+b^2*x^4))"), elem("1/(x+sqrt(b*x^2+sqrt(a+b^2*x^4)))")), elem("1"))
}
