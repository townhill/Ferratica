package polynomial

import (
	"fmt"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-gulq3: ∫(b*d+2*c*d*x)^4*(a+b*x+c*x^2)^(1/2) dx with parameters a,b,c,d ran for
// 37+ minutes at ~1 GB/s. The exact core had declined the integral (see the algebraic package's
// gulq3 tests), the Euler chart answered with a 15 KB sum carrying sqrt(c), sqrt(-b^2/(4c)) and
// arctan terms, and canonicalizeSingleSqrtAlgebraic built that sum with the field builder before
// discovering it could not be a single-sqrt rational function. The precheck below decides that on
// the AST.

func TestSingleSqrtAlgebraicShape(t *testing.T) {
	cases := []struct {
		expr string
		want bool
	}{
		{"x/sqrt(a+b*x+c*x^2)^3", true},
		{"(x + sqrt(a+b*x+c*x^2))/(1 - x*(a+b*x+c*x^2)^(1/2))", true},
		{"sqrt(4)*sqrt(x^2+1)", true},
		{"sqrt(c^2*d^2)*sqrt(x^2+1)", true},
		{"sqrt(c^2/d^2)*sqrt(x^2+1)", true},
		{"sqrt(2)*x", true}, // no radical in x: left to the builder
		// A constant radical next to the radical in x is a second algebraic extension.
		{"(sqrt(a+b*x+c*x^2) - sqrt(c)*x)/((sqrt(a+b*x+c*x^2) - sqrt(c)*x)^2 + (-(b^2))/(4*c))", false},
		{"sqrt(2)*sqrt(x^2+1)", false},
		{"c^(1/2)*sqrt(x^2+1)", false},
		{"c^(3/2)*sqrt(x^2+1)", false},
		{"sqrt(x^2+1)/sqrt((-(b^2))/(4*c))", false},
		// A non-sqrt function of x is a transcendental extension.
		{"arctan(sqrt(a+b*x+c*x^2)/sqrt((-(b^2))/(4*c)))", false},
		{"log(x + sqrt(x^2+1))", false},
		{"atanh(x)*sqrt(x^2+1)", false},
	}
	for _, tc := range cases {
		e, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || e == nil {
			t.Fatalf("parse %q: %v", tc.expr, errs)
		}
		if got := singleSqrtAlgebraicShape(e, "x"); got != tc.want {
			t.Errorf("singleSqrtAlgebraicShape(%q) = %v, want %v", tc.expr, got, tc.want)
		}
	}
}

// gulq3EulerImageShape rebuilds the shape of the back-substituted Euler primitive of
// (b*d+2*c*d*x)^4*sqrt(a+b*x+c*x^2): seven blocks, each six rational terms in
// T = sqrt(g) - sqrt(c)*x over ((T^2 - b^2/(4c))^k, k = 1..6, plus one arctan term.
func gulq3EulerImageShape() string {
	T := "(sqrt(a + b*x + c*x^2) - sqrt(c)*x)"
	m := "((-(b^2))/(4*c))"
	var blocks []string
	for i := 0; i < 7; i++ {
		var terms []string
		for k := 1; k <= 6; k++ {
			terms = append(terms, fmt.Sprintf("(%d/(%d*%s^%d)*%s)/(%s^2 + %s)^%d", 231-11*k, 1024*(i+1), m, 7-k, T, T, m, k))
		}
		terms = append(terms, fmt.Sprintf("(231/(1024*%s^6)*arctan(%s/sqrt(%s)))/sqrt(%s)", m, T, m, m))
		blocks = append(blocks, fmt.Sprintf("((-16)*d^4*c^%d*b^%d*a^%d)/(8192*c^6)*(%s)", 4-i%3, 7+2*i, 6-i%4, strings.Join(terms, " + ")))
	}
	return strings.Join(blocks, " + ")
}

func TestCanonicalizeSingleSqrtAlgebraicDeclinesEulerImageWithoutBuilding(t *testing.T) {
	out := gulq3EulerImageShape()
	start := time.Now()
	canon, ok := canonicalizeSingleSqrtAlgebraic(out, "x", "(a + b*x + c*x^2)")
	if ok {
		t.Fatalf("an expression with sqrt(c) and arctan terms cannot be a single-sqrt rational function, got %q", canon)
	}
	// Before the precheck the field build of this shape ran for 37+ minutes. The bound is far
	// above the milliseconds the AST walk takes, so load cannot trip it, while a regression to
	// the build cannot pass it.
	if elapsed := time.Since(start); elapsed > 60*time.Second {
		t.Fatalf("canonicalization precheck took %v", elapsed)
	}
}

func TestParametricQuadraticRadicalPolynomialFamilyIntegrates(t *testing.T) {
	cases := []string{
		"(b*d+2*c*d*x)^2*(a+b*x+c*x^2)^(1/2)",
		"(b*d+2*c*d*x)^4*(a+b*x+c*x^2)^(1/2)",
		"(b*d+2*c*d*x)^6*(a+b*x+c*x^2)^(1/2)",
		"(b*d+2*c*d*x)^2*(a+b*x+c*x^2)^(3/2)",
		"(b*d+2*c*d*x)^4*(a+b*x+c*x^2)^(3/2)",
		"1/sqrt(a+b*x+c*x^2)",
		"x/sqrt(a+b*x+c*x^2)",
		"(3*d+4*d*x)^2*sqrt(1+3*x+2*x^2)",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			res, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "c", "d"})
			if err != nil {
				t.Fatal(err)
			}
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("elementary genus-0 integral not integrated: %q", res)
			}
			// The exact core answers these now; the Euler chart's back-substituted form, with its
			// (sqrt(g) - sqrt(c)*x) denominators, is the shape whose canonicalization hung.
			if strings.Contains(res, "- sqrt(c)*x)^2") {
				t.Fatalf("answered by the Euler fallback form: %q", res)
			}
			// The conic infinity log term renders explicitly (sqrt(c)*log(...)), never as a Σ
			// RootSum: the routes that integrate an image and re-parse the printed primitive
			// cannot read Σ-notation (tryFormatConstantScaledQuadraticLog).
			if strings.Contains(res, "Σ") && expr != "(3*d+4*d*x)^2*sqrt(1+3*x+2*x^2)" {
				t.Fatalf("parametric answer rendered as a RootSum: %q", res)
			}
			gulq3AssertAntiderivative(t, expr, res, "x", []string{"a", "b", "c", "d"})
		})
	}
}

// gulq3AssertAntiderivative checks result independently of the RUBI comparison harness, which
// declines every parametric answer with a costly radical tower: exact differentiation at the two
// fixed parameter instantiations first (a sampled pass, VerdictInstantiated, is this test's own
// evidence ladder, not a shipped certificate: Ferratica-ngb1i), then the branch-aware
// numeric derivative check.
func gulq3AssertAntiderivative(t *testing.T, integrand, result, variable string, params []string) {
	t.Helper()
	if ver, applicable := verifyByParameterInstantiation(integrand, result, variable); applicable && ver != nil && (ver.Certifies() || ver.Instantiated()) {
		return
	}
	if verifyAntiderivativeNumeric(integrand, result, variable, params) {
		return
	}
	t.Fatalf("result does not differentiate to the integrand: %q", result)
}

// TestConicInfinityLogRendersExplicitRadical pins the printed form of the conic infinity log term
// for the two parametric shapes the string-image routes re-parse (the power pullback for
// x/sqrt(a+b*x^2+c*x^4) and the nested quadratic radical pullback), which declined while the term
// printed as Σ_{z: z^2 - c = 0} (κ·z)·log(...).
func TestConicInfinityLogRendersExplicitRadical(t *testing.T) {
	cases := []struct {
		expr, variable, params string
		want                   []string
	}{
		{"1/sqrt(a+b*x+c*x^2)", "x", "a,b,c", []string{"sqrt(c)*log(", "2*sqrt(a+b*x+c*x^2)*sqrt(c)"}},
		{"r/sqrt(-alpha^2+2*e*r^2-2*k*r^4)", "r", "alpha,e,k", []string{"sqrt(2*k)*arctan("}},
		{"x/sqrt(a+b*x^2+c*x^4)", "x", "a,b,c", []string{"sqrt(c)*log("}},
		{"r/sqrt(-alpha^2-2*k*r+2*e*r^2)", "r", "alpha,k,e", []string{"sqrt(2*e)*log("}},
		{"sqrt(x^2+sqrt(1+x^4))/sqrt(1+x^4)", "x", "", []string{"/sqrt(2)*log("}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			var params []string
			if tc.params != "" {
				params = strings.Split(tc.params, ",")
			}
			res, err := IntegrateStringWithParams(tc.expr, tc.variable, params)
			if err != nil {
				t.Fatal(err)
			}
			if strings.Contains(res, "Σ") || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("expected an explicit elementary primitive, got %q", res)
			}
			compact := strings.ReplaceAll(res, " ", "")
			for _, w := range tc.want {
				if !strings.Contains(compact, strings.ReplaceAll(w, " ", "")) {
					t.Fatalf("expected %q in %q", w, res)
				}
			}
			gulq3AssertAntiderivative(t, tc.expr, res, tc.variable, params)
		})
	}
}

func TestRespellRadicandsAsInIntegrand(t *testing.T) {
	cases := []struct{ integrand, result, want string }{
		// a parametric radicand written as an expanded monomial sum is restored to the user's order
		{"1/sqrt(a*x^2+b*x+c)", "sqrt(a)*log(2*sqrt(x^2*a + x*b + c) + x)", "sqrt(a)*log(2*sqrt(a*x^2 + b*x + c) + x)"},
		// a numeric radicand keeps the canonical order
		{"x^3/sqrt(-1+x^4)", "(1/2)*sqrt(x^4 - 1)", "(1/2)*sqrt(x^4 - 1)"},
		// a repeated factor or a product of sums is not an expanded monomial sum
		{"sqrt(2*x*x)/(x^3+x+1)", "sqrt(2*x^2)/x", "sqrt(2*x^2)/x"},
		{"1/sqrt((x-a)*(x+a))", "log(x + sqrt(x^2 - a^2))", "log(x + sqrt(x^2 - a^2))"},
		// an unrelated radicand is never touched; Σ-notation is left alone
		{"1/sqrt(a*x^2+b*x+c)", "sqrt(x^2*a + b)", "sqrt(x^2*a + b)"},
		{"1/sqrt(a*x^2+b*x+c)", "Σ_{z: z^2 - a = 0} z*log(sqrt(x^2*a + x*b + c))", "Σ_{z: z^2 - a = 0} z*log(sqrt(x^2*a + x*b + c))"},
	}
	for _, tc := range cases {
		if got := respellRadicandsAsInIntegrand(tc.integrand, tc.result, "x"); got != tc.want {
			t.Errorf("respell(%q, %q) = %q, want %q", tc.integrand, tc.result, got, tc.want)
		}
	}
}
