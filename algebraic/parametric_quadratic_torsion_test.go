package algebraic_test

import (
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Torsion log parts on y² = M(x) over K = Q(params) (Ferratica-6mf13).
//
// THE FAMILIES. On the Tate normal form y² + (1−c)xy − by = x³ − bx², P = (0, 0) with Y = y + T,
// T = ((1−c)x − b)/2, the curve is Y² = x³ − bx² + T² and Y(P) = −b/2. When N·P = O there is f with
// div f = N(P) − N(O) (Silverman AEC, Thm XI.8.1), and u = f/ι*f has div u = N(P) − N(ιP), so
// du/u = (κ + C·x)/(x·Y) dx with κ = N·Y(P) = −N·b/2 and a constant C fixed by the torsion. With
// 2Y = sqrt(4x³ − 4bx² + ((1−c)x − b)²) the integrands below are (2κ + 2C·x)/(x·sqrt(...)). C was
// computed outside the engine: Miller's algorithm in dual numbers over Q(s), s² = M(x₀), at three
// rational x₀ for each of 38-51 parameter values, then exact rational interpolation with holdout
// points (N = 5: C = (3−t)/2; N = 6: C = 2; N = 7: C = (3+3t−t²)/2).
//
// j is not constant on these families (they parametrize X₁(N)), so no change of variable x = λu
// removes t. The twist sqrt(d·(...)) makes the residue orbit irreducible over Q(t, d).
//
// The flex family y² = x³ + d(ax+b)² has a point of order 3 for all a, b, d: the line
// y = √d(ax+b) meets the curve only at x = 0, so u = (y − √d·L)/(y + √d·L), L = ax + b, has
// div u = 3(P₊ − P₋) and du/u = √d·(ax + 3b)/(x·y) dx.

const (
	// tateRadicandN5 is 4x³ − 4bx² + ((1−c)x − b)² at b = c = t (X₁(5)).
	tateRadicandN5 = "4*x^3-4*t*x^2+((1-t)*x-t)^2"
	// tateRadicandN6 is the same at c = t, b = t² + t (X₁(6)).
	tateRadicandN6 = "4*x^3-4*(t^2+t)*x^2+((1-t)*x-t^2-t)^2"
	// tateRadicandN7 is the same at b = t³ − t², c = t² − t (X₁(7)).
	tateRadicandN7 = "4*x^3-4*(t^3-t^2)*x^2+((1-t^2+t)*x-t^3+t^2)^2"
	flexRadicand   = "x^3+d*(a*x+b)^2"

	// floatConditioningTolerance is the relative tolerance of the float64 derivative comparison.
	// These answers cancel heavily: the order-7 logand has degree 10 in t, and a sample at distance
	// 0.18 from a pole of row 77 divides by the cube of a small factor, so the default 1e-7 failed
	// correct answers there (|difference| 1.8e-3 on 5.4; finite differences of the same expression
	// get worse as the step shrinks, which is rounding, not error). Both answers were separately
	// confirmed in exact rational arithmetic in Q[s]/(s² − M(x₀)) at nine points each. A wrong
	// answer is off by O(1), far outside this tolerance.
	floatConditioningTolerance = 1e-3
)

// TestParametricTorsionLogPart_NonScalableFamilies: order 3, 5, 6 and 7 classes whose curves vary
// with the parameters. The printed answer is differentiated independently of the integrator.
func TestParametricTorsionLogPart_NonScalableFamilies(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		params    []string
	}{
		{"flex order 3, three parameters", "(a*x+3*b)/(x*sqrt(" + flexRadicand + "))", []string{"a", "b", "d"}},
		{"flex order 3, rational residues", "(a*x+3*b)/(x*sqrt(x^3+(a*x+b)^2))", []string{"a", "b"}},
		{"Tate N=5", "(-5*t+(3-t)*x)/(x*sqrt(" + tateRadicandN5 + "))", []string{"t"}},
		{"Tate N=5 twisted", "(-5*t+(3-t)*x)/(x*sqrt(d*(" + tateRadicandN5 + ")))", []string{"t", "d"}},
		{"Tate N=6", "(-6*(t^2+t)+4*x)/(x*sqrt(" + tateRadicandN6 + "))", []string{"t"}},
		{"Tate N=7", "(-7*(t^3-t^2)+(3+3*t-t^2)*x)/(x*sqrt(" + tateRadicandN7 + "))", []string{"t"}},
		// The pole moved off x = 0, so no coefficient of the radicand is a monomial in the parameters.
		{"Tate N=5 shifted", "(-5*t+(3-t)*(x+c))/((x+c)*sqrt(" + strings.ReplaceAll(tateRadicandN5, "x", "(x+c)") + "))", []string{"t", "c"}},
		// Genus 2, order 5: y² = x⁵ + L², L = x² + bx + c, gives y² − L² = x⁵, so
		// u = (y − L)/(y + L) has div u = 5(P₊ − P₋) and du/u = (x² + 3bx + 5c)/(x·y) dx.
		{"genus 2 order 5", "(x^2+3*b*x+5*c)/(x*sqrt(x^5+(x^2+b*x+c)^2))", []string{"b", "c"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			assertParametricPrimitiveWithTolerance(t, tc.integrand, tc.params, floatConditioningTolerance)
		})
	}
}

// TestParametricTorsionLogPart_RubiRows are the RUBI 1.3.2 rows that exposed the gap. Their
// parameters do scale away, but the core must not depend on that.
func TestParametricTorsionLogPart_RubiRows(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"(c-2*d*x)/((c+d*x)*sqrt(c^3+4*d^3*x^3))", []string{"c", "d"}},
		{"(c-2*d*x)/((c+d*x)*sqrt(c^3-8*d^3*x^3))", []string{"c", "d"}},
		{"(a^(1/3)+b^(1/3)*x)/((2*a^(1/3)-b^(1/3)*x)*sqrt(a+b*x^3))", []string{"a", "b"}},
		{"(a^(1/3)-b^(1/3)*x)/((2*a^(1/3)+b^(1/3)*x)*sqrt(a-b*x^3))", []string{"a", "b"}},
		{"(a^(1/3)-b^(1/3)*x)/((2*a^(1/3)+b^(1/3)*x)*sqrt(-a+b*x^3))", []string{"a", "b"}},
		{"(a^(1/3)+b^(1/3)*x)/((2*a^(1/3)-b^(1/3)*x)*sqrt(-a-b*x^3))", []string{"a", "b"}},
		// The orbit B²A²z² − 1 splits over Q(A, B).
		{"(a^2+b*x)/((2*a^2-b*x)*sqrt(a^6+b^3*x^3))", []string{"a", "b"}},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			assertParametricPrimitiveWithTolerance(t, tc.integrand, tc.params, floatConditioningTolerance)
		})
	}
}

// TestParametricTorsionLogPart_WrongConstantIsNotElementary: the same residues with C changed. The
// class is still torsion, so the generator exists, but the remainder after the log part is a nonzero
// holomorphic differential and no elementary answer exists. Printing one would be a wrong answer.
func TestParametricTorsionLogPart_WrongConstantIsNotElementary(t *testing.T) {
	for _, integrand := range []string{
		"(-5*t+(4-t)*x)/(x*sqrt(" + tateRadicandN5 + "))",
		"(a*x+3*b+x)/(x*sqrt(" + flexRadicand + "))",
	} {
		t.Run(integrand, func(t *testing.T) {
			params := []string{"t"}
			if strings.Contains(integrand, "a*x") {
				params = []string{"a", "b", "d"}
			}
			got, err := polynomial.IntegrateStringWithParams(integrand, "x", params)
			if err != nil {
				t.Fatalf("integration error: %v", err)
			}
			if !polynomial.IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected no elementary answer, got %q", got)
			}
		})
	}
}

// TestParametricTorsionLogPart_NonTorsionDeclinesPromptly: a generic pole on a generic curve is not
// torsion. It must end without an elementary answer and without an unbounded generator search.
func TestParametricTorsionLogPart_NonTorsionDeclinesPromptly(t *testing.T) {
	const limit = 60 * time.Second
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"1/((x-c)*sqrt(x^3+a*x+b))", []string{"a", "b", "c"}},
		{"(x+d)/((x-c)*sqrt(x^3+a*x+b))", []string{"a", "b", "c", "d"}},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			start := time.Now()
			got, err := polynomial.IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("integration error: %v", err)
			}
			if !polynomial.IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected no elementary answer, got %q", got)
			}
			if el := time.Since(start); el > limit {
				t.Fatalf("took %v, limit %v", el, limit)
			}
		})
	}
}
