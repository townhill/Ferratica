package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func qtTestRoots(t *testing.T, coeffs []int64) (*ekCtx, []*RationalFunc) {
	t.Helper()
	cs := make([]*big.Rat, len(coeffs))
	for i, c := range coeffs {
		cs[i] = big.NewRat(c, 1)
	}
	cx := newEkCtx()
	cx.e1 = false
	_, roots, _, ok := qeTowerRoots(cx, cs)
	if !ok {
		t.Fatalf("no tower roots for %v", coeffs)
	}
	return cx, roots
}

// The field axioms hold on elements built from the roots: (a*b)/b = a, associativity and distributivity.
func TestTowerFieldAxioms(t *testing.T) {
	for _, coeffs := range [][]int64{{1, 0, 1, 0, 1}, {8, 8, 0, -1, 8}, {2, 0, 3, 0, 1}, {1, 4, 4, 0, 4}} {
		cx, r := qtTestRoots(t, coeffs)
		a := ekAdd(cx, ekMul(cx, r[0], r[1]), r[2])
		b := ekSub(cx, ekMul(cx, r[1], r[2]), ekAdd(cx, r[3], ekConst(2)))
		c := ekAdd(cx, r[0], ekConst(3))
		inv, err := ekInv(cx, b)
		if err != nil {
			t.Fatalf("%v: inverse of b: %v", coeffs, err)
		}
		if !ekEq(cx, ekMul(cx, ekMul(cx, a, b), inv), a) {
			t.Errorf("%v: (a*b)/b != a", coeffs)
		}
		if !ekEq(cx, ekMul(cx, ekMul(cx, a, b), c), ekMul(cx, a, ekMul(cx, b, c))) {
			t.Errorf("%v: associativity", coeffs)
		}
		if !ekEq(cx, ekMul(cx, a, ekAdd(cx, b, c)), ekAdd(cx, ekMul(cx, a, b), ekMul(cx, a, c))) {
			t.Errorf("%v: distributivity", coeffs)
		}
	}
}

// Group 1 of RUBI 1.2.2 (poles at +-i or irrational points next to a double pole at infinity): the quad-pole column
// order fix in ellipticReduce plus the tower. Each answer is certified and its derivative is checked on the real axis.
func TestQuarticEllipticB21ComplexPoles(t *testing.T) {
	for _, expr := range []string{
		"sqrt(1+x^2+x^4)/(1+x^2)",
		"sqrt(1+x^2+x^4)/(1+x^2)^2",
		"1/((1+x^2)*(1+x^2+x^4)^(3/2))",
		"sqrt(2+3*x^2+x^4)/(7+5*x^2)",
		"sqrt((x^2-1)*(x^2-4))/(x^2+9)", // quad pole with all roots rational (the old column pairing bug)
	} {
		ans := qeIntegrate(t, expr)
		qeDerivativeMatches(t, expr, ans, []float64{-3.3, -0.4, 0.6, 1.9, 4.1})
	}
	// The exact core proves this one non-elementary, and since the user decision of 2026-11-25
	// (Ferratica-d3ix8) the quartic elliptic route declines after a proof, so the pipeline prints the
	// verdict. The route's own answer is still checked, by calling it with no proof.
	const proved = "sqrt(1+x^2+x^4)/((x-2)*(x-3))"
	if res, err := IntegrateStringWithParams(proved, "x", nil); err != nil || res != "Non-elementary integral" {
		t.Errorf("%q: %q (%v), want the core's verdict", proved, res, err)
	}
	out, ok := quarticEllipticFallbackOutcome(proved, "x", nil, DefaultIntegrateOptions(), nil)
	if !ok || out == nil || !verifyHypergeometricAnswerByComplexAD(proved, out.Formatted, "x").Certifies() {
		t.Fatalf("%q: the quartic elliptic route gave no certified answer without a proof", proved)
	}
	qeDerivativeMatches(t, proved, out.Formatted, []float64{-3.3, -0.4, 0.6, 1.9, 4.1})
}

// Irreducible quartics: biquadratic (nested square roots) and Ferrari with a rational resolvent root.
func TestQuarticEllipticB21IrreducibleQuartics(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt(x^4+x^2+3)",
		"x^2/sqrt(x^4+3*x^2+3)",
		"1/sqrt(8+8*x-x^3+8*x^4)",
		"1/sqrt(9-6*x-44*x^2+15*x^3+3*x^4)",
	} {
		ans := qeIntegrate(t, expr)
		if !strings.Contains(ans, "elliptic_") {
			t.Errorf("%q: no elliptic function in %s", expr, ans)
		}
	}
}

func TestQuarticEllipticB21RootsAreExact(t *testing.T) {
	for _, coeffs := range [][]int64{{3, 0, 1, 0, 1}, {8, 8, 0, -1, 8}, {1, 0, 1, 0, 1}, {9, -6, -44, 15, 3}} {
		qtTestRoots(t, coeffs) // fails unless every root verifies B(root)=0 exactly and the roots are distinct
	}
}

func TestQuarticEllipticB21RefutesTamperedAnswer(t *testing.T) {
	expr := "sqrt(1+x^2+x^4)/(1+x^2)"
	ans := qeIntegrate(t, expr)
	if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+ans+")", "x").Certifies() {
		t.Fatal("tampered answer was certified")
	}
}

// An irreducible quartic with no rational resolvent root (Galois group S4) is outside the roots built here.
func TestQuarticEllipticB21DeclinesOutsideClass(t *testing.T) {
	cx := newEkCtx()
	cs := []*big.Rat{big.NewRat(1, 1), big.NewRat(1, 1), big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(1, 1)}
	if _, _, _, ok := qeTowerRoots(cx, cs); ok {
		t.Fatal("x^4+x+1 should be declined by the tower roots")
	}
}

// Quartics with parameters (binomial a+c*x^4 with a linear pole; the radical of x times a quartic radical),
// certified against the original integrand at several parameter sets.
func TestQuarticEllipticB21ParametricBinomial(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"1/((d+e*x)*sqrt(a+c*x^4))", []string{"a", "c", "d", "e"}},
		{"x^(3/2)/(a*x+b*x^3+c*x^5)^(3/2)", []string{"a", "b", "c"}},
	} {
		res, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
		if err != nil || !specialAnswerCertifies(tc.expr, res) {
			t.Errorf("%q: not a certified special-function answer: %v %s", tc.expr, err, res)
		}
	}
}
