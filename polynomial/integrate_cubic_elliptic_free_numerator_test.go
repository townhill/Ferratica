package polynomial

import (
	"math/big"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// The free-numerator theorem of integrate_cubic_elliptic_b21_preexact.go and the pre-core entry it licenses
// (RUBI 1.3.2 lines 59-62 and 130-133, which ran past ten minutes in the exact core).

var ceFreeNumeratorRubiRows = []b21dCase{
	{"(e+f*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(a+b*x^3))", []string{"a", "b", "e", "f"}},
	{"(e+f*x)/((2^(2/3)*a^(1/3)-b^(1/3)*x)*sqrt(a-b*x^3))", []string{"a", "b", "e", "f"}},
	{"(e+f*x)/((2^(2/3)*a^(1/3)-b^(1/3)*x)*sqrt(-a+b*x^3))", []string{"a", "b", "e", "f"}},
	{"(e+f*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(-a-b*x^3))", []string{"a", "b", "e", "f"}},
	{"(e+f*x)/((b^(1/3)*x+a^(1/3)*(1-sqrt(3)))*sqrt(a+b*x^3))", []string{"a", "b", "e", "f"}},
	{"(e+f*x)/((-b^(1/3)*x+a^(1/3)*(1-sqrt(3)))*sqrt(a-b*x^3))", []string{"a", "b", "e", "f"}},
	{"(e+f*x)/((-b^(1/3)*x+a^(1/3)*(1-sqrt(3)))*sqrt(-a+b*x^3))", []string{"a", "b", "e", "f"}},
	{"(e+f*x)/((b^(1/3)*x+a^(1/3)*(1-sqrt(3)))*sqrt(-a-b*x^3))", []string{"a", "b", "e", "f"}},
}

// TestCubicEllipticFreeNumeratorProves: the hypotheses hold for the family, as written with the declared
// parameter e under its alias, in the reparametrized image (root symbols), with numeric coefficients, with
// rational factors on the free symbols, and for a general cubic.
func TestCubicEllipticFreeNumeratorProves(t *testing.T) {
	for _, src := range []string{
		"(ee+f*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(a+b*x^3))",
		"(ee+f*x)/((2^(2/3)*a^(1/3)-b^(1/3)*x)*sqrt(-a+b*x^3))",
		"(ee+f*x)/((b^(1/3)*x+a^(1/3)*(1-sqrt(3)))*sqrt(a+b*x^3))",
		"(ee+f*x)/((-b^(1/3)*x+a^(1/3)*(1-sqrt(3)))*sqrt(-a+b*x^3))",
		"(ee+f*x)/((2^(2/3)*aRoot3+bRoot3*x)*sqrt(aRoot3^3+bRoot3^3*x^3))",
		"(ee+f*x)/((2*a^(1/3)-b^(1/3)*x)*sqrt(a+b*x^3))",
		"(ee+f*x)/((2^(2/3)+x)*sqrt(1+x^3))",
		"(g+f*x)/((c+d*x)*sqrt(c^3+4*d^3*x^3))",
		"(2*g-f*x/3)/((c+d*x)*sqrt(1+x+x^3))",
		"(g+f*x)/(x*sqrt(1+x^3))",
	} {
		parsed, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", src, errs)
		}
		if !cubicEllipticFreeNumeratorProvesNoElementaryAntiderivative(parsed, "x") {
			t.Errorf("%s: not proved", src)
		}
	}
}

// TestCubicEllipticFreeNumeratorDoesNotProve: outside the hypotheses nothing is claimed. The first seven are
// ELEMENTARY (the core's torsion answers of TestParametricTorsionLogPart_RubiRows and RUBI 1.3.2): their
// numerator is a fixed line of the curve's own symbols.
func TestCubicEllipticFreeNumeratorDoesNotProve(t *testing.T) {
	for _, src := range []string{
		"(c-2*d*x)/((c+d*x)*sqrt(c^3+4*d^3*x^3))",
		"(c-2*d*x)/((c+d*x)*sqrt(c^3-8*d^3*x^3))",
		"(a^(1/3)+b^(1/3)*x)/((2*a^(1/3)-b^(1/3)*x)*sqrt(a+b*x^3))",
		"(a^(1/3)-b^(1/3)*x)/((2*a^(1/3)+b^(1/3)*x)*sqrt(-a+b*x^3))",
		"(a^2+b*x)/((2*a^2-b*x)*sqrt(a^6+b^3*x^3))",
		"(2^(2/3)*a^(1/3)-2*b^(1/3)*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(a+b*x^3))",
		"(2^(2/3)-2*x)/((2^(2/3)+x)*sqrt(1+x^3))",
		// one free symbol only, or a symbol that occurs twice
		"(g+a*x)/((c+d*x)*sqrt(a+b*x^3))",
		"(g+g*x)/((c+d*x)*sqrt(1+x^3))",
		"(g+f*x)/((f+d*x)*sqrt(1+x^3))",
		"(1+f*x)/((c+d*x)*sqrt(1+x^3))",
		"(g+2*x)/((c+d*x)*sqrt(1+x^3))",
		// named constants of the evaluators, in any letter case, are not free symbols
		"(e+f*x)/((c+d*x)*sqrt(1+x^3))",
		"(pI+f*x)/((3+x)*sqrt(1+x^3))",
		"(g+EulerGamma*x)/((3+x)*sqrt(1+x^3))",
		"(g+f*x)/((Pi+x)*sqrt(1+x^3))",
		// a radical of a compound base, or another function: sqrt(a^2)+a is 0 for a < 0, where this cubic is
		// (x-1)^2*(x+2) and the integrand is elementary
		"(g+f*x)/((3+x)*sqrt(x^3-3*x+2+((a^2)^(1/2)+a)*(x+5)))",
		"(g+f*x)/((3+x)*sqrt(x^3-3*x+2+(sqrt(a^2)+a)*(x+5)))",
		"(g+f*x)/((3+x)*sqrt(x^3-3*x+2+(sqrt(a)*sqrt(b)+sqrt(a*b))*(x+5)))",
		"(g+f*x)/((3+x)*sqrt(1+x^3+abs(a)))",
		"(g+f*x)/((3+x)*sqrt(1+x^3+a^n))",
		"(g+f*x)/((3+x)*sqrt(1+x^3+(-8)^(1/3)))",
		// the pole at a branch point, a repeated root, a quadratic or quartic radicand
		"(g+f*x)/((1+x)*sqrt(1+x^3))",
		"(g+f*x)/((2+x)*sqrt(x^3+x^2))",
		"(g+f*x)/((2+x)*sqrt(1+x^2))",
		"(g+f*x)/((2+x)*sqrt(1+x^4))",
		// another pole order, two poles, no pole, another numerator degree, an extra factor, another radical power
		"(g+f*x)/((2+x)^2*sqrt(1+x^3))",
		"(g+f*x)/((2+x)*(3+x)*sqrt(1+x^3))",
		"(g+f*x)/sqrt(1+x^3)",
		"(g+f*x+h*x^2)/((2+x)*sqrt(1+x^3))",
		"1/((2+x)*sqrt(1+x^3))",
		"c*(g+f*x)/((2+x)*sqrt(1+x^3))",
		"(g+f*x)*sqrt(1+x^3)/(2+x)",
		"(g+f*x)/((2+x)*(1+x^3)^(3/2))",
		"(g+f*x)/((2+x)*sqrt(1+x^3))+1",
	} {
		parsed, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", src, errs)
		}
		if cubicEllipticFreeNumeratorProvesNoElementaryAntiderivative(parsed, "x") {
			t.Errorf("%s: claimed", src)
		}
	}
}

// TestCubicEllipticFreeNumeratorNonVanishing: the enclosure proves the non-vanishing of what does not vanish and
// of nothing that does (2^(2/3) cubed is 4; the branch point -1 of 1+x^3).
func TestCubicEllipticFreeNumeratorNonVanishing(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want bool
	}{
		{"1-(2^(2/3))^3/4", false},
		{"(a^(1/3))^3-a", false},
		{"1-(1-sqrt(3))^3", true},
		{"a-4*a", true},
		{"a*b-sqrt(3)", true},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.expr, errs)
		}
		got := ceProvablyNonZeroAt(parsed, map[string]*big.Rat{"a": big.NewRat(2, 1), "b": big.NewRat(3, 1)})
		if got != tc.want {
			t.Errorf("non-zero(%s) = %v, want %v", tc.expr, got, tc.want)
		}
	}
}

// TestCubicEllipticFreeNumeratorPipelineAnswers: the eight RUBI rows are answered by certified Legendre integrals
// in seconds, and a tampered answer is refuted.
func TestCubicEllipticFreeNumeratorPipelineAnswers(t *testing.T) {
	for _, c := range ceFreeNumeratorRubiRows {
		start := time.Now()
		res := b21dIntegrate(t, c)
		if !qebHasLegendre(res) {
			t.Errorf("%q: no Legendre integral in %.200s", c.expr, res)
		}
		if verifyHypergeometricAnswerByComplexAD(c.expr, "(11/10)*("+res+")", "x").Certifies() {
			t.Errorf("%q: tampered answer was certified", c.expr)
		}
		if elapsed := time.Since(start); elapsed > loadbudget.Scale(2*time.Minute) {
			t.Errorf("%q: %v, the pre-core entry was not taken", c.expr, elapsed)
		}
	}
}

// TestCubicEllipticFreeNumeratorPreCoreGuards: outermost requests with heuristics only, and only the family with a
// parameter radical (the scope of the hook; the theorem itself holds without one).
func TestCubicEllipticFreeNumeratorPreCoreGuards(t *testing.T) {
	expr, params := "(ee+f*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(a+b*x^3))", []string{"a", "b", "ee", "f"}
	if _, ok := cubicEllipticFreeNumeratorPreCoreOutcome(expr, "x", &IntegrateOptions{Params: params, AllowHeuristics: true, nestedWork: true}, nil); ok {
		t.Fatal("answered a nested request")
	}
	if _, ok := cubicEllipticFreeNumeratorPreCoreOutcome(expr, "x", &IntegrateOptions{Params: params}, nil); ok {
		t.Fatal("answered with heuristics off")
	}
	if _, ok := cubicEllipticFreeNumeratorPreCoreOutcome("(g+f*x)/((c+d*x)*sqrt(1+x^3))", "x",
		&IntegrateOptions{Params: []string{"c", "d", "f", "g"}, AllowHeuristics: true}, nil); ok {
		t.Fatal("took the pre-core entry without a parameter radical")
	}
	// The reparametrized image is admitted through the reparametrization's frame only: called directly it has
	// neither that frame nor a parameter radical. (TestCubicEllipticFreeNumeratorPipelineAnswers takes the frame.)
	if _, ok := cubicEllipticFreeNumeratorPreCoreOutcome("(ee+f*x)/((2^(2/3)*aRoot3+bRoot3*x)*sqrt(aRoot3^3+bRoot3^3*x^3))", "x",
		&IntegrateOptions{Params: []string{"aRoot3", "bRoot3", "ee", "f"}, AllowHeuristics: true}, nil); ok {
		t.Fatal("took the pre-core entry for an image outside the reparametrization")
	}
	if _, ok := cubicEllipticFreeNumeratorPreCoreOutcome("(2^(2/3)*a^(1/3)-2*b^(1/3)*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(a+b*x^3))", "x",
		&IntegrateOptions{Params: []string{"a", "b"}, AllowHeuristics: true}, nil); ok {
		t.Fatal("preempted the core on an elementary torsion row")
	}
}
