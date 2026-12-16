package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Exponential carrier times a rational function with non-affine poles (Ferratica-b15, RUBI 6.1.2
// sinh(a+b*(c+d*x)^(1/3))/x and /x^2): irreducible quadratic factors through the quadratic formula, repeated
// poles by a Hermite-type reduction. special_functions_ei_low_degree_poles.go.

// eiLowDegreeDirect runs the third attempt of tryIntegrateHyperexpRationalLinearPoleEi on its own.
func eiLowDegreeDirect(t *testing.T, expr string) (string, bool) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	residual, rate, carrier, ok := splitSingleHyperexpCarrier(parsed, "x")
	if !ok {
		t.Fatalf("%q: no single hyperexponential carrier", expr)
	}
	num, den, ok := splitProperRationalAST(residual, "x")
	if !ok {
		t.Fatalf("%q: residual is not a quotient", expr)
	}
	return tryIntegrateHyperexpRationalLowDegreePoleEi(num, den, rate, carrier, "x")
}

// requireEiAnswerCertified asserts the complex-AD certificate against the integrand and that an (11/10) copy is refused.
func requireEiAnswerCertified(t *testing.T, integrand, answer string) {
	t.Helper()
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("answer for %q is not certified by complex AD: %s (%s)", integrand, answer, ver.Details)
	}
	tampered := "(11/10)*(" + answer + ")"
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, tampered, "x"); ver.Certifies() {
		t.Fatalf("complex AD certified a tampered answer for %q: %s", integrand, tampered)
	}
}

type eiLowDegreeCase struct {
	integrand string
	params    []string
}

// The required cases, plus variations over the same family: a non-unit rate, a symbolic discriminant,
// an improper numerator (polynomial part), a mixed affine and quadratic denominator, higher multiplicities and
// a quartic denominator that splits into (x-s)(x+s)(x^2+s^2).
var eiLowDegreeCases = []eiLowDegreeCase{
	{"exp(x)/(x^2+1)", nil},
	{"exp(x)/(x^2-2)", nil},
	{"exp(x)/(x^2+x+1)", nil},
	{"exp(b*x)/(x^2+s*x+s^2)", []string{"b", "s"}},
	{"exp(x)/(x^2+1)^2", nil},
	{"exp(b*x)*x^2/(x^3-s^3)^2", []string{"b", "s"}},
	{"exp(b*x)*3*x^2/(x^3-s^3)", []string{"b", "s"}},
	{"exp(2*x)/(x^2+3)", nil},
	{"exp(-x)/(x^2+1)^2", nil},
	{"exp(x)/(x^2+1)^3", nil},
	{"exp(b*x)/(x^2+s)", []string{"b", "s"}},
	{"exp(b*x)/(x^2+s)^2", []string{"b", "s"}},
	{"exp(x)*x^3/(x^2+1)", nil},
	{"exp(b*x)*(x^4+1)/(x^2+s*x+s^2)", []string{"b", "s"}},
	{"exp(x)/((x-1)*(x^2+1))", nil},
	{"exp(x)/((x+1)^2*(x^2+1))", nil},
	{"exp(x)/(x^4-1)", nil},
	{"exp(b*x)/(x^4-s^4)", []string{"b", "s"}},
	{"exp(b*x)*(x+2)/(x^2+x+s)^2", []string{"b", "s"}},
	// Non-monic denominators: a numeric leading coefficient, a parametric one, and a constant content.
	{"exp(x)/(2*x^2+3)", nil},
	{"exp(b*x)/(s*x^2+1)^2", []string{"b", "s"}},
	{"exp(x)/(3*(x^2+1)^2)", nil},
}

// TestEiLowDegreePolesDirectAttemptCertified runs the new attempt alone: it must answer, the answer must name Ei,
// and complex AD must certify it against the integrand while refusing an (11/10) tamper.
func TestEiLowDegreePolesDirectAttemptCertified(t *testing.T) {
	for _, tc := range eiLowDegreeCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, ok := eiLowDegreeDirect(t, tc.integrand)
			if !ok || !strings.Contains(got, "Ei(") {
				t.Fatalf("the low-degree Ei attempt declined %q (got %q)", tc.integrand, got)
			}
			requireEiAnswerCertified(t, tc.integrand, got)
		})
	}
}

// TestEiLowDegreePolesThroughStringAPI is the same family through the public API (the pipeline order, the
// acceptance gate and the display layer included).
func TestEiLowDegreePolesThroughStringAPI(t *testing.T) {
	for _, tc := range eiLowDegreeCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("integrate %q: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) || !strings.Contains(got, "Ei(") {
				t.Fatalf("integrate %q = %q, want an Ei answer", tc.integrand, got)
			}
			requireEiAnswerCertified(t, tc.integrand, got)
		})
	}
}

// TestEiLowDegreePolesDeclineIrreducibleCubic: a denominator factor of degree 3 has roots that need a RootSum, so
// the attempt declines (no answer, no error). Numeric and one-parameter cubics, and a quartic with no splitting.
func TestEiLowDegreePolesDeclineIrreducibleCubic(t *testing.T) {
	for _, tc := range []eiLowDegreeCase{
		{"exp(x)/(x^3-2)", nil},
		{"exp(x)/(x^3+x+1)", nil},
		{"exp(x)/(x^3-s)", []string{"s"}},
		{"exp(x)/(x^4+1)", nil},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			if got, ok := eiLowDegreeDirect(t, tc.integrand); ok {
				t.Fatalf("the low-degree Ei attempt answered %q with %q, want a decline", tc.integrand, got)
			}
			got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("integrate %q: %v", tc.integrand, err)
			}
			if strings.Contains(got, "Ei(") && !IsNoElementaryAnswerOutput(got) {
				t.Fatalf("integrate %q = %q: an Ei answer for an irreducible cubic pole", tc.integrand, got)
			}
		})
	}
}

// TestEiLowDegreePolesElementaryAnswerStaysWithTheCore: when the Hermite reduction leaves no simple pole the
// integral is elementary; this attempt must not ship it (the exact core owns its spelling), and the pipeline
// still answers it. D(exp(x)/(1+x^2)) = exp(x)*(x^2-2*x+1)/(x^2+1)^2.
func TestEiLowDegreePolesElementaryAnswerStaysWithTheCore(t *testing.T) {
	const integrand = "exp(x)*(x^2-2*x+1)/(x^2+1)^2"
	if got, ok := eiLowDegreeDirect(t, integrand); ok {
		t.Fatalf("the Ei attempt shipped an elementary integral: %q", got)
	}
	got, err := IntegrateStringWithParams(integrand, "x", nil)
	if err != nil || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("integrate %q = %q (err %v)", integrand, got, err)
	}
	if strings.Contains(got, "Ei(") {
		t.Fatalf("an elementary integral came back with Ei: %q", got)
	}
	requireEiAnswerCertified(t, integrand, got)
}

// TestEiLowDegreePolesAffineAnswersUnchanged: the affine-pole attempts run first, so an integrand they answer
// keeps exactly their output (simple, repeated and parametric split poles). The new attempt is never consulted.
func TestEiLowDegreePolesAffineAnswersUnchanged(t *testing.T) {
	for _, in := range []string{"exp(x)/x", "exp(x)/x^2", "exp(x)/(x^2-1)", "exp(b*x)/(x^2-s^2)", "exp(2*x)/((x-1)^2*(x+3))"} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", in, errs)
		}
		residual, rate, carrier, okS := splitSingleHyperexpCarrier(parsed, "x")
		num, den, okQ := splitProperRationalAST(residual, "x")
		if !okS || !okQ {
			t.Fatalf("%q: not a carrier times a quotient", in)
		}
		want, ok := tryIntegrateExpRationalDistinctSimplePoleEi(residual, rate, "x")
		if !ok {
			data, okB := buildHyperexpAffinePartialFractions(residual, num, den, "x")
			if !okB {
				t.Fatalf("%q: neither affine attempt answers it", in)
			}
			if want, ok = formatHyperexpAffinePartialFractionIntegral(data, rate, carrier, "x"); !ok {
				t.Fatalf("%q: the affine partial-fraction attempt could not format", in)
			}
		}
		if got, okD := tryIntegrateHyperexpRationalLinearPoleEi(parsed, "x"); !okD || got != want {
			t.Errorf("%s: dispatcher %q (ok=%v), want the affine attempt's %q", in, got, okD, want)
		}
	}
}

// TestSplitSquarefreeOverParameterField: y^3 - s^3 = (y - s)(y^2 + s*y + s^2) over Q(s); an irreducible cubic is
// one factor; the product identity is exact either way.
func TestSplitSquarefreeOverParameterField(t *testing.T) {
	for _, tc := range []struct {
		poly    string
		degrees []int
	}{
		{"x^3-s^3", []int{1, 2}},
		{"x^4-s^4", []int{1, 1, 2}},
		{"x^3-2", []int{3}},
		{"x^3-s", []int{3}},
		{"x^4-1", []int{1, 1, 2}},
	} {
		parsed, errs := parser.Parse(tc.poly)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", tc.poly, errs)
		}
		q, err := BuildPolyOverField(parsed, "x")
		if err != nil {
			t.Fatalf("build %q: %v", tc.poly, err)
		}
		factors, unit, ok := splitSquarefreeOverParameterField(q, "x")
		if !ok {
			t.Fatalf("%s: could not split", tc.poly)
		}
		product := NewPolyOverFieldConst(unit)
		degrees := map[int]int{}
		for _, f := range factors {
			product = product.Mul(f)
			degrees[f.Degree()]++
		}
		if !product.Sub(q).IsZero() {
			t.Errorf("%s: unit*product != q", tc.poly)
		}
		want := map[int]int{}
		for _, d := range tc.degrees {
			want[d]++
		}
		for d, n := range want {
			if degrees[d] != n {
				t.Errorf("%s: factor degrees %v, want %v", tc.poly, degrees, want)
				break
			}
		}
	}
}

// TestLinearRadicalOffsetRootAcceptGate: the offset-root fallback ships an answer only when the check against the
// ORIGINAL integrand accepts it. It once discarded the accept flag, so a refuted answer shipped under a "Match" label.
func TestLinearRadicalOffsetRootAcceptGate(t *testing.T) {
	const integrand = "cosh(sqrt(c+x))/x"
	ans, _, ok := linearRadicalOffsetRootCompute(integrand, "x", []string{"c"})
	if !ok {
		t.Fatalf("route declined %s", integrand)
	}
	if _, accepted := linearRadicalOffsetRootAccept(integrand, ans, "x"); !accepted {
		t.Fatalf("the gate refused the correct answer %s", ans)
	}
	for _, wrong := range []string{"(11/10)*(" + ans + ")", "(" + ans + ")+x"} {
		if ver, accepted := linearRadicalOffsetRootAccept(integrand, wrong, "x"); accepted {
			t.Fatalf("the gate accepted a wrong answer %s (verification %v)", wrong, ver)
		}
	}
}

// TestRubiHyperbolicSineCubeRootOffset: RUBI 6.1.2, the two rows the cube-root pullback could not finish
// (Undecided before the quadratic factor of y^3 - s^3 was taken by the Ei route). Each answer must be equivalent to
// RUBI's, certified by complex AD against the original integrand, and a 11/10 tamper must be refused by both.
func TestRubiHyperbolicSineCubeRootOffset(t *testing.T) {
	rows := []struct{ integrand, expected string }{
		{"sinh(a+b*(c+d*x)^(1/3))/x",
			"-cosh(a+b*c^(1/3))*Shi(b*(c^(1/3)-(c+d*x)^(1/3)))-cosh(a+(-1)^(2/3)*b*c^(1/3))*Shi(b*((-1)^(2/3)*c^(1/3)-(c+d*x)^(1/3)))+cosh(a-(-1)^(1/3)*b*c^(1/3))*Shi(b*((-1)^(1/3)*c^(1/3)+(c+d*x)^(1/3)))+Chi(b*(c^(1/3)-(c+d*x)^(1/3)))*sinh(a+b*c^(1/3))+Chi(b*((-1)^(1/3)*c^(1/3)+(c+d*x)^(1/3)))*sinh(a-(-1)^(1/3)*b*c^(1/3))+Chi(-b*((-1)^(2/3)*c^(1/3)-(c+d*x)^(1/3)))*sinh(a+(-1)^(2/3)*b*c^(1/3))"},
		{"sinh(a+b*(c+d*x)^(1/3))/x^2",
			"1/3*b*d*Chi(b*(c^(1/3)-(c+d*x)^(1/3)))*cosh(a+b*c^(1/3))/c^(2/3)-1/3*(-1)^(1/3)*b*d*Chi(b*((-1)^(1/3)*c^(1/3)+(c+d*x)^(1/3)))*cosh(a-(-1)^(1/3)*b*c^(1/3))/c^(2/3)+1/3*(-1)^(2/3)*b*d*Chi(-b*((-1)^(2/3)*c^(1/3)-(c+d*x)^(1/3)))*cosh(a+(-1)^(2/3)*b*c^(1/3))/c^(2/3)-1/3*b*d*Shi(b*(c^(1/3)-(c+d*x)^(1/3)))*sinh(a+b*c^(1/3))/c^(2/3)-1/3*(-1)^(1/3)*b*d*Shi(b*((-1)^(1/3)*c^(1/3)+(c+d*x)^(1/3)))*sinh(a-(-1)^(1/3)*b*c^(1/3))/c^(2/3)-1/3*(-1)^(2/3)*b*d*Shi(b*((-1)^(2/3)*c^(1/3)-(c+d*x)^(1/3)))*sinh(a+(-1)^(2/3)*b*c^(1/3))/c^(2/3)-sinh(a+b*(c+d*x)^(1/3))/x"},
	}
	params := []string{"a", "b", "c", "d"}
	for _, r := range rows {
		r := r
		t.Run(r.integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(r.integrand, "x", params)
			if err != nil || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("integrate %s = %q (err %v)", r.integrand, got, err)
			}
			if !RubiResultEquivalent(r.integrand, "x", got, r.expected) {
				t.Fatalf("integrate %s = %s, not equivalent to RUBI's %s", r.integrand, got, r.expected)
			}
			requireEiAnswerCertified(t, r.integrand, got)
			if RubiResultEquivalent(r.integrand, "x", "(11/10)*("+got+")", r.expected) {
				t.Fatalf("the comparator accepted a tampered answer for %s", r.integrand)
			}
		})
	}
}
