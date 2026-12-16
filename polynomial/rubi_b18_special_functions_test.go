package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// b18Family is one route's rows: each integrand has a representative of a family of RUBI 7.4-8.9 and its
// neighbours in order and argument, so a fix for one row cannot pass by matching its text.
var b18Families = []struct {
	name string
	rows []struct {
		integrand string
		params    []string
	}
}{
	{"by parts over Si and Ci", []struct {
		integrand string
		params    []string
	}{
		{"Si(b*x)^2", []string{"b"}},
		{"x*Ci(a+b*x)^2", []string{"a", "b"}},
		{"Si(a+b*x)/x^2", []string{"a", "b"}},
		{"Si(2*x)*sin(5*x)", nil},
		{"Ci(c+d*x)*cos(a+b*x)", []string{"a", "b", "c", "d"}},
		{"x^2*Ci(b*x)*sin(b*x)", []string{"b"}},
		{"Si(b*x)*sin(b*x)/x^3", []string{"b"}},
	}},
	{"by parts over Shi and Chi", []struct {
		integrand string
		params    []string
	}{
		{"Shi(b*x)^2", []string{"b"}},
		{"x^2*Chi(a+b*x)^2", []string{"a", "b"}},
		{"Shi(2*x)*sinh(5*x)", nil},
		{"Chi(c+d*x)*cosh(a+b*x)", []string{"a", "b", "c", "d"}},
		{"cosh(b*x)*Shi(b*x)/x^2", []string{"b"}},
	}},
	{"by parts over Ei and li", []struct {
		integrand string
		params    []string
	}{
		{"Ei(b*x)^2", []string{"b"}},
		{"x*Ei(a+b*x)^2", []string{"a", "b"}},
		{"Ei(b*x)/x^3", []string{"b"}},
		{"e^(a+b*x)*x*Ei(c+d*x)", []string{"a", "b", "c", "d", "e"}},
		{"Li(b*x)/x^3", []string{"b"}},
		{"x^2*Li(a+b*x)", []string{"a", "b"}},
	}},
	{"E_n over E_1", []struct {
		integrand string
		params    []string
	}{
		{"Ei(1,b*x)/x^4", []string{"b"}},
		{"x^3*Ei(-3,b*x)", []string{"b"}},
		{"Ei(3,b*x)/x", []string{"b"}},
		{"(c+d*x)^3*Ei(3,a+b*x)", []string{"a", "b", "c", "d"}},
		{"Ei(-2,a+b*x)/(c+d*x)^3", []string{"a", "b", "c", "d"}},
	}},
	{"upper incomplete gamma", []struct {
		integrand string
		params    []string
	}{
		{"GAMMA(1,a*x)", []string{"a"}},
		{"x*GAMMA(0,a*x)", []string{"a"}},
		{"GAMMA(-2,a*x)/x^4", []string{"a"}},
		{"x^100*GAMMA(2,a*x)", []string{"a"}},
		{"x^100*GAMMA(1/2,a*x)", []string{"a"}},
		{"GAMMA(1/2,a*x)/x^3", []string{"a"}},
		{"GAMMA(2,a+b*x)/x^(1/3)", []string{"a", "b"}},
		{"(c+d*x)^3*GAMMA(-2,a+b*x)", []string{"a", "b", "c", "d"}},
	}},
	{"Fresnel integrals", []struct {
		integrand string
		params    []string
	}{
		{"FresnelS(b*x)^2", []string{"b"}},
		{"x^7*FresnelC(b*x)", []string{"b"}},
		{"FresnelS(b*x)/x^4", []string{"b"}},
		{"x*cos(1/2*pi*b^2*x^2)*FresnelS(b*x)", []string{"b"}},
		{"FresnelC(a+b*x)^2", []string{"a", "b"}},
	}},
	{"polygamma and Hurwitz zeta", []struct {
		integrand string
		params    []string
	}{
		{"(c+d*x)^3*lnGAMMA(a+b*x)", []string{"a", "b", "c", "d"}},
		{"log(GAMMA(a+b*x))", []string{"a", "b"}},
		{"x^2*Psi(1,a+b*x)", []string{"a", "b"}},
		{"x*Zeta(s,a+b*x)", []string{"a", "b", "s"}},
		{"x^2*Zeta(2,a+b*x)", []string{"a", "b"}},
		{"Zeta(s,a+b*x)/x^2+b*s*Zeta(1+s,a+b*x)/x", []string{"a", "b", "s"}},
	}},
	{"Lambert W", []struct {
		integrand string
		params    []string
	}{
		{"x^3*ProductLog(a*x)", []string{"a"}},
		{"ProductLog(a*x)^2/x^5", []string{"a"}},
		{"1/ProductLog(a+b*x)^3", []string{"a", "b"}},
		{"x^2/(1+ProductLog(a/x))", []string{"a"}},
		{"ProductLog(a/x^(1/5))^4", []string{"a"}},
		{"sqrt(c*ProductLog(a*x^2))", []string{"a", "c"}},
		{"x*(c*ProductLog(a*x))^p", []string{"a", "c", "p"}},
		{"ProductLog(a*x^(1/(1-p)))^p", []string{"a", "p"}},
	}},
	{"unspecified functions", []struct {
		integrand string
		params    []string
	}{
		{"Derivative(3)(f)(x)", []string{"f"}},
		{"(a+b*Derivative(1)(f)(x))*Derivative(2)(f)(x)", []string{"a", "b", "f"}},
		{"(g(x)*Derivative(1)(f)(x)-f(x)*Derivative(1)(g)(x))/(f(x)^2+g(x)^2)", []string{"f", "g"}},
		{"(g(x)*Derivative(1)(f)(x)+f(x)*Derivative(1)(g)(x))/(a+b*f(x)^3*g(x)^3)", []string{"a", "b", "f", "g"}},
		{"f(x)*(2*g(x)*Derivative(1)(f)(x)+f(x)*Derivative(1)(g)(x))/(a+b*f(x)^4*g(x)^2)", []string{"a", "b", "f", "g"}},
		{"f(x)*Derivative(1)(F)(f(x)^2*g(x))*(2*g(x)*Derivative(1)(f)(x)+f(x)*Derivative(1)(g)(x))", []string{"F", "f", "g"}},
		{"b^3*F^(a+b*x)*f(x)*log(F)^3+F^(a+b*x)*Derivative(3)(f)(x)", []string{"F", "a", "b", "f"}},
		{"cos(a+b*x)*f(x)/b^2+cos(a+b*x)*Derivative(-2)(f)(x)", []string{"a", "b", "f"}},
	}},
	{"exp of acoth as one radical", []struct {
		integrand string
		params    []string
	}{
		{"e^(1/4*acoth(a*x))", []string{"a", "e"}},
		{"e^(1/2*acoth(a*x))*x^3", []string{"a", "e"}},
		{"x^4/e^(5/2*acoth(a*x))", []string{"a", "e"}},
		{"e^acoth(a*x)*(c-a*c*x)", []string{"a", "c", "e"}},
		{"e^acoth(a*x)*(c-c/(a*x))^p", []string{"a", "c", "e", "p"}},
		{"(c-c/(a*x))^p/e^(2*p*acoth(a*x))", []string{"a", "c", "e", "p"}},
	}},
	{"exp of asech and acsch", []struct {
		integrand string
		params    []string
	}{
		{"e^asech(a*x)/x^2", []string{"a", "e"}},
		{"x^3/e^asech(a*x)", []string{"a", "e"}},
		{"e^(2*asech(a*x))/x^3", []string{"a", "e"}},
		{"e^acsch(a*x)*x^3", []string{"a", "e"}},
		{"1/(e^acsch(a*x)*x^2)", []string{"a", "e"}},
	}},
	{"asech and acsch by parts and by theta", []struct {
		integrand string
		params    []string
	}{
		{"x^3*(a+b*asech(c*x))", []string{"a", "b", "c"}},
		{"(a+b*asech(c*x))^2/x^3", []string{"a", "b", "c"}},
		{"(a+b*acsch(c*x))^2/x^4", []string{"a", "b", "c"}},
		{"1/(x^2*(a+b*asech(c*x)))", []string{"a", "b", "c"}},
		{"1/(x^3*(a+b*acsch(c*x))^2)", []string{"a", "b", "c"}},
		{"x*(a+b*asech(c*x))*sqrt(d+f*x^2)", []string{"a", "b", "c", "d", "f"}},
		{"x^2*asech(sqrt(x))", nil},
		{"asech(1/x)", nil},
	}},
}

// Every row is answered, its answer is certified, and the 11/10 copy of the answer is not: a check that
// passes everything would pass the copy too.
func TestRubiBatch18FamiliesAreAnsweredAndCertified(t *testing.T) {
	for _, family := range b18Families {
		t.Run(family.name, func(t *testing.T) {
			for _, row := range family.rows {
				answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
				if err != nil {
					t.Errorf("%s: %v", row.integrand, err)
					continue
				}
				if IsNoElementaryAnswerOutput(answer) {
					t.Errorf("%s: no answer: %s", row.integrand, answer)
					continue
				}
				if !RubiResultEquivalent(row.integrand, "x", answer, "unrelated-reference") {
					t.Errorf("%s: answer not certified: %s", row.integrand, answer)
				}
				if answerHasRootSum(answer) {
					continue // the root-sum checks have their own tamper tests
				}
				if RubiResultEquivalent(row.integrand, "x", "(11/10)*("+answer+")", "unrelated-reference") {
					t.Errorf("%s: an 11/10 copy of the answer was accepted", row.integrand)
				}
			}
		})
	}
}

// GAMMA(s, z) is the upper incomplete function, as RUBI and the standard notation have it: the answer
// to Gamma(1, a*x) = exp(-a*x) is exp itself, with no Gamma left. The lower-case gamma(s, z) keeps its reading.
func TestCapitalGammaIsTheUpperIncompleteFunction(t *testing.T) {
	answer, err := IntegrateStringWithParams("GAMMA(1,a*x)", "x", []string{"a"})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(answer, "amma") {
		t.Errorf("Gamma(1, a*x) is exp(-a*x), got %s", answer)
	}
	if !verifyDerivativeMatches(t, "-exp(-a*x)/a", "GAMMA(1,a*x)") {
		t.Error("complex AD reads GAMMA(1, u) as something other than exp(-u)")
	}
	// The small gamma keeps the lower-incomplete reading: the two spellings build different functions.
	build := func(text string) string {
		fb := NewFieldBuilder("x")
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		rf, buildErr := fb.Build(parsed)
		if buildErr != nil {
			t.Fatalf("%s: %v", text, buildErr)
		}
		return rf.String()
	}
	if build("gamma(2,x)") == build("GAMMA(2,x)") {
		t.Error("gamma(2,x) and GAMMA(2,x) build the same function")
	}
}

func verifyDerivativeMatches(t *testing.T, answer, integrand string) bool {
	t.Helper()
	return verifyHypergeometricAnswerByComplexAD(integrand, answer, "x").Certifies()
}

// An integrand the routes decline, with the core not run on it, is a decline: no error, no empty text, no verdict.
func TestSkippedCorePrintsADecline(t *testing.T) {
	answer, err := IntegrateStringWithParams("(a+b*acsch(c*x))/(x*sqrt(d+f*x))", "x", []string{"a", "b", "c", "d", "f"})
	if err != nil {
		t.Fatal(err)
	}
	if answer != UndecidedIntegralText {
		t.Errorf("got %q", answer)
	}
	// GammaInc is the core's own spelling and keeps the core.
	if sfbpSkipsCore("GammaInc(1/2,x)/x", "x") {
		t.Error("GammaInc skipped the core")
	}
	if !sfbpSkipsCore("GAMMA(1/2,x)/x", "x") || !sfbpSkipsCore("asech(x)/x", "x") {
		t.Error("capital GAMMA and asech should skip the core")
	}
}

// An integrand near 1e-30 at every sample is still compared: the check must not pass a wrong answer because the
// values are tiny, and must pass the right one.
func TestComplexADComparesTinyIntegrandsRelatively(t *testing.T) {
	const integrand = "x^100"
	if !verifyHypergeometricAnswerByComplexAD(integrand, "x^101/101", "x").Certifies() {
		t.Error("x^101/101 not certified for x^100")
	}
	if verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*x^101/101", "x").Certifies() {
		t.Error("an 11/10 copy of x^101/101 was certified for x^100")
	}
}

func TestDerivativeChainParsesAndPrintsBack(t *testing.T) {
	for _, text := range []string{"Derivative(1)(f)(x)", "Derivative(-2)(g)(a + b*x)", "Derivative(3)(F)(f(x)*g(x))"} {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("%q: %v", text, errs)
		}
		printed := formatExpr(parsed)
		if !strings.HasPrefix(printed, "Derivative(") || strings.Count(printed, ")(") != 2 {
			t.Errorf("%q prints as %q", text, printed)
		}
		again, errs := parser.Parse(printed)
		if len(errs) > 0 {
			t.Fatalf("%q does not parse back: %v", printed, errs)
		}
		if formatExpr(again) != printed {
			t.Errorf("%q does not round-trip: %q", printed, formatExpr(again))
		}
	}
	// A chain is Derivative's alone: elsewhere a second group stays an implicit product.
	parsed, errs := parser.Parse("sin(x)(y)")
	if len(errs) > 0 {
		t.Fatalf("sin(x)(y): %v", errs)
	}
	if printed := formatExpr(parsed); strings.Contains(printed, ")(") {
		t.Errorf("sin(x)(y) prints as %q", printed)
	}
}

func TestInstantiatedAbstractFunctionsDifferentiateByTheChainRule(t *testing.T) {
	for _, family := range []afInstanceFamily{{terms: 3, seed: 0}, {terms: 3, seed: 1}, {terms: 6, seed: 0}} {
		instance := func(text string) string {
			out, ok := instantiateAbstractFunctions(text, family)
			if !ok {
				t.Fatalf("%s not instantiated", text)
			}
			return out
		}
		if !verifyHypergeometricAnswerByComplexAD(instance("Derivative(2)(f)(x)"), instance("Derivative(1)(f)(x)"), "x").Certifies() {
			t.Errorf("D of f' is not f'' in the instance %+v", family)
		}
		if !verifyHypergeometricAnswerByComplexAD(instance("f(x)"), instance("Derivative(-1)(f)(x)"), "x").Certifies() {
			t.Errorf("D of the primitive of f is not f in the instance %+v", family)
		}
	}
	if hasAbstractFunctionCall("sin(x)+exp(x)+Si(x)+e^x") {
		t.Error("named functions read as unspecified")
	}
	if !hasAbstractFunctionCall("1+f(x)") || !hasAbstractFunctionCall("Derivative(1)(g)(x)") {
		t.Error("unspecified functions not seen")
	}
}

func TestQuadraticRootSumsExpandToTheTwoRoots(t *testing.T) {
	// Sigma_{z: z^2 - 4 = 0} z*log(x - z) = 2*log(x-2) - 2*log(x+2), whose derivative is 8/(x^2-4).
	answer := "Σ_{z: z^2 - 4 = 0} z*log(x - z)"
	explicit, ok := expandQuadraticRootSums(answer)
	if !ok {
		t.Fatal("not expanded")
	}
	if !verifyHypergeometricAnswerByComplexAD("8/(x^2-4)", explicit, "x").Certifies() {
		t.Errorf("wrong expansion: %s", explicit)
	}
	if verifyHypergeometricAnswerByComplexAD("9/(x^2-4)", answer, "x").Certifies() {
		t.Error("certified the wrong integrand")
	}
	if _, ok := expandQuadraticRootSums("Σ_{z: z^3 - 4 = 0} z*log(x - z)"); ok {
		t.Error("a cubic was expanded")
	}
}
