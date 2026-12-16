package polynomial

import (
	"math"
	"strings"
	"testing"
)

// Ferratica-at9jm.3: polygamma of a symbolic order and powers of Gamma (RUBI batch 18, 8.6).
//
//	int P(x)*psi^(n)(a+b*x) dx = sum_k (-1)^k P^(k)(x)*psi^(n-1-k)(a+b*x)/b^(k+1)   (NIST 5.15, tabular by parts)
//	int Gamma(u)^n*psi(u)*D(u) dx = Gamma(u)^n/n                                     (NIST 5.2.2, chain rule)
//	Factorial(z) = Gamma(1+z)                                                         (NIST 5.4.1)

// at9jm3Row is one integrand with RUBI's (or a hand-derived) antiderivative.
type at9jm3Row struct {
	integrand string
	params    []string
	expected  string
}

// The seven rows of fam_P (TestRubiMaximasyntaxtestfiles8SpecialFunctions86Parametric, lines 217-220,
// 230-232), with RUBI's answers.
var at9jm3FamilyRows = []at9jm3Row{
	{"(c+d*x)^3*Psi(n,a+b*x)", []string{"a", "b", "c", "d", "n"},
		"-6*d^3*Psi(-4+n,a+b*x)/b^4+6*d^2*(c+d*x)*Psi(-3+n,a+b*x)/b^3-3*d*(c+d*x)^2*Psi(-2+n,a+b*x)/b^2+(c+d*x)^3*Psi(-1+n,a+b*x)/b"},
	{"(c+d*x)^2*Psi(n,a+b*x)", []string{"a", "b", "c", "d", "n"},
		"2*d^2*Psi(-3+n,a+b*x)/b^3-2*d*(c+d*x)*Psi(-2+n,a+b*x)/b^2+(c+d*x)^2*Psi(-1+n,a+b*x)/b"},
	{"(c+d*x)*Psi(n,a+b*x)", []string{"a", "b", "c", "d", "n"},
		"-d*Psi(-2+n,a+b*x)/b^2+(c+d*x)*Psi(-1+n,a+b*x)/b"},
	{"Psi(n,a+b*x)", []string{"a", "b", "n"}, "Psi(-1+n,a+b*x)/b"},
	{"Psi(n,a+b*x)/x^2-b*Psi(1+n,a+b*x)/x", []string{"a", "b", "n"}, "-Psi(n,a+b*x)/x"},
	{"GAMMA(a+b*x)^n*Psi(0,a+b*x)", []string{"a", "b", "n"}, "GAMMA(a+b*x)^n/(b*n)"},
	{"Factorial(a+b*x)^n*Psi(0,1+a+b*x)", []string{"a", "b", "n"}, "Factorial(a+b*x)^n/(b*n)"},
}

// Variations of the same rules: other orders and order parameters, a negative slope, a non-affine argument,
// a power of Gamma in the denominator, other spellings of psi, and integer powers.
var at9jm3VariationRows = []at9jm3Row{
	{"x^2*Psi(n+2,a-b*x)", []string{"a", "b", "n"},
		"-x^2*Psi(n+1,a-b*x)/b-2*x*Psi(n,a-b*x)/b^2-2*Psi(n-1,a-b*x)/b^3"},
	{"(c-d*x)^2*Psi(m,b*x)", []string{"b", "c", "d", "m"},
		"(c-d*x)^2*Psi(m-1,b*x)/b+2*d*(c-d*x)*Psi(m-2,b*x)/b^2+2*d^2*Psi(m-3,b*x)/b^3"},
	{"x*Psi(3+n,x)", []string{"n"}, "x*Psi(n+2,x)-Psi(n+1,x)"},
	{"x^4*Psi(n,x)", []string{"n"},
		"x^4*Psi(n-1,x)-4*x^3*Psi(n-2,x)+12*x^2*Psi(n-3,x)-24*x*Psi(n-4,x)+24*Psi(n-5,x)"},
	{"Psi(n,x)/x^2-Psi(n+1,x)/x", []string{"n"}, "-Psi(n,x)/x"},
	{"GAMMA(a-b*x)^n*Psi(0,a-b*x)", []string{"a", "b", "n"}, "-GAMMA(a-b*x)^n/(b*n)"},
	{"GAMMA(x)^2*Psi(0,x)", nil, "GAMMA(x)^2/2"},
	{"Psi(0,a+b*x)/GAMMA(a+b*x)^n", []string{"a", "b", "n"}, "-1/(b*n*GAMMA(a+b*x)^n)"},
	{"x*GAMMA(x^2)^n*Psi(0,x^2)", []string{"n"}, "GAMMA(x^2)^n/(2*n)"},
	{"c*GAMMA(a+b*x)^(n+1)*digamma(a+b*x)", []string{"a", "b", "c", "n"}, "c*GAMMA(a+b*x)^(n+1)/(b*(n+1))"},
	{"Factorial(x)^3*Psi(0,x+1)", nil, "Factorial(x)^3/3"},
	{"Factorial(a-b*x)^n*Psi(0,1+a-b*x)", []string{"a", "b", "n"}, "-Factorial(a-b*x)^n/(b*n)"},
}

func at9jm3CheckRows(t *testing.T, rows []at9jm3Row) {
	t.Helper()
	for _, row := range rows {
		answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
		if err != nil {
			t.Errorf("%s: %v", row.integrand, err)
			continue
		}
		if IsNoElementaryAnswerOutput(answer) {
			t.Errorf("%s: no answer: %s", row.integrand, answer)
			continue
		}
		// The harness check against RUBI's answer, and against an unrelated reference: the certificate is of
		// the answer against the integrand, not a comparison of texts.
		if !RubiResultEquivalent(row.integrand, "x", answer, row.expected) {
			t.Errorf("%s: answer %s not certified against %s", row.integrand, answer, row.expected)
		}
		if !RubiResultEquivalent(row.integrand, "x", answer, "unrelated-reference") {
			t.Errorf("%s: answer %s not certified by itself", row.integrand, answer)
		}
		// The reference itself is an antiderivative under the same check, and an 11/10 copy of either is not.
		if !RubiResultEquivalent(row.integrand, "x", row.expected, "unrelated-reference") {
			t.Errorf("%s: the reference %s is not certified", row.integrand, row.expected)
		}
		for _, wrong := range []string{"(11/10)*(" + answer + ")", "(11/10)*(" + row.expected + ")"} {
			if RubiResultEquivalent(row.integrand, "x", wrong, "unrelated-reference") {
				t.Errorf("%s: the tampered answer %s was accepted", row.integrand, wrong)
			}
		}
	}
}

func TestRubiB18PolygammaFamilyAt9jm3(t *testing.T) {
	at9jm3CheckRows(t, at9jm3FamilyRows)
}

func TestRubiB18PolygammaVariationsAt9jm3(t *testing.T) {
	at9jm3CheckRows(t, at9jm3VariationRows)
}

// A symbolic order is bound to integers in the check, and the bound check still refutes a wrong order:
// psi^(n) in place of psi^(n-1), one wrong term of the cubic, and a sign error.
func TestPolyGammaOrderBindingRefutesWrongOrderAt9jm3(t *testing.T) {
	cases := []struct {
		integrand, answer string
		certifies         bool
	}{
		{"Psi(n,a+b*x)", "Psi(-1+n,a+b*x)/b", true},
		{"Psi(n,a+b*x)", "Psi(n,a+b*x)/b", false},
		{"Psi(n,a+b*x)", "Psi(-2+n,a+b*x)/b", false},
		{"Psi(n,a+b*x)", "-Psi(-1+n,a+b*x)/b", false},
		{"(c+d*x)^3*Psi(n,a+b*x)",
			"-6*d^3*Psi(-4+n,a+b*x)/b^4+6*d^2*(c+d*x)*Psi(-3+n,a+b*x)/b^3-3*d*(c+d*x)^2*Psi(-2+n,a+b*x)/b^2+(c+d*x)^3*Psi(-1+n,a+b*x)/b", true},
		{"(c+d*x)^3*Psi(n,a+b*x)",
			"-6*d^3*Psi(-3+n,a+b*x)/b^4+6*d^2*(c+d*x)*Psi(-3+n,a+b*x)/b^3-3*d*(c+d*x)^2*Psi(-2+n,a+b*x)/b^2+(c+d*x)^3*Psi(-1+n,a+b*x)/b", false},
		{"(c+d*x)^3*Psi(n,a+b*x)",
			"6*d^3*Psi(-4+n,a+b*x)/b^4+6*d^2*(c+d*x)*Psi(-3+n,a+b*x)/b^3-3*d*(c+d*x)^2*Psi(-2+n,a+b*x)/b^2+(c+d*x)^3*Psi(-1+n,a+b*x)/b", false},
		{"Psi(n,a+b*x)/x^2-b*Psi(1+n,a+b*x)/x", "-Psi(n+1,a+b*x)/x", false},
	}
	for _, c := range cases {
		ver := verifyHypergeometricAnswerByComplexAD(c.integrand, c.answer, "x")
		if ver.Certifies() != c.certifies {
			t.Errorf("%s with %s: certifies=%v, want %v (%s)", c.integrand, c.answer, ver.Certifies(), c.certifies, ver.Details)
		}
		// A wrong order is refuted, not merely left inconclusive: the bound samples are defined.
		if !c.certifies && !ver.Refuted() {
			t.Errorf("%s with %s: a wrong answer was not refuted (%s)", c.integrand, c.answer, ver.Details)
		}
	}
}

// The binding gives every order an integer value inside the evaluator's range, starts the two sets at
// different orders, leaves the other parameters alone, and leaves a set unbound when no integer fits.
func TestPolyGammaOrderBindingRuleAt9jm3(t *testing.T) {
	ia := mustParseOrNil("(c+d*x)^3*Psi(n,a+b*x)")
	aa := mustParseOrNil("Psi(n-4,a+b*x)+Psi(n-1,a+b*x)")
	names, sets, ok := hypergeometricFreeParams("x", ia, aa)
	if !ok || len(sets) != 2 {
		t.Fatalf("free params: %v %v %v", names, sets, ok)
	}
	var bound []float64
	for k, set := range sets {
		n := real(set["n"])
		if n != math.Round(n) || imag(set["n"]) != 0 {
			t.Errorf("set %d: n = %v is not an integer", k, set["n"])
		}
		for _, shift := range []float64{-4, 0} {
			if o := n + shift; o < polyGammaMinBoundOrder || o > polyGammaMaxBoundOrder {
				t.Errorf("set %d: order %v out of range", k, o)
			}
		}
		if real(set["a"]) != hypergeometricVerifyParamSets[k][0] {
			t.Errorf("set %d: a was moved to %v", k, set["a"])
		}
		bound = append(bound, n)
	}
	if bound[0] == bound[1] {
		t.Errorf("both sets bind n = %v", bound[0])
	}
	// n and n+50 never both fit in [-20, 29]: the set keeps its table value of n, and a correct answer is left
	// inconclusive (declining is not a proof), neither certified nor refuted.
	far := mustParseOrNil("Psi(n,x)+Psi(n+50,x)")
	_, farSets, _ := hypergeometricFreeParams("x", far)
	for k, set := range farSets {
		if real(set["n"]) != hypergeometricVerifyParamSets[k][0] {
			t.Errorf("set %d: n bound to %v although n and n+50 cannot both be in range", k, set["n"])
		}
	}
	if ver := verifyHypergeometricAnswerByComplexAD("Psi(n,x)+Psi(n+50,x)", "Psi(n-1,x)+Psi(n+49,x)", "x"); ver.Certifies() || ver.Refuted() {
		t.Errorf("orders that cannot all be bound gave a verdict: %s", ver.Details)
	}
	// n and n+40 do fit (n = -11 gives -11 and 29), and the bound pair certifies.
	if ver := verifyHypergeometricAnswerByComplexAD("Psi(n+40,x)", "Psi(n+39,x)", "x"); !ver.Certifies() {
		t.Errorf("Psi(n+39, x) not certified for Psi(n+40, x): %s", ver.Details)
	}
	// No Psi order, no binding: the tables are unchanged.
	_, plain, _ := hypergeometricFreeParams("x", mustParseOrNil("x^n*Zeta(n,x)"))
	for k, set := range plain {
		if real(set["n"]) != hypergeometricVerifyParamSets[k][0] {
			t.Errorf("set %d: n of a Zeta order was bound: %v", k, set["n"])
		}
	}
}

// Integrands the rules do not cover are declined, never answered by a false rule.
func TestPolygammaGammaPowerDeclinesAt9jm3(t *testing.T) {
	declined := []string{
		"x*GAMMA(a+b*x)^n*Psi(0,a+b*x)", // the cofactor is not constant
		"GAMMA(a+b*x)^n*Psi(0,c+b*x)",   // psi of another argument
		"GAMMA(a+b*x)^n*Psi(1,a+b*x)",   // trigamma, not D Gamma/Gamma
		"GAMMA(a+b*x)*GAMMA(c+d*x)*Psi(0,a+b*x)",
		"GAMMA(a+b*x)^n",
	}
	for _, e := range declined {
		parsed := mustParseOrNil(e)
		engine := &gpcrEngine{variable: "x", params: []string{"a", "b", "c", "d", "n"}}
		if answer, ok := engine.answer(parsed); ok {
			t.Errorf("%s: the chain rule answered %s", e, answer)
		}
	}
	// p = 0: psi(u)*D(u) alone is lnGamma, the by-parts route's answer, not this one's.
	engine := &gpcrEngine{variable: "x", params: []string{"a", "b"}}
	if answer, ok := engine.answer(mustParseOrNil("GAMMA(a+b*x)*Psi(0,a+b*x)/GAMMA(a+b*x)")); ok {
		t.Errorf("p = 0 answered %s", answer)
	}
	// RUBI leaves these unintegrated; by parts must not invent an answer for them.
	for _, e := range []string{"Psi(n,a+b*x)/(c+d*x)", "Psi(n,a+b*x)/(c+d*x)^2", "(c+d*x)^(1/2)*Psi(n,a+b*x)"} {
		if answer, ok := specialFunctionByPartsAnswer(mustParseOrNil(e), "x", []string{"a", "b", "c", "d", "n"}); ok {
			if verifyHypergeometricAnswerByComplexAD(e, answer, "x").Certifies() {
				continue // a certified answer would be a correct one
			}
			t.Errorf("%s: by parts produced an uncertified answer %s", e, answer)
		}
	}
}

// Factorial is Gamma(1+z) in the evaluator and in the derivative table (NIST 5.4.1).
func TestFactorialIsGammaOfOnePlusAt9jm3(t *testing.T) {
	env := map[string]complex128{"x": complex(0.3, 0.2)}
	f, err := cdEval(mustParseOrNil("Factorial(x)"), "x", env)
	if err != nil {
		t.Fatal(err)
	}
	g, err := cdEval(mustParseOrNil("GAMMA(1+x)"), "x", env)
	if err != nil {
		t.Fatal(err)
	}
	if d := f.v - g.v; math.Hypot(real(d), imag(d)) > 1e-12 || math.Hypot(real(f.d-g.d), imag(f.d-g.d)) > 1e-12 {
		t.Errorf("Factorial(x) = %v, Gamma(1+x) = %v", f, g)
	}
	// Factorial(3) = 3! = 6.
	six, err := cdEval(mustParseOrNil("Factorial(3)"), "x", env)
	if err != nil || math.Abs(real(six.v)-6) > 1e-10 {
		t.Errorf("Factorial(3) = %v (%v)", six.v, err)
	}
	d := computeDerivative(mustParseOrNil("Factorial(a+b*x)"), "x")
	if !strings.Contains(d, "Factorial(") || !strings.Contains(d, "digamma(") {
		t.Errorf("D Factorial(a+b*x) = %q", d)
	}
	if !verifyHypergeometricAnswerByComplexAD(d, "Factorial(a+b*x)", "x").Certifies() {
		t.Errorf("D Factorial(a+b*x) = %q is not certified", d)
	}
}

// The by-parts route reads a symbolic order as an atom: its derivative and primitive shift the order.
func TestPsiSymbolicOrderAtomAt9jm3(t *testing.T) {
	atom, ok := sfbpAtomOf(mustParseOrNil("Psi(n,x)"), "x")
	if !ok || atom.kind != "psi" {
		t.Fatalf("Psi(n, x) is not an atom: %v %v", atom, ok)
	}
	dA, ok := sfbpAtomDerivative(atom, "x")
	if !ok || !strings.Contains(sfbpKey(dA), "Psi(n + 1") {
		t.Errorf("D Psi(n, x) = %v", dA)
	}
	prim, ok := sfbpTabularPrimitive(atom, "x")
	if !ok || !strings.Contains(sfbpKey(prim), "Psi(n - 1") {
		t.Errorf("primitive of Psi(n, x) = %v", prim)
	}
	// Psi(1+n, u) and Psi(n+1, u) are one atom after the normal form.
	one := sfbpKey(sfbpNormalForm(mustParseOrNil("Psi(1+n,x)"), "x"))
	two := sfbpKey(sfbpNormalForm(mustParseOrNil("Psi(n+1,x)"), "x"))
	if one != two {
		t.Errorf("Psi(1+n, x) -> %s, Psi(n+1, x) -> %s", one, two)
	}
	// A numeric non-integer order is no atom derivative.
	half, _ := sfbpAtomOf(mustParseOrNil("Psi(1/2,x)"), "x")
	if _, ok := sfbpAtomDerivative(half, "x"); ok {
		t.Error("Psi(1/2, x) got a derivative")
	}
}

// Ferratica-408ph: buildPolyGamma once answered int PolyGamma(1,x) with
// x*PolyGamma(1,x) - x^2/2*PolyGamma(2,x), reading the successor PolyGamma(2,x) as a constant. The successor
// is an open placeholder now (open_placeholder.go): an answer that contains it, or a verdict over its field,
// is a decline. Every input below that reaches that builder, alone or beside exp, log, trig or a second
// polygamma, either declines or returns an answer the complex-AD derivative certifies.
func TestPolyGammaSuccessorIsNoConstantAt9jm3(t *testing.T) {
	inputs := []string{
		"PolyGamma(1,x)", "PolyGamma(1,x)*exp(x)", "x*PolyGamma(1,x)", "PolyGamma(1,x)^2",
		"PolyGamma(1,x)*PolyGamma(2,x)", "PolyGamma(1,x)/x", "exp(x)*PolyGamma(1,exp(x))",
		"PolyGamma(1,x)*log(x)", "digamma(x)*exp(x)", "PolyGamma(1,2*x+1)*sin(x)",
		"PolyGamma(1,x)+x*PolyGamma(2,x)", "PolyGamma(2,x)*exp(2*x)", "PolyGamma(3,x)*x^2+PolyGamma(1,x)",
		"trigamma(x)*exp(x)", "PolyGamma(1,x)*(1+PolyGamma(2,x))",
	}
	answered := 0
	for _, e := range inputs {
		answer, err := IntegrateString(e, "x")
		if err != nil || IsNoElementaryAnswerOutput(answer) || strings.Contains(answer, "Non-elementary") {
			continue // a decline
		}
		answered++
		if !verifyHypergeometricAnswerByComplexAD(e, answer, "x").Certifies() {
			t.Errorf("%s: answer %s is not certified", e, answer)
		}
	}
	if answered < 6 {
		t.Errorf("only %d of the inputs were answered", answered)
	}
	// The wrong answer of the bead is refuted by the same check.
	if ver := verifyHypergeometricAnswerByComplexAD("PolyGamma(1,x)", "x*PolyGamma(1,x)-x^2/2*PolyGamma(2,x)", "x"); !ver.Refuted() {
		t.Errorf("the 408ph answer was not refuted: %s", ver.Details)
	}
}

// Review of at9jm.3 and Codex on PR #385: the binding samples the integrand's domain only for ONE order parameter
// whose orders are p + k. Each wrong pair below certified under an earlier binding rule (consecutive integers for two
// parameters; orders of the answer bound too; three non-collinear sets for three parameters; integer parameters for a
// composite order) and must be refused by the certificate and by RubiResultEquivalent. Pairs outside the rule get no
// verdict at all, a correct one included: declining is not a proof.
func TestPolyGammaOrderBindingIndependentParamsAt9jm3(t *testing.T) {
	wrong := []struct{ integrand, answer string }{
		{"Psi(m,x)+Psi(n,x)", "Psi(m-1,x)+Psi(m,x)"},
		{"Psi(m,a+b*x)*0+Psi(n,a+b*x)", "Psi(n-1,a+b*x)/b+(n-m-1)*x"},
		{"cos(pi*n)*x^n", "(-1)^n*x^(n+1)/(n+1)+0*Psi(n,x)"},
		{"Psi(m,x)+Psi(n,x)+Psi(p,x)", "Psi(m-1,x)+Psi(n-1,x)+Psi((5*m-1)/3,x)"},
		{"(1-cos(pi*n)^2)*Psi(n+m,x+10)", "0"},
	}
	for _, c := range wrong {
		if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, c.answer, "x"); ver.Certifies() {
			t.Errorf("%s with %s certified: %s", c.integrand, c.answer, ver.Details)
		}
		// Expected "0": equal strings short-circuit, so "0" makes the helper check the answer itself.
		if c.answer != "0" && RubiResultEquivalent(c.integrand, "x", c.answer, "0") {
			t.Errorf("%s with %s: RubiResultEquivalent accepted a wrong answer", c.integrand, c.answer)
		}
	}
	outside := []struct{ integrand, answer string }{
		{"Psi(m,x)+Psi(n,x)", "Psi(m-1,x)+Psi(n-1,x)"},  // two order parameters
		{"x*Psi(2*n,x)", "x*Psi(2*n-1,x)-Psi(2*n-2,x)"}, // composite order 2*n
		{"Psi(n+m,x)", "Psi(n+m-1,x)"},                  // composite order n+m
	}
	for _, c := range outside {
		if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, c.answer, "x"); ver.Certifies() || ver.Refuted() {
			t.Errorf("%s with %s: a pair outside the binding rule got a verdict: %s", c.integrand, c.answer, ver.Details)
		}
	}
	for _, pair := range [][2]string{{"cos(pi*n)*x^n", "Psi(n,x)"}, {"Psi(m,x)+Psi(n,x)", "Psi(m-1,x)"}, {"Psi(n+m,x)", "Psi(n+m-1,x)"}} {
		_, sets, _ := hypergeometricFreeParams("x", mustParseOrNil(pair[0]), mustParseOrNil(pair[1]))
		for k, set := range sets {
			for name, v := range set {
				if real(v) != math.Round(real(v)) || k >= len(hypergeometricVerifyParamSets) {
					continue
				}
				if idx := indexOfParamName("x", pair, name); idx >= 0 && real(v) != hypergeometricVerifyParamSets[k][idx] {
					t.Errorf("%s / %s set %d: %s was bound to %v", pair[0], pair[1], k, name, v)
				}
			}
		}
	}
}

// indexOfParamName is the position of name among the sorted free parameters of the pair, as
// hypergeometricFreeParams assigns the table values.
func indexOfParamName(variable string, pair [2]string, name string) int {
	names, _, _ := hypergeometricFreeParams(variable, mustParseOrNil(pair[0]), mustParseOrNil(pair[1]))
	for i, n := range names {
		if n == name {
			return i
		}
	}
	return -1
}
