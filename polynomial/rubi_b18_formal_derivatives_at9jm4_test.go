package polynomial

// RUBI 8.10 formal derivatives, batch 18 family D (bead Ferratica-at9jm.4): symbolic derivative orders
// (integrate_abstract_function_order.go) and the derivative-divides through power products with symbolic
// exponents (integrate_abstract_function_monomial.go). Every answer is accepted by the abstract-function check
// alone (integrate_abstract_function_check.go), with the atoms as independent indeterminates.

import (
	"math/big"
	"strings"
	"testing"
)

type at9jm4Row struct {
	integrand, expected string
	params              []string
}

// The 25 rows of TestRubiMaximasyntaxtestfiles8SpecialFunctions8Parametric that were undecided.
var at9jm4FamilyRows = []at9jm4Row{
	{"Derivative(n)(f)(x)", "Derivative(-1+n)(f)(x)", []string{"f", "n"}},
	{"f(x)^(-1+m)*g(x)^(-1+n)*(m*g(x)*Derivative(1)(f)(x)+n*f(x)*Derivative(1)(g)(x))/(1-f(x)^(2*m)*g(x)^(2*n))", "atanh(f(x)^m*g(x)^n)", []string{"f", "g", "m", "n"}},
	{"f(x)^(-1+m)*g(x)^(-1+n)*(-m*g(x)*Derivative(1)(f)(x)+n*f(x)*Derivative(1)(g)(x))/(f(x)^(2*m)-g(x)^(2*n))", "atanh(g(x)^n/f(x)^m)", []string{"f", "g", "m", "n"}},
	{"f(x)^(-1+m)*g(x)^(-1-n)*(-m*g(x)*Derivative(1)(f)(x)-n*f(x)*Derivative(1)(g)(x))/(f(x)^(2*m)+(-1)/g(x)^(2*n))", "atanh(1/(f(x)^m*g(x)^n))", []string{"f", "g", "m", "n"}},
	{"cos(g(x)*Derivative(m)(f)(x))*(Derivative(1)(g)(x)*Derivative(m)(f)(x)+g(x)*Derivative(1+m)(f)(x))", "sin(g(x)*Derivative(m)(f)(x))", []string{"f", "g", "m"}},
	{"cos(Derivative(-1+m)(f)(x)*Derivative(-1+n)(g)(x))*(Derivative(m)(f)(x)*Derivative(-1+n)(g)(x)+Derivative(-1+m)(f)(x)*Derivative(n)(g)(x))", "sin(Derivative(-1+m)(f)(x)*Derivative(-1+n)(g)(x))", []string{"f", "g", "m", "n"}},
	{"(Derivative(1)(g)(x)*Derivative(m)(f)(x)+g(x)*Derivative(1+m)(f)(x))/(a+b*g(x)^2*Derivative(m)(f)(x)^2)", "arctan(g(x)*sqrt(b)*Derivative(m)(f)(x)/sqrt(a))/(sqrt(a)*sqrt(b))", []string{"a", "b", "f", "g", "m"}},
	{"(Derivative(1+m)(f)(x)*Derivative(n)(g)(x)+Derivative(m)(f)(x)*Derivative(1+n)(g)(x))/(a+b*Derivative(m)(f)(x)^2*Derivative(n)(g)(x)^2)", "arctan(sqrt(b)*Derivative(m)(f)(x)*Derivative(n)(g)(x)/sqrt(a))/(sqrt(a)*sqrt(b))", []string{"a", "b", "f", "g", "m", "n"}},
	{"Derivative(1)(F)(g(x)*Derivative(m)(f)(x))*(Derivative(1)(g)(x)*Derivative(m)(f)(x)+g(x)*Derivative(1+m)(f)(x))", "F(g(x)*Derivative(m)(f)(x))", []string{"F", "f", "g", "m"}},
	{"Derivative(1)(F)(Derivative(-1+m)(f)(x)*Derivative(-1+n)(g)(x))*(Derivative(m)(f)(x)*Derivative(-1+n)(g)(x)+Derivative(-1+m)(f)(x)*Derivative(n)(g)(x))", "F(Derivative(-1+m)(f)(x)*Derivative(-1+n)(g)(x))", []string{"F", "f", "g", "m", "n"}},
	{"cos(g(x)^2*Derivative(m)(f)(x))*g(x)*(2*Derivative(1)(g)(x)*Derivative(m)(f)(x)+g(x)*Derivative(1+m)(f)(x))", "sin(g(x)^2*Derivative(m)(f)(x))", []string{"f", "g", "m"}},
	{"cos(g(x)*Derivative(m)(f)(x)^2)*Derivative(m)(f)(x)*(Derivative(1)(g)(x)*Derivative(m)(f)(x)+2*g(x)*Derivative(1+m)(f)(x))", "sin(g(x)*Derivative(m)(f)(x)^2)", []string{"f", "g", "m"}},
	{"cos(Derivative(-1+m)(f)(x)^2*Derivative(-1+n)(g)(x))*Derivative(-1+m)(f)(x)*(2*Derivative(m)(f)(x)*Derivative(-1+n)(g)(x)+Derivative(-1+m)(f)(x)*Derivative(n)(g)(x))", "sin(Derivative(-1+m)(f)(x)^2*Derivative(-1+n)(g)(x))", []string{"f", "g", "m", "n"}},
	{"g(x)*(2*Derivative(1)(g)(x)*Derivative(m)(f)(x)+g(x)*Derivative(1+m)(f)(x))/(a+b*g(x)^4*Derivative(m)(f)(x)^2)", "arctan(g(x)^2*sqrt(b)*Derivative(m)(f)(x)/sqrt(a))/(sqrt(a)*sqrt(b))", []string{"a", "b", "f", "g", "m"}},
	{"Derivative(m)(f)(x)*(Derivative(1)(g)(x)*Derivative(m)(f)(x)+2*g(x)*Derivative(1+m)(f)(x))/(a+b*g(x)^2*Derivative(m)(f)(x)^4)", "arctan(g(x)*sqrt(b)*Derivative(m)(f)(x)^2/sqrt(a))/(sqrt(a)*sqrt(b))", []string{"a", "b", "f", "g", "m"}},
	{"Derivative(m)(f)(x)*(2*Derivative(1+m)(f)(x)*Derivative(n)(g)(x)+Derivative(m)(f)(x)*Derivative(1+n)(g)(x))/(a+b*Derivative(m)(f)(x)^4*Derivative(n)(g)(x)^2)", "arctan(sqrt(b)*Derivative(m)(f)(x)^2*Derivative(n)(g)(x)/sqrt(a))/(sqrt(a)*sqrt(b))", []string{"a", "b", "f", "g", "m", "n"}},
	{"g(x)*Derivative(1)(F)(g(x)^2*Derivative(m)(f)(x))*(2*Derivative(1)(g)(x)*Derivative(m)(f)(x)+g(x)*Derivative(1+m)(f)(x))", "F(g(x)^2*Derivative(m)(f)(x))", []string{"F", "f", "g", "m"}},
	{"Derivative(1)(F)(g(x)*Derivative(m)(f)(x)^2)*Derivative(m)(f)(x)*(Derivative(1)(g)(x)*Derivative(m)(f)(x)+2*g(x)*Derivative(1+m)(f)(x))", "F(g(x)*Derivative(m)(f)(x)^2)", []string{"F", "f", "g", "m"}},
	{"Derivative(1)(F)(Derivative(-1+m)(f)(x)^2*Derivative(-1+n)(g)(x))*Derivative(-1+m)(f)(x)*(2*Derivative(m)(f)(x)*Derivative(-1+n)(g)(x)+Derivative(-1+m)(f)(x)*Derivative(n)(g)(x))", "F(Derivative(-1+m)(f)(x)^2*Derivative(-1+n)(g)(x))", []string{"F", "f", "g", "m", "n"}},
	{"cos(g(x)^3*Derivative(m)(f)(x)^2)*g(x)^2*Derivative(m)(f)(x)*(3*Derivative(1)(g)(x)*Derivative(m)(f)(x)+2*g(x)*Derivative(1+m)(f)(x))", "sin(g(x)^3*Derivative(m)(f)(x)^2)", []string{"f", "g", "m"}},
	{"cos(Derivative(m)(f)(x)^2*Derivative(n)(g)(x)^3)*Derivative(m)(f)(x)*Derivative(n)(g)(x)^2*(2*Derivative(1+m)(f)(x)*Derivative(n)(g)(x)+3*Derivative(m)(f)(x)*Derivative(1+n)(g)(x))", "sin(Derivative(m)(f)(x)^2*Derivative(n)(g)(x)^3)", []string{"f", "g", "m", "n"}},
	{"g(x)^2*Derivative(m)(f)(x)*(3*Derivative(1)(g)(x)*Derivative(m)(f)(x)+2*g(x)*Derivative(1+m)(f)(x))/(a+b*g(x)^6*Derivative(m)(f)(x)^4)", "arctan(g(x)^3*sqrt(b)*Derivative(m)(f)(x)^2/sqrt(a))/(sqrt(a)*sqrt(b))", []string{"a", "b", "f", "g", "m"}},
	{"Derivative(m)(f)(x)*Derivative(n)(g)(x)^2*(2*Derivative(1+m)(f)(x)*Derivative(n)(g)(x)+3*Derivative(m)(f)(x)*Derivative(1+n)(g)(x))/(a+b*Derivative(m)(f)(x)^4*Derivative(n)(g)(x)^6)", "arctan(sqrt(b)*Derivative(m)(f)(x)^2*Derivative(n)(g)(x)^3/sqrt(a))/(sqrt(a)*sqrt(b))", []string{"a", "b", "f", "g", "m", "n"}},
	{"g(x)^2*Derivative(1)(F)(g(x)^3*Derivative(m)(f)(x)^2)*Derivative(m)(f)(x)*(3*Derivative(1)(g)(x)*Derivative(m)(f)(x)+2*g(x)*Derivative(1+m)(f)(x))", "F(g(x)^3*Derivative(m)(f)(x)^2)", []string{"F", "f", "g", "m"}},
	{"Derivative(1)(F)(Derivative(m)(f)(x)^2*Derivative(n)(g)(x)^3)*Derivative(m)(f)(x)*Derivative(n)(g)(x)^2*(2*Derivative(1+m)(f)(x)*Derivative(n)(g)(x)+3*Derivative(m)(f)(x)*Derivative(1+n)(g)(x))", "F(Derivative(m)(f)(x)^2*Derivative(n)(g)(x)^3)", []string{"F", "f", "g", "m", "n"}},
}

// at9jm4RequireCertified integrates a row and requires an answer the abstract-function check accepts, and
// refuses the 11/10 copy of: a check that passes everything would pass the copy too.
func at9jm4RequireCertified(t *testing.T, integrand, expected string, params []string) string {
	t.Helper()
	answer, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Errorf("%s: %v", integrand, err)
		return ""
	}
	if IsNoElementaryAnswerOutput(answer) {
		t.Errorf("%s: no answer: %s", integrand, answer)
		return ""
	}
	if !RubiResultEquivalent(integrand, "x", answer, expected) {
		t.Errorf("%s: answer not certified: %s", integrand, answer)
	}
	if v := abstractFunctionJetCheck(integrand, answer, "x"); v != afZero {
		t.Errorf("%s: jet check of %s is %v, not zero", integrand, answer, v)
	}
	if abstractFunctionCheck(integrand, "(11/10)*("+answer+")", "x") {
		t.Errorf("%s: an 11/10 copy of %s was accepted", integrand, answer)
	}
	return answer
}

func TestRubiB18FormalDerivativesAt9jm4(t *testing.T) {
	for _, row := range at9jm4FamilyRows {
		at9jm4RequireCertified(t, row.integrand, row.expected, row.params)
		// RUBI's own answer, in its order notation, passes the same check: -1+m is the order m-1 of m's chain.
		if !abstractFunctionCheck(row.integrand, row.expected, "x") {
			t.Errorf("%s: RUBI's %s is not accepted", row.integrand, row.expected)
		}
	}
}

// Variations of the family: other orders and spellings of one order, other outer functions, a sign flip, other
// exponents, a numeric twin, symbolic orders under symbolic exponents, three atoms, and two-step reductions.
func TestFormalDerivativeVariationsAt9jm4(t *testing.T) {
	for _, row := range []at9jm4Row{
		{"Derivative(n)(f)(a+b*x)", "Derivative(-1+n)(f)(a+b*x)/b", []string{"a", "b", "f", "n"}},
		{"Derivative(2*n)(f)(x)", "Derivative(-1+2*n)(f)(x)", []string{"f", "n"}},
		{"Derivative(n-1)(f)(x)", "Derivative(-2+n)(f)(x)", []string{"f", "n"}},
		{"Derivative(m+1/2)(g)(x)", "Derivative(-1/2+m)(g)(x)", []string{"g", "m"}},
		{"cos(g(x)*Derivative(m-1)(f)(x))*(Derivative(1)(g)(x)*Derivative(-1+m)(f)(x)+g(x)*Derivative(m+0)(f)(x))", "sin(g(x)*Derivative(-1+m)(f)(x))", []string{"f", "g", "m"}},
		{"sin(g(x)*Derivative(m)(f)(x))*(Derivative(1)(g)(x)*Derivative(m)(f)(x)+g(x)*Derivative(1+m)(f)(x))", "-cos(g(x)*Derivative(m)(f)(x))", []string{"f", "g", "m"}},
		{"exp(Derivative(m)(f)(x)^2*g(x))*(2*Derivative(m)(f)(x)*Derivative(1+m)(f)(x)*g(x)+Derivative(m)(f)(x)^2*Derivative(1)(g)(x))", "exp(Derivative(m)(f)(x)^2*g(x))", []string{"f", "g", "m"}},
		{"Derivative(1)(F)(Derivative(m)(f)(x)*Derivative(n)(g)(x)*h(x))*(Derivative(1+m)(f)(x)*Derivative(n)(g)(x)*h(x)+Derivative(m)(f)(x)*Derivative(1+n)(g)(x)*h(x)+Derivative(m)(f)(x)*Derivative(n)(g)(x)*Derivative(1)(h)(x))", "F(Derivative(m)(f)(x)*Derivative(n)(g)(x)*h(x))", []string{"F", "f", "g", "h", "m", "n"}},
		{"Derivative(m)(f)(x)*Derivative(1+m)(f)(x)", "Derivative(m)(f)(x)^2/2", []string{"f", "m"}},
		{"Derivative(1+m)(f)(x)/Derivative(m)(f)(x)", "log(Derivative(m)(f)(x))", []string{"f", "m"}},
		{"m*f(x)^(-1+m)*Derivative(1)(f)(x)/(1-f(x)^(2*m))", "atanh(f(x)^m)", []string{"f", "m"}},
		{"f(x)^(-1+m)*g(x)^(-1+n)*(m*g(x)*Derivative(1)(f)(x)+n*f(x)*Derivative(1)(g)(x))/(1+f(x)^(2*m)*g(x)^(2*n))", "arctan(f(x)^m*g(x)^n)", []string{"f", "g", "m", "n"}},
		{"f(x)^(-1+m)*g(x)^(-1+n)*(m*g(x)*Derivative(1)(f)(x)+n*f(x)*Derivative(1)(g)(x))/(a+b*f(x)^(2*m)*g(x)^(2*n))", "arctan(sqrt(b)*f(x)^m*g(x)^n/sqrt(a))/(sqrt(a)*sqrt(b))", []string{"a", "b", "f", "g", "m", "n"}},
		{"f(x)^(-1+2*m)*g(x)^(-1+n)*(2*m*g(x)*Derivative(1)(f)(x)+n*f(x)*Derivative(1)(g)(x))/(1-f(x)^(4*m)*g(x)^(2*n))", "atanh(f(x)^(2*m)*g(x)^n)", []string{"f", "g", "m", "n"}},
		{"f(x)^(-1+m)*g(x)^(-1+n)*(m*g(x)*Derivative(1)(f)(x)-n*f(x)*Derivative(1)(g)(x))/(f(x)^(2*m)-g(x)^(2*n))", "-atanh(g(x)^n/f(x)^m)", []string{"f", "g", "m", "n"}},
		{"cos(f(x)^m*g(x)^n)*f(x)^(-1+m)*g(x)^(-1+n)*(m*g(x)*Derivative(1)(f)(x)+n*f(x)*Derivative(1)(g)(x))", "sin(f(x)^m*g(x)^n)", []string{"f", "g", "m", "n"}},
		{"m*Derivative(k)(f)(x)^(-1+m)*Derivative(1+k)(f)(x)/(1-Derivative(k)(f)(x)^(2*m))", "atanh(Derivative(k)(f)(x)^m)", []string{"f", "k", "m"}},
		// The numeric twin of the first atanh row, which the fixed exponent list read wrongly (f^(-1+2) unfolded).
		{"f(x)^(-1+2)*g(x)^(-1+3)*(2*g(x)*Derivative(1)(f)(x)+3*f(x)*Derivative(1)(g)(x))/(1-f(x)^4*g(x)^6)", "atanh(f(x)^2*g(x)^3)", []string{"f", "g"}},
		{"m*f(x)^(-1+m)*Derivative(1)(f)(x)+n*g(x)^(-1+n)*Derivative(1)(g)(x)", "f(x)^m+g(x)^n", []string{"f", "g", "m", "n"}},
		{"f(x)^(-1+m)*g(x)^(-1+n)*(m*g(x)*Derivative(1)(f)(x)+n*f(x)*Derivative(1)(g)(x))/(1-f(x)^(2*m)*g(x)^(2*n))+n*g(x)^(-1+n)*Derivative(1)(g)(x)", "atanh(f(x)^m*g(x)^n)+g(x)^n", []string{"f", "g", "m", "n"}},
	} {
		at9jm4RequireCertified(t, row.integrand, row.expected, row.params)
		if !abstractFunctionCheck(row.integrand, row.expected, "x") {
			t.Errorf("%s: the reference %s is not accepted", row.integrand, row.expected)
		}
	}
}

// Integrands that are no total derivative: the route declines them, and nothing calls them non-elementary.
func TestFormalDerivativeNonDerivativesDeclineAt9jm4(t *testing.T) {
	for _, row := range []at9jm4Row{
		// 2*g*f^(m+1) in place of g*f^(m+1).
		{"cos(g(x)*Derivative(m)(f)(x))*(Derivative(1)(g)(x)*Derivative(m)(f)(x)+2*g(x)*Derivative(1+m)(f)(x))", "", []string{"f", "g", "m"}},
		// (1+n)*f*g' in place of n*f*g': removing f' and g' in turn would cycle.
		{"f(x)^(-1+m)*g(x)^(-1+n)*(m*g(x)*Derivative(1)(f)(x)+(1+n)*f(x)*Derivative(1)(g)(x))/(1-f(x)^(2*m)*g(x)^(2*n))", "", []string{"f", "g", "m", "n"}},
		// Two independent chains.
		{"Derivative(m)(f)(x)*Derivative(n)(f)(x)", "", []string{"f", "m", "n"}},
	} {
		parsed, ok := sfbpParse(row.integrand)
		if !ok {
			t.Fatalf("%s does not parse", row.integrand)
		}
		if answer, routed := abstractFunctionRun(parsed, "x", row.params); routed {
			t.Errorf("%s: the route answered %s", row.integrand, answer)
		}
		answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
		if err != nil {
			t.Errorf("%s: %v", row.integrand, err)
			continue
		}
		if answer != UndecidedIntegralText {
			t.Errorf("%s: expected the undecided text, got %q", row.integrand, answer)
		}
		if strings.Contains(strings.ToLower(answer), "non-elementary") {
			t.Errorf("%s: called non-elementary: %s", row.integrand, answer)
		}
	}
}

// One order, however it is spelled, is one base and offset; a non-integer numeric order, an order in x and a
// product of two parameters are not read.
func TestDerivativeOrderCanonicalFormAt9jm4(t *testing.T) {
	read := func(text string) (string, int64, bool) {
		parsed, ok := sfbpParse(text)
		if !ok {
			t.Fatalf("%s does not parse", text)
		}
		base, offset, okO := afReadOrder(parsed, "x")
		return base.text(), offset, okO
	}
	for _, spelling := range []string{"-1+m", "m-1", "m+(-1)", "(2*m-2)/2", "-(1-m)"} {
		base, offset, ok := read(spelling)
		if !ok || base != "m" || offset != -1 {
			t.Errorf("%s reads as base %q offset %d ok=%v, want m and -1", spelling, base, offset, ok)
		}
	}
	for _, c := range []struct {
		text, base string
		offset     int64
	}{{"3", "0", 3}, {"-2", "0", -2}, {"n", "n", 0}, {"m+1/2", "1/2+m", 0}, {"m-1/2", "1/2+m", -1}, {"2*n+3", "2*n", 3}, {"m+n-1", "m+n", -1}} {
		base, offset, ok := read(c.text)
		if !ok || base != c.base || offset != c.offset {
			t.Errorf("%s reads as base %q offset %d ok=%v, want %q and %d", c.text, base, offset, ok, c.base, c.offset)
		}
	}
	for _, text := range []string{"1/2", "x", "x+m", "m*n", "33", "sin(m)", "pi"} {
		if _, _, ok := read(text); ok {
			t.Errorf("%s was read as an order", text)
		}
	}
	if got := afOrderText(afLinearSymbol("n"), -1); got != "-1+n" {
		t.Errorf("the order n-1 prints as %q", got)
	}
}

// The check keeps chains apart: Derivative(-1+m)(f) is no primitive of Derivative(n)(f), nor is g's chain f's.
func TestAbstractFunctionCheckKeepsSymbolicChainsApartAt9jm4(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		accepted          bool
	}{
		{"Derivative(n)(f)(x)", "Derivative(n-1)(f)(x)", true},
		{"Derivative(1+n)(f)(x)", "Derivative(n)(f)(x)", true},
		{"Derivative(2*n)(f)(x)", "Derivative(2*n-1)(f)(x)", true},
		{"Derivative(n)(f)(x)", "Derivative(-1+m)(f)(x)", false},
		{"Derivative(n)(f)(x)", "Derivative(-1+n)(g)(x)", false},
		{"Derivative(n)(f)(x)", "Derivative(n)(f)(x)", false},
		{"Derivative(2*n)(f)(x)", "Derivative(-1+n)(f)(x)", false},
		{"Derivative(n)(f)(x)", "Derivative(-1+n)(f)(2*x)", false},
	} {
		if got := abstractFunctionCheck(c.integrand, c.answer, "x"); got != c.accepted {
			t.Errorf("check(%s, %s) = %v, want %v", c.integrand, c.answer, got, c.accepted)
		}
	}
}

// The instance F^(B+k)(z) = sum_j gamma_j*alpha_j^k*exp(B*ln(alpha_j))*exp(alpha_j*z) differentiates along its chain.
func TestSymbolicOrderInstancesDifferentiateByTheChainRuleAt9jm4(t *testing.T) {
	for _, family := range []afInstanceFamily{{terms: 4, seed: 0}, {terms: 4, seed: 1}} {
		instance := func(text string) string {
			out, ok := instantiateAbstractFunctions(text, family)
			if !ok {
				t.Fatalf("%s not instantiated", text)
			}
			return out
		}
		if !verifyHypergeometricAnswerByComplexAD(instance("Derivative(1+m)(f)(x)"), instance("Derivative(m)(f)(x)"), "x").Certifies() {
			t.Errorf("D of f^(m) is not f^(m+1) in the instance %+v", family)
		}
		if !verifyHypergeometricAnswerByComplexAD(instance("Derivative(m)(f)(x)"), instance("Derivative(-1+m)(f)(x)"), "x").Certifies() {
			t.Errorf("D of f^(m-1) is not f^(m) in the instance %+v", family)
		}
		if verifyHypergeometricAnswerByComplexAD(instance("Derivative(2+m)(f)(x)"), instance("Derivative(m)(f)(x)"), "x").Certifies() {
			t.Errorf("D of f^(m) is f^(m+2) in the instance %+v", family)
		}
	}
	if terms, ok := afInstanceTerms("Derivative(-3+m)(f)(x)", "Derivative(3+m)(f)(x)"); !ok || terms < 8 {
		t.Errorf("orders m-3 .. m+4 need 8 exponentials, got %d ok=%v", terms, ok)
	}
}

// Symbolic powers of an atom are written over the generators A^p; a non-integer coefficient and a power of a
// product are left alone, since (z1*z2)^w is not z1^w*z2^w.
func TestCanonicalAtomPowersAt9jm4(t *testing.T) {
	isAtom := func(name string) bool { return name == "A" || name == "B" }
	ctx := afMonomialContext{isAtom: isAtom, variable: "x"}
	for _, c := range []struct{ in, want string }{
		{"A^(2*m-1)", "(A^m)^2*A^(-1)"},
		{"A^(m+n)", "A^m*A^n"},
		{"A^(m/2)", "A^(m/2)"},
		{"(A*B)^m", "(A*B)^m"},
		{"A^(x+1)", "A^(x + 1)"},
	} {
		parsed, ok := sfbpParse(c.in)
		if !ok {
			t.Fatalf("%s does not parse", c.in)
		}
		want, _ := sfbpParse(c.want)
		if got := sfbpKey(afCanonicalAtomPowers(parsed, ctx)); got != sfbpKey(want) {
			t.Errorf("%s -> %s, want %s", c.in, got, sfbpKey(want))
		}
	}
	// A non-integer power of a sum is never split (extractSumContents).
	pp := newAfPowerProduct()
	sum, _ := sfbpParse("A*B - A")
	pp.addFactor(sum, afLinearConstant(big.NewRat(1, 2)))
	ctx.extractSumContents(pp)
	if len(pp.atoms) != 0 || sfbpKey(pp.factors[0].base) != sfbpKey(sum) {
		t.Errorf("(A*B - A)^(1/2) was split: atoms %v, base %s", pp.atoms, sfbpKey(pp.factors[0].base))
	}
	pp = newAfPowerProduct()
	pp.addFactor(sum, afLinearInt(-1))
	ctx.extractSumContents(pp)
	if e, ok := pp.atoms["A"]; !ok || !e.equal(afLinearInt(-1)) {
		t.Errorf("(A*B - A)^(-1) did not move A^(-1) out: %v", pp.atoms)
	}
}
