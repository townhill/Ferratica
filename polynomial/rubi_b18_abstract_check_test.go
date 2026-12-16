package polynomial

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// A small exact remainder is still a remainder: no magnitude makes it zero.
func TestAbstractFunctionAnswersKeepTinyTerms(t *testing.T) {
	for _, row := range []struct{ integrand, dropped, term string }{
		{"Derivative(1)(f)(x)+1/10000000000", "f(x)", "10000000000"},
		{"Derivative(1)(f)(x)+x/10000000000", "f(x)", "20000000000"},
		{"Derivative(1)(f)(x)+1/1000000000000000000000000000000", "f(x)", "1000000000000000000000000000000"},
		{"x*Derivative(1)(f)(x)+f(x)+1/10000000000", "x*f(x)", "10000000000"},
		{"2*Derivative(2)(f)(x)-3/100000000000", "2*Derivative(1)(f)(x)", "100000000000"},
		{"Derivative(1)(f)(x)/(1+f(x))+sqrt(x)/10000000000", "log(1+f(x))", "15000000000"},
	} {
		answer, err := IntegrateStringWithParams(row.integrand, "x", nil)
		if err != nil {
			t.Errorf("%s: %v", row.integrand, err)
			continue
		}
		if !strings.Contains(answer, row.term) {
			t.Errorf("%s lost its small term: %s", row.integrand, answer)
		}
		if !abstractFunctionCheck(row.integrand, answer, "x") {
			t.Errorf("%s: its own answer %s is refused", row.integrand, answer)
		}
		if abstractFunctionCheck(row.integrand, row.dropped, "x") {
			t.Errorf("%s: %s, without the small term, is accepted", row.integrand, row.dropped)
		}
	}
}

// f, f', f”, ... are independent indeterminates, so an identity that only one concrete f satisfies is false.
func TestAbstractFunctionCheckTreatsDerivativesAsIndeterminates(t *testing.T) {
	for _, row := range []struct {
		integrand, answer string
		want              bool
	}{
		{"Derivative(1)(f)(x)", "f(x)", true},
		{"x*Derivative(1)(f)(x)+f(x)", "x*f(x)", true},
		{"Derivative(1)(f)(x)/(1+f(x))", "log(1+f(x))", true},
		{"f(x)*Derivative(1)(g)(x)+g(x)*Derivative(1)(f)(x)", "f(x)*g(x)", true},
		{"Derivative(1)(F)(g(x))*Derivative(1)(g)(x)", "F(g(x))", true},
		{"2*f(x)*Derivative(1)(f)(x)", "f(x)^2", true},
		{"2*Derivative(1)(F)(2*x)", "F(x+x)", true},
		{"f(x)", "Derivative(-1)(f)(x)", true},
		{"Derivative(1)(f)(x)+1/10000000000", "f(x)+x/10000000000", true},
		{"exp(f(x))*Derivative(1)(f)(x)", "exp(f(x))", true},
		{"Derivative(1)(f)(x)/sqrt(1+f(x))", "2*sqrt(1+f(x))", true},
		{"Derivative(1)(f)(x)/(1+f(x)^2)", "arctan(f(x))", true},

		{"f(x)", "(21/10)*Derivative(1)(f)(x)-(1/10)*f(x)", false},
		{"Derivative(1)(f)(x)", "2*f(x)", false},
		{"f(x)", "Derivative(1)(f)(x)", false},
		{"Derivative(1)(f)(x)+1/10000000000", "f(x)", false},
		{"Derivative(1)(f)(x)/(1+f(x))+sqrt(x)/10000000000", "log(1+f(x))", false},
		{"Derivative(2)(f)(x)", "Derivative(1)(f)(x)+x/10000000000", false},
		{"Derivative(1)(F)(2*x)", "F(2*x)", false},
		{"f(x)*g(x)", "f(x)*Derivative(-1)(g)(x)", false},
	} {
		if got := abstractFunctionCheck(row.integrand, row.answer, "x"); got != row.want {
			t.Errorf("check of %s against %s = %v, want %v", row.answer, row.integrand, got, row.want)
		}
	}
}

// The family of the reported case: exp(alpha*z) + gamma*exp(beta*z), the single function the check used to
// substitute, satisfies f” = (alpha+beta)*f' - alpha*beta*f, which gives a false "primitive" for each name.
func TestAbstractFunctionCheckRefusesTheOldInstancesDifferentialEquation(t *testing.T) {
	for _, name := range []string{"f", "g", "h", "F", "G", "u", "v"} {
		h := int64(name[0])
		alpha := big.NewRat(3+h%5, 7)
		beta := big.NewRat(-(2 + h%7), 9)
		sum := new(big.Rat).Add(alpha, beta)
		product := new(big.Rat).Mul(alpha, beta)
		// f = (f'' - (alpha+beta)*f')/(-alpha*beta), so D((f' - (alpha+beta)*f)/(-alpha*beta)) = f on that function.
		answer := fmt.Sprintf("(Derivative(1)(%s)(x)-(%s)*%s(x))/(%s)", name, sum.RatString(), name,
			new(big.Rat).Neg(product).RatString())
		integrand := name + "(x)"
		if abstractFunctionCheck(integrand, answer, "x") {
			t.Errorf("accepted %s as a primitive of %s", answer, integrand)
		}
		if RubiResultEquivalent(integrand, "x", answer, "unrelated") {
			t.Errorf("RUBI comparison accepted %s as a primitive of %s", answer, integrand)
		}
	}
}

func TestExpOfReciprocalRewriteIsCollected(t *testing.T) {
	rewrite := func(name string, k int64) string {
		parsed, errs := parser.Parse(fmt.Sprintf("%d*%s(x)", k, name))
		if len(errs) > 0 {
			t.Fatalf("parse: %v", errs)
		}
		out, ok := expOfReciprocalInverseHyperbolic(parsed)
		if !ok {
			return ""
		}
		return formatExpr(out)
	}
	for _, name := range []string{"asech", "acsch"} {
		// Uncollected, 16 is 851,961 nodes.
		for _, k := range []int64{8, 16, -16} {
			text := rewrite(name, k)
			if text == "" {
				t.Errorf("exp(%d*%s(x)) was not rewritten", k, name)
			} else if len(text) > 2000 {
				t.Errorf("exp(%d*%s(x)) rewrites to %d bytes", k, name, len(text))
			}
		}
		for _, k := range []int64{17, -17, 64, 1000000000} {
			if text := rewrite(name, k); text != "" {
				t.Errorf("exp(%d*%s(x)) was expanded to %d bytes", k, name, len(text))
			}
		}
	}
}

// (p + q*s)*(p - q*s) = w^2 - (w^2 + c) = -c, so A^2 - B^2*(w^2 + c) = (-c)^k exactly. It holds for any k, far
// beyond the power the rewrite uses.
func TestReciprocalUnitPowerKeepsItsNorm(t *testing.T) {
	evaluate := func(coefficients []*big.Int, w *big.Rat) *big.Rat {
		out := new(big.Rat)
		for j := len(coefficients) - 1; j >= 0; j-- {
			out.Mul(out, w)
			out.Add(out, new(big.Rat).SetInt(coefficients[j]))
		}
		return out
	}
	for _, unit := range []struct{ pSign, qSign, c int64 }{{1, 1, -1}, {1, -1, -1}, {1, 1, 1}, {-1, 1, 1}} {
		for _, k := range []int64{1, 2, 3, 16, 17, 128, 129} {
			a, b := reciprocalUnitPower(k, unit.pSign, unit.qSign, unit.c)
			w := big.NewRat(3, 2)
			square := new(big.Rat).Add(new(big.Rat).Mul(w, w), big.NewRat(unit.c, 1))
			va, vb := evaluate(a, w), evaluate(b, w)
			norm := new(big.Rat).Sub(new(big.Rat).Mul(va, va), new(big.Rat).Mul(new(big.Rat).Mul(vb, vb), square))
			want := big.NewRat(1, 1)
			if unit.c == 1 && k%2 == 1 {
				want = big.NewRat(-1, 1)
			}
			if norm.Cmp(want) != 0 {
				t.Errorf("unit %+v, k=%d: norm %s, want %s", unit, k, norm.RatString(), want.RatString())
			}
		}
	}
}

// Above the expansion's limit the pipeline's other routes answer these, and the check certifies them.
func TestExpOfReciprocalLargePowersAreAnswered(t *testing.T) {
	for _, integrand := range []string{
		"exp(32*asech(x))/x^2",
		"exp(32*acsch(x))/x^2",
		"exp(17*acsch(x))",
	} {
		answer, err := IntegrateStringWithParams(integrand, "x", nil)
		if err != nil {
			t.Errorf("%s: %v", integrand, err)
			continue
		}
		if IsNoElementaryAnswerOutput(answer) || strings.Contains(answer, "()") {
			t.Errorf("%s: %s", integrand, answer)
			continue
		}
		if !RubiResultEquivalent(integrand, "x", answer, "unrelated") {
			t.Errorf("%s: the answer is not confirmed: %s", integrand, answer)
		}
	}
}

// The expansion is the exponential, as values, for every sign of k and on both sides of the axes.
func TestExpOfReciprocalRewriteAgreesWithTheExponential(t *testing.T) {
	for _, name := range []string{"asech", "acsch"} {
		for _, k := range []int64{1, 2, 3, 4, 5, 8, 12, -1, -2, -3, -4, -5, -8, -12} {
			original := fmt.Sprintf("exp(%d*%s(2*x+1))", k, name)
			parsed, errs := parser.Parse(original)
			if len(errs) > 0 {
				t.Fatalf("parse %s: %v", original, errs)
			}
			rewritten := rewriteExpOfReciprocalInverseHyperbolic(parsed)
			if formatExpr(rewritten) == formatExpr(parsed) {
				t.Errorf("%s was not rewritten", original)
				continue
			}
			for _, x := range []complex128{0.3 + 0.1i, -0.7 + 0.2i, 0.4 - 0.3i, -0.2 - 0.5i} {
				want, err1 := cdEval(parsed, "x", map[string]complex128{"x": x})
				got, err2 := cdEval(rewritten, "x", map[string]complex128{"x": x})
				if err1 != nil || err2 != nil {
					t.Fatalf("%s at %v: %v, %v", original, x, err1, err2)
				}
				if cmplx.Abs(got.v-want.v) > 1e-7*(1+cmplx.Abs(want.v)) {
					t.Errorf("%s at %v: rewrite %v, exponential %v", original, x, got.v, want.v)
				}
			}
		}
	}
}

// The second resort is numeric, and must not hold for the equation of a smaller family either: the number of
// exponentials follows the highest order in the texts.
func TestAbstractFunctionInstanceCheckFollowsTheOrders(t *testing.T) {
	// The three-term family's equation for f: f''' = e1*f'' - e2*f' + e3*f.
	alphas := make([]*big.Rat, 3)
	for j := int64(0); j < 3; j++ {
		alphas[j] = afInstanceRate("f", j, 0)
	}
	e1 := new(big.Rat).Add(new(big.Rat).Add(alphas[0], alphas[1]), alphas[2])
	e2 := new(big.Rat).Add(new(big.Rat).Add(new(big.Rat).Mul(alphas[0], alphas[1]), new(big.Rat).Mul(alphas[0], alphas[2])), new(big.Rat).Mul(alphas[1], alphas[2]))
	e3 := new(big.Rat).Mul(new(big.Rat).Mul(alphas[0], alphas[1]), alphas[2])
	answer := fmt.Sprintf("(Derivative(2)(f)(x)-(%s)*Derivative(1)(f)(x)+(%s)*f(x))/(%s)", e1.RatString(), e2.RatString(), e3.RatString())
	if abstractFunctionInstanceCheck("f(x)", answer, "x") {
		t.Errorf("the instance check accepted %s", answer)
	}
	if abstractFunctionInstanceCheck("f(x)", "(21/10)*Derivative(1)(f)(x)-(1/10)*f(x)", "x") {
		t.Error("the instance check accepted the reported false primitive")
	}
	for _, row := range [][2]string{
		{"Derivative(1)(f)(x)", "f(x)"},
		{"f(x)", "Derivative(-1)(f)(x)"},
		{"Derivative(3)(f)(x)", "Derivative(2)(f)(x)"},
		{"Derivative(1)(f)(x)/(1+f(x))", "log(1+f(x))"},
	} {
		if !abstractFunctionInstanceCheck(row[0], row[1], "x") {
			t.Errorf("the instance check refused %s as a primitive of %s", row[1], row[0])
		}
	}
	if _, ok := afInstanceTerms("Derivative(33)(f)(x)"); ok {
		t.Error("an instance was built for order 33")
	}
}

func TestAbstractFunctionZeroTest(t *testing.T) {
	for _, row := range []struct {
		text string
		zero bool
	}{
		{"a-a", true},
		{"(a+b)^2-a^2-2*a*b-b^2", true},
		{"1/10000000000", false},
		{"1/1000000000000000000000000000000000000000000000000000000000000000000000", false},
		{"a/10000000000000000000000000", false},
		{"sqrt(a)^2-a", true},
		{"exp(a)*exp(b)-exp(a+b)", true},
		{"sqrt(a)/10000000000", false},
		{"sqrt(a)^2-a+sqrt(b)/10000000000000000000000000", false},
		// No size of a term passes for zero next to a relation that needs 256 bits.
		{"sqrt(a)^2-a+sqrt(b)/10000000000000000000000000000000000000000000000000000000000000000000000", false},
		{"sin(a)^2+cos(a)^2-1+exp(-500*a)", false},
		{"sin(a)^2+cos(a)^2-1+exp(-1000)", false},
		{"sqrt(a+exp(-500*a))-sqrt(a)", false},
		// Absorbed in an addition at any precision: the sum is exactly 0 at 256 bits.
		{"a-(a+exp(-1000))", false},
		{"a-(a+1/exp(1000))", false},
		{"a-(a+10^(-201/2))", false},
		// Underflowed to exactly 0 by a lifted exp: that is no evidence of no term.
		{"a-(a+exp(-20000))", false},
		{"a-(a+exp(100000*a))", false},
		{"sin(a)^2+cos(a)^2-1+exp(-20000)", false},
		// A relation with large coefficients is still a zero: rounding scales with the terms.
		{"10000000000000000000000*sqrt(a)^2-10000000000000000000000*a", true},
		// True on part of the plane is not a zero.
		{"sqrt(a^2)-a", false},
		{"log(exp(a))-a", false},
	} {
		parsed, ok := sfbpParse(row.text)
		if !ok {
			t.Fatalf("parse %s", row.text)
		}
		if got := afZeroTest(parsed) == afZero; got != row.zero {
			t.Errorf("afZeroTest(%s) reads as zero = %v, want %v", row.text, got, row.zero)
		}
	}
	// Equal arguments make equal values in the exact test, however they are spelled.
	for _, text := range []string{"sqrt(a*b)-(a^1*b^1)^(1/2)", "exp(2*a)-exp(a+a)", "(a*b)^(3/2)-(b*a)^(3/2)", "sin(a+b)-sin(b+a)"} {
		parsed, ok := sfbpParse(text)
		if !ok {
			t.Fatalf("parse %s", text)
		}
		if afExactVerdict(parsed) != afZero {
			t.Errorf("%s is not an exact zero", text)
		}
	}
	// A vanishing numerator over a denominator with a small term.
	parsed, ok := sfbpParse("(sqrt(a)^2-a)/(1+exp(-500*a))")
	if !ok {
		t.Fatal("parse")
	}
	if afZeroTest(parsed) != afZero {
		t.Error("a vanishing numerator does not read as zero")
	}
	// Exact arithmetic decides rational expressions outright, however small the value.
	for _, text := range []string{"1/10000000000", "a/10000000000000000000000000", "a^3600-a^3599"} {
		parsed, _ := sfbpParse(text)
		if afExactVerdict(parsed) != afNonzero {
			t.Errorf("%s is not an exact nonzero", text)
		}
	}
}

// A remainder is not zero because it is small. Each of these came back as the dropped form, labelled proved.
func TestAbstractFunctionRemaindersAreNotZeroBySize(t *testing.T) {
	for _, row := range []struct{ integrand, dropped string }{
		{"Derivative(1)(f)(x)+exp(-500*x)", "f(x)"},
		{"Derivative(1)(f)(x)+exp(-300*x)", "f(x)"},
		{"Derivative(1)(f)(x)+exp(-1000*x^2)", "f(x)"},
		{"Derivative(1)(f)(x)+x^3600", "f(x)"},
		{"Derivative(1)(f)(x)+x^1000000", "f(x)"},
		{"Derivative(1)(f)(x)+exp(-1000)", "f(x)"},
		{"Derivative(1)(f)(x)+1/exp(1000)", "f(x)"},
		{"Derivative(1)(f)(x)+10^(-201/2)", "f(x)"},
		{"Derivative(1)(f)(x)+sqrt(x)/1000000000000000/1000000000000000/1000000000000000/1000000000000000", "f(x)"},
		{"Derivative(1)(f)(x)/(1+f(x))+exp(-1000)", "log(1+f(x))"},
		// Past the exact range of the 256-bit exp, a lifted value underflows to exactly 0.
		{"Derivative(1)(f)(x)+exp(-20000)", "f(x)"},
		{"Derivative(1)(f)(x)+exp(-100000)", "f(x)"},
		{"Derivative(1)(f)(x)*(1+exp(-20000))", "f(x)"},
		{"Derivative(1)(f)(x)+exp(100000*x)", "f(x)"},
		{"Derivative(1)(f)(x)+exp(1000000000*x)", "f(x)"},
		{"Derivative(1)(f)(x)+exp(1000000000000000*x^2)", "f(x)"},
		{"Derivative(1)(f)(x)+exp(-1000000000000000*x^3)", "f(x)"},
		{"Derivative(1)(f)(x)+exp(-20000)+sin(x)^2+cos(x)^2-1", "f(x)"},
		{"Derivative(1)(f)(x)+exp(-20000)+sqrt(x)^2-x", "f(x)"},
	} {
		if abstractFunctionCheck(row.integrand, row.dropped, "x") {
			t.Errorf("the check accepted %s as a primitive of %s", row.dropped, row.integrand)
		}
		if RubiResultEquivalent(row.integrand, "x", row.dropped, "unrelated") {
			t.Errorf("the RUBI comparison accepted %s as a primitive of %s", row.dropped, row.integrand)
		}
		answer, err := IntegrateStringWithParams(row.integrand, "x", nil)
		if err != nil {
			continue
		}
		compact := strings.ReplaceAll(answer, " ", "")
		if compact == row.dropped || compact == "log(f(x)+1)" {
			t.Errorf("%s returned %s", row.integrand, answer)
		}
	}
}

// The two differentiators must agree before an answer is accepted, and these two were wrong.
func TestAbstractFunctionCheckSurvivesDifferentiatorBugs(t *testing.T) {
	for _, row := range []struct {
		integrand, answer string
		want              bool
	}{
		{"Derivative(1)(f)(x)", "f(x)+BesselJ(0,f(x))", false},
		{"Derivative(1)(f)(x)", "f(x)+BesselY(0,f(x))", false},
		{"Derivative(1)(f)(x)", "f(x)+BesselJ(0,f(x)^2)", false},
		{"Derivative(1)(f)(x)", "f(x)+SphericalBesselJ(0,f(x))", false},
		{"-f(x)*exp(-f(x))*Derivative(1)(f)(x)", "-GAMMA(2,f(x))", false},
		{"-f(x)*exp(-f(x))*Derivative(1)(f)(x)", "GAMMA(2,f(x))", true},
	} {
		if got := abstractFunctionCheck(row.integrand, row.answer, "x"); got != row.want {
			t.Errorf("check of %s against %s = %v, want %v", row.answer, row.integrand, got, row.want)
		}
	}
}

func TestComputeDerivativeOfSpecialFunctionsAtDegreeZero(t *testing.T) {
	parse := func(text string) ast.Expr {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", text, errs)
		}
		return parsed
	}
	for _, text := range []string{"BesselJ(0,x)", "BesselY(0,x)", "BesselI(0,x)", "BesselK(0,x)", "SphericalBesselJ(0,x)"} {
		if got := computeDerivative(parse(text), "x"); got == "0" {
			t.Errorf("D(%s) = 0", text)
		}
	}
	for _, text := range []string{"ChebyshevT(0,x)", "ChebyshevU(0,x)", "LegendreP(0,x)", "HermiteH(0,x)", "LaguerreL(0,x)"} {
		if got := computeDerivative(parse(text), "x"); got != "0" {
			t.Errorf("D(%s) = %q, want 0", text, got)
		}
	}
	// Capital GAMMA(a, z) is the upper incomplete function: its derivative is -z^(a-1)*exp(-z).
	x := complex128(0.7 + 0.4i)
	derivative, err := cdEval(parse(computeDerivative(parse("GAMMA(3,x)"), "x")), "x", map[string]complex128{"x": x})
	if err != nil {
		t.Fatal(err)
	}
	if want := -x * x * cmplx.Exp(-x); cmplx.Abs(derivative.v-want) > 1e-12 {
		t.Errorf("D(GAMMA(3,x)) at %v = %v, want %v", x, derivative.v, want)
	}
	lower, err := cdEval(parse(computeDerivative(parse("gamma(3,x)"), "x")), "x", map[string]complex128{"x": x})
	if err != nil {
		t.Fatal(err)
	}
	if want := x * x * cmplx.Exp(-x); cmplx.Abs(lower.v-want) > 1e-12 {
		t.Errorf("D(gamma(3,x)) at %v = %v, want %v", x, lower.v, want)
	}
}

// Each of these used to stall the check on a short input.
func TestAbstractFunctionCheckStaysBounded(t *testing.T) {
	nested := "x"
	for i := 0; i < 9; i++ {
		nested = "f(" + nested + ")"
	}
	// The worker can outlive the test, so it must not call t.Error: it sends its failure messages
	// and the test goroutine reports them.
	finished := make(chan []string, 1)
	go func() {
		var failures []string
		if abstractFunctionCheck("Derivative(+99999999999)(f)(x)", "f(x)", "x") {
			failures = append(failures, "an order of 1e11 was accepted")
		}
		abstractFunctionCheck("Derivative(1)(f)(x)+((x^100)^100)^100", "f(x)", "x")
		abstractFunctionCheck(nested, "f(x)", "x")
		for _, text := range []string{"(x^100)^100-x^10000", "((x^100)^100)^100-x^1000000", "(x^1000000)^1000000"} {
			parsed, ok := sfbpParse(text)
			if !ok {
				failures = append(failures, "parse "+text)
				continue
			}
			afExactVerdict(parsed)
		}
		finished <- failures
	}()
	select {
	case failures := <-finished:
		for _, failure := range failures {
			t.Error(failure)
		}
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatal("the check did not finish on a short input")
	}
	parsed, ok := sfbpParse("(x^100)^100-x^10000")
	if !ok || afExactVerdict(parsed) != afZero {
		t.Error("(x^100)^100 - x^10000 is not an exact zero")
	}
}

func TestAbstractFunctionCheckKeepsBranchesAndNamesApart(t *testing.T) {
	for _, row := range [][2]string{
		{"Derivative(1)(f)(sqrt(x^2))", "f(x)"},
		{"Derivative(1)(f)(log(exp(x)))", "f(x)"},
	} {
		if abstractFunctionCheck(row[0], row[1], "x") {
			t.Errorf("%s accepted as a primitive of %s: its arguments agree on part of the plane only", row[1], row[0])
		}
	}
	if abstractFunctionInstanceCheck("f(x)", "Derivative(-1)(u)(x)", "x") {
		t.Error("the instance check cannot tell f from u")
	}
	letters := "abcdfghjklmnopqrstuvwxyzABCDFGHJKLMNOPQRSTUVWXYZ"
	seen := map[string]string{}
	for _, c := range letters {
		name := string(c)
		text := abstractFunctionInstance(name, 0, "x", afInstanceFamily{terms: 3})
		if other, clash := seen[text]; clash {
			t.Errorf("%s and %s share an instance", name, other)
		}
		seen[text] = name
		rates := map[string]bool{}
		for j := int64(0); j < 12; j++ {
			rates[afInstanceRate(name, j, 0).RatString()] = true
		}
		if len(rates) != 12 {
			t.Errorf("%s has repeated rates: %d of 12 distinct", name, len(rates))
		}
	}
	// Large coefficients are not a reason to refuse: rounding scales with the terms.
	big := "10000000000000000000000"
	if !abstractFunctionCheck(big+"*sqrt(x)^2*Derivative(1)(f)(x)", big+"*x*f(x)-"+big+"*Derivative(-1)(f)(x)", "x") {
		t.Error("a correct answer with large coefficients was refused")
	}
}
