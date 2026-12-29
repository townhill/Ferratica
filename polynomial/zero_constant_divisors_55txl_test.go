package polynomial

// Constants that are 0 (or another rational number) without showing it: sin(pi), cos(pi)+1, cos(pi/5)-(1+sqrt(5))/4.
// The engine read them as free constants and divided by them (Ferratica-55txl).

import (
	"errors"
	"fmt"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

func parse55txl(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(text)
	if len(errs) > 0 || e == nil {
		t.Fatalf("%s: %v", text, errs)
	}
	return e
}

// TestExactIntegrandConstants reads the rewrite alone. want "" means that the integrand is left as it is.
func TestExactIntegrandConstants(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"cos(sin(pi)*x)", "cos(0*x)"},
		{"x+cos(pi)+1", "x"},
		{"x+cos(pi/7)-cos(2*pi/7)+cos(3*pi/7)-1/2", "x"},
		{"x^(cos(pi/5)-(1+sqrt(5))/4)", "x^0"},
		{"x+sqrt(4)-2", "x"},
		{"x+abs(-2)-2", "x"},
		{"(arctan(1)-pi/4)*x", "0*x"},
		{"x+sin(1)^2+cos(1)^2-1", "x"},
		{"cos(pi/4)*x", "sqrt(2)/2*x"},
		{"exp(i*pi)*x", "-1*x"},
		{"x+4*arctan(1)", "x+pi"},
		{"x+2*cos(pi/6)", "x+sqrt(3)"},
		{"x+(-8)^(1/3)", "x+1+sqrt(3)*i"}, // the principal root
		// Nothing to rewrite, or nothing that is proved.
		{"x+sqrt(2)", ""},
		{"x+sqrt(8)", ""},
		{"sin(1)*x", ""},
		{"cos(pi/7)*x", ""},
		{"x+pi-3", ""},
		{"x+exp(1)-2", ""},
		{"sin(a)*x", ""},
		{"x+x", ""},
		{"tan(pi/2)*x", ""}, // a pole: not a value
	} {
		got, changed := exactIntegrandConstants(parse55txl(t, tc.in), nil)
		if tc.want == "" {
			if changed {
				t.Errorf("%s was rewritten to %s", tc.in, formatExpr(got))
			}
			continue
		}
		if !changed || strings.ReplaceAll(formatExpr(got), " ", "") != strings.ReplaceAll(formatExpr(parse55txl(t, tc.want)), " ", "") {
			t.Errorf("%s: got %s (changed %v), want %s", tc.in, formatExpr(got), changed, tc.want)
		}
	}
}

// TestExactIntegrandConstantsLeavesNamedSymbols: i, e and pi are the variable or a parameter when the request says so.
func TestExactIntegrandConstantsLeavesNamedSymbols(t *testing.T) {
	for name, text := range map[string]string{"i": "exp(i*pi)", "pi": "sin(pi)", "e": "e-e*cos(0*pi)+e"} {
		if got, changed := exactIntegrandConstants(parse55txl(t, text), []string{name}); changed && !exprContainsSymbol(got, name) {
			t.Errorf("%s with the symbol %s free became %s", text, name, formatExpr(got))
		}
	}
}

// TestExactConstantValuesAgreeWithTheEvaluator compares the value tables with the principal-branch evaluator.
func TestExactConstantValuesAgreeWithTheEvaluator(t *testing.T) {
	unit := map[string]complex128{"i": 1i}
	checked := 0
	check := func(text string) {
		e := parse55txl(t, text)
		value, changed := exactIntegrandConstants(e, nil)
		if !changed {
			return
		}
		want, okW := constantNumericValue(e, unit)
		got, okG := constantNumericValue(value, unit)
		if !okW || !okG {
			return
		}
		checked++
		if cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Errorf("%s = %v, but %s = %v", text, want, formatExpr(value), got)
		}
	}
	for _, fn := range []string{"sin", "cos", "tan", "cot", "sec", "csc"} {
		for k := -30; k <= 30; k++ {
			check(fmt.Sprintf("%s(%d*pi/12)", fn, k))
		}
	}
	for k := -30; k <= 30; k++ {
		check(fmt.Sprintf("exp(i*(%d*pi/12))", k))
	}
	for _, fn := range []string{"arcsin", "arccos", "arctan", "arccot", "arcsec", "arccsc"} {
		for _, arg := range []string{"1/2", "-1/2", "2", "-2", "sqrt(2)", "-sqrt(2)", "sqrt(2)/2", "-sqrt(2)/2", "sqrt(3)", "-sqrt(3)", "1", "-1"} {
			check(fn + "(" + arg + ")")
		}
	}
	for _, text := range []string{
		"4*arctan(1)", "cos(pi/12)*sin(pi/12)", "2*cos(pi/6)", "exp(i*pi/3)*exp(i*pi/4)", "exp(5*i*pi/6)^3", "exp(-i*pi/4)^(1/2)",
		"cos(pi/4)^(1/2)", "(-cos(pi/3))^(1/2)", "cos(3*pi/4)^(1/3)", "sqrt(cos(pi)*2)*sqrt(cos(pi)*3)", "arcsin(1)*arctan(1)",
		"tan(5*pi/12)/tan(pi/12)", "1/(1+cos(pi/4))", "exp(1+i*pi/6)", "log(cos(pi))", "cos(pi/3)^(-3/2)",
	} {
		check(text)
	}
	if checked < 396 {
		t.Fatalf("only %d values were compared", checked)
	}
}

// TestIntegralsWithZeroConstants: the integrand is a simple one once the constant has its value.
func TestIntegralsWithZeroConstants(t *testing.T) {
	for _, tc := range []struct{ integrand, simple string }{
		{"x^(sin(pi)-1)", "1/x"},
		{"cos(sin(pi)*x)", "1"},
		{"exp(sin(pi)*x)", "1"},
		{"1/(x*(x+cos(pi)+1))", "1/x^2"},
		{"x^(cos(pi))*x^(tan(pi/4)-1)", "1/x"},
		{"1/(x^2+sin(pi))", "1/x^2"},
		{"1/(x^2+cos(pi)+1)", "1/x^2"},
		{"1/(x^2+sin(pi/6)-1/2)", "1/x^2"},
		{"1/(x*(x+cos(pi/4)-sqrt(2)/2))", "1/x^2"},
		{"x^(2*sin(pi/3)-sqrt(3)-1)", "1/x"},
		{"cos((sqrt(4)-2)*x)", "1"},
		{"exp((exp(i*pi)+1)*x)", "1"},
		{"exp((arcsin(1)-pi/2)*x)", "1"},
		{"exp((arctan(1)-pi/4)*x)", "1"},
		{"1/(x*(x+abs(-2)-2))", "1/x^2"},
		{"1/(x*(x+cos(pi/7)-cos(2*pi/7)+cos(3*pi/7)-1/2))", "1/x^2"},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			t.Parallel()
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatal(err)
			}
			want, err := IntegrateString(tc.simple, "x")
			if err != nil {
				t.Fatal(err)
			}
			difference := parse55txl(t, "("+got+")-("+want+")")
			for _, at := range []complex128{0.7, 2.9, 1.3 + 0.4i} { // the answers may differ by a constant
				v, okV := constantNumericValue(difference, map[string]complex128{"x": at, "i": 1i})
				w, okW := constantNumericValue(difference, map[string]complex128{"x": at + 0.5, "i": 1i})
				if !okV || !okW || cmplx.Abs(v-w) > 1e-9 {
					t.Fatalf("got %s, want %s up to a constant", got, want)
				}
			}
		})
	}
}

// TestZeroConstantDivisorIsRefuted: an answer that divides by a constant that is 0 is undefined everywhere. The answers
// are those of the engine before the fix, and ones with a divisor that no table reads.
func TestZeroConstantDivisorIsRefuted(t *testing.T) {
	for _, tc := range []struct {
		answer, integrand string
		refuted           bool
	}{
		{"(1/(sin(pi)))*sin(sin(pi)*x)", "cos(sin(pi)*x)", true},
		{"x^(sin(pi)-1+1)/(sin(pi)-1+1)", "x^(sin(pi)-1)", true},
		{"((1/2)*tan((1/2)*pi)^2+1/2)*log(x)", "1/(x*(x+cos(pi)+1))", true}, // tan(pi/2) is a pole
		{"x/log(1)", "1/x", true},
		{"log(x+a) + tan(pi/2)*log(x+b)", "1/(x+a)", true},
		{"sin((sin(2)-2*sin(1)*cos(1))*x)/(sin(2)-2*sin(1)*cos(1))", "cos((sin(2)-2*sin(1)*cos(1))*x)", true},
		{"x/(cosh(1)^2-sinh(1)^2-1)", "1", true},
		{"x/(abs(-2)-2)", "1", true},
		// Right answers with constants near these.
		{"sin(sin(1)*x)/sin(1)", "cos(sin(1)*x)", false},
		{"sin(sin(3)*x)/sin(3)", "cos(sin(3)*x)", false},
		{"x/(cos(pi/7)-9/10)", "1/(cos(pi/7)-9/10)", false},
		{"x/(sin(22/7*1000))", "1/sin(22/7*1000)", false},
		{"x/tan(pi/8)", "1/tan(pi/8)", false},
		{"sin(sin(PI)*x)/sin(PI)", "cos(sin(PI)*x)", false}, // PI and Pi are free symbols
		{"log(x)/sin(Pi)", "1/(x*sin(Pi))", false},
	} {
		if got, detail := preExactIndependentRefutation(tc.integrand, tc.answer, "x", nil); got != tc.refuted {
			t.Errorf("%s for %s: refuted %v (%s), want %v", tc.answer, tc.integrand, got, detail, tc.refuted)
		}
	}
}

// TestDivisorZeroOnAnInterval: log(x^2)-2*log(x) is 0 for x > 0 and -2*pi*i for x < 0. An answer that divides by it is
// undefined for x > 0, where the integrand is not.
func TestDivisorZeroOnAnInterval(t *testing.T) {
	for _, tc := range []struct {
		answer, integrand string
		refuted           bool
	}{
		{"(log(x)-log(x+log(x^2)-2*log(x)))/(log(x^2)-2*log(x))", "1/(x*(x+log(x^2)-2*log(x)))", true},
		{"x*log(x)/(sqrt(x^2)-x)", "1/(sqrt(x^2)-x)", false}, // the integrand is undefined there too
		{"Σ_{z: (log(x) - (1/2)*log(x^2))*z^2 - 1/8 = 0} z*log(z*x - 1/2)", "1/(x^2+log(x^2)-2*log(x))", true},
		{"log(x)/log(2)", "1/(x*log(2))", false},
		{"log(log(x))", "1/(x*log(x))", false},
		{"-1/(x-1)", "1/(x-1)^2", false},
	} {
		if got, detail := preExactIndependentRefutation(tc.integrand, tc.answer, "x", nil); got != tc.refuted {
			t.Errorf("%s for %s: refuted %v (%s), want %v", tc.answer, tc.integrand, got, detail, tc.refuted)
		}
	}
}

// TestPowerRuleHoldsForNegativeX: log(x)+log(1/x) is 0 for x > 0 and off the real axis, and 2*pi*i for x < 0. The reverse
// power rule dropped it.
func TestPowerRuleHoldsForNegativeX(t *testing.T) {
	for integrand, dropped := range map[string]string{
		"arctan(x)*(1/(1+x^2)+(log(x)+log(1/x))/x)": "(1/2)*arctan(x)^2",
		"log(x)*(1/x+(log(x)+log(1/x))/(x+1))":      "(1/2)*log(x)^2",
		"arctan(x)/(1+x^2)+log(x)+log(1/x)":         "(1/2)*arctan(x)^2",
	} {
		if got, ok := tryIntegrateInverseFunctionPowerRule(parse55txl(t, integrand), "x"); ok {
			t.Errorf("%s: the power rule returned %s", integrand, got)
		}
		if got, err := IntegrateString(integrand, "x"); err != nil || got == dropped {
			t.Errorf("%s: got %q, %v", integrand, got, err)
		}
	}
	for _, integrand := range []string{"log(x)/x", "log(1/x)/x", "arcsin(x/a)^2/sqrt(a^2-x^2)", "arctan(x)^3/(1+x^2)"} {
		if _, ok := tryIntegrateInverseFunctionPowerRule(parse55txl(t, integrand), "x"); !ok {
			t.Errorf("%s: the power rule no longer applies", integrand)
		}
	}
}

// TestRationalValueOfConstant: a rational value is returned only with a proof.
func TestRationalValueOfConstant(t *testing.T) {
	for text, want := range map[string]*big.Rat{
		"cos(pi/7)-cos(2*pi/7)+cos(3*pi/7)": big.NewRat(1, 2),
		"cos(pi/5)-(1+sqrt(5))/4":           new(big.Rat),
		"cos(pi/7)*cos(2*pi/7)*cos(3*pi/7)": big.NewRat(1, 8),
		"sqrt(3+2*sqrt(2))-sqrt(2)":         big.NewRat(1, 1),
		"cos(pi/7)":                         nil,
		"sqrt(2)+sqrt(3)":                   nil,
		"exp(pi)-pi":                        nil,
		"355/113-pi":                        nil,
	} {
		got, ok := rationalValueOfConstant(parse55txl(t, text))
		if ok != (want != nil) || (ok && got.Cmp(want) != 0) {
			t.Errorf("%s: got %v %v, want %v", text, got, ok, want)
		}
	}
}

// TestConstantsAtZeroAndOne: the functions with the value 0 or 1 at 0 and at 1 are read as numbers. cosh(0)-1 is 0, and
// 1/(x^2+cosh(0)-1) ended in an error.
func TestConstantsAtZeroAndOne(t *testing.T) {
	for text, want := range map[string]string{
		"x+cosh(0)-1":            "x",
		"x*exp(0)":               "x*1",
		"x+log(1)":               "x",
		"x+sinh(sin(pi))":        "x",
		"x+acosh(cos(0))":        "x",
		"x*(tanh(0)+asinh(0)+1)": "x*1",
		"x*log(2)":               "x*log(2)",
		"x*cosh(1)":              "x*cosh(1)",
		"x*log(-1)":              "x*log(-1)",
		"x*exp(1)":               "x*exp(1)",
	} {
		got, _ := exactIntegrandConstants(parse55txl(t, text), []string{"x"})
		if formatExpr(got) != formatExpr(parse55txl(t, want)) {
			t.Errorf("%s: got %s, want %s", text, formatExpr(got), want)
		}
	}
	got, err := IntegrateString("1/(x^2+cosh(0)-1)", "x")
	if err != nil || !verifyHypergeometricAnswerByComplexAD("1/x^2", got, "x").Certifies() {
		t.Errorf("1/(x^2+cosh(0)-1): got %q, %v", got, err)
	}
	for _, undefined := range []string{"x/log(1)", "x/sinh(0)", "x/(cosh(0)-1)", "x/(exp(0)-1)"} {
		if _, err := IntegrateString(undefined, "x"); !errors.Is(err, ErrUndefinedInput) {
			t.Errorf("%s: got error %v, want ErrUndefinedInput", undefined, err)
		}
	}
}

// TestCapitalPiAndEKeepOneMeaning (Ferratica-mfkxx): the evaluators read PI, Pi and E as numbers and the field
// builder as symbols, so exp(x^2) was "verified" as an antiderivative of exp(x^2)*(2*x+sin(PI)).
func TestCapitalPiAndEKeepOneMeaning(t *testing.T) {
	for _, tc := range []struct {
		integrand, symbol string
		params            []string
	}{
		{"exp(x^2)*(2*x+sin(PI))", "PI", nil},
		{"exp(sin(PI)*x)", "PI", nil},
		{"exp(sin(Pi)*x)*x", "Pi", nil},
		{"exp(sin(Pi)*x)*x", "Pi", []string{"Pi"}},
		{"exp((E-e)*x)", "E", nil},
		{"exp(log(E)*x)-exp(x)", "E", nil},
	} {
		opts := DefaultIntegrateOptions()
		opts.Params = tc.params
		outcome, err := IntegrateExpr(tc.integrand, "x", opts)
		if err != nil || outcome.Status != IntegrationStatusSuccess {
			t.Errorf("%s: %v, %v", tc.integrand, outcome, err)
			continue
		}
		// With another name for the symbol both readings are the same, so the check is independent of the fix.
		rename := func(s string) string { return renameSymbolIdentifiers(s, map[string]string{tc.symbol: "q"}) }
		if !verifyHypergeometricAnswerByComplexAD(rename(tc.integrand), rename(outcome.Formatted), "x").Certifies() {
			t.Errorf("%s: %s is not an antiderivative for a free %s", tc.integrand, outcome.Formatted, tc.symbol)
		}
		if outcome.Expr != tc.integrand || strings.Contains(outcome.Formatted, tc.symbol[:1]+tc.symbol) {
			t.Errorf("%s: the alias shows in %q, %q", tc.integrand, outcome.Expr, outcome.Formatted)
		}
	}
}

// TestCapitalPiIsAFreeSymbol: only pi is the number for the integrator, so sin(Pi) is not 0.
func TestCapitalPiIsAFreeSymbol(t *testing.T) {
	got, err := IntegrateString("1/(x*sin(Pi))", "x")
	if err != nil || !strings.Contains(got, "Pi") {
		t.Errorf("1/(x*sin(Pi)): got %q, %v", got, err)
	}
	if _, err := IntegrateString("1/(x*sin(pi))", "x"); !errors.Is(err, ErrUndefinedInput) {
		t.Errorf("1/(x*sin(pi)): got error %v, want ErrUndefinedInput", err)
	}
	err = checkIntegrandDefinedSomewhere(parse55txl(t, "x*Pi/(Pi-Pi)"))
	if !errors.Is(err, ErrUndefinedInput) || !strings.Contains(err.Error(), "Pi-Pi") && !strings.Contains(err.Error(), "Pi - Pi") {
		t.Errorf("x*Pi/(Pi-Pi): got %v, want the division named as written", err)
	}
	// The simplifier reads Pi as pi, and its check does so too.
	if err := CheckExpressionDefinedString("1/sin(Pi)"); !errors.Is(err, ErrUndefinedInput) {
		t.Errorf("simplify 1/sin(Pi): got error %v, want ErrUndefinedInput", err)
	}
}

// TestRationalCandidateIsCheckedBeforeItsProof: sqrt(10^24+1)-10^12 is 5e-13. The minimal polynomial of fifteen such terms
// took minutes, before any route ran.
func TestRationalCandidateIsCheckedBeforeItsProof(t *testing.T) {
	near := parse55txl(t, "sqrt(10^24+1)-10^12")
	if equalAt256Bits(near, new(big.Rat)) {
		t.Error("sqrt(10^24+1)-10^12 was read as 0")
	}
	if !equalAt256Bits(parse55txl(t, "sqrt(3+2*sqrt(2))-sqrt(2)"), big.NewRat(1, 1)) {
		t.Error("sqrt(3+2*sqrt(2))-sqrt(2) was not read as 1")
	}
	terms := []string{"x*sin(x)"}
	roots := []string{}
	for k := 1; k <= 15; k++ {
		terms = append(terms, fmt.Sprintf("sqrt(10^24+%d)-10^12", k))
		roots = append(roots, fmt.Sprintf("sqrt(%d)", 4*k+3))
	}
	if hasSmallMinimalPolynomial(parse55txl(t, strings.Join(roots, "+"))) {
		t.Error("the sum of fifteen square roots passed the degree bound")
	}
	if !hasSmallMinimalPolynomial(parse55txl(t, "sqrt(2)*sqrt(3)-sqrt(2)*cbrt(5)+sqrt(2)")) {
		t.Error("a constant of degree 12 did not pass the degree bound")
	}
	start := time.Now()
	valuedIntegrandConstants(strings.Join(terms, "+"), "x", nil)
	if elapsed := time.Since(start); elapsed > 10*time.Second {
		t.Errorf("reading the constants took %v", elapsed)
	}
}

// constantsZeroByRealRootsOnly are not 0 on the principal branches and are 0 for a field that takes some root of each
// radicand: cbrt(-1) = -1, sqrt(-2)*sqrt(-3) = sqrt(6).
var constantsZeroByRealRootsOnly = []string{
	"cbrt(-1)+1", "cbrt(-8)+2", "(-1)^(2/3)-1", "(-1)^(1/5)+1", "(-32)^(1/5)+2", "((-2)^2)^(1/4)-(-2)^(1/2)",
	"sqrt(-2)*sqrt(-3)-sqrt(6)", "sqrt(1/(-2))-1/sqrt(-2)", "((1-sqrt(2))^3)^(1/3)-1+sqrt(2)",
	"sqrt(-log(2))*sqrt(-log(3))-sqrt(log(2)*log(3))", "exp(log(-8)/3)+2", "sin(4)^(2/3)-(-sin(4))^(2/3)",
	"(sin(4)^3)^(1/3)-sin(4)",
}

// TestSmallConstantIsNotProvedZero: the value of a constant selects a candidate, and a small enough factor makes every
// constant a candidate for 0. The proof has to hold on the principal branches, not for some choice of the roots.
func TestSmallConstantIsNotProvedZero(t *testing.T) {
	factors := []string{"1", "1/10^12", "1/10^60", "(sqrt(10^200+1)-10^100)", "exp(-400)"}
	for _, constant := range constantsZeroByRealRootsOnly {
		for _, factor := range factors {
			text := "(" + constant + ")*(" + factor + ")"
			if got, ok := rationalValueOfConstant(parse55txl(t, text)); ok {
				t.Errorf("%s was read as %s", text, got.RatString())
			}
		}
	}
	// The same factors on constants that are 0.
	for _, constant := range []string{
		"cbrt(8)-2", "cos(pi/7)-cos(2*pi/7)+cos(3*pi/7)-1/2", "log(4)-2*log(2)", "log(6)-log(2)-log(3)",
		"sqrt(3+2*sqrt(2))-1-sqrt(2)", "sin(2)^2+cos(2)^2-1",
	} {
		for _, factor := range factors[:2] {
			text := "(" + constant + ")*(" + factor + ")"
			if got, ok := rationalValueOfConstant(parse55txl(t, text)); !ok || got.Sign() != 0 {
				t.Errorf("%s: got %v %v, want 0", text, got, ok)
			}
		}
	}
}

// TestIntegralWithSmallConstantFactor: the antiderivative of c*x is c*x^2/2 for a small c too. It was 0.
func TestIntegralWithSmallConstantFactor(t *testing.T) {
	for _, constant := range constantsZeroByRealRootsOnly {
		for _, scale := range []string{"1000", "10^12", "10^30"} {
			factor := "((" + constant + ")/" + scale + ")"
			t.Run(factor, func(t *testing.T) {
				t.Parallel()
				got, err := IntegrateString(factor+"*x", "x")
				if err != nil {
					t.Fatal(err)
				}
				answer := parse55txl(t, got)
				at := func(e ast.Expr, x complex128) complex128 {
					v, ok := constantNumericValue(evaluableConstantForm(e), map[string]complex128{"x": x, "i": 1i, imaginaryUnitSymbol: 1i})
					if !ok {
						t.Fatalf("%s has no value at %v", got, x)
					}
					return v
				}
				want := 1.5 * at(parse55txl(t, factor), 0)
				if difference := at(answer, 2) - at(answer, 1); want == 0 || cmplx.Abs(difference-want) > 1e-9*cmplx.Abs(want) {
					t.Errorf("got %s: it grows by %v from 1 to 2, want %v", got, difference, want)
				}
			})
		}
	}
}

// TestZeroArgumentIsUndefined: sin(a-a) is 0, and the message names the symbols as the user wrote them.
func TestZeroArgumentIsUndefined(t *testing.T) {
	for _, integrand := range []string{"x/sin(a-a)", "x/sin(Pi-Pi)", "log(x)/tan(PI-PI)", "x/(cos(Pi-Pi)-1)", "x/(E-E)"} {
		_, err := IntegrateExpr(integrand, "x", nil)
		if !errors.Is(err, ErrUndefinedInput) || !strings.HasSuffix(err.Error(), "in "+integrand) {
			t.Errorf("%s: got error %v", integrand, err)
		}
	}
	for _, integrand := range []string{"x/cos(a-a)", "x/sin(a-b)", "x*sin(a-a)"} {
		if _, err := IntegrateExpr(integrand, "x", nil); err != nil {
			t.Errorf("%s: got error %v", integrand, err)
		}
	}
}
