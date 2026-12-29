package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// The constants log(q) and sqrt(q) of an integrand are written in terms of independent ones (Ferratica-k0sqv).
func TestRelateDependentNumericConstants(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"log(2)+log(4)", "log(2)+2*log(2)"},
		{"log(4)+log(8)", "log(4)+3/2*log(4)"},
		{"log(1/2)+log(2)", "-log(2)+log(2)"},
		{"log(6)+log(2)+log(3)", "log(2)+log(3)+log(2)+log(3)"},
		{"log(12)+log(18)", ""}, // independent: the exponent vectors (2,1) and (1,2)
		{"log(12)+log(18)+log(2)", "log(12)+2*log(12)-3*log(2)+log(2)"},
		{"log(2)+log(3)", ""},
		{"log(4)+x", ""}, // alone it depends on nothing
		{"log(-2)+log(2)", ""},
		{"1+log(1)", "1+0"},
		{"sqrt(2)+sqrt(8)", "sqrt(2)+2*sqrt(2)"},
		{"sqrt(2)+sqrt(1/2)", "sqrt(2)+1/2*sqrt(2)"},
		{"sqrt(2)+sqrt(3)+sqrt(6)", "sqrt(2)+sqrt(3)+sqrt(2)*sqrt(3)"},
		{"sqrt(2)+8^(1/2)", "sqrt(2)+2*sqrt(2)"},
		{"sqrt(2)+8^(-3/2)", "sqrt(2)+(2*sqrt(2))^(-3)"},
		{"2+sqrt(4)", "2+2"},
		{"sqrt(2)+sqrt(3)", ""},
		{"sqrt(8)+x", ""},
		{"sqrt(-2)+sqrt(-8)", "sqrt(-2)+2*sqrt(-2)"},
		{"sqrt(-2)+sqrt(-3)", ""},
		// A relation between numbers of different signs goes through i.
		{"sqrt(-2)+sqrt(-3)+sqrt(6)", "i*sqrt(2)+i*sqrt(3)+sqrt(2)*sqrt(3)"},
		{"sqrt(2)+sqrt(-3)+sqrt(-6)", "sqrt(2)+i*sqrt(3)+i*sqrt(2)*sqrt(3)"},
		{"sqrt(-2)+sqrt(3)+sqrt(-5)+sqrt(30)", "i*sqrt(2)+sqrt(3)+i*sqrt(5)+sqrt(2)*sqrt(3)*sqrt(5)"},
		{"sqrt(-1)+sqrt(-2)+sqrt(2)", "i+i*sqrt(2)+sqrt(2)"},
		{"sqrt(-1)+i", "i+i"},
		{"sqrt(-4)+i", "2*i+i"},
		{"sqrt(-2)+i*sqrt(2)", "i*sqrt(2)+i*sqrt(2)"},
		{"sqrt(-2)+i", ""},
		// One constant in two spellings.
		{"sqrt(2)+2^(3/2)", "sqrt(2)+sqrt(2)^3"},
		{"2^(3/2)+sqrt(8)", "sqrt(2)^3+2*sqrt(2)"},
		{"Sqrt(8)+2^0.5", "2*sqrt(2)+sqrt(2)"},
		{"sqrt(2)+2^(1/2)", "sqrt(2)+sqrt(2)"},
		{"x*2^(1/2)+2^(1/2)", ""},
		{"2^(3/2)+x*2^(3/2)", ""},
		{"sqrt(x)+sqrt(2*x)+sqrt(8*x)", ""},
	} {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.in, errs)
		}
		got, changed := relateDependentNumericConstants(parsed, true)
		if changed != (tc.want != "") {
			t.Errorf("%s: changed = %v (%s), want %v", tc.in, changed, formatExpr(got), tc.want != "")
			continue
		}
		if !changed {
			continue
		}
		want, errs := parser.Parse(tc.want)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.want, errs)
		}
		if exprs := []string{canonicalDisplayForm(formatExpr(got)), canonicalDisplayForm(formatExpr(want))}; exprs[0] != exprs[1] {
			// The spelling of a product may differ; the value may not.
			if cmp := compareConstantExprs(got, want); cmp.relation != constantsEqual {
				t.Errorf("%s -> %s, want %s (%s)", tc.in, exprs[0], exprs[1], cmp.reason)
			}
		}
		// Every rewrite is an identity on the principal branches.
		at := map[string]complex128{"x": 1.5}
		a, okA := constantNumericValue(parsed, at)
		b, okB := constantNumericValue(got, at)
		if !okA || !okB {
			t.Errorf("%s: no value (%v, %v)", tc.in, okA, okB)
		} else if d := a - b; real(d)*real(d)+imag(d)*imag(d) > 1e-24 {
			t.Errorf("%s = %v but its rewrite %s = %v", tc.in, a, formatExpr(got), b)
		}
	}
}

// i is a name like any other when it is a parameter or the variable.
func TestRelatedConstantsLeaveAParameterCalledIAlone(t *testing.T) {
	for _, tc := range []struct {
		expr, variable string
		params         []string
		want           string
	}{
		{"1/((x-sqrt(-1))*(x-i))", "x", nil, "1/((x - i)*(x - i))"},
		{"1/((x-sqrt(-1))*(x-i))", "x", []string{"i"}, ""},
		{"1/((i-sqrt(-1))*(i-2))", "i", nil, ""},
		{"1/((x-sqrt(-2))*(x-sqrt(-3))*(x-sqrt(6)))", "x", []string{"i"}, ""},
	} {
		got, changed := relateIntegrandConstants(tc.expr, tc.variable, tc.params)
		if changed != (tc.want != "") || canonicalDisplayForm(got) != canonicalDisplayForm(tc.want) {
			t.Errorf("%s d%s, parameters %v: got %q, want %q", tc.expr, tc.variable, tc.params, got, tc.want)
		}
	}
}

// Routes that serve the outermost request only still run on a rewritten integrand: the rewrite was once a nested
// pipeline call, and these lost their Appell F1 answers.
func TestRelatedConstantsKeepOutermostRoutes(t *testing.T) {
	for _, integrand := range []string{
		"(1+log(2)*x^2)^(1/3)*(2+log(4)*x^2)^(1/5)",
		"(1+sqrt(2)*x^2)^(1/3)*(2+sqrt(8)*x^2)^(1/5)",
	} {
		out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
			t.Errorf("%s: no answer: %v, %+v", integrand, err, out)
		} else if v := verifyHypergeometricAnswerByComplexAD(integrand, out.Formatted, "x"); !v.Certifies() {
			t.Errorf("%s: %s is not certified: %+v", integrand, out.Formatted, v)
		}
	}
}

// constantDivisionByZero judges an answer without the code under test: a denominator that is 0 to rounding in float64 at
// a generic point.
func constantDivisionByZero(e ast.Expr) string {
	at := map[string]complex128{"x": complex(0.7, 0.4), "a": complex(1.3, -0.6)}
	why := ""
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryDiv {
				v, okV := constantNumericValue(n.Right, at)
				scale, okS := constantErrorScale(n.Right, at)
				if okV && okS && cmplx.Abs(v) < 1e-13*scale {
					why = formatExpr(n.Right)
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return why
}

// Two spellings of one pole are one double pole. Every row divided by zero under a verified certificate before.
func TestDependentConstantPolesAreMerged(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
		want      string
	}{
		{"1/((x-log(2))*(2*x-log(4)))", nil, "-1/(2*(x-log(2)))"},
		{"1/((x-sqrt(2))*(2*x-sqrt(8)))", nil, "-1/(2*(x-sqrt(2)))"},
		{"1/((x-log(6))*(x-log(2)-log(3)))", nil, "-1/(x-log(6))"},
		{"1/((x-sqrt(6))*(x-sqrt(2)*sqrt(3)))", nil, "-1/(x-sqrt(6))"},
		{"1/((x+log(1/2))*(x-log(2)))", nil, "-1/(x-log(2))"},
		{"1/((x-2)*(x-sqrt(4)))", nil, "-1/(x-2)"},
		{"1/((x-log(2))*(2*x-log(4))^2)", nil, "-1/(8*(x-log(2))^2)"},
		{"1/((x-a*log(2))*(2*x-a*log(4)))", []string{"a"}, "-1/(2*(x-a*log(2)))"},
		{"1/((x-sqrt(-1))*(x-i))", nil, "-1/(x-i)"},
		{"1/((x-sqrt(-4))*(x-2*i))", nil, "-1/(x-2*i)"},
		{"1/((x-sqrt(-2))*(x-i*sqrt(2)))", nil, "-1/(x-i*sqrt(2))"},
		{"1/((x-sqrt(8))*(x-2^(3/2)))", nil, "-1/(x-sqrt(8))"},
		{"1/((x-sqrt(2))*(x-2^(1/2)))", nil, "-1/(x-sqrt(2))"},
		{"1/((x-sqrt(-2)*sqrt(-3))*(x+sqrt(6)))", nil, "-1/(x+sqrt(6))"},
		{"1/((x-sqrt(-2))*(x-sqrt(-3))*(x-sqrt(6)))", nil, ""},
		{"1/((x-sqrt(-2))*(x-sqrt(-3))*(x+sqrt(6)))", nil, ""},
		{"1/((a+x)*(x-log(2))*(2*x-log(4)))", []string{"a"}, ""},
		{"1/((a+x)*(x-sqrt(2))*(2*x-sqrt(8)))", []string{"a"}, ""},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{Params: tc.params, AllowSplit: true, AllowHeuristics: true, Verify: true})
			if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
				t.Fatalf("no answer: %v, %+v", err, out)
			}
			if parsed, errs := parser.Parse(out.Formatted); len(errs) == 0 {
				if why := constantDivisionByZero(parsed); why != "" {
					t.Fatalf("%s divides by 0 = %s", out.Formatted, why)
				}
			}
			if v := verifyHypergeometricAnswerByComplexAD(tc.integrand, out.Formatted, "x"); !v.Certifies() {
				t.Fatalf("%s is not certified: %+v", out.Formatted, v)
			}
			if tc.want != "" && !RubiResultEquivalent(tc.integrand, "x", out.Formatted, tc.want) {
				t.Errorf("got %s, want %s", out.Formatted, tc.want)
			}
			if tc.want != "" && strings.Contains(out.Formatted, "log(x") {
				t.Errorf("%s has a logarithm of x, want a rational function", out.Formatted)
			}
			if out.Expr != tc.integrand {
				t.Errorf("Expr = %q, want the request %q", out.Expr, tc.integrand)
			}
		})
	}
}

// Independent constants keep their answers, and a constant that depends on no other keeps its spelling.
func TestIndependentConstantPolesKeepTheirAnswers(t *testing.T) {
	for _, tc := range []struct{ integrand, want string }{
		{"1/((x-log(2))*(x-log(3)))", "log(x-log(2))/(log(2)-log(3))+log(x-log(3))/(log(3)-log(2))"},
		{"1/(x-log(4))", "log(x-log(4))"},
		{"1/(x-sqrt(8))", "log(x-sqrt(8))"},
		{"1/((x-sqrt(-2))*(x-sqrt(-3)))", "log(x-sqrt(-2))/(sqrt(-2)-sqrt(-3))+log(x-sqrt(-3))/(sqrt(-3)-sqrt(-2))"},
		{"1/((x-2*i)*(x-i))", "log(x-2*i)/i-log(x-i)/i"},
	} {
		out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
			t.Fatalf("%s: no answer: %v, %+v", tc.integrand, err, out)
		}
		if !RubiResultEquivalent(tc.integrand, "x", out.Formatted, tc.want) {
			t.Errorf("%s: got %s, want %s", tc.integrand, out.Formatted, tc.want)
		}
	}
}

// A division by a constant that is 0 only after an identity is a refutation, whatever the identity is.
func TestAnswerDividesByHiddenZero(t *testing.T) {
	for _, tc := range []struct {
		answer string
		want   bool
	}{
		{"log(x-log(2))/(log(2)-log(4)/2)", true},
		{"log(x)/(sqrt(3+2*sqrt(2))-1-sqrt(2))", true},
		{"log(x)/(4^(1/3)-2^(2/3))", true},
		{"log(x)/(exp(2)-exp(1)^2)", true},
		{"log(x)*(atan(1)-pi/4)^(-1)", true},
		{"x/((2*log(2)-log(4))*a)", true},
		{"-1/((2*log(4)-4*log(2))*x+2*log(4)*log(2)-log(4)^2)", true},
		{"log((log(4)-2*log(2))*x)", true},
		{"x/(sqrt(-1)-i)", true},
		{"x/(sqrt(-4)-2*i)", true},
		{"x/(e-exp(1))", true},
		{"x/(log(e)-1)", true},
		{"x/(asin(1)-pi/2)", true},
		{"x/(acos(0)-pi/2)", true},
		{"x/(log(-2)-log(2)-i*pi)", true},
		// Small, but not 0.
		{"x/(1-erf(10))", false},
		{"x/(1-tanh(45))", false},
		{"x/(1-tanh(100))", false},
		{"cos(x)/(pi/2-atan(10^40))", false},
		{"cos(x)/(pi/2-atan(10^90))", false},
		{"x/(sin(10^(-50))-10^(-50))", false},
		{"x/(cosh(99)-sinh(99))", false},
		{"cos(x)/(sin(pi^(-100))-pi^(-100))", false},
		{"cos(x)/(sin(pi^(-62))-pi^(-62))", false},
		{"cos(x)/(sin(e^(-70))-e^(-70))", false},
		{"cos(x)/(tan(pi^(-100))-pi^(-100))", false},
		{"cos(x)/(sinh(pi^(-100))-pi^(-100))", false},
		{"cos(x)/(atan(pi^(-100))-pi^(-100))", false},
		{"cos(x)/(tanh(pi^(-80))-pi^(-80))", false},
		{"cos(x)/(sin(a*pi^(-100))-a*pi^(-100))", false},
		{"cos(x)/(sin(3^(-100))-3^(-100))", false},
		{"cos(x)/(sin((2*pi/7)^900)-(2*pi/7)^900)", false},
		{"x/(sqrt(2)-1414213562373095048801688724209698078569671875376948073176679737990732478462107/1000000000000000000000000000000000000000000000000000000000000000000000000000000)", false},
		{"x/(sqrt(-1)+i)", false},
		{"x/(e-2718281828459045/1000000000000000)", false},
		{"log(x-log(2))/(log(2)-log(3))", false},
		{"x/(log(2)-6931471805599453/10000000000000000)", false}, // 1e-17, not 0
		{"x/(exp(-1000)+exp(-1001))", false},
		{"x/(a-log(2))", false},
		{"log(x)/(sqrt(2)+sqrt(3)-sqrt(5))", false},
		{"1/(x-log(2))", false},
		{"x/(1+i*sqrt(2))", false},
	} {
		parsed, errs := parser.Parse(tc.answer)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.answer, errs)
		}
		if why := answerDividesByHiddenZero(parsed, nil); (why != "") != tc.want {
			t.Errorf("%s: %q, want a hit: %v", tc.answer, why, tc.want)
		}
	}
}

// The sum over the roots of c*z^2-1 is empty when c is 0, whatever the integrand.
func TestRootSumDividesByHiddenZero(t *testing.T) {
	for _, tc := range []struct {
		answer string
		want   bool
	}{
		{"Σ_{z: ((4^(1/3))^2*(2^(1/3))^2 - 4*4^(1/3)*2^(1/3) + 4)*z^2 - 1 = 0} z*log(x - z)", true},
		{"Σ_{z: (2*log(2)-log(4))*z^9 + z = 0} z*log(x - z)", true},
		{"Σ_{z: z^2 - 1 = 0} (z/(2*log(2)-log(4)))*log(x - z)", true},
		{"Σ_{z: z^2 - 1 = 0} z*log(x - z) + x/(atan(1)-pi/4)", true},
		{"Σ_{z: (2*log(2)-log(5))*z^9 + (2*log(2)-log(4))*z - 1 = 0} z*log(x - z)", false},
		{"Σ_{z: z^2 - sqrt(2)*z - 1 = 0} z*log(x - z)", false},
	} {
		if why := rootSumDividesByHiddenZero(tc.answer, nil); (why != "") != tc.want {
			t.Errorf("%s: %q, want a hit: %v", tc.answer, why, tc.want)
		}
	}
}

// An answer found undefined by reading it is withheld in those words: no sample point refuted it.
func TestHiddenZeroVetoNamesItsGround(t *testing.T) {
	for _, answer := range []string{"log(x)/(2*log(2)-log(4))", "Σ_{z: (2*log(2)-log(4))*z^2 - 1 = 0} z*log(x - z)", "log(x)/(1/2-2/4)"} {
		out := vetoRefutedFinalOutcome("1/x", "x", DefaultIntegrateOptions(), &IntegrationOutcome{Formatted: answer, Status: IntegrationStatusSuccess})
		if out.Status == IntegrationStatusSuccess || out.Certificate == nil {
			t.Errorf("%s: shipped", answer)
			continue
		}
		if reason := out.Certificate.Reason; strings.Contains(reason, "complex AD") || !strings.Contains(reason, "undefined answer") {
			t.Errorf("%s: reason %q", answer, reason)
		}
	}
}

// e is a symbol when it is a parameter. (The parser reads i as the imaginary unit in any case.)
func TestHiddenZeroReadsParameters(t *testing.T) {
	parsed, _ := parser.Parse("x/(e-exp(1))")
	if why := answerDividesByHiddenZero(parsed, []string{"e"}); why != "" {
		t.Error(why)
	}
}

// The builder reads pi and e as constants and E, Pi and PI as free symbols, which the evaluators look up in lower case.
func TestHiddenZeroReadsSymbolsAsTheBuilderDoes(t *testing.T) {
	for _, tc := range []struct {
		answer string
		params []string
		zero   bool
	}{
		{"x/(E-exp(1))", nil, false},
		{"x/(Pi-4*atan(1))", nil, false},
		{"x/(PI-Pi+log(2)-log(4)/2)", nil, false},
		{"x/(E*(log(2)-log(4)/2))", nil, true},
		{"x/(E-E+log(2)-log(4)/2)", nil, true},
		{"x/(e-exp(1))", nil, true},
		{"x/(e-exp(1))", []string{"E"}, true},
		{"x/(E-exp(1))", []string{"E"}, false},
		{"x/(pi-4*atan(1))", []string{"Pi"}, true},
		{"x/(pi-4*atan(1))", []string{"pi"}, false},
	} {
		parsed, errs := parser.Parse(tc.answer)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.answer, errs)
		}
		if why := answerDividesByHiddenZero(parsed, tc.params); (why != "") != tc.zero {
			t.Errorf("%s %v: %q, want a hidden zero: %v", tc.answer, tc.params, why, tc.zero)
		}
	}
	for integrand, want := range map[string]string{
		"1/(E-exp(1))":         "1/(E - exp(1))*x",
		"1/(Pi-4*atan(1))":     "1/(Pi - pi)*x", // Pi is a free symbol
		"1/((x-E)*(x-exp(1)))": "1/(E - exp(1))*log(x - E) + (-1)/(E - exp(1))*log(x - exp(1))",
	} {
		out, err := IntegrateString(integrand, "x")
		if err != nil || out != want {
			t.Errorf("%s: %q, %v; want %q", integrand, out, err, want)
		}
	}
}

// A route renames the symbol e, and looked for it in any case: with E and no e the rename changed nothing, and the route
// called itself until the stack overflowed.
func TestSymbolCapitalEDoesNotRecurse(t *testing.T) {
	for _, integrand := range []string{"exp(x^2)/(x+E)", "atan(x)*exp(x^2)/(x+E)", "log(x)^2*sin(x)/(x+E)"} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", integrand, errs)
		}
		if out, ok := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(parsed, "x", nil); ok {
			t.Errorf("%s: %s", integrand, out)
		}
	}
	for _, name := range []string{"E", "e", "f"} {
		parsed, _ := parser.Parse("atan(x)/(" + name + "+" + name + "*x^2)^(3/2)")
		if _, ok := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(parsed, "x", nil); !ok {
			t.Errorf("atan(x)/(%s+%s*x^2)^(3/2) is declined", name, name)
		}
	}
}

// Poles that differ as texts: equal constants are one pole, different ones are two, and constants that nothing can
// evaluate count as two.
func TestConstantIsDistinctFromZero(t *testing.T) {
	for _, tc := range []struct {
		difference string
		want       bool
	}{
		{"log(2)-log(4)/2", false},
		{"1/2-2/4", false},
		{"sqrt(3+2*sqrt(2))-1-sqrt(2)", false},
		{"atan(1)-pi/4", false},
		{"acos(0)-pi/2", false},
		{"asin(1)-pi/2", false},
		{"acos(-1)-pi", false},
		{"acos(-1)-2", true},
		{"e-exp(1)", false},
		{"gamma(1/2)^2-pi", false},
		{"E-exp(1)", true},
		{"gamma(1/2)^2-Pi", true},
		{"Pi-PI", true},
		{"a-a", false},
		{"log(2)-log(3)", true},
		{"a-b", true},
		{"a-2*a", true},
		{"i-2*i", true},
		{"f(1)-f(2)", true},
		{"a-conj(a)", true},
		{"abs(a)-a", true},
		{"zeta(3)-pi^3/26", true},
		{"besselj(0,1)-besselj(0,2)", true},
		{"erf(10)-erf(11)+log(2)", true},
		{"1-tanh(45)", true},
		{"sin(10^(-20))-10^(-20)", true},
		{"sin(a^300)-a^300", true},
		{"atan(a^300)-a^300", true},
	} {
		parsed, errs := parser.Parse(tc.difference)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.difference, errs)
		}
		if got := constantIsDistinctFromZero(parsed, nil); got != tc.want {
			t.Errorf("%s: distinct = %v, want %v", tc.difference, got, tc.want)
		}
	}
}

// A dependence the rewrite does not read must not ship as a division by zero.
func TestUnreadConstantDependenceIsNotADivisionByZero(t *testing.T) {
	for _, integrand := range []string{
		"1/((x-sqrt(3+2*sqrt(2)))*(x-1-sqrt(2)))",
		"1/((x-4^(1/3))*(x-2^(2/3)))",
		"1/((x-exp(2))*(x-exp(1)^2))",
		"1/((x-atan(1))*(x-pi/4))",
		"1/((x-e)*(x-exp(1)))",
		"1/((x-asin(1))*(x-pi/2))",
		"1/((x-acos(0))*(x-pi/2))",
		"1/((x-log(e))*(x-1))",
	} {
		out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
			t.Logf("%s: no answer (%v)", integrand, err)
			if out != nil && out.Status == IntegrationStatusSuccess {
				t.Errorf("%s: success without an antiderivative: %q", integrand, out.Formatted)
			}
			continue
		}
		t.Logf("%s: %s", integrand, out.Formatted)
		parsed, errs := parser.Parse(out.Formatted)
		if len(errs) > 0 {
			continue
		}
		if why := constantDivisionByZero(parsed); why != "" {
			t.Errorf("%s: %s divides by 0 = %s", integrand, out.Formatted, why)
		}
	}
}
