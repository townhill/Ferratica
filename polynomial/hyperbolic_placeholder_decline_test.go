package polynomial

import (
	"errors"
	"fmt"
	"sort"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-ouwe9. A hyperbolic call of x is a symbol with derivative 0 until the rewrite
// writes it through exp. These tests pin the rules of hyperbolic_placeholder_guard.go and
// the rewrite's refusals: a field where such a symbol is left decides nothing.

// builtRationalForHyperbolicTest builds expr over Q(x) and returns it with its builder.
func builtRationalForHyperbolicTest(t *testing.T, expr string, params ...string) (*RationalFunc, *FieldBuilder) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", expr, errs)
	}
	fb := NewFieldBuilderWithParams("x", params)
	rf, err := fb.Build(parsed)
	if err != nil {
		t.Fatalf("build %s: %v", expr, err)
	}
	return rf, fb
}

// towerDescription prints every generator of field with its definition, and its derivation table.
func towerDescription(field *DifferentialField) string {
	var b strings.Builder
	for _, ext := range field.Extensions {
		fmt.Fprintf(&b, "%s type=%v operand=%v minpoly=%v deriv=%v\n", ext.Var, ext.Type, ext.Operand, ext.MinimalPoly, ext.Deriv)
	}
	names := make([]string, 0, len(field.DerivOp.VarDeriv))
	for v := range field.DerivOp.VarDeriv {
		names = append(names, v)
	}
	sort.Strings(names)
	for _, v := range names {
		fmt.Fprintf(&b, "D(%s)=%v\n", v, field.DerivOp.VarDeriv[v])
	}
	return b.String()
}

// The first three rows are exact derivatives. With cosh(x) (or sinh(x)) under the radical and the
// other function outside it, the rewrite leaves the radical's placeholder, and a proof route in
// that field called them non-elementary. The next rows have no hyperbolic call outside the radical
// (no rewrite at all; the algebraic core read cosh(x) as a parameter), and in the last two the
// field's own exp(x) lies above the radical, so the rewrite refuses.
func TestIntegrateDeclinesInAFieldWithAHyperbolicPlaceholder(t *testing.T) {
	for _, tc := range []struct{ expr, symbol string }{
		{"2*sqrt(x^3+cosh(x))^3 - 2*x^3*sqrt(x^3+cosh(x)) + (3*x^2*sinh(x)+sinh(x)^2)/sqrt(x^3+cosh(x))", "cosh(x)"}, // D(2*sinh(x)*sqrt(x^3+cosh(x)))
		{"sqrt(x^2+cosh(x))^3 - x^2*sqrt(x^2+cosh(x)) + sinh(x)*(2*x+sinh(x))/(2*sqrt(x^2+cosh(x)))", "cosh(x)"},     // D(sinh(x)*sqrt(x^2+cosh(x)))
		{"2*sqrt(x^3+sinh(x))^3 - 2*x^3*sqrt(x^3+sinh(x)) + (3*x^2*cosh(x)+cosh(x)^2)/sqrt(x^3+sinh(x))", "sinh(x)"}, // D(2*cosh(x)*sqrt(x^3+sinh(x)))
		{"sinh(x)^2/sqrt(x^3+cosh(x))", "cosh(x)"},
		{"sinh(x)/sqrt(x^2+cosh(2*x))", "cosh(2*x)"},
		{"1/((x^2+1)*sqrt(x^3+cosh(x)))", "cosh(x)"},
		{"1/(x*sqrt(cosh(x)))", "cosh(x)"},
		{"x*cosh(x)^(1/3)", "cosh(x)"},
		{"sqrt(x^3+cosh(x))*exp(x)*cosh(x)", "cosh(x)"},
		{"sqrt(x^3+cosh(x))*exp(x)*cosh(x) + sqrt(x^3+cosh(x))*exp(x)*sinh(x) + exp(x)*cosh(x)*(3*x^2+sinh(x))/(2*sqrt(x^3+cosh(x)))", "cosh(x)"}, // D(exp(x)*cosh(x)*sqrt(x^3+cosh(x)))
	} {
		t.Run(tc.expr, func(t *testing.T) {
			num, den, field := builtForHyperbolicTest(t, tc.expr)
			res, err := Integrate(num, den, field)
			var decline *hyperbolicPlaceholderError
			if res != nil || !errors.As(err, &decline) {
				t.Fatalf("Integrate = %+v, %v; want the placeholder decline", res, err)
			}
			if decline.Symbol != tc.symbol {
				t.Fatalf("declined over %q, want %q", decline.Symbol, tc.symbol)
			}
			if !errors.Is(err, ErrRischDEUndecided) {
				t.Fatalf("the decline is not an undecided outcome: %v", err)
			}
		})
	}
}

// The rewrite works on a field of its own. It used to rewrite the caller's field when it reused an
// exp generator, and with it every clone, which shares the extensions.
func TestHyperbolicRewriteLeavesTheCallersFieldAsItWas(t *testing.T) {
	for _, tc := range []struct {
		expr      string
		rewritten bool
	}{
		{"x*sinh(x)*sqrt(x+exp(x))", true},                // through the field's own exp(x)
		{"(x*sinh(x)/cosh(x)-2)/sqrt(x^2+cosh(x))", true}, // through a new generator
		{"sqrt(x^3+cosh(x))*exp(x)*cosh(x)", false},       // refused midway
	} {
		t.Run(tc.expr, func(t *testing.T) {
			num, den, field := builtForHyperbolicTest(t, tc.expr)
			clone := cloneDifferentialField(field)
			before := towerDescription(field)
			_, _, rewritten, err := RewriteHyperbolicToExponential(num, den, field)
			if (err == nil) != tc.rewritten {
				t.Fatalf("rewrite error = %v, want rewritten = %v", err, tc.rewritten)
			}
			if after := towerDescription(field); after != before {
				t.Fatalf("the caller's field changed:\n%s\nwas:\n%s", after, before)
			}
			if after := towerDescription(clone); after != before {
				t.Fatalf("a clone of the caller's field changed:\n%s\nwas:\n%s", after, before)
			}
			if err != nil {
				return
			}
			if rewritten == field {
				t.Fatalf("the rewrite returned the caller's field")
			}
			for _, ext := range rewritten.Extensions {
				for _, original := range field.Extensions {
					if ext == original {
						t.Fatalf("the rewritten field shares the generator %s with the caller's", ext.Var)
					}
				}
			}
		})
	}
}

// With exp(x) below the radical the rewritten radicand lies in the field under it and the
// derivative is recomputed there. With exp(x) above the radical it would depend on a generator
// above it; the rewrite refuses.
func TestHyperbolicRewriteNeedsTheExpGeneratorBelowWhatItRewrites(t *testing.T) {
	num, den, field := builtForHyperbolicTest(t, "exp(x)*cosh(x)*sqrt(x^3+cosh(x))")
	n, d, rewritten, err := RewriteHyperbolicToExponential(num, den, field)
	if err != nil {
		t.Fatalf("exp(x) below the radical: %v", err)
	}
	if got := survivingHyperbolicPlaceholder(n, d, rewritten); got != "" {
		t.Fatalf("placeholder left: %q", got)
	}
	top := rewritten.Extensions[len(rewritten.Extensions)-1]
	exp := rewritten.Extensions[0]
	if top.Type != ExtensionAlgebraic || exp.Type != ExtensionExp {
		t.Fatalf("tower is not exp below a radical:\n%s", towerDescription(rewritten))
	}
	// D(y) = (3*x^2 + sinh(x))/(2*y), and sinh(x) is written in the exp generator.
	derivVars := map[string]bool{}
	addRationalFuncVariables(top.Deriv, derivVars)
	if !derivVars[exp.Var] {
		t.Fatalf("D(%s) = %v does not hold the derivative of cosh(x)", top.Var, top.Deriv)
	}

	num, den, field = builtForHyperbolicTest(t, "sqrt(x^3+cosh(x))*exp(x)*cosh(x)")
	if field.Extensions[0].Type != ExtensionAlgebraic {
		t.Fatalf("the builder put exp(x) first; the test proves nothing:\n%s", towerDescription(field))
	}
	_, _, _, err = RewriteHyperbolicToExponential(num, den, field)
	if reason, generator := rewriteRefusal(err); reason != refusalGeneratorAbove || generator != field.Extensions[0].Var {
		t.Fatalf("exp(x) above the radical: error = %v, want a refusal on %s for the generator above it", err, field.Extensions[0].Var)
	}
}

// A special function's derivative is stored by the builder with the factor D(operand) in it. Over
// a placeholder that factor was computed as 0, and substituting into the stored derivative does
// not bring it back. The builder no longer makes such a generator (buildCall expands the
// argument), so the test builds one by hand, directly over the placeholder and over a radical of it.
func TestHyperbolicRewriteRefusesAStoredDerivativeOverAPlaceholder(t *testing.T) {
	for _, tc := range []struct{ expr, operand string }{
		{"x*cosh(x)", "cosh(x)"},
		{"x*cosh(x)*sqrt(cosh(x))", "y1"},
	} {
		t.Run(tc.operand, func(t *testing.T) {
			num, den, field := builtForHyperbolicTest(t, tc.expr)
			if tc.operand != "cosh(x)" && field.GetExtension(tc.operand) == nil {
				t.Fatalf("no generator %s:\n%s", tc.operand, towerDescription(field))
			}
			field.Extensions = append(field.Extensions, &Extension{
				Var:     "s9",
				Type:    ExtensionFresnelS,
				Operand: NewRationalFunc(NewPolyVar(tc.operand), polyOne),
				Deriv:   rationalZero,
			})
			field.DerivOp.VarDeriv["s9"] = rationalZero
			_, _, _, err := RewriteHyperbolicToExponential(num, den, field)
			if reason, generator := rewriteRefusal(err); reason != refusalStoredDerivative || generator != "s9" {
				t.Fatalf("error = %v, want a refusal on s9 for its stored derivative", err)
			}
		})
	}
}

// Two calls of one function are two symbols. Keyed by function, the collection kept one of them
// and the other stayed a constant in the rewritten integrand.
func TestHyperbolicRewriteCoversEveryArgumentOfAFunction(t *testing.T) {
	for _, tc := range []struct{ expr, operand string }{
		{"x*cosh(x)*cosh(2*x)", "x"},
		{"cosh(x)/(x+cosh(2*x))", "x"},
		{"x*sinh(x)*sinh(3*x)*cosh(x)", "x"},
		{"x*sinh(2*x)*sinh(4*x)/cosh(6*x)", "2*x"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			num, den, field := builtForHyperbolicTest(t, tc.expr)
			n, d, rewritten, err := RewriteHyperbolicToExponential(num, den, field)
			if err != nil {
				t.Fatalf("rewrite: %v", err)
			}
			if got := survivingHyperbolicPlaceholder(n, d, rewritten); got != "" {
				t.Fatalf("placeholder left in the rewritten integrand: %q", got)
			}
			if got := rewritten.Extensions[0].Operand.String(); got != tc.operand {
				t.Fatalf("E = exp(%s), want exp(%s)", got, tc.operand)
			}
		})
	}
}

// End to end: the core integrates a product of several frequencies itself, with its own exact
// check. It used to error on the calls the rewrite had left, and the answer came from the
// exponential-expansion fallback without a certificate.
func TestHyperbolicProductOfSeveralFrequenciesIsIntegratedByTheCore(t *testing.T) {
	for _, expr := range []string{
		"cosh(x)*cosh(2*x)*cosh(3*x)",
		"sinh(x)*sinh(2*x)*sinh(3*x)",
		"x*cosh(x)*cosh(2*x)",
	} {
		t.Run(expr, func(t *testing.T) {
			o, err := IntegrateExpr(expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: %v, %v", o, err)
			}
			if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary ||
				o.Certificate == nil || !o.Certificate.Verified {
				t.Fatalf("outcome = %v/%v, certificate %+v; want a verified elementary answer", o.Status, o.Semantics, o.Certificate)
			}
			if o.Certificate.Method == "hyperbolic-to-exponential-expansion" {
				t.Fatalf("answered by the expansion fallback, not by the core")
			}
			if !verifyAntiderivativeNumeric(expr, o.Formatted, "x", nil) {
				t.Fatalf("the answer does not differentiate to the integrand: %s", o.Formatted)
			}
		})
	}
}

// cosh(a) is a constant. It stays in the integrand and does not stop the rewrite of sinh(x).
func TestHyperbolicRewriteKeepsACallOfAConstant(t *testing.T) {
	num, den, field := builtForHyperbolicTest(t, "x*sinh(x)*cosh(a)", "a")
	n, d, rewritten, err := RewriteHyperbolicToExponential(num, den, field)
	if err != nil || rewritten == field {
		t.Fatalf("sinh(x) next to cosh(a) was not rewritten: %v", err)
	}
	vars := map[string]bool{}
	addPolyOverFieldVariables(n, vars)
	addPolyOverFieldVariables(d, vars)
	if !vars["cosh(a)"] || vars["sinh(x)"] {
		t.Fatalf("rewritten integrand %v / %v: want cosh(a) kept and sinh(x) gone", n, d)
	}

	num, den, field = builtForHyperbolicTest(t, "x*cosh(a)", "a")
	n, d, rewritten, err = RewriteHyperbolicToExponential(num, den, field)
	if err != nil || rewritten != field || n != num || d != den {
		t.Fatalf("an integrand with constant calls only was touched: %v", err)
	}
}

// D(cosh(x)) = 0 in the field as built. That does not make cosh(x), or a generator defined over
// it, a constant of the request.
func TestAnElementOverAHyperbolicPlaceholderIsNotAConstant(t *testing.T) {
	for _, tc := range []struct {
		expr     string
		constant bool
	}{
		{"cosh(x)", false},
		{"3*sinh(2*x)^2+a", false},
		{"sqrt(cosh(x))", false},
		{"cosh(a)", true},
		{"a^2+2", true},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			rf, fb := builtRationalForHyperbolicTest(t, tc.expr, "a")
			if got := IsConstantInField(rf, fb.Field); got != tc.constant {
				t.Fatalf("IsConstantInField = %v, want %v", got, tc.constant)
			}
		})
	}
}

// A special function of a hyperbolic call is built over the call's definition in exp, as log, exp
// and the inverse trigonometric functions are. Over the placeholder each of these builders minted
// a constant (LambertW(cosh(x)) = cW1) or stored a derivative 0.
func TestSpecialFunctionOfAHyperbolicCallIsBuiltOverExp(t *testing.T) {
	for _, expr := range []string{
		"LambertW(cosh(x))",
		"FresnelS(cosh(x))",
		"FresnelC(tanh(x))",
		"dilog(cosh(x))",
		"erf(sinh(2*x))",
		"Ei(cosh(x))",
		"Si(sinh(x))",
		"EllipticF(cosh(x), 1/2)",
		"GammaInc(2, cosh(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			rf, fb := builtRationalForHyperbolicTest(t, expr)
			vars := map[string]bool{}
			addRationalFuncVariables(rf, vars)
			for v := range vars {
				if fb.Field.DerivOp.ConstantVars[v] {
					t.Fatalf("%s was built as the constant %s", expr, v)
				}
			}
			top := fb.Field.GetTopVariable()
			num, den := convertPolyMVToPolyOverField(rf.Num, top), convertPolyMVToPolyOverField(rf.Den, top)
			if got := survivingHyperbolicPlaceholder(num, den, fb.Field); got != "" {
				t.Fatalf("placeholder %q left in the field:\n%s", got, towerDescription(fb.Field))
			}
			if IsConstantInField(rf, fb.Field) {
				t.Fatalf("%s has derivative 0 in the field:\n%s", expr, towerDescription(fb.Field))
			}
		})
	}
}

// No builder may turn a function of a hyperbolic call into a constant of the field with the call
// out of sight: that is the one state none of the rules can see afterwards. For every function
// name of buildCall's dispatch, either the placeholder is still visible in the result or in the
// field (Integrate then declines), or the result has a nonzero derivative.
func TestNoBuilderHidesAHyperbolicCallInAConstant(t *testing.T) {
	oneArgument := []string{
		"sqrt", "exp", "log", "ln", "sin", "cos", "tan", "sec", "csc", "cot",
		"sinh", "cosh", "tanh", "coth", "sech", "csch",
		"asinh", "arcsinh", "acosh", "arccosh", "atanh", "arctanh", "acoth", "arccoth",
		"asech", "arcsech", "acsch", "arccsch",
		"arctan", "atan", "arcsin", "asin", "arccos", "acos", "arcsec", "asec", "arccsc", "acsc", "arccot", "acot",
		"erf", "erfc", "Ei", "li", "Si", "Ci", "Li2", "dilog", "Ti2", "Cl2", "LambertW",
		"digamma", "psi", "trigamma", "EllipticE", "FresnelS", "FresnelC", "Gamma",
	}
	var exprs []string
	for _, name := range oneArgument {
		for _, arg := range []string{"cosh(x)", "tanh(2*x)", "x*sinh(x)"} {
			exprs = append(exprs, name+"("+arg+")")
		}
	}
	exprs = append(exprs,
		"polylog(2, cosh(x))", "polylog(3, tanh(x))", "polygamma(1, cosh(x))", "psi(1, cosh(x))",
		"EllipticF(cosh(x), 1/2)", "EllipticF(x, cosh(x))", "EllipticE(cosh(x), 1/2)", "EllipticE(x, cosh(x))",
		"hypergeometric1f1(1, 2, cosh(x))", "hyperu(1, 2, cosh(x))", "whittakerm(1, 2, cosh(x))", "whittakerw(1, 2, cosh(x))",
		"lowergamma(2, cosh(x))", "GammaInc(2, cosh(x))", "GammaInc(cosh(x), x)", "incompletebeta(cosh(x), 2, 3)",
		"2^cosh(x)", "x^cosh(x)", "cosh(x)^x", "cosh(x)^(1/3)", "cosh(x)^pi", "sqrt(2)^cosh(x)",
	)
	// The builder turns these away, and nothing is hidden in what is not built: a one-argument
	// EllipticE, a parameter that must be a constant and is cosh(x), and two Whittaker functions
	// whose exp generator the builder finds dependent. Any other expression must build, or the
	// test would pass on a builder that builds nothing.
	notBuilt := map[string]bool{
		"EllipticE(cosh(x))": true, "EllipticE(tanh(2*x))": true, "EllipticE(x*sinh(x))": true,
		"Gamma(cosh(x))": true, "Gamma(tanh(2*x))": true, "Gamma(x*sinh(x))": true,
		"EllipticF(x, cosh(x))": true, "EllipticE(x, cosh(x))": true,
		"GammaInc(cosh(x), x)": true, "incompletebeta(cosh(x), 2, 3)": true,
		"whittakerm(1, 2, cosh(x))": true, "whittakerw(1, 2, cosh(x))": true,
	}
	for _, expr := range exprs {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			fb := NewFieldBuilder("x")
			rf, err := fb.Build(parsed)
			if err != nil || rf == nil {
				if !notBuilt[expr] {
					t.Fatalf("not built: %v", err)
				}
				return // not built at all: nothing is hidden
			}
			if notBuilt[expr] {
				t.Fatalf("built now (%v); take it off the list of expressions the builder turns away", rf)
			}
			top := fb.Field.GetTopVariable()
			num, den := convertPolyMVToPolyOverField(rf.Num, top), convertPolyMVToPolyOverField(rf.Den, top)
			if survivingHyperbolicPlaceholder(num, den, fb.Field) != "" {
				return
			}
			if d := fb.Field.DerivOp.DerivRationalFunc(rf); d == nil || IsZeroInField(d.Simplify(), fb.Field) {
				t.Fatalf("built as a constant with the hyperbolic call out of sight: %v\n%s", rf, towerDescription(fb.Field))
			}
		})
	}
}

// The generator is shown with the argument as written.
func TestSpecialFunctionOfAHyperbolicCallKeepsItsWrittenArgument(t *testing.T) {
	rf, fb := builtRationalForHyperbolicTest(t, "FresnelS(cosh(x))")
	v, ok := rationalFuncAsSingleGeneratorVar(rf)
	if !ok {
		t.Fatalf("FresnelS(cosh(x)) is not a generator: %v", rf)
	}
	if got := fb.VarToExpr[v].ArgStr; got != "cosh(x)" {
		t.Fatalf("generator shown as FresnelS(%s), want FresnelS(cosh(x))", got)
	}
}

// Each of these was answered as if the special function were a constant, (1/2)*x^2*F(...), and the
// answer was reported verified (dilog, FresnelS, FresnelC, LambertW) or printed unverified. None
// has a closed form the engine knows: nothing naming the function may come back as an answer.
func TestSpecialFunctionOfAHyperbolicCallIsNotIntegratedAsAConstant(t *testing.T) {
	for _, tc := range []struct{ expr, function string }{
		{"x*LambertW(cosh(x))", "LambertW"},
		{"x*FresnelS(cosh(x))", "FresnelS"},
		{"x*FresnelC(tanh(x))", "FresnelC"},
		{"x*dilog(cosh(x))", "Li_2"},
		{"x*cosh(x)*FresnelS(cosh(x))", "FresnelS"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			o, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: %v, %v", o, err)
			}
			if o.Status == IntegrationStatusSuccess || (o.Certificate != nil && o.Certificate.Verified) {
				t.Fatalf("outcome = %v/%v, verified: %s", o.Status, o.Semantics, o.Formatted)
			}
			if strings.Contains(o.Formatted, tc.function) {
				t.Fatalf("a candidate was printed: %s", o.Formatted)
			}
		})
	}
}

// The hyperbolic phase runs before the fast path for logarithmic towers. The integrand below is
// the derivative of cosh(x)*log(log(x)); over log(x) and log(log(x)) alone the fast path took
// sinh(x) and cosh(x) for constants.
func TestHyperbolicPhaseRunsBeforeTheFastLogarithmicPath(t *testing.T) {
	num, den, field := builtForHyperbolicTest(t, "sinh(x)*log(log(x)) + cosh(x)/(x*log(x))")
	if !CanUseFastLogPath(field) {
		t.Fatalf("not a logarithmic tower; the test proves nothing:\n%s", towerDescription(field))
	}
	res, err := Integrate(num, den, field)
	if err != nil || res == nil {
		t.Fatalf("Integrate: %v, %v", res, err)
	}
	if res.WorkingField == nil || res.WorkingField.Extensions[0].Type != ExtensionExp {
		t.Fatalf("the result was not computed in the rewritten field")
	}
	if !res.IsElementary {
		t.Fatalf("an exact derivative was not integrated: %s", res.NonElementaryReason)
	}
	ver := VerifyIntegrationResult(res, res.WorkingNum, res.WorkingDen, res.WorkingField, nil)
	if ver == nil || !ver.Certifies() {
		t.Fatalf("the result does not differentiate to the rewritten integrand: %+v", ver)
	}
}
