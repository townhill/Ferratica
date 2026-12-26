package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-ouwe9. The builder ran its structure tests with cosh(x) as a symbol with
// derivative 0. The rewrite changes what the generators are, so the tower it returns is tested
// again (hyperbolic_rewrite_certificate.go), and no search outside Integrate differentiates in a
// field where such a symbol is left.

// rewriteRefusal returns the reason and the generator of a refusal of the hyperbolic rewrite, and
// 0 for any other error and for none.
func rewriteRefusal(err error) (hyperbolicRewriteRefusalReason, string) {
	var refusal *hyperbolicRewriteRefusal
	if !errors.As(err, &refusal) {
		return 0, ""
	}
	return refusal.Reason, refusal.Generator
}

func TestRewrittenTowerIsCertifiedAgain(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		reason hyperbolicRewriteRefusalReason // 0: the rewritten tower is accepted
		kind   ExtensionType                  // of the generator the rewrite refuses
	}{
		// Irreducible while cosh(x) is an indeterminate; over Q(x, E) the radicand is a power.
		{"cosh(x)*sqrt(cosh(x)^2-1)", refusalNotCertified, ExtensionAlgebraic},
		{"cosh(x)*(cosh(x)^3)^(1/6)", refusalNotCertified, ExtensionAlgebraic},
		// Two roots, one of them rewritten: their independence is not tested here.
		{"cosh(x)*sqrt(cosh(x))*sqrt(x)", refusalNotCertified, ExtensionAlgebraic},
		{"cosh(x)*sqrt(x)*sqrt(cosh(x))", refusalNotCertified, ExtensionAlgebraic},
		// One function written twice, once through exp: the field's exp(x) lies above the first.
		{"cosh(x)*sqrt(x+cosh(x))*sqrt(x+(exp(x)+exp(-x))/2)", refusalGeneratorAbove, ExtensionAlgebraic},

		// A single rewritten root is algebraic over Q(x, E) as it was over Q(x, cosh(x)).
		{expr: "cosh(x)*sqrt(x^2+cosh(x))"},
		// The tangent of a hyperbolic call is built over exp(x) by the builder, which decides
		// there whether a second tangent is a new monomial: the rewrite has only the integrand
		// left to rewrite (TestTrigOfAHyperbolicCallIsBuiltOverExp).
		{expr: "cosh(x)*tan(cosh(x))"},
		{expr: "cosh(x)*sin(cosh(x))"},
		{expr: "cosh(x)*(tan(2*cosh(x)) - tan(cosh(x)))"},
		{expr: "cosh(x)*tan(3*cosh(x))*tan(cosh(x))"},
		{expr: "sinh(x)*(sin(3*sinh(x)) + sin(sinh(x)))"},
		{expr: "cosh(x)*tan(cosh(x))*tan((exp(x)+exp(-x))/2)"},
		{expr: "cosh(x)*cosh(x)^(1/3)"},
		{expr: "sinh(x)^(3/2)/x^3"},
		// Generators the rewrite does not touch are tested over the larger field and stay.
		{expr: "cosh(x)*tan(x)"},
		{expr: "cosh(x)*exp(x^2)"},
		{expr: "cosh(x)*atan(x)"},
		{expr: "cosh(x)*atan(x)*atan(2*x)"},
		{expr: "cosh(x)*asin(x)*acot(2*x)"},
		{expr: "cosh(x)*log(x)*log(x+1)"},
		{expr: "sinh(x)*erf(x)"},
		{expr: "cosh(x)*sqrt(log(x))"},
		// Roots the rewrite does not touch keep the builder's certificate, two of them too.
		{expr: "cosh(x)*sqrt(x)*sqrt(x+1)"},
		{expr: "cosh(x)*erf(x)*sqrt(x)"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			num, den, field := builtForHyperbolicTest(t, tc.expr)
			n, d, rewritten, err := RewriteHyperbolicToExponential(num, den, field)
			reason, generator := rewriteRefusal(err)
			if reason != tc.reason {
				t.Fatalf("refusal reason = %d (%v), want %d\n%s", reason, err, tc.reason, towerDescription(field))
			}
			if tc.reason != 0 {
				ext := field.GetExtension(generator)
				if ext == nil || ext.Type != tc.kind {
					t.Fatalf("refused on %q (%v), want a generator of type %v\n%s", generator, err, tc.kind, towerDescription(field))
				}
				return
			}
			if err != nil || rewritten == field {
				t.Fatalf("not rewritten: %v", err)
			}
			if got := survivingHyperbolicPlaceholder(n, d, rewritten); got != "" {
				t.Fatalf("placeholder %q left:\n%s", got, towerDescription(rewritten))
			}
		})
	}
}

// Every kind of generator that has a structure test gets it: a dependent one is refused with a
// reason, an independent one is accepted. The rewrite reaches the exponential and tangent cases; the
// others are called here directly.
func TestEveryKindOfRewrittenMonomialIsTested(t *testing.T) {
	rational := func(expr string) *RationalFunc {
		rf, _ := builtRationalForHyperbolicTest(t, expr)
		return rf
	}
	gaussian := NewRationalFunc(NewPolyVar("t1"), polyOne) // exp(-x^2) in the field of erf(x), exp(x) in that of Ei(x)
	three := NewRationalConst(big.NewRat(3, 1))
	for _, tc := range []struct {
		name                   string
		below                  string // an expression whose field is the tower below
		kind                   ExtensionType
		dependent, independent *RationalFunc // the operand, or the derivative of a primitive
	}{
		{"exp", "exp(x)", ExtensionExp, rational("x/2"), rational("x^2")},
		{"log", "log(x)", ExtensionLog, rational("x^3"), rational("x+1")},
		{"tan", "tan(x)", ExtensionTan, rational("2*x"), rational("x^2")},
		// The primitives, by their derivative: arctan(2*x/(1-x^2)) = 2*arctan(x) + constant, and
		// arctan(2*x) is independent of arctan(x).
		{"arctan", "atan(x)", ExtensionArctan, rational("2/(1+x^2)"), rational("2/(1+4*x^2)")},
		{"arccot", "atan(x)", ExtensionArccot, rational("-1/(1+x^2)"), rational("-2/(1+4*x^2)")},
		{"arcsin", "log(x)", ExtensionArcsin, rational("2/x"), rational("1/(1+x^2)")},
		{"primitive", "erf(x)", ExtensionPrimitive, gaussian.Mul(three), rational("1/(x^2+1)")},
		{"incomplete gamma", "erf(x)", ExtensionGammaInc, gaussian.Mul(three), gaussian.Mul(gaussian)},
		{"erf", "erf(x)", ExtensionErf, gaussian.Mul(three), gaussian.Mul(gaussian)},
		{"Fresnel S", "erf(x)", ExtensionFresnelS, gaussian.Mul(three), gaussian.Mul(gaussian)},
		// li(exp(x)) = Ei(x): one derivative, exp(x)/x.
		{"li", "Ei(x)", ExtensionLi, gaussian.Mul(rational("1/x")), gaussian.Mul(rational("1/(x+1)"))},
		{"Ei", "Ei(x)", ExtensionEi, gaussian.Mul(rational("1/x")), gaussian.Mul(rational("1/(x+1)"))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, fb := builtRationalForHyperbolicTest(t, tc.below)
			generator := func(f *RationalFunc) *Extension {
				switch tc.kind {
				case ExtensionExp, ExtensionLog, ExtensionTan:
					return &Extension{Var: "w", Type: tc.kind, Operand: f}
				}
				return &Extension{Var: "w", Type: tc.kind, Deriv: f}
			}
			reason, name := rewriteRefusal(certifyRewrittenMonomial(generator(tc.dependent), fb.Field))
			if reason != refusalNotCertified || name != "w" {
				t.Errorf("%v accepted over\n%s", tc.dependent, towerDescription(fb.Field))
			}
			if err := certifyRewrittenMonomial(generator(tc.independent), fb.Field); err != nil {
				t.Errorf("%v refused: %v", tc.independent, err)
			}
		})
	}
}

// tangentsOfAPlaceholderForTest returns x*cosh(x) over a field with tan(m*cosh(x)) adjoined for
// each multiple m, every one the tangent of a constant, since D(cosh(x)) is read as 0 there. The
// builder made such towers until it built the tangent's argument over exp(x) (ensureTanExtension);
// the test makes them by hand.
func tangentsOfAPlaceholderForTest(t *testing.T, multiples ...int64) (*PolyOverField, *PolyOverField, *DifferentialField) {
	t.Helper()
	rf, fb := builtRationalForHyperbolicTest(t, "x*cosh(x)")
	field := fb.Field
	for i, m := range multiples {
		operand := NewRationalFunc(NewPolyVar("cosh(x)"), polyOne).Mul(NewRationalConst(big.NewRat(m, 1)))
		name := fmt.Sprintf("u%d", 90+i)
		if subst, adjoined, err := field.AddTanExtension(operand, name); err != nil || subst != nil || adjoined != name {
			t.Fatalf("tan(%d*cosh(x)) was not adjoined as %s: %v, %q, %v", m, name, subst, adjoined, err)
		}
	}
	top := field.GetTopVariable()
	return convertPolyMVToPolyOverField(rf.Num, top), convertPolyMVToPolyOverField(rf.Den, top), field
}

// Through E = exp(x) the tangents of cosh(x) and of 2*cosh(x) are tan(a) and tan(2*a) =
// 2*tan(a)/(1 - tan(a)^2): the second is in the field of the first and is no monomial over it
// (Bronstein, Symbolic Integration I, Thm 9.3.2(ii) and Cor 9.3.2(iv), printed pp.288-292). One
// rewritten tangent is a monomial over Q(x, E) and stays.
func TestRewrittenTangentsOfAPlaceholderAreCertifiedAgain(t *testing.T) {
	for _, tc := range []struct {
		multiples []int64
		refused   bool
	}{
		{[]int64{1}, false},
		{[]int64{3}, false},
		{[]int64{1, 2}, true},
		{[]int64{2, 1}, true},
		{[]int64{1, 3}, true},
		{[]int64{2, 3}, true},
		{[]int64{1, 2, 3}, true},
	} {
		t.Run(fmt.Sprint(tc.multiples), func(t *testing.T) {
			num, den, field := tangentsOfAPlaceholderForTest(t, tc.multiples...)
			n, d, rewritten, err := RewriteHyperbolicToExponential(num, den, field)
			reason, generator := rewriteRefusal(err)
			if tc.refused {
				ext := field.GetExtension(generator)
				if reason != refusalNotCertified || ext == nil || ext.Type != ExtensionTan {
					t.Fatalf("refusal = %d on %q (%v), want an uncertified tangent\n%s", reason, generator, err, towerDescription(field))
				}
				result, intErr := Integrate(num, den, field)
				var placeholder *hyperbolicPlaceholderError
				if result != nil || !errors.As(intErr, &placeholder) {
					t.Fatalf("Integrate = %v, %v; want the placeholder decline", result, intErr)
				}
				return
			}
			if err != nil || rewritten == field {
				t.Fatalf("not rewritten: %v", err)
			}
			if got := survivingHyperbolicPlaceholder(n, d, rewritten); got != "" {
				t.Fatalf("placeholder %q left:\n%s", got, towerDescription(rewritten))
			}
		})
	}
}

// A tower the rewrite cannot certify is left as the builder made it, with its placeholders, and
// Integrate declines there: neither an antiderivative nor a proof.
func TestIntegrateDeclinesWhenTheRewrittenTowerIsNotCertified(t *testing.T) {
	for _, expr := range []string{
		"cosh(x)*sqrt(cosh(x)^2-1)/x",
		"cosh(x)*sqrt(cosh(x))*sqrt(x)",
		"cosh(x)*(cosh(x)^3)^(1/6)/x",
	} {
		t.Run(expr, func(t *testing.T) {
			num, den, field := builtForHyperbolicTest(t, expr)
			result, err := Integrate(num, den, field)
			var placeholder *hyperbolicPlaceholderError
			if !errors.As(err, &placeholder) || !errors.Is(err, ErrRischDEUndecided) {
				t.Fatalf("Integrate = %v, %v; want the placeholder decline", result, err)
			}
			if result != nil {
				t.Fatalf("a result came with the decline: %v", result)
			}
		})
	}
}

// sin, cos, tan, sec, csc and cot of a hyperbolic call are built on a tangent generator whose
// operand is written through exp(x). Over the placeholder it was the tangent of a constant, and
// Integrate declined: sinh(x)*tan(cosh(x)) then came back from a later route without a certificate.
func TestTrigOfAHyperbolicCallIsBuiltOverExp(t *testing.T) {
	for _, expr := range []string{
		"tan(cosh(x))", "sin(cosh(x))", "cos(sinh(2*x))", "sec(tanh(x))", "csc(x*cosh(x))", "cot(1+sech(x))",
		"tan(2*cosh(x)) - tan(cosh(x))", "sin(3*sinh(x)) + sin(sinh(x))", "x*tan(cosh(x))^2",
		"tan(a*cosh(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			rf, fb := builtRationalForHyperbolicTest(t, expr, "a")
			if rf == nil || len(fb.Field.Extensions) == 0 {
				t.Fatalf("no generator built:\n%s", towerDescription(fb.Field))
			}
			tangents := 0
			for _, ext := range fb.Field.Extensions {
				vars := make(map[string]bool)
				addExtensionDefinitionVariables(ext, vars)
				if names := hyperbolicPlaceholdersAmong(vars, fb.Field); len(names) > 0 {
					t.Fatalf("%s is defined over the placeholder %s:\n%s", ext.Var, names[0], towerDescription(fb.Field))
				}
				if ext.Type != ExtensionTan {
					continue
				}
				tangents++
				if d := fb.Field.DerivOp.DerivRationalFunc(NewRationalFunc(NewPolyVar(ext.Var), polyOne)); d == nil || d.Simplify().IsZero() {
					t.Fatalf("D(%s) = %v: the tangent of a function of x is not a constant\n%s", ext.Var, d, towerDescription(fb.Field))
				}
			}
			if tangents == 0 {
				t.Fatalf("no tangent generator:\n%s", towerDescription(fb.Field))
			}
		})
	}
}

// The substitution u = cosh(x), u = sinh(x) or u = tanh(x) with a trigonometric function of u: the
// exact core integrates each over Q(x, exp(x), tan(u)) and the answer is checked by differentiation
// in that field.
func TestTrigOfAHyperbolicCallIsIntegratedByTheCore(t *testing.T) {
	for _, tc := range []struct{ expr, answer string }{
		{"sinh(x)*tan(cosh(x))", "(1/2)*log(1 + tan(cosh(x))^2)"},
		{"sinh(x)*tan(2*cosh(x))", "(1/4)*log(1 + tan(2*cosh(x))^2)"},
		{"cosh(x)*sec(sinh(x))^2", "tan(sinh(x))"},
		{"sech(x)^2*tan(tanh(x))", "(1/2)*log(1 + tan(tanh(x))^2)"},
		// tan(2*a) - 2*tan(a)/(1 - tan(a)^2) = 0 with a = cosh(x): the integrand is D(-cosh(x)/x).
		{"cosh(x)*(tan(2*cosh(x)) - 2*tan(cosh(x))/(1-tan(cosh(x))^2))/(x*log(x)) + cosh(x)/x^2 - sinh(x)/x", "(-exp(2*x) - 1)/(2*x*exp(x))"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			out, err := IntegrateExpr(tc.expr, "x", DefaultIntegrateOptions())
			if err != nil || out == nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("status %v, semantics %v, answer %q", out.Status, out.Semantics, out.Formatted)
			}
			if out.Certificate == nil || !out.Certificate.Verified || !out.Certificate.Verification.Certifies() {
				t.Fatalf("certificate %+v for %q, want a verified answer", out.Certificate, out.Formatted)
			}
			if out.Formatted != tc.answer {
				t.Fatalf("answer %q, want %q", out.Formatted, tc.answer)
			}
		})
	}
}

// IsInConstantField follows the rule of IsConstantInField: D(cosh(x)) = 0 in the field as built
// does not make an element over cosh(x) a constant of the request. derivativeVanishes is the bare
// derivative test, which the constant-system reduction keeps.
func TestIsInConstantFieldDoesNotCountAHyperbolicPlaceholder(t *testing.T) {
	for _, tc := range []struct {
		expr     string
		constant bool
	}{
		{"cosh(x)", false},
		{"3*sinh(2*x)^2+a", false},
		{"sqrt(cosh(x))", false},
		{"cosh(a)", true},
		{"a^2+2", true},
		{"x", false},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			rf, fb := builtRationalForHyperbolicTest(t, tc.expr, "a")
			if got := fb.Field.IsInConstantField(rf); got != tc.constant {
				t.Fatalf("IsInConstantField = %v, want %v", got, tc.constant)
			}
			if tc.expr != "x" && !fb.Field.derivativeVanishes(rf) {
				t.Fatalf("D(%s) is not 0 in the field as built; the row tests nothing:\n%s", tc.expr, towerDescription(fb.Field))
			}
		})
	}
}

// The chain-rule route for a special function reads the integrand as c*D(F(u))*F(u)^n with c a
// constant. It took cosh(x) for one: the first two rows were answered (1/2)*cosh(x)*FresnelS(x)^2
// and (1/4)*sinh(2*x)*FresnelC(x)^4.
func TestChainRuleRouteDoesNotTakeAHyperbolicCallForAConstant(t *testing.T) {
	for _, tc := range []struct{ expr, function string }{
		{"cosh(x)*sin(pi*x^2/2)*FresnelS(x)", "FresnelS"},
		{"sinh(2*x)*cos(pi*x^2/2)*FresnelC(x)^3", "FresnelC"},
		{"sqrt(tanh(x))*sin(pi*x^2/2)*FresnelS(x)", "FresnelS"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			o, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: %v, %v", o, err)
			}
			if o.Status == IntegrationStatusSuccess || strings.Contains(o.Formatted, tc.function) {
				t.Fatalf("outcome = %v/%v, a candidate was printed: %s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}

// A constant written with a hyperbolic call is still a constant coefficient, and the second row,
// which the route answered wrongly as FresnelS(cosh(x))^2 times a function of cos(pi*cosh(x)^2/2),
// now gets its primitive with the certificate of the special-function field:
// D(FresnelS(c)*c + cos(pi*c^2/2)/pi) = sin(pi*c^2/2)*c'*c + FresnelS(c)*c' - sin(pi*c^2/2)*c*c'
// = sinh(x)*FresnelS(cosh(x)) for c = cosh(x). No numeric checker of the package evaluates a
// Fresnel integral, so the test reads the engine's own exact certificate.
func TestChainRuleRouteKeepsAConstantHyperbolicCoefficient(t *testing.T) {
	for _, tc := range []struct{ expr, term string }{
		{"cosh(a)*sin(pi*x^2/2)*FresnelS(x)", "cosh(a)*FresnelS(x)^2"},
		{"sinh(x)*FresnelS(cosh(x))", "cosh(x)*FresnelS(cosh(x))"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			o, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: %v, %v", o, err)
			}
			if o.Status != IntegrationStatusSuccess || o.Certificate == nil || !o.Certificate.Verified {
				t.Fatalf("outcome = %v/%v, certificate %+v; want a verified answer", o.Status, o.Semantics, o.Certificate)
			}
			if !strings.Contains(o.Formatted, tc.term) {
				t.Fatalf("answer = %s, want the term %s", o.Formatted, tc.term)
			}
		})
	}
}

// Both parallel Risch searches accept v when D(v) = f in the field they are given. For
// y^2 = cosh(x) the builder's field has D(y) = 0, and sqrt(cosh(x))*P(x, log(x)) was integrated
// with sqrt(cosh(x)) held constant. The tower search declines for such an f; the candidate search
// (Step C) skips every candidate written over a placeholder: without that it answers the last four
// rows, exp(x)*sqrt(cosh(x)) with itself and x*sqrt(sinh(2*x)) with (1/2)*x^2*sqrt(sinh(2*x)).
func TestParallelRischSearchesDeclineOverAHyperbolicPlaceholder(t *testing.T) {
	for _, expr := range []string{
		"x*sqrt(cosh(x))",
		"sqrt(cosh(x))*(x^2+log(x))",
		"cosh(x)^(1/3)*(x^2+log(x))",
		"x*sqrt(x+sinh(2*x))*log(x)",
		"exp(x)*sqrt(cosh(x))",
		"exp(x)*cosh(x)^(1/3)",
		"sqrt(sinh(2*x))",
		"x*sqrt(sinh(2*x))",
	} {
		t.Run(expr, func(t *testing.T) {
			rf, fb := builtRationalForHyperbolicTest(t, expr)
			if !writtenOverHyperbolicPlaceholder(rf, fb.Field) {
				t.Fatalf("no placeholder under the integrand; the row tests nothing:\n%s", towerDescription(fb.Field))
			}
			if anti, _, ok := tryParallelRischHeuristic(rf, fb.Field, time.Time{}); ok {
				t.Fatalf("the tower search answered %v", anti)
			}
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			if anti, ok := tryParallelRischFromASTCandidates(parsed, "x"); ok {
				t.Fatalf("the candidate search answered %v", anti)
			}
		})
	}
}

// End to end. The first row went out unverified: its string check is skipped as too costly and the
// refuter cannot evaluate LambertW(2). The others were refuted or printed the same way.
func TestRadicalOfAHyperbolicCallIsNotIntegratedAsAConstant(t *testing.T) {
	sum := "x^2"
	for k := 2; k <= 22; k++ {
		sum += fmt.Sprintf("+%d*x^%d", k, k+1)
	}
	for _, expr := range []string{
		"LambertW(2)*sqrt(cosh(x))*(" + sum + "+log(x))",
		"LambertW(2)*sqrt(cosh(x))*(x^2+log(x))",
		"LambertW(2)*sqrt(cosh(x))*x",
		"LambertW(2)*cosh(x)^(1/3)*(x^2+log(x))",
	} {
		t.Run(expr[:min(len(expr), 48)], func(t *testing.T) {
			o, err := IntegrateExpr(expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: %v, %v", o, err)
			}
			if o.Status == IntegrationStatusSuccess || strings.Contains(o.Formatted, "cosh") {
				t.Fatalf("outcome = %v/%v, a candidate was printed: %.160s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}
