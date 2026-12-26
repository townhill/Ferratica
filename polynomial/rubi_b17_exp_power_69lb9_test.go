package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-69lb9: products of exponentials under non-integer powers
// (integrate_exponential_power_product.go). The exact core read (cosh(u)+sinh(u))^n as exp(n*u), which differs
// from the principal power by exp(2*pi*i*n*K(u)) (Corless-Jeffrey 1996, Thm 5(c) p.31), so the final veto
// withheld it and RUBI 6.7.1 line 1049 was Undecided. The route answers f/k in the integrand's own powers.

// epp69Values are the parameter values of the off-strip checks: generic, non-integer exponents, slopes large
// enough that the sample points below put Im(u) outside (-pi, pi], where K(u) != 0.
var epp69Values = map[string]complex128{
	"F": 2.3, "a": 0.7, "b": 1.9, "c": 0.4, "d": 2.9, "g": 0.8, "f": 1.3, "m": 0.6, "n": 1.7,
}

// epp69OffStripPoints have |Im x| up to 3.5: with a slope 2 or 2.9 the arguments reach unwinding numbers
// K = -2..1; 0.5+0.3i stays on the principal strip.
var epp69OffStripPoints = []complex128{
	complex(0.2, 1.5), complex(-0.3, 2.4), complex(0.1, -1.7), complex(0.5, 0.3), complex(0.25, 3.5), complex(-0.45, -2.9),
}

func epp69Params(names []string) map[string]complex128 {
	out := map[string]complex128{}
	for _, name := range names {
		v, ok := epp69Values[name]
		if !ok {
			v = 1.1
		}
		out[name] = v
	}
	return out
}

// epp69OffStrip demands that d/dx answer = integrand at the off-strip points, where only a branch-correct answer
// can agree, and, when expForm is given, that the exp(p*u) reading of the answer is refuted there.
func epp69OffStrip(t *testing.T, integrand, answer, expForm string, params []string) {
	t.Helper()
	values := epp69Params(params)
	v, err := verifyByComplexADAt(answer, integrand, "x", values, epp69OffStripPoints)
	if err != nil {
		t.Fatalf("%s: off-strip check of %s: %v", integrand, answer, err)
	}
	if v.checked < len(epp69OffStripPoints)-1 || v.worst >= 1e-8 {
		t.Errorf("%s: %s is not an antiderivative off the strip: checked %d, worst %.3g", integrand, answer, v.checked, v.worst)
	}
	if expForm == "" {
		return
	}
	w, err := verifyByComplexADAt(expForm, integrand, "x", values, epp69OffStripPoints)
	if err != nil {
		t.Fatalf("%s: off-strip check of the exp form %s: %v", integrand, expForm, err)
	}
	if w.checked == 0 || w.worst < 1e-3 {
		t.Errorf("%s: the exp form %s was not refuted off the strip (checked %d, worst %.3g): the check does not discriminate",
			integrand, expForm, w.checked, w.worst)
	}
}

// epp69Certified demands the complex-AD certificate against the ORIGINAL integrand and refuses the 11/10 copy.
func epp69Certified(t *testing.T, integrand, answer string) {
	t.Helper()
	if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("%s: complex AD does not certify %s: %+v", integrand, answer, v)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+answer+")", "x"); v.Certifies() {
		t.Fatalf("%s: the 11/10 control certified", integrand)
	}
}

// epp69Pipeline integrates through IntegrateExpr (so through the final refutation veto) and demands this route.
func epp69Pipeline(t *testing.T, integrand string, params []string) string {
	t.Helper()
	out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if out.Status != IntegrationStatusSuccess || out.Certificate == nil || out.Certificate.Method != eppMethod {
		method := ""
		if out.Certificate != nil {
			method = out.Certificate.Engine + "/" + out.Certificate.Method
		}
		t.Fatalf("%s: status %s by %s, want success by %s: %s", integrand, out.Status, method, eppMethod, out.Formatted)
	}
	return out.Formatted
}

// The corpus rows, as the RUBI harness runs them: the public parametric API against RUBI's reference.
func TestRubiB17ExponentialPowerProductCorpusRows69lb9(t *testing.T) {
	for _, row := range []struct {
		integrand, rubi string
		params          []string
	}{
		// RUBI 6.7.1 line 1049 (Undecided before: the core's exp(n*(c+d*x)) form was withheld by the final veto).
		{"F^(a+b*x)*(cosh(c+d*x)+sinh(c+d*x))^n", "(e^(c+d*x))^n*F^(a+b*x)/(d*n+b*log(F))", []string{"F", "a", "b", "c", "d", "n"}},
		// RUBI 6.7.1 line 1050 (answered before by the exp-power substitution with its branch bookkeeping).
		{"F^(a+b*x)*(cosh(c+d*x)-sinh(c+d*x))^n", "-(e^(-c-d*x))^n*F^(a+b*x)/(d*n-b*log(F))", []string{"F", "a", "b", "c", "d", "n"}},
		// RUBI 2.3 line 765 (answered before by the core with log(exp(...)) branch terms).
		{"(a*F^(c+d*x))^m*(b*F^(e+f*x))^n", "(a*F^(c+d*x))^m*(b*F^(e+f*x))^n/((d*m+f*n)*log(F))", []string{"F", "a", "b", "c", "d", "e", "f", "m", "n"}},
	} {
		public, err := IntegrateStringWithParams(row.integrand, "x", row.params)
		if err != nil {
			t.Fatalf("%s: %v", row.integrand, err)
		}
		if isNonElementaryOutputString(public) || strings.Contains(public, UndecidedIntegralText) || strings.TrimSpace(public) == "" {
			t.Fatalf("%s: no answer: %s", row.integrand, public)
		}
		if !RubiResultEquivalent(row.integrand, "x", public, row.rubi) {
			t.Errorf("%s: answer %s is not equivalent to RUBI's %s", row.integrand, public, row.rubi)
		}
	}
}

// Line 1049 through the pipeline: this route answers, the answer survives the final veto, it is an
// antiderivative off the strip, and the refuter that withheld the core's exp form does not refute it.
func TestRubiB17ExponentialPowerProductRow1049SurvivesTheVeto69lb9(t *testing.T) {
	const row = "F^(a+b*x)*(cosh(c+d*x)+sinh(c+d*x))^n"
	params := []string{"F", "a", "b", "c", "d", "n"}
	answer := epp69Pipeline(t, row, params)
	epp69Certified(t, row, answer)
	const expForm = "F^(a+b*x)*exp(n*(c+d*x))/(d*n+b*log(F))"
	epp69OffStrip(t, row, answer, expForm, params)
	if refuted, detail := preExactIndependentRefutationLimits(row, answer, "x", params, preExactVetoLimits); refuted {
		t.Errorf("the refuter refutes %s: %s", answer, detail)
	}
	if refuted, _ := preExactIndependentRefutationLimits(row, expForm, "x", params, preExactVetoLimits); !refuted {
		t.Errorf("the refuter does not refute the exp form %s: the veto check does not discriminate", expForm)
	}
}

// The family: exponents with a parameter, before the exact core. Each answer is the route's (direct call and
// through the pipeline), certified, refuses the 11/10 copy, and is an antiderivative off the strip where the
// exp(p*u) reading is not.
func TestRubiB17ExponentialPowerProductFamily69lb9(t *testing.T) {
	for _, row := range []struct {
		integrand string
		params    []string
		expForm   string
	}{
		{"(cosh(c+d*x)+sinh(c+d*x))^n", []string{"c", "d", "n"}, "exp(n*(c+d*x))/(n*d)"},
		{"(sinh(c+d*x)+cosh(c+d*x))^n", []string{"c", "d", "n"}, "exp(n*(c+d*x))/(n*d)"},
		{"(cosh(2*x)+sinh(2*x))^n", []string{"n"}, "exp(2*n*x)/(2*n)"},
		{"(cosh(c+d*x)-sinh(c+d*x))^n", []string{"c", "d", "n"}, "-exp(-n*(c+d*x))/(n*d)"},
		{"(-sinh(c+d*x)+cosh(c+d*x))^n", []string{"c", "d", "n"}, "-exp(-n*(c+d*x))/(n*d)"},
		{"F^(a+b*x)*(exp(c+d*x))^n", []string{"F", "a", "b", "c", "d", "n"}, "F^(a+b*x)*exp(n*(c+d*x))/(d*n+b*log(F))"},
		{"(exp(c+d*x))^n", []string{"c", "d", "n"}, "exp(n*(c+d*x))/(n*d)"},
		{"(e^(c+d*x))^n", []string{"c", "d", "n"}, "exp(n*(c+d*x))/(n*d)"},
		{"F^(a+b*x)/(cosh(c+d*x)+sinh(c+d*x))^n", []string{"F", "a", "b", "c", "d", "n"}, "F^(a+b*x)*exp(-n*(c+d*x))/(b*log(F)-d*n)"},
		// products of two such powers
		{"(cosh(c+d*x)+sinh(c+d*x))^n*(exp(a+b*x))^m", []string{"a", "b", "c", "d", "m", "n"}, "exp(n*(c+d*x)+m*(a+b*x))/(n*d+m*b)"},
		{"(cosh(c+d*x)+sinh(c+d*x))^n*(cosh(a+b*x)-sinh(a+b*x))^m", []string{"a", "b", "c", "d", "m", "n"}, "exp(n*(c+d*x)-m*(a+b*x))/(n*d-m*b)"},
		{"(a*F^(c+d*x))^m*(b*F^(g+f*x))^n", []string{"F", "a", "b", "c", "d", "f", "g", "m", "n"}, ""},
		// a constant coefficient, a constant inside the power, a power of a power
		{"3*(cosh(c+d*x)+sinh(c+d*x))^n", []string{"c", "d", "n"}, "3*exp(n*(c+d*x))/(n*d)"},
		{"(a*exp(c+d*x))^n", []string{"a", "c", "d", "n"}, ""},
		{"(-exp(c+d*x))^n", []string{"c", "d", "n"}, ""},
		{"(F^(a+b*x))^n", []string{"F", "a", "b", "n"}, ""},
		{"((cosh(c+d*x)+sinh(c+d*x))^m)^n", []string{"c", "d", "m", "n"}, "exp(m*n*(c+d*x))/(m*n*d)"},
	} {
		t.Run(row.integrand, func(t *testing.T) {
			opts := &IntegrateOptions{Params: row.params, AllowHeuristics: true, Verify: true}
			direct, ok := exponentialPowerProductPreCoreOutcome(row.integrand, "x", opts, nil)
			if !ok || direct == nil {
				t.Fatalf("the route declined")
			}
			epp69Certified(t, row.integrand, direct.Formatted)
			epp69OffStrip(t, row.integrand, direct.Formatted, row.expForm, row.params)
			piped := epp69Pipeline(t, row.integrand, row.params)
			epp69OffStrip(t, row.integrand, piped, "", row.params)
		})
	}
}

// Numeric non-integer exponents: before the change (cosh(2*x)+sinh(2*x))^(1/3) was answered by the exp-power
// substitution as (3/2)*exp(-8*x/3)*exp(2*x)^(2/3)*..., which is exp(2*pi*i/3)-wrong for Im(x) > pi/2. The
// post-failure position answers it; the pre-core position declines numeric exponents. Since Ferratica-ouwe9
// the core no longer reads the derivative of the radicand's placeholders as 0 and answers the two pipeline rows
// itself, so what is demanded there is a certified answer that holds off the strip, by any route.
func TestRubiB17ExponentialPowerProductNumericExponents69lb9(t *testing.T) {
	for _, row := range []struct {
		integrand, expForm string
		viaPipeline        bool
	}{
		{"(cosh(2*x)+sinh(2*x))^(1/3)", "(3/2)*exp(2*x/3)", true},
		{"(cosh(x)-sinh(x))^(2/3)", "(-3/2)*exp(-2*x/3)", true},
		{"2^x*(cosh(3*x)+sinh(3*x))^(5/2)", "2^x*exp(15*x/2)/(15/2+log(2))", false},
		{"(cosh(2*x)+sinh(2*x))^(1/3)*(exp(x))^(1/2)", "exp(7*x/6)*6/7", false},
	} {
		t.Run(row.integrand, func(t *testing.T) {
			opts := &IntegrateOptions{AllowHeuristics: true, Verify: true}
			if _, ok := exponentialPowerProductPreCoreOutcome(row.integrand, "x", opts, nil); ok {
				t.Fatalf("the pre-core route answered a numeric exponent")
			}
			direct, ok := exponentialPowerProductFallbackOutcome(row.integrand, "x", nil, opts, nil)
			if !ok || direct == nil {
				t.Fatalf("the post-failure route declined")
			}
			epp69Certified(t, row.integrand, direct.Formatted)
			epp69OffStrip(t, row.integrand, direct.Formatted, row.expForm, nil)
			if row.viaPipeline {
				out, err := IntegrateExpr(row.integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
				if err != nil {
					t.Fatal(err)
				}
				if out.Status != IntegrationStatusSuccess || out.Certificate == nil || !out.Certificate.Verified {
					t.Fatalf("status %s, want a certified answer: %s", out.Status, out.Formatted)
				}
				epp69OffStrip(t, row.integrand, out.Formatted, "", nil)
			}
		})
	}
}

// The shape gate declines everything that is not a product of exponentials under a non-integer power, or whose
// k is zero; declining is "not handled", never a verdict.
func TestRubiB17ExponentialPowerProductDeclines69lb9(t *testing.T) {
	for _, src := range []string{
		"(cosh(x)+2*sinh(x))^n",           // not an exponential: D(B)/B is not constant
		"(cosh(x)+sinh(2*x))^n",           // two arguments
		"(2*cosh(x)+2*sinh(x))^n",         // non-unit coefficients are outside the narrow shape
		"x*(exp(x))^n",                    // a polynomial cofactor
		"(exp(x^2))^n",                    // a non-affine argument
		"(exp(log(x)))^n",                 // a non-affine argument
		"(1+exp(x))^n",                    // not a product of exponentials
		"exp(x)^n*exp(-n*x)",              // k = n - n = 0 exactly: locally constant, the power rule's business
		"F^(a+b*x)*exp(n*(c+d*x))",        // no non-integer power: stays with the exact core
		"(exp(x))^2*(cosh(x)+sinh(x))^3",  // integer powers only
		"exp(x)^2^3",                      // an integer exponent spelled as a power
		"sin(x)*(exp(x))^n",               // a trigonometric cofactor
		"(cosh(x)+sinh(x))^n+(exp(x))^n",  // a sum of two products
		"(cosh(x)+sinh(x))^(x)",           // the exponent depends on x
		"(cosh(c+d*x)+sinh(c+d*x))^n/x",   // a rational cofactor
		"cosh(x)^n*sinh(x)^n",             // not a pair under one power
		"(cosh(x)*sinh(x))^n",             // a product, not a sum, of the pair
		"(cos(c+d*x)+i*sin(c+d*x))^n",     // circular: outside this route
		"exp(n*x)",                        // nothing under a power
		"(cosh(c+d*x)+sinh(c+d*x))^n*x^m", // a power of x
	} {
		parsed := mustParseExpr(t, src)
		if answer, ok := exponentialPowerProductAnswer(parsed, "x", false); ok {
			t.Errorf("%s: the shape gate admitted it: %s", src, answer)
		}
	}
	// Numeric exponents only before the core: declined there, admitted after.
	for _, src := range []string{"(cosh(2*x)+sinh(2*x))^(1/3)", "(exp(x))^(1/2)", "exp(x)^2.5"} {
		parsed := mustParseExpr(t, src)
		if answer, ok := exponentialPowerProductAnswer(parsed, "x", true); ok {
			t.Errorf("%s: the pre-core gate admitted a numeric exponent: %s", src, answer)
		}
		if _, ok := exponentialPowerProductAnswer(parsed, "x", false); !ok {
			t.Errorf("%s: the post-failure gate declined", src)
		}
	}
}

// The negative control keeps its old route through the whole pipeline.
func TestRubiB17ExponentialPowerProductNegativeControlKeepsItsRoute69lb9(t *testing.T) {
	out, err := IntegrateExpr("(cosh(x)+2*sinh(x))^n", "x", &IntegrateOptions{Params: []string{"n"}, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil {
		t.Fatal(err)
	}
	if out.Certificate != nil && out.Certificate.Method == eppMethod {
		t.Fatalf("(cosh(x)+2*sinh(x))^n was answered by %s: %s", eppMethod, out.Formatted)
	}
}
