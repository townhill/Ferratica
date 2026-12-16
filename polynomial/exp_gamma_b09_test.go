package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

type b09Row struct {
	integrand string
	params    []string
	expected  string // RUBI's reference antiderivative where a corpus row is quoted; "" for a variation
}

// b09Check integrates through the public parametric API, as the RUBI harness does, and demands that the
// answer is accepted against the ORIGINAL integrand: by RubiResultEquivalent against RUBI's reference where
// there is one, and by the branch-aware complex-AD certificate (with the 11/10 copy refused) always.
func b09Check(t *testing.T, row b09Row) {
	t.Helper()
	// The route itself: it must answer, and its answer is certified against the ORIGINAL integrand by
	// expGammaFallbackOutcome (inverseTrigSubstitutionCheck) before it ships. Variations are decided here, so an
	// earlier route of the pipeline that happens to answer a variation differently cannot hide a regression.
	outcome, ok := expGammaFallbackOutcome(row.integrand, "x", &IntegrateOptions{Params: row.params, AllowHeuristics: true, Verify: true}, nil)
	if !ok || outcome == nil {
		t.Fatalf("%s: the exp-gamma route declined", row.integrand)
	}
	answer := outcome.Formatted
	if v := verifyHypergeometricAnswerByComplexAD(row.integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("%s: complex AD does not certify %s: %+v", row.integrand, answer, v)
	}
	if v := verifyHypergeometricAnswerByComplexAD(row.integrand, "(11/10)*("+answer+")", "x"); v.Certifies() {
		t.Fatalf("%s: the 11/10 control certified", row.integrand)
	}
	if row.expected == "" {
		return
	}
	// A corpus row: as the RUBI harness runs it, through the public parametric API, against RUBI's reference.
	public, err := IntegrateStringWithParams(row.integrand, "x", row.params)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	if isNonElementaryOutputString(public) || strings.Contains(public, UndecidedIntegralText) || strings.TrimSpace(public) == "" {
		t.Fatalf("%s: no answer: %s", row.integrand, public)
	}
	if !RubiResultEquivalent(row.integrand, "x", public, row.expected) {
		t.Errorf("%s: answer %s is not equivalent to RUBI's %s", row.integrand, public, row.expected)
	}
}

// Ei family: n = 1, rational cofactors with explicit poles (partial fractions, J_j of NIST 6.2.5).
func TestExpGammaB09EiFamily(t *testing.T) {
	for _, row := range []b09Row{
		{"F^(c*(a+b*x))/(d+e*x)^2", []string{"F", "a", "b", "c", "d", "e"}, "-F^(c*(a+b*x))/(e*(d+e*x))+b*c*F^(c*(a-b*d/e))*Ei(b*c*(d+e*x)*log(F)/e)*log(F)/e^2"},
		{"F^(c*(a+b*x))/(d^2+2*d*e*x+e^2*x^2)", []string{"F", "a", "b", "c", "d", "e"}, "-F^(c*(a+b*x))/(e*(d+e*x))+b*c*F^(c*(a-b*d/e))*Ei(b*c*(d+e*x)*log(F)/e)*log(F)/e^2"},
		{"e^(-a-b*x)*(a+b*x)^3/x", []string{"a", "b", "e"}, "-2*e^(-a-b*x)-3*e^(-a-b*x)*a-3*e^(-a-b*x)*a^2-2*e^(-a-b*x)*b*x-3*e^(-a-b*x)*a*b*x-e^(-a-b*x)*b^2*x^2+a^3*Ei(-b*x)/e^a"},
		{"sqrt(e^(a+b*x))/x", []string{"a", "b", "e"}, "Ei(1/2*b*x)*sqrt(e^(a+b*x))/e^(1/2*b*x)"},
		{"e^(a+b*x)/(c+d*x^2)", []string{"a", "b", "c", "d", "e"}, ""},
		{"e^(d+e*x)/(x^2*(a+b*x+c*x^2))", []string{"a", "b", "c", "d", "e"}, ""},
		{"F^(a+b/(c+d*x))/(e+f*x)^2", []string{"F", "a", "b", "c", "d", "e", "f"}, ""},
		{"e^(e/(c+d*x))*(a+b*x)^3", []string{"a", "b", "c", "d", "e"}, ""},
		// variations: other powers, numeric slopes, both signs of the slope
		{"exp(x)/x^4", nil, ""},
		{"exp(-2*x)/(x+3)^3", nil, ""},
		{"exp(3*x+1)*(x+2)/x^3", nil, ""},
		{"exp(b*x)/(x*(x^2+1))", []string{"b"}, ""},
		{"exp(-x)/(x^2-4)", nil, ""},
		{"exp(1/x)*x^2", nil, ""},
		{"exp(-3/(x+1))*x/(x+2)", nil, ""},
	} {
		b09Check(t, row)
	}
}

// Gamma family: |n| >= 2 and fractional n, m, with the locally constant unit kept explicit (NIST 8.8.13).
func TestExpGammaB09GammaFamily(t *testing.T) {
	for _, row := range []b09Row{
		{"f^(a+b*x^3)*x^4", []string{"a", "b", "f"}, ""},
		{"f^(a+b*x^2)/x^5", []string{"a", "b", "f"}, ""},
		{"f^(a+b/x^3)*x^4", []string{"a", "b", "f"}, ""},
		{"F^(a+b*(c+d*x)^3)/(c+d*x)^4", []string{"F", "a", "b", "c", "d"}, ""},
		{"F^(a+b/(c+d*x)^2)*(c+d*x)^3", []string{"F", "a", "b", "c", "d"}, ""},
		{"e^(a^3+3*a^2*b*x+3*a*b^2*x^2+b^3*x^3)*x^4", []string{"a", "b", "e"}, ""},
		{"f^(a+b*x+c*x^2)/(b+2*c*x)^3", []string{"a", "b", "c", "f"}, ""},
		{"F^(c*(a+b*x))*(d+e*x)^(4/3)", []string{"F", "a", "b", "c", "d", "e"}, ""},
		{"f^(a+b*(c+d*x)^(1/3))", []string{"a", "b", "c", "d", "f"}, "6*f^(a+b*(c+d*x)^(1/3))/(b^3*d*log(f)^3)-6*f^(a+b*(c+d*x)^(1/3))*(c+d*x)^(1/3)/(b^2*d*log(f)^2)+3*f^(a+b*(c+d*x)^(1/3))*(c+d*x)^(2/3)/(b*d*log(f))"},
		// variations
		{"f^(a+b*x^2)*x^12", []string{"a", "b", "f"}, ""}, // large order: certified at 256 bits (GAMMA in the extended evaluator)
		{"exp(-x^4)*x", nil, ""},
		{"exp(x^3)/x^2", nil, ""},
		{"exp(k*x^5)*x^3", []string{"k"}, ""},
		{"exp(-x^2)/x^6", nil, ""},
		{"exp(x^(1/2))*x", nil, ""},
	} {
		b09Check(t, row)
	}
}

func TestExpGammaB09LogFamily(t *testing.T) {
	for _, row := range []b09Row{
		{"x^3/log(c*x)", []string{"c"}, "Ei(4*log(c*x))/c^4"},
		{"1/(x^2*log(c*x))", []string{"c"}, "c*Ei(-log(c*x))"},
		{"x*(a+b*log(c*x))^p", []string{"a", "b", "c", "p"}, "2^(-1-p)*GAMMA(1+p,-2*(a+b*log(c*x))/b)*(a+b*log(c*x))^p/(e^(2*a/b)*c^2*((-a-b*log(c*x))/b)^p)"},
		{"x^2*(a+b*log(c*sqrt(x)))^p", []string{"a", "b", "c", "p"}, ""},
		{"1/((a*g+b*g*x)^2*(A+B*log(e*(a+b*x)/(c+d*x))))", []string{"A", "B", "a", "b", "c", "d", "e", "g"}, ""},
		{"1/((a*g+b*g*x)^3*(A+B*log(e*(a+b*x)^2/(c+d*x)^2))^2)", []string{"A", "B", "a", "b", "c", "d", "e", "g"}, ""},
		{"(g+h*x)^2/(a+b*log(c*(d*(e+f*x)^p)^q))", []string{"a", "b", "c", "d", "e", "f", "g", "h", "p", "q"}, ""},
		{"log(c*(d+e*x))^p", []string{"c", "d", "e", "p"}, "GAMMA(1+p,-log(c*(d+e*x)))*log(c*(d+e*x))^p/(c*e*(-log(c*(d+e*x)))^p)"},
		{"x^3/log(c*(a+b*x^2)^p)^2", []string{"a", "b", "c", "p"}, ""},
		{"x^3*(a+b*log(c*(d+e*sqrt(x))^2))^p", []string{"a", "b", "c", "d", "e", "p"}, ""},
		{"(a+b*log(c*(d+e/x^(1/3))^2))^p/x^3", []string{"a", "b", "c", "d", "e", "p"}, ""},
		{"(h+i*x)^2/((d*e+d*f*x)*(a+b*log(c*(e+f*x))))", []string{"a", "b", "c", "d", "e", "f", "h"}, ""},          // i is the imaginary unit
		{"(g+h*x)^2/(a+b*log(c*(d*(e+f*x)^p)^q))", []string{"a", "b", "c", "d", "e", "f", "g", "h", "p", "q"}, ""}, // ten parameters
		{"e^(a+b*x)*log(x)", []string{"a", "b", "e"}, "-e^a*Ei(b*x)/b + e^(a+b*x)*log(x)/b"},
		// variations: other powers of the logarithm, a numeric base, both signs
		{"x^5/log(3*x)^4", nil, ""},
		{"x^2*(1-log(2*x))^(5/2)", nil, ""},
		{"exp(2*x)*log(x+1)", nil, ""},
	} {
		b09Check(t, row)
	}
}

// Constant bases: F^g is exp(g*log F), the prime factorization sharing 4^x and 2^x. A post-failure fallback of
// the pipeline, so these go through the public API as the harness does.
func TestExpGammaB09ConstantBases(t *testing.T) {
	for _, row := range []b09Row{
		{"(1+4^x)/(1+2^x)", nil, "x+2^x/log(2)-2*log(1+2^x)/log(2)"},
		{"4^x/(a+2^x*b)", []string{"a", "b"}, "2^x/(b*log(2))-a*log(a+2^x*b)/(b^2*log(2))"},
		{"a^x*b^x/x", []string{"a", "b"}, "Ei(x*(log(a)+log(b)))"},
		{"f^(a+4*b*x)/(c+d*f^(e+2*b*x))", []string{"a", "b", "c", "d", "e", "f"}, "f^(a-2*e)*f^(e+2*b*x)/(2*b*d*log(f))-c*f^(a-2*e)*log(c+d*f^(e+2*b*x))/(2*b*d^2*log(f))"},
		{"9^x/(a+3^x*b)", []string{"a", "b"}, ""},
		{"8^x/(1+2^x)", nil, ""},
	} {
		public, err := IntegrateStringWithParams(row.integrand, "x", row.params)
		if err != nil {
			t.Fatalf("%s: %v", row.integrand, err)
		}
		if isNonElementaryOutputString(public) || strings.Contains(public, UndecidedIntegralText) || strings.TrimSpace(public) == "" {
			t.Fatalf("%s: no answer: %s", row.integrand, public)
		}
		if row.expected != "" && !RubiResultEquivalent(row.integrand, "x", public, row.expected) {
			t.Errorf("%s: answer %s is not equivalent to RUBI's %s", row.integrand, public, row.expected)
		}
		if strings.Contains(public, "Σ") {
			continue
		}
		if v := verifyHypergeometricAnswerByComplexAD(row.integrand, public, "x"); v.Certifies() {
			if c := verifyHypergeometricAnswerByComplexAD(row.integrand, "(11/10)*("+public+")", "x"); c.Certifies() {
				t.Fatalf("%s: the 11/10 control certified", row.integrand)
			}
		} else if !v.IsSkipped() {
			t.Fatalf("%s: complex AD refutes %s: %+v", row.integrand, public, v)
		}
	}
}

// The exponent shape is read exactly: nearby shapes that are not A + k*u^n are declined, not forced.
func TestExpGammaB09DeclinesWhatIsNotTheShape(t *testing.T) {
	for _, s := range []string{"exp(x^2+x^3)/x", "exp(x+1/x)", "exp(x)*sin(x)/x", "exp(x^2)*log(x)"} {
		parsed := mustParseExpr(t, s)
		if ans, ok := egRun(parsed, "x"); ok {
			t.Errorf("%s: route claimed an answer: %s", s, formatExpr(ans))
		}
	}
}

func TestEiFarFieldAgreesWithTheSeriesWhereBothApply(t *testing.T) {
	for _, z := range []complex128{complex(-20, 5), complex(-25, 0.5), complex(-8, 30), complex(35, 3)} {
		series, ok := cmplxEi(z)
		if !ok {
			t.Fatalf("series declined %v", z)
		}
		e1, ok := cmplxGammaCF(0, -z)
		if !ok {
			t.Fatalf("cf declined %v", z)
		}
		far := -e1 + cmplx.Log(z) - cmplx.Log(-z)
		if d := cmplx.Abs(series - far); d > 1e-3*(1+cmplx.Abs(far)) {
			t.Errorf("z=%v: series %v, far %v", z, series, far)
		}
	}
}
