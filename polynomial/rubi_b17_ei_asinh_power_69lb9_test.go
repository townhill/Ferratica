package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-69lb9 (RUBI batch 17).
//
// Gap A: exp(n*cosh(a+b*x))*tanh(a+b*x) and its coth/sinh twins. With u = cosh(a+b*x) the derivative-divides
// image is exp(n*u)/(b*u) once tanh = sinh/cosh is read as two factors (NIST Handbook 4.28.4) and D(u) as
// b*sinh(a+b*x) (4.34.2): Ei(n*u)/b. The unsplit factor tanh(a+b*x) kept x in the image.
//
// Gap C: x^m*asinh(a*x)^n/sqrt(1+a^2*x^2). With theta = asinh(a*x) the image is
// sinh(theta)^m*theta^n/cosh(theta)*cosh(theta)/a^(m+1); its cosh(theta)/cosh(theta) is now cancelled before the
// nested request, which reads theta^n*sinh(theta)^m as a sum of exponentials (incomplete gamma functions).

type b17Row struct {
	integrand string
	params    []string
	rubi      string
}

var b17RubiRows = []b17Row{
	{"e^(n*cosh(a+b*x))*tanh(a+b*x)", []string{"a", "b", "e", "n"}, "Ei(n*cosh(a+b*x))/b"},
	{"e^(n*cosh(a*c+b*c*x))*tanh(c*(a+b*x))", []string{"a", "b", "c", "e", "n"}, "Ei(n*cosh(c*(a+b*x)))/(b*c)"},
	{"e^(n*cosh(c*(a+b*x)))*tanh(a*c+b*c*x)", []string{"a", "b", "c", "e", "n"}, "Ei(n*cosh(a*c+b*c*x))/(b*c)"},
	{"e^(n*sinh(a+b*x))*coth(a+b*x)", []string{"a", "b", "e", "n"}, "Ei(n*sinh(a+b*x))/b"},
	{"e^(n*sinh(a*c+b*c*x))*coth(c*(a+b*x))", []string{"a", "b", "c", "e", "n"}, "Ei(n*sinh(c*(a+b*x)))/(b*c)"},
	{"e^(n*sinh(c*(a+b*x)))*coth(a*c+b*c*x)", []string{"a", "b", "c", "e", "n"}, "Ei(n*sinh(a*c+b*c*x))/(b*c)"},
	{"x^3*asinh(a*x)^n/sqrt(1+a^2*x^2)", []string{"a", "n"}, "1/8*3^(-1-n)*asinh(a*x)^n*GAMMA(1+n,-3*asinh(a*x))/(a^4*(-asinh(a*x))^n)-3/8*asinh(a*x)^n*GAMMA(1+n,-asinh(a*x))/(a^4*(-asinh(a*x))^n)-3/8*GAMMA(1+n,asinh(a*x))/a^4+1/8*3^(-1-n)*GAMMA(1+n,3*asinh(a*x))/a^4"},
	{"x^2*asinh(a*x)^n/sqrt(1+a^2*x^2)", []string{"a", "n"}, "-1/2*asinh(a*x)^(1+n)/(a^3*(1+n))+2^(-3-n)*asinh(a*x)^n*GAMMA(1+n,-2*asinh(a*x))/(a^3*(-asinh(a*x))^n)-2^(-3-n)*GAMMA(1+n,2*asinh(a*x))/a^3"},
	{"x*asinh(a*x)^n/sqrt(1+a^2*x^2)", []string{"a", "n"}, "1/2*asinh(a*x)^n*GAMMA(1+n,-asinh(a*x))/(a^2*(-asinh(a*x))^n)+1/2*GAMMA(1+n,asinh(a*x))/a^2"},
}

// b17Answer integrates row and fails the test when there is no antiderivative.
func b17Answer(t *testing.T, integrand string, params []string) string {
	t.Helper()
	result, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%q: %v", integrand, err)
	}
	if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
		t.Fatalf("%q: no antiderivative: %s", integrand, result)
	}
	return result
}

func TestRubiB17EiAsinhPowerRows69lb9(t *testing.T) {
	for _, row := range b17RubiRows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result := b17Answer(t, row.integrand, row.params)
			if !RubiResultEquivalent(row.integrand, "x", result, row.rubi) {
				t.Fatalf("%q:\n  got  %s\n  RUBI %s", row.integrand, result, row.rubi)
			}
			// RubiResultEquivalent certifies the result against the integrand; the tampered copy shows that the
			// certificate can fail. RUBI's own expression carries the same certificate, so the two differ by a
			// locally constant term.
			if verifyHypergeometricAnswerByComplexAD(row.integrand, "(11/10)*("+result+")", "x").Certifies() {
				t.Fatalf("%q: the 11/10 copy of %s was certified", row.integrand, result)
			}
			if !verifyHypergeometricAnswerByComplexAD(row.integrand, row.rubi, "x").Certifies() {
				t.Fatalf("%q: RUBI's answer %s not certified", row.integrand, row.rubi)
			}
		})
	}
}

// Variations with no RUBI answer: each answer must carry the complex-AD certificate against its integrand, and
// the 11/10 copy must not.
func TestB17QuotientAndAsinhPowerVariations69lb9(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		// Gap A: circular twins, coth beside u = cosh (an Ei pair), sech/csch/sec, numeric arguments.
		{"exp(n*cos(x))*tan(x)", []string{"n"}},
		{"exp(n*sin(x))*cot(x)", []string{"n"}},
		{"exp(n*cos(a+b*x))*tan(a+b*x)", []string{"a", "b", "n"}},
		{"exp(n*cosh(x))*tanh(x)", []string{"n"}},
		{"exp(n*sinh(x))*coth(x)", []string{"n"}},
		{"exp(n*cosh(x))*coth(x)", []string{"n"}},
		{"exp(n*cosh(x))*sinh(x)*sech(x)", []string{"n"}},
		{"exp(n*sinh(x))*cosh(x)*csch(x)", []string{"n"}},
		{"exp(n*cos(x))*sin(x)*sec(x)", []string{"n"}},
		{"exp(3*sinh(2*x+1))*coth(2*x+1)", nil},
		{"exp(n*cosh(x))*tanh(x)^3", []string{"n"}},
		// Gap C: the powers x^1..x^3 at a = 1 and at a numeric a, and the arccosh twin (image theta^n*cosh(theta)).
		{"x*asinh(x)^n/sqrt(1+x^2)", []string{"n"}},
		{"x^2*asinh(2*x)^n/sqrt(1+4*x^2)", []string{"n"}},
		{"x^3*asinh(x)^n/sqrt(1+x^2)", []string{"n"}},
		{"x*acosh(a*x)^n/(sqrt(a*x-1)*sqrt(a*x+1))", []string{"a", "n"}},
		{"x^2*acosh(x)^n/(sqrt(x-1)*sqrt(x+1))", []string{"n"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result := b17Answer(t, row.integrand, row.params)
			if !verifyHypergeometricAnswerByComplexAD(row.integrand, result, "x").Certifies() {
				t.Fatalf("%q: answer not certified: %s", row.integrand, result)
			}
			if verifyHypergeometricAnswerByComplexAD(row.integrand, "(11/10)*("+result+")", "x").Certifies() {
				t.Fatalf("%q: the 11/10 copy of %s was certified", row.integrand, result)
			}
		})
	}
}

// The x^0 member of the Gap C family is asinh(a*x)^(n+1)/(a*(n+1)) by the chain rule; RubiResultEquivalent
// certifies whatever the pipeline prints for it against the integrand.
func TestB17AsinhPowerZeroth69lb9(t *testing.T) {
	const integrand = "asinh(a*x)^n/sqrt(1+a^2*x^2)"
	result := b17Answer(t, integrand, []string{"a", "n"})
	if !RubiResultEquivalent(integrand, "x", result, "asinh(a*x)^(1+n)/(a*(1+n))") {
		t.Fatalf("%q: got %s", integrand, result)
	}
}

// The arctanh image theta^n*tanh(theta) has no incomplete-gamma closed form: the route keeps declining, quickly.
func TestB17ArctanhPowerKeepsDeclining69lb9(t *testing.T) {
	const integrand = "x*atanh(x)^n/(1-x^2)"
	start := time.Now()
	result, err := IntegrateStringWithParams(integrand, "x", []string{"n"})
	if err == nil && !IsNoElementaryAnswerOutput(result) {
		t.Fatalf("%q: unexpected answer %s", integrand, result)
	}
	if elapsed := time.Since(start); elapsed > loadbudget.Scale(60*time.Second) {
		t.Fatalf("%q: decline took %v", integrand, elapsed)
	}
}

func TestDDSplitQuotientFactors69lb9(t *testing.T) {
	_, byKey, order, ok := ddFactors(mustParseExpr(t, "tanh(x)^3*sech(x)*exp(x)*cot(2*x)/csc(2*x)"))
	if !ok {
		t.Fatal("ddFactors failed")
	}
	split, splitOrder, changed := ddSplitQuotientFactors(byKey, order, "", "x")
	if !changed {
		t.Fatal("no split reported")
	}
	want := map[string]int64{"sinh(x)": 3, "cosh(x)": -4, "exp(x)": 1, "cos(2*x)": 1, "sin(2*x)": 0}
	if len(splitOrder) != len(want) {
		t.Fatalf("factors %v, want the keys of %v", splitOrder, want)
	}
	for key, exp := range want {
		if f := split[key]; f == nil || f.exp != exp {
			t.Fatalf("%s: got %+v, want exponent %d (factors %v)", key, f, exp, splitOrder)
		}
	}
	// The factor that is g itself is kept; a quotient of a constant argument is not split.
	_, byKey, order, _ = ddFactors(mustParseExpr(t, "tanh(x)*tanh(a)"))
	split, _, changed = ddSplitQuotientFactors(byKey, order, "tanh(x)", "x")
	if changed || split["tanh(x)"] == nil || split["tanh(a)"] == nil {
		t.Fatalf("tanh(x) with g = tanh(x), tanh(a): split %v", split)
	}
}

func TestDerivativeDividesQuotientImages69lb9(t *testing.T) {
	for _, r := range []struct{ f, g, want string }{
		{"exp(n*cosh(x))*tanh(x)", "cosh(x)", "u^(-1)"},
		{"exp(n*sinh(a+b*x))*coth(a+b*x)", "sinh(a+b*x)", "u^(-1)"},
		{"exp(n*cos(x))*tan(x)", "cos(x)", "u^(-1)"},
		{"exp(n*cosh(x))*sinh(x)*sech(x)", "cosh(x)", "u^(-1)"},
		{"exp(n*cosh(x))*coth(x)", "cosh(x)", "u^2"},
	} {
		h, ok := derivativeDividesImage(mustParseExpr(t, r.f), mustParseExpr(t, r.g), "x", "u")
		if !ok {
			t.Fatalf("%s with g = %s: no image", r.f, r.g)
		}
		text := strings.ReplaceAll(formatExpr(h), " ", "")
		if containsVariable(h, "x") || !strings.Contains(text, r.want) {
			t.Fatalf("%s with g = %s: image %s (want it free of x, with %s)", r.f, r.g, text, r.want)
		}
		// h(g(x))*g'(x) = f(x) at sample points.
		back := strings.TrimSpace(formatExpr(substituteSymbolAST(h, "u", mustParseExpr(t, r.g))))
		dg, err := DifferentiateString(r.g, "x")
		if err != nil {
			t.Fatal(err)
		}
		if got := verifyRenderedAnswerNumeric("0", "("+back+")*("+dg+") - ("+r.f+")", "x"); got == renderedMismatch {
			t.Fatalf("%s with g = %s: h(g)*g' differs from f", r.f, r.g)
		}
	}
	// u = tanh(x) still reads the unsplit tanh against D(u) = 1 - u^2.
	if h, ok := derivativeDividesImage(mustParseExpr(t, "exp(tanh(x))*(1-tanh(x)^2)"), mustParseExpr(t, "tanh(x)"), "x", "u"); !ok || containsVariable(h, "x") {
		t.Fatalf("exp(tanh(x))*(1-tanh(x)^2) with g = tanh(x): no image")
	}
	// A quotient of another argument does not cancel.
	if h, ok := derivativeDividesImage(mustParseExpr(t, "exp(n*cosh(x))*tanh(2*x)"), mustParseExpr(t, "cosh(x)"), "x", "u"); ok {
		t.Fatalf("tanh(2*x) beside u = cosh(x) accepted: %s", formatExpr(h))
	}
}

func TestHyperbolicNetForm69lb9(t *testing.T) {
	s := &invTrigSubstitution{theta: "t"}
	for _, r := range []struct{ in, want string }{
		{"(sinh(t)*t^n)/cosh(t)*cosh(t)", "t^n*sinh(t)"},
		{"sinh(t)^3*t^n/cosh(t)*cosh(t)", "t^n*sinh(t)^3"},
		{"cosh(t)/a*t^n/sinh(t)*sinh(t)/a", "(t^n*cosh(t))/(a*a)"},
		{"t^n*tanh(t)*cosh(t)^2", "t^n*sinh(t)*cosh(t)"},
		{"-(t^n*coth(t)*sinh(t))", "(-1)*t^n*cosh(t)"},
	} {
		got := strings.TrimSpace(formatExpr(s.hyperbolicNetForm(mustParseExpr(t, r.in))))
		if got != r.want {
			t.Fatalf("%s: net form %s, want %s", r.in, got, r.want)
		}
	}
	// No cancellation, or a hyperbolic sum in a cofactor: the term is returned as it is.
	for _, in := range []string{"t^n*sinh(t)/cosh(t)", "t^n*sinh(t)^2", "t*cosh(t)/(1+sinh(t))*cosh(t)/cosh(t)"} {
		e := mustParseExpr(t, in)
		if got := s.hyperbolicNetForm(e); got != e {
			t.Fatalf("%s: rewritten to %s", in, formatExpr(got))
		}
	}
	// The shape reading is the one of before: theta^n beside a net cosh denominator stays out of scope.
	for _, r := range []struct {
		in                string
		inScope, monomial bool
	}{
		{"t^n*sinh(t)/cosh(t)", false, true},
		{"(sinh(t)*t^n)/cosh(t)*cosh(t)", true, true},
		{"t*cosh(t)/(1+sinh(t))", true, false},
	} {
		inScope, monomial := s.hyperbolicTermShape(mustParseExpr(t, r.in))
		if inScope != r.inScope || monomial != r.monomial {
			t.Fatalf("%s: shape (%v, %v), want (%v, %v)", r.in, inScope, monomial, r.inScope, r.monomial)
		}
	}
}
