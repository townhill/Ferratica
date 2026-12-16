package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// plgCases are integrands of the class, one or more per sub-family: raising, lowering to logarithms,
// fractional and symbolic powers (the 2F1 tail), Mobius and exponential arguments, symbolic and
// half-integer orders, and logarithm cofactors. The second block is not in the RUBI corpus.
var plgCases = []struct {
	expr   string
	params []string
}{
	{"polylog(2,a*x)/x", []string{"a"}},
	{"polylog(n,a*x^q)/x", []string{"a", "n", "q"}},
	{"polylog(3,a*x^2)/x^4", []string{"a"}},
	{"polylog(2,a*x^q)", []string{"a", "q"}},
	{"polylog(3,a*x^q)/x^2", []string{"a", "q"}},
	{"(d*x)^(3/2)*polylog(2,a*x)", []string{"a", "d"}},
	{"(d*x)^m*polylog(4,a*x^3)", []string{"a", "d", "m"}},
	{"(d*x)^m*polylog(2,a*x^q)", []string{"a", "d", "m", "q"}},
	{"polylog(-3/2,a*x)+polylog(-1/2,a*x)", []string{"a"}},
	{"polylog(2,c*(a+b*x))/x^2", []string{"a", "b", "c"}},
	{"polylog(3,e*((a+b*x)/(c+d*x))^n)/((a+b*x)*(c+d*x))", []string{"a", "b", "c", "d", "e", "n"}},
	{"polylog(-2,e*((a+b*x)/(c+d*x))^n)/((a+b*x)*(c+d*x))", []string{"a", "b", "c", "d", "e", "n"}},
	{"x^2*polylog(n,d*(F^(c*(a+b*x)))^p)", []string{"F", "a", "b", "c", "d", "n", "p"}},
	{"log(1-c*x)*polylog(2,c*x)", []string{"c"}},
	{"(g+h*log(1-c*x))*polylog(2,c*x)/x", []string{"c", "g", "h"}},
	{"polylog(2,x)/((-1+x)*x)", nil},
	// Not in the RUBI corpus.
	{"polylog(5,a*x)/x", []string{"a"}},
	{"polylog(4,a*x^q)", []string{"a", "q"}},
	{"x^(1/3)*polylog(2,a*x^2)", []string{"a"}},
	{"(d*x)^m*polylog(3,a*x^q)/x", []string{"a", "d", "m", "q"}},
	{"polylog(n,b*exp(c*x))*(1+x)", []string{"b", "c", "n"}},
	{"polylog(s,a*sqrt(x))/x", []string{"a", "s"}},
	{"polylog(2,a/x^2)/x", []string{"a"}},
	{"polylog(1/2,a*x)+polylog(3/2,a*x)", []string{"a"}},
	{"3*polylog(2,2*x)/x-polylog(3,x/5)/x", nil},
	{"log(1-2*x)*polylog(2,2*x)/x^2", nil},
	{"(g+h*log(f*(d+e*x)^n))*polylog(2,c*x)", []string{"c", "d", "e", "f", "g", "h", "n"}},
	{"polylog(2,c*(a+b*x))/(x-3)", []string{"a", "b", "c"}},
}

func plgRun(t *testing.T, expr string, params []string) (string, bool) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	return integratePolylogLadderRun(parsed, "x", params)
}

func TestPolylogLadderCertified(t *testing.T) {
	for _, c := range plgCases {
		answer, ok := plgRun(t, c.expr, c.params)
		if !ok {
			t.Errorf("%s: declined", c.expr)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, answer, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", c.expr, answer, ver.Details)
		}
	}
}

func TestPolylogLadderTamperRefuted(t *testing.T) {
	for _, c := range plgCases[:9] {
		answer, ok := plgRun(t, c.expr, c.params)
		if !ok {
			t.Errorf("%s: declined", c.expr)
			continue
		}
		tampered := "(11/10)*(" + answer + ")"
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, tampered, "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", c.expr)
		}
	}
}

// Just outside the class: no bottom of the ladder (a symbolic order without a raising step), an order
// that depends on x, and a polylogarithm inside another function.
func TestPolylogLadderDeclines(t *testing.T) {
	for _, c := range []struct {
		expr   string
		params []string
	}{
		{"polylog(n,a*x)", []string{"a", "n"}},
		{"x*polylog(n,a*x^q)", []string{"a", "n", "q"}},
		{"polylog(3/2,a*x)", []string{"a"}},
		{"polylog(x,a*x)/x", []string{"a"}},
		{"exp(polylog(2,x))", nil},
		{"polylog(n,a*x)^2/x", []string{"a", "n"}},
	} {
		if answer, ok := plgRun(t, c.expr, c.params); ok {
			t.Errorf("%s: expected decline, got %s", c.expr, answer)
		}
	}
}

// The service: answers for the class, a decline (never an error) for a symbolic order without a ladder,
// and the exact core for literal integer orders (builder_polylog.go).
func TestPolylogLadderEndToEnd(t *testing.T) {
	for _, c := range []struct {
		expr   string
		params []string
		want   string
	}{
		{"polylog(n,a*x)/x", []string{"a", "n"}, "polylog(n + 1"},
		{"(d*x)^m*polylog(2,a*x)", []string{"a", "d", "m"}, "Hypergeometric2F1"},
		{"polylog(2,a*x^2)/x^2", []string{"a"}, "olylog(2"},
		{"x^2*polylog(3,a*x)", []string{"a"}, "PolyLog(3"},
		{"polylog(-1,a*x)", []string{"a"}, "log"},
	} {
		out, err := IntegrateStringWithParams(c.expr, "x", c.params)
		if err != nil || !strings.Contains(out, c.want) {
			t.Errorf("%s: got %q, %v", c.expr, out, err)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, out, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", c.expr, out, ver.Details)
		}
	}
	for _, c := range []struct {
		expr   string
		params []string
	}{
		{"polylog(n,a*x)", []string{"a", "n"}},
		{"polylog(3/2,a*x)", []string{"a"}},
	} {
		out, err := IntegrateStringWithParams(c.expr, "x", c.params)
		if err != nil || !strings.Contains(out, UndecidedIntegralText) {
			t.Errorf("%s: want a decline, got %q, %v", c.expr, out, err)
		}
	}
}

// The identities of the file comment, each as a certificate on explicit strings (independent of the
// engine): the derivative ladder, the constant-w raising ladder and the 2F1 tail.
func TestPolylogLadderIdentities(t *testing.T) {
	for _, c := range []struct{ integrand, answer string }{
		// D Li_s(u) = Li_(s-1)(u)*Du/u for a symbolic order and a Mobius-power argument.
		{"n*(b*c-a*d)/((a+b*x)*(c+d*x))*polylog(s-1,e*((a+b*x)/(c+d*x))^n)", "polylog(s,e*((a+b*x)/(c+d*x))^n)"},
		// Li_1 and Li_0.
		{"-log(1-a*x^q)*q/x", "polylog(2,a*x^q)"},
		{"q/x*a*x^q/(1-a*x^q)", "polylog(1,a*x^q)"},
		{"q/x*polylog(-1,a*x^q)", "a*x^q/(1-a*x^q)"},
		// int Q*Li_s(u) = Q*Li_(s+1)/w - Q'*Li_(s+2)/w^2 + Q''*Li_(s+3)/w^3, w = c.
		{"(x^2+3*x)*polylog(s,b*exp(c*x))", "(x^2+3*x)*polylog(s+1,b*exp(c*x))/c-(2*x+3)*polylog(s+2,b*exp(c*x))/c^2+2*polylog(s+3,b*exp(c*x))/c^3"},
		// int G/(1-u) = G*x/(lambda+1)*2F1(1, beta; beta+1; u), G = (d*x)^m, u = a*x^q.
		{"(d*x)^m/(1-a*x^q)", "(d*x)^m*x/(m+1)*Hypergeometric2F1(1,(m+1)/q,(m+1)/q+1,a*x^q)"},
	} {
		if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, c.answer, "x"); !ver.Certifies() {
			t.Errorf("d/dx %s = %s not certified: %s", c.answer, c.integrand, ver.Details)
		}
	}
}

// The structural logarithmic derivative against the plain derivative.
func TestPolylogLadderLogDerivative(t *testing.T) {
	for _, text := range []string{"a*x^q", "c*(a+b*x)", "e1*((a+b*x)/(c+d*x))^n", "d*(F^(c*(a+b*x)))^p", "(d*x)^m/x^2", "b*exp(c*x)*sqrt(x)"} {
		u, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", text, errs)
		}
		engine := &plgEngine{variable: "x", s: &sfbpEngine{variable: "x", memo: map[string]ast.Expr{}}}
		w, ok := engine.dlog(u)
		if !ok {
			t.Fatalf("%s: no logarithmic derivative", text)
		}
		// d/dx log(u) = w, checked as an antiderivative statement.
		if ver := verifyHypergeometricAnswerByComplexAD(sfbpKey(w), "log("+text+")", "x"); !ver.Certifies() {
			t.Errorf("Dlog(%s) = %s not certified: %s", text, sfbpKey(w), ver.Details)
		}
	}
}

// The closed forms of the nonpositive orders against the builder's tower: the core integrates them as
// rational functions.
func TestPolylogBuilderOrders(t *testing.T) {
	if got := sfbpKey(plgNonPositiveClosedForm(-2, ast.NewVar("z"))); !strings.Contains(got, "z") {
		t.Fatalf("closed form %q", got)
	}
	coefs := plgEulerianNumerator(4) // 1, 11, 11, 1
	want := []int64{1, 11, 11, 1}
	if len(coefs) != len(want) {
		t.Fatalf("A_4 = %v", coefs)
	}
	for i, c := range coefs {
		if c.Int64() != want[i] {
			t.Errorf("A_4[%d] = %v, want %d", i, c, want[i])
		}
	}
	for _, expr := range []string{"polylog(4,x)", "x*polylog(3,2*x)", "polylog(3,x)/x^2", "polylog(-3,x)", "polylog(1,x)*x", "polylog(0,3*x)"} {
		out, err := IntegrateStringWithParams(expr, "x", nil)
		if err != nil {
			t.Errorf("%s: %v", expr, err)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(expr, out, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", expr, out, ver.Details)
		}
	}
}

// A primitive's logarithm is replaced by an aligned one only where the primitive changes by a locally
// constant term: linearly, with a coefficient free of x. The same argument respelled is always replaced.
func TestPolylogLadderAlignLogs(t *testing.T) {
	engine := &plgEngine{variable: "x", s: &sfbpEngine{variable: "x", params: []string{"c"}, memo: map[string]ast.Expr{}}}
	ref, _ := parser.Parse("1-c*x")
	engine.addRef(ref)
	for _, c := range []struct{ in, want string }{
		{"3*log(x*c-1)/c+x", "log(1 - c*x)"},
		{"x*log(x*c-1)", "log(x*c - 1)"},
		{"log(x*c-1)^2", "log(x*c - 1)"},
		{"x*log(1-x*c)", "log(1 - c*x)"},
		{"2*log((x*c-1)/x)", "log(x)"},
	} {
		parsed, errs := parser.Parse(c.in)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", c.in, errs)
		}
		if got := sfbpKey(engine.alignLogs(parsed)); !strings.Contains(got, c.want) {
			t.Errorf("alignLogs(%s) = %s, want it to contain %s", c.in, got, c.want)
		}
	}
}
