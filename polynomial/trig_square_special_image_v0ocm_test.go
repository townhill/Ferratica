package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-v0ocm: cos(u)^k/(a+a*sin(u)) and (a+a*sin(u))^(j/2) beside a cofactor in x
// (integrate_trig_square_special_image.go). The route tests call the route as the pipeline does after a failure
// without an answer; the helpers are those of rubi_batch09_last_resort_routes_test.go.

// The reported rows, RUBI 4.1.10 lines 124-126, 260, 261, 266, 267 and 286-288 (the k = 4 row of 286 is in
// TestTrigSquareSpecialImageSymbolicPower).
func TestTrigSquareSpecialImageReportedRows(t *testing.T) {
	b09RunRoute(t, trigSquareSpecialImageOutcome, trigSquareImageMethod, []b09Case{
		{"sqrt(a+a*sin(c+d*x))/x", "a,c,d"},
		{"sqrt(a+a*sin(c+d*x))/x^2", "a,c,d"},
		{"sqrt(a+a*sin(c+d*x))/x^3", "a,c,d"},
		{"cos(c+d*x)^2/((e+f*x)*(a+a*sin(c+d*x)))", "a,c,d,e,f"},
		{"cos(c+d*x)^2/((e+f*x)^2*(a+a*sin(c+d*x)))", "a,c,d,e,f"},
		{"cos(c+d*x)^3/((e+f*x)*(a+a*sin(c+d*x)))", "a,c,d,e,f"},
		{"cos(c+d*x)^3/((e+f*x)^2*(a+a*sin(c+d*x)))", "a,c,d,e,f"},
	})
}

// Symbolic powers of the cofactor, in incomplete Gamma functions (lines 286-288).
func TestTrigSquareSpecialImageSymbolicPower(t *testing.T) {
	b09RunRoute(t, trigSquareSpecialImageOutcome, trigSquareImageMethod, []b09Case{
		{"(e+f*x)^m*cos(c+d*x)^2/(a+a*sin(c+d*x))", "a,c,d,e,f,m"},
		{"(e+f*x)^m*cos(c+d*x)^3/(a+a*sin(c+d*x))", "a,c,d,e,f,m"},
		{"(e+f*x)^m*cos(c+d*x)^4/(a+a*sin(c+d*x))", "a,c,d,e,f,m"},
	})
}

// The family: the other unit-linear denominators and radicands, other exponents and signs, renamed parameters.
func TestTrigSquareSpecialImageFamily(t *testing.T) {
	b09RunRoute(t, trigSquareSpecialImageOutcome, trigSquareImageMethod, []b09Case{
		// Pythagorean quotient
		{"cos(p+q*x)^2/((g+h*x)*(b-b*sin(p+q*x)))", "b,g,h,p,q"},
		{"sin(c+d*x)^2/(x*(a+a*cos(c+d*x)))", "a,c,d"},
		{"sin(c+d*x)^3/(x^2*(a-a*cos(c+d*x)))", "a,c,d"},
		{"cos(c+d*x)^4/(x*(a+a*sin(c+d*x))^2)", "a,c,d"},
		{"cos(x)^2/(x*(3-3*sin(x)))", ""},
		{"sinh(c+d*x)^2/(x*(a+a*cosh(c+d*x)))", "a,c,d"},
		{"sinh(c+d*x)^2/(x^2*(a-a*cosh(c+d*x)))", "a,c,d"},
		// half-angle square radicand
		{"sqrt(a-a*sin(c+d*x))/x", "a,c,d"},
		{"sqrt(b+b*sin(p+q*x))/(g+h*x)^2", "b,g,h,p,q"},
		{"(a+a*sin(c+d*x))^(3/2)/x", "a,c,d"},
		{"(a-a*sin(c+d*x))^(3/2)/x^2", "a,c,d"},
		{"sqrt(2+2*sin(x))/x", ""},
		// both reductions
		{"cos(c+d*x)^2*sqrt(a-a*sin(c+d*x))/(x*(a+a*sin(c+d*x)))", "a,c,d"},
	})
}

// Through the pipeline. The radical and the pole rows reach the last-resort route after every other route has
// declined; the symbolic powers are answered before the core by the symbolic-power route, which reads the
// cancelled quotient (speSplit). The k = 4 row ran past 200 s in the core before that.
func TestTrigSquareSpecialImageThroughThePipeline(t *testing.T) {
	for _, tc := range []struct {
		b09Case
		method string
	}{
		{b09Case{"sqrt(a+a*sin(c+d*x))/x", "a,c,d"}, trigSquareImageMethod},
		{b09Case{"cos(c+d*x)^2/((e+f*x)*(a+a*sin(c+d*x)))", "a,c,d,e,f"}, trigSquareImageMethod},
		{b09Case{"(e+f*x)^m*cos(c+d*x)^4/(a+a*sin(c+d*x))", "a,c,d,e,f,m"}, speMethod},
		{b09Case{"(e+f*x)^m*cos(c+d*x)^3/(a+a*sin(c+d*x))", "a,c,d,e,f,m"}, speMethod},
		{b09Case{"(e+f*x)^m*cos(c+d*x)^2/(a+a*sin(c+d*x))", "a,c,d,e,f,m"}, speMethod},
		{b09Case{"x^n*sin(p+q*x)^3/(b-b*cos(p+q*x))", "b,n,p,q"}, speMethod},
		{b09Case{"(g+h*x)^n*sinh(p+q*x)^2/(b+b*cosh(p+q*x))", "b,g,h,n,p,q"}, speMethod},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", tc.options())
			if err != nil {
				t.Fatal(err)
			}
			b09CheckAnswer(t, tc.b09Case, out, tc.method)
		})
	}
}

// The symbolic-power route still declines a quotient that does not cancel.
func TestTrigSquareSpecialImageSymbolicPowerDeclines(t *testing.T) {
	for _, integrand := range []string{
		"(e+f*x)^m*cos(c+d*x)^2/(a+b*sin(c+d*x))",
		"(e+f*x)^m*cos(c+d*x)/(a+a*sin(c+d*x))",
		"(e+f*x)^m*sin(c+d*x)^2/(a+a*sin(c+d*x))",
	} {
		parsed, ok := sfbpParse(integrand)
		if !ok {
			t.Fatalf("%s does not parse", integrand)
		}
		if answer, ok := symbolicPowerExponentialAnswer(parsed, "x"); ok {
			t.Errorf("%s is out of scope, got %s", integrand, answer)
		}
	}
}

// Shapes that must decline: no unit-linear factor (c1 != +-c0), too few complement powers, another argument,
// a square that is not there, and no trigonometric function at all.
func TestTrigSquareSpecialImageDeclines(t *testing.T) {
	b09RouteDeclines(t, trigSquareSpecialImageOutcome, []b09Case{
		{"cos(c+d*x)^2/(x*(a+b*sin(c+d*x)))", "a,b,c,d"},
		{"cos(c+d*x)^2/(x*(a+2*a*sin(c+d*x)))", "a,c,d"},
		{"cos(c+d*x)/(x*(a+a*sin(c+d*x)))", "a,c,d"},
		{"cos(c+d*x)^3/(x*(a+a*sin(c+d*x))^2)", "a,c,d"},
		{"cos(c+2*d*x)^2/(x*(a+a*sin(c+d*x)))", "a,c,d"},
		{"sin(c+d*x)^2/(x*(a+a*sin(c+d*x)))", "a,c,d"},
		{"sqrt(a+b*sin(c+d*x))/x", "a,b,c,d"},
		{"sqrt(a+a*x)/x", "a"},
	})
}

// The route displaces nothing: it declines inside another request, after a proof and after a formula.
func TestTrigSquareSpecialImageDisplacesNothing(t *testing.T) {
	c := b09Case{"sqrt(a+a*sin(c+d*x))/x", "a,c,d"}
	proof := &IntegrationOutcome{Status: IntegrationStatusNonElementary, Formatted: "Non-elementary integral"}
	if !outcomeProvesNonElementary(proof) {
		t.Fatal("the control outcome is not a proof")
	}
	formula := &IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: "x^2"}
	if _, ok := trigSquareSpecialImageOutcome(c.integrand, "x", proof, c.options(), nil, lastResortOutermost); ok {
		t.Error("answered after a proof")
	}
	if _, ok := trigSquareSpecialImageOutcome(c.integrand, "x", formula, c.options(), nil, lastResortOutermost); ok {
		t.Error("answered after a formula")
	}
	nested := c.options()
	nested.nestedWork = true
	if _, ok := trigSquareSpecialImageOutcome(c.integrand, "x", nil, nested, nil, lastResortOutermost); ok {
		t.Error("answered a nested request")
	}
}

// Siblings with an elementary antiderivative keep an elementary answer from an earlier route.
func TestTrigSquareSpecialImageElementarySiblings(t *testing.T) {
	for _, c := range []b09Case{
		{"x*sqrt(a+a*sin(c+d*x))", "a,c,d"},
		{"x^2*sqrt(a+a*cos(x))", "a"},
		{"(e+f*x)*cos(c+d*x)^2/(a+a*sin(c+d*x))", "a,c,d,e,f"},
		{"(e+f*x)^2*cos(c+d*x)^3/(a+a*sin(c+d*x))", "a,c,d,e,f"},
		{"cos(c+d*x)^2/(a+a*sin(c+d*x))", "a,c,d"},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(c.integrand, "x", c.options())
			if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("no answer: %v %+v", err, out)
			}
			if out.Certificate != nil && out.Certificate.Method == trigSquareImageMethod {
				t.Fatalf("answered by the last-resort route: %s", out.Formatted)
			}
			for _, special := range namedSpecialFunctionTokens {
				if strings.Contains(out.Formatted, special) {
					t.Fatalf("special function %s in %s", special, out.Formatted)
				}
			}
		})
	}
}

// The Pythagorean cancellation itself, with its sign in the hyperbolic case.
func TestTrigSquareSpecialImageCancellation(t *testing.T) {
	for _, tc := range []struct{ integrand, image string }{
		{"cos(u*x)^2/(x*(a+a*sin(u*x)))", "(1 - sin(u*x))/(x*a)"},
		{"cos(u*x)^5/(x*(a-a*sin(u*x))^2)", "((1 + sin(u*x))^2*cos(u*x))/(x*a^2)"},
		{"sinh(u*x)^2/(x*(a+a*cosh(u*x)))", "((-1)*(1 - cosh(u*x)))/(x*a)"},
		{"sinh(u*x)^4/(x*(a-a*cosh(u*x))^2)", "(1 + cosh(u*x))^2/(x*a^2)"},
	} {
		parsed, ok := sfbpParse(tc.integrand)
		if !ok {
			t.Fatalf("%s does not parse", tc.integrand)
		}
		image, multiplier, _, ok := tsiImage(parsed, "x")
		if !ok || multiplier != nil {
			t.Fatalf("%s: ok=%v multiplier=%v", tc.integrand, ok, multiplier)
		}
		if got := sfbpKey(image); got != tc.image {
			t.Errorf("%s: image %s, want %s", tc.integrand, got, tc.image)
		}
	}
}
