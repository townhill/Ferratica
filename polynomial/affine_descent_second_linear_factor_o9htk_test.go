package polynomial

import (
	"ferratica/ast"
	"strings"
	"testing"
)

// RUBI 1.2.1.4 sqrt(a+b*x+c*x^2)/((d+e*x)*(f+g*x)^4) ran 8+ minutes: the descent image kept the
// second linear factor as d - e*f/g + (e/g)*u beside K1 + K2*u + K3*u^2, and the image's Hermite
// reduction ran a gcd in seven variables. With that factor compressed too (step 4a) the family is
// answered. Each answer is checked independently of the route: numeric differentiation, complex
// differentiation at parameter bindings of both signs, and a tampered answer that must fail.
func TestAffineDescentSecondLinearFactorFamily(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f", "g"}
	for _, expr := range []string{
		"sqrt(a+b*x+c*x^2)/((d+e*x)*(f+g*x)^4)",
		"sqrt(a+b*x+c*x^2)/((d+e*x)*(f+g*x)^3)",
		"1/((d+e*x)*(f+g*x)^3*sqrt(a+b*x+c*x^2))",
		"(a+b*x+c*x^2)^(3/2)/((d+e*x)*(f+g*x)^3)",
		"sqrt(a+b*x+c*x^2)/((d+e*x)^2*(f+g*x)^2)",
	} {
		t.Run(expr, func(t *testing.T) {
			out, err := IntegrateExpr(expr, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
			if err != nil || out == nil || out.Certificate == nil || out.Certificate.Method != "parameter-affine-descent" {
				t.Fatalf("expected affine descent, got %+v, %v", out, err)
			}
			if IsNoElementaryAnswerOutput(out.Formatted) || verifyAntiderivativeNumericVerdict(expr, out.Formatted, "x", params) != numericDerivativePass {
				t.Fatalf("answer failed the independent derivative check: %s", out.Formatted)
			}
			if !radicalTransportVerifies(out.Formatted, expr, "x", radicalTransportBindings(params)) {
				t.Fatalf("answer failed the complex derivative checks with both signs of parameters: %s", out.Formatted)
			}
			if verifyAntiderivativeNumericVerdict(expr, "(101/100)*("+out.Formatted+")", "x", params) != numericDerivativeFail {
				t.Fatalf("tampered answer must not certify")
			}
			if strings.Contains(out.Formatted, "K4") || strings.Contains(out.Formatted, "K5") {
				t.Fatalf("a compression symbol leaked into the answer: %s", out.Formatted)
			}
		})
	}
}

// Step 4a in isolation: a linear image gets one symbol per distinct non-rational coefficient,
// rational coefficients stay, and an image with nothing to compress is left to the caller.
func TestAffineDescentCompressedLinear(t *testing.T) {
	next := 0
	seen := map[string]string{}
	d := &affineDescent{variable: "x", u: "u"}
	d.compressCoeff = func(c *RationalFunc) ast.Expr {
		key := c.String()
		if _, ok := seen[key]; !ok {
			next++
			seen[key] = "K" + string(rune('0'+next))
		}
		return mustParseForTest(t, seen[key])
	}
	cases := []struct{ img, want string }{
		{"(d-e*f/g)+(e/g)*u", "K1 + K2*u"},
		{"(e/g)+(e/g)*u", "K2 + K2*u"},
		{"3+(e/g)*u", "3 + K2*u"},
		{"(d-e*f/g)+2*u", "K1 + 2*u"},
		{"(e/g)*u", "K2*u"},
	}
	for _, tc := range cases {
		p, err := BuildPolyOverField(mustParseForTest(t, tc.img), "u")
		if err != nil {
			t.Fatalf("%s: %v", tc.img, err)
		}
		got := d.compressedLinear(normalizePolyOverFieldInput(p))
		if got == nil || formatExpr(got) != tc.want {
			t.Errorf("%s: got %v, want %s", tc.img, got, tc.want)
		}
	}
	for _, plain := range []string{"1+2*u", "u"} {
		p, _ := BuildPolyOverField(mustParseForTest(t, plain), "u")
		if got := d.compressedLinear(normalizePolyOverFieldInput(p)); got != nil {
			t.Errorf("%s: got %v, want nil (nothing to compress)", plain, formatExpr(got))
		}
	}
}

// The first attempt of the route uses step 4a on a two-linear-factor row, and does not on a row
// with a single linear factor (nothing left to compress once the pole is the monomial u).
func TestAffineDescentFactorCompressionScope(t *testing.T) {
	opts := func(params ...string) *IntegrateOptions {
		return &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true}
	}
	fc := &affineDescentFactorCompression{}
	if _, _, ok := affineDescentAttempt(mustParseForTest(t, "sqrt(a+b*x+c*x^2)/((d+e*x)*(f+g*x)^3)"), "x", opts("a", "b", "c", "d", "e", "f", "g"), true, fc); !ok || !fc.used {
		t.Fatalf("two linear factors: ok=%v used=%v, want both", ok, fc.used)
	}
	fc = &affineDescentFactorCompression{}
	if _, _, ok := affineDescentAttempt(mustParseForTest(t, "sqrt(a+b*x+c*x^2)/(d+e*x)^3"), "x", opts("a", "b", "c", "d", "e"), true, fc); !ok || fc.used {
		t.Fatalf("one linear factor: ok=%v used=%v, want ok and unused", ok, fc.used)
	}
}
