package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// N*D^(-k) is read as N/D^k (reciprocal_power_spelling.go); other spellings are left alone.
func TestRewriteNegativePowersAsQuotients(t *testing.T) {
	cases := []struct {
		in, want string
		changed  bool
	}{
		{"(A+B*sin(x))*((a+b*sin(x))*(c+d*sin(x)))^((-1))", "(A + B*sin(x))/((a + b*sin(x))*(c + d*sin(x)))", true},
		{"x^2*(1+x)^(-3)", "x^2/(1 + x)^3", true},
		{"(1+x)^(-1)", "1/(1 + x)", true},
		{"x*(1+x)^(-1)*y*(2+x)^(-2)", "(x*y)/((1 + x)*(2 + x)^2)", true},
		{"sin(x*(1+x)^(-1))", "sin(x/(1 + x))", true},
		{"x/(1+x)", "", false},
		{"x^(-1/2)*(1+x)", "", false},
		{"x^n*(1+x)", "", false},
		// a factor free of the variable keeps its spelling; the others move
		{"exp(1)^(-2)*x^2", "", false},
		{"a^(-1)*x*(1+x)^(-1)", "(a^(-1)*x)/(1 + x)", true},
		{"(a+b)^(-2)", "", false},
		// a product with a fractional negative power is left as written, integer powers included
		{"(1+k*x)^(-2)*(x-1)^(-1/2)*(x-t)^(-1/2)", "", false},
		{"(1+k*x)^(-2)*(x-1)^((-1)*(1/2))", "", false},
		{"sin((1+x)^(-1))*(x-1)^(-1/2)", "sin(1/(1 + x))*(x - 1)^((-1)/2)", true},
		{"(1+x*(2+x)^(-1))^(-2)*(x-1)^(-1/2)", "(1 + x/(2 + x))^(-2)*(x - 1)^((-1)/2)", true},
	}
	for _, c := range cases {
		got, ok := rewriteNegativePowersAsQuotients(c.in, "x")
		if ok != c.changed {
			t.Errorf("%s: changed=%v, want %v (%q)", c.in, ok, c.changed, got)
			continue
		}
		if ok && strings.ReplaceAll(got, " ", "") != strings.ReplaceAll(c.want, " ", "") {
			t.Errorf("%s: got %q, want %q", c.in, got, c.want)
		}
	}
}

// The quotient spelling of bench H rubi_4_1_4_2_r29 reaches the Weierstrass route; the negative-power spelling
// was undecided after 20 s. Members of the family must give an antiderivative whose derivative is the integrand.
func TestNegativePowerQuotientReachesTrigRationalRoutes(t *testing.T) {
	for _, integrand := range []string{
		"(3+2*sin(x)+5*sin(x)^2)*((a+b*sin(x))*(c+d*sin(x)))^((-1))",
		"(2+cos(x))*((a+b*cos(x))*(c+d*cos(x)))^(-1)",
	} {
		answer, err := IntegrateString(integrand, "x")
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		F, err := NewAnswerEvaluator(answer, "x")
		if err != nil {
			t.Fatalf("%s: answer %q: %v", integrand, answer, err)
		}
		f, err := NewAnswerEvaluator(integrand, "x")
		if err != nil {
			t.Fatal(err)
		}
		const h = 1e-5
		for _, x0 := range []float64{0.21, 0.43, 0.71, 0.83} {
			hi := answerValueComplex(t, F.Eval(answerEvalPoint(complex(x0+h, 0))))
			lo := answerValueComplex(t, F.Eval(answerEvalPoint(complex(x0-h, 0))))
			want := answerValueComplex(t, f.Eval(answerEvalPoint(complex(x0, 0))))
			if got := (hi - lo) / (2 * h); cmplx.Abs(got-want) > 2e-4*cmplx.Abs(want) {
				t.Errorf("%s at x = %g: central difference %v, integrand %v\nanswer: %s", integrand, x0, got, want, answer)
			}
		}
	}
}
