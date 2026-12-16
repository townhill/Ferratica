package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Ferratica-urqrw. The u = x^n routes back-substituted their answers verbatim and printed
// (x^2)^0*sqrt(...), (x^2)^2, sqrt(1), 1/c*a and a nested transport fraction. tidyExactDisplayText
// applies exact identities only: E^1 -> E, (s^a)^k -> s^(a*k) for an INTEGER k, sqrt(1) -> 1, the
// symbolic denominators of a product gathered into one quotient, and A/(B/C) -> (A*C)/B. Non-integer
// outer exponents are a branch choice and are left alone.
func TestTidyExactDisplayTextRewrites(t *testing.T) {
	cases := []struct{ in, want string }{
		{"(x^2)^0*sqrt(a + b*x^2 + c*(x^2)^2)", "sqrt(a + b*x^2 + c*x^4)"},
		{"x^0*sqrt(a + b*x + c*x^2)", "sqrt(a + b*x + c*x^2)"},
		{"2*sqrt(1)*y", "2*y"},
		{"log(y)/sqrt(1)", "log(y)"},
		{"1/c*a", "a/c"},
		{"x^2/c*b", "(x^2*b)/c"},
		{"(1/2)*b", "1/2*b"}, // a numeric denominator stays a factor (the formatter's own spelling)
		{"1/c^2*a*b", "(a*b)/c^2"},
		{"(1/2)/sqrt(2)*log(y)", "(1/2)/sqrt(2)*log(y)"}, // a radical denominator stays a factor
		{"N/((2*sqrt(x))/sqrt(R))", "(N*sqrt(R))/(2*sqrt(x))"},
		{"(x^(1/2))^2", "x"},
		{"(x^2)^(1/2)", "(x^2)^(1/2)"},                             // a branch choice: never folded
		{"(x^3)^(-2)", "x^(-6)"},                                   // integer outer exponent
		{"(x+1)^0*y", "(x + 1)^0*y"},                               // only symbol bases are folded
		{"Σ_{z: z^2-a=0} z*log(x-z)", "Σ_{z: z^2-a=0} z*log(x-z)"}, // root-sum display notation does not parse: unchanged
	}
	for _, tc := range cases {
		got := tidyExactDisplayText(tc.in)
		if got != tc.want {
			t.Errorf("tidyExactDisplayText(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

// exactDisplayTidyCases print through the routes the tidy now covers: the log-power route
// (sqrt(a+b*x^2+c*x^4)/x), the radicand-square-factor route over the odd-cofactor route with a
// reparametrized parameter radical (RUBI 1.2.4.2 row 107), the Ostrogradsky route directly, and a sign
// and pole-order variation.
var exactDisplayTidyCases = []string{
	"sqrt(a+b*x^2+c*x^4)/x",
	"sqrt(a*x+b*x^3+c*x^5)/x^(3/2)",
	"sqrt(a+b*x+c*x^2)/x",
	"sqrt(a-b*x^2+c*x^4)/x",
	"sqrt(a*x-b*x^3+c*x^5)/x^(3/2)",
}

var exactDisplayTidyParams = []string{"a", "b", "c"}

// exactDisplayTidyArtifacts are the spellings the tidy removes.
var exactDisplayTidyArtifacts = []string{"^0", "sqrt(1)", "1/c*", "/c*b", "(x^2)^", "/((2*sqrt(x)"}

func exactDisplayTidyKey(integrand string) string {
	return blPolySubprocKey("exact-display-tidy-urqrw", integrand)
}

func init() {
	for _, in := range exactDisplayTidyCases {
		BLRegisterSubprocCase(exactDisplayTidyKey(in), func(t *testing.T) {
			got, err := IntegrateStringWithParams(in, "x", exactDisplayTidyParams)
			if err != nil {
				t.Fatalf("%s: %v", in, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("%s: no elementary answer for an elementary integrand: %s", in, got)
			}
			for _, artifact := range exactDisplayTidyArtifacts {
				if strings.Contains(got, artifact) {
					t.Errorf("%s: answer still prints %q: %s", in, artifact, got)
				}
			}
			if v := verifyAntiderivativeNumericVerdict(in, got, "x", exactDisplayTidyParams); v != numericDerivativePass {
				t.Fatalf("%s: answer failed the real derivative check (verdict %d): %s", in, v, got)
			}
			if !radicalTransportVerifies(got, in, "x", radicalTransportBindings(exactDisplayTidyParams)) {
				t.Fatalf("%s: answer failed the complex derivative checks with both signs of the parameters: %s", in, got)
			}
			if v := verifyAntiderivativeNumericVerdict(in, "(101/100)*("+got+")", "x", exactDisplayTidyParams); v != numericDerivativeFail {
				t.Fatalf("%s: a tampered answer was not refuted (verdict %d)", in, v)
			}
		})
	}
}

// TestExactDisplayTidyAnswers integrates each case in a child process (the bound is a hang guard; every
// case takes under 3 s alone) and checks the printed answer and its value there.
func TestExactDisplayTidyAnswers(t *testing.T) {
	for _, in := range exactDisplayTidyCases {
		t.Run(in, func(t *testing.T) {
			BLRunBounded(t, exactDisplayTidyKey(in), parallelLoadTimeout(60*time.Second))
		})
	}
}
