package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Ferratica-zm7jq: every half-power of a quotient whose square root is split is written with that
// square root.
func TestExpressHalfPowersThroughSplitRoots(t *testing.T) {
	for src, want := range map[string]string{
		"sqrt((x+1)/x)+((x+1)/x)^(3/2)":       "sqrt((x+1)/x)+((x+1)/x)^1*sqrt((x+1)/x)",
		"sqrt((x+1)/x)*((x+1)/x)^(-1/2)":      "sqrt((x+1)/x)*(((x+1)/x)^(-1)*sqrt((x+1)/x))",
		"sqrt((x+1)/x)+((x+1)/x)^(1/2)":       "sqrt((x+1)/x)+sqrt((x+1)/x)",
		"sqrt((x+1)/x)/(1+((x+1)/x)^(5/2))":   "sqrt((x+1)/x)/(1+((x+1)/x)^2*sqrt((x+1)/x))",
		"sqrt(1/x+5)+((5*x+1)/x)^(3/2)":       "sqrt(1/x+5)+((5*x+1)/x)^1*sqrt((5*x+1)/x)",
		"exp(x)*sqrt((x+1)/x)+log(1+x)^(3/2)": "",
		// (x+1)/x and x^2+x are in one square class, but the principal roots differ by a sign for x < -1.
		"sqrt((x+1)/x)*(x^2+x)^(3/2)":   "",
		"sqrt((x+1)/x)*((x+2)/x)^(3/2)": "",
		"sqrt((x+1)/x)*((x+1)/x)^(1/3)": "",
		"sqrt((x+1)/x)*((x+1)/x)^2":     "",
		"sqrt(x+1)*(x+1)^(3/2)":         "", // no quotient: the root is not split
		"((x+1)/x)^(3/2)":               "", // no square root to share
	} {
		if want == "" {
			want = src
		}
		in, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", src, errs)
		}
		expected, errs := parser.Parse(want)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", want, errs)
		}
		if got := formatExpr(expressHalfPowersThroughSplitRoots(in)); got != formatExpr(expected) {
			t.Errorf("%s: got %s, want %s", src, got, formatExpr(expected))
		}
	}
}
