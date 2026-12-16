package polynomial

import (
	"math"
	"strings"
	"testing"

	"ferratica/parser"
)

// review 2026-10-29: the arcsec/arccsc closed form used log(x + s) with coefficient ±1, which is
// right only for c = ±1. For operand c*x and s = sqrt(c^2 x^2 - 1):
//
//	∫ arcsec(c x) dx = x*arcsec(c x) - (1/c)*log(c x + s)
//	∫ arccsc(c x) dx = x*arccsc(c x) + (1/c)*log(c x + s)
func TestScaledArcsecArccscClosedForm(t *testing.T) {
	cases := []struct {
		name string
		expr string
		// wantContains is the log coefficient (with its sign) the answer must print.
		wantContains string
		// wantExact is non-empty for the unscaled cases, whose printed form must not change.
		wantExact string
		// numericOnly marks cases the symbolic verifier reports inconclusive (arcsec(x/2)).
		numericOnly bool
	}{
		{name: "arcsec_2x", expr: "arcsec(2*x)", wantContains: "- (1/2)*log("},
		{name: "arccsc_3x", expr: "arccsc(3*x)", wantContains: "+ (1/3)*log("},
		{name: "arcsec_x_over_2", expr: "arcsec(x/2)", wantContains: "- 2*log(", numericOnly: true},
		{name: "arcsec_neg_2x", expr: "arcsec(-2*x)", wantContains: "+ (1/2)*log("},
		{
			name:      "arccsc_x",
			expr:      "arccsc(x)",
			wantExact: "x*arccsc(x) + log((sqrt(1 - 1/x^2) + 1)*x)",
		},
		{
			name:      "arcsec_x",
			expr:      "arcsec(x)",
			wantExact: "x*arcsec(x) - log((sqrt(1 - 1/x^2) + 1)*x)",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", tc.expr, err)
			}
			if tc.wantExact != "" && got != tc.wantExact {
				t.Fatalf("IntegrateString(%q) = %q, want %q", tc.expr, got, tc.wantExact)
			}
			if tc.wantContains != "" && !strings.Contains(got, tc.wantContains) {
				t.Fatalf("IntegrateString(%q) = %q, want it to contain %q", tc.expr, got, tc.wantContains)
			}
			if !tc.numericOnly {
				ver := VerifyByDifferentiation(tc.expr, got, "x")
				if ver == nil || !ver.Valid || ver.IsSkipped() {
					t.Fatalf("answer for %q did not verify: %q (ver=%+v)", tc.expr, got, ver)
				}
			}
			// Independent check: centered finite difference at points with |c*x| > 1.
			ri, _ := parser.Parse(got)
			ii, _ := parser.Parse(tc.expr)
			if ri == nil || ii == nil {
				t.Fatalf("cannot parse %q or %q", got, tc.expr)
			}
			const h = 1e-6
			checked := 0
			for _, x0 := range []float64{2.3, -3.1, 5.7} {
				fp, e1 := evalNumericExprFloat64(ri, map[string]float64{"x": x0 + h})
				fm, e2 := evalNumericExprFloat64(ri, map[string]float64{"x": x0 - h})
				g, e3 := evalNumericExprFloat64(ii, map[string]float64{"x": x0})
				if e1 != nil || e2 != nil || e3 != nil {
					continue
				}
				if math.Abs((fp-fm)/(2*h)-g) > 1e-4*(1+math.Abs(g)) {
					t.Fatalf("d/dx of %q at x=%v is %v, want %v", got, x0, (fp-fm)/(2*h), g)
				}
				checked++
			}
			if checked == 0 {
				t.Fatalf("no sample point could be evaluated for %q", got)
			}
		})
	}
}
