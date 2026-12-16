package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-gfvik: for g = c*x^k the derivative-divides route rewrites x^m -> (u/c)^(m/k)
// (k | m) inside a base too, not only as a factor, so a+b*x^3+c*x^6 becomes a+b*u+c*u^2 under u = x^3.
// RUBI batch 08 had 17 parametric rows x^m*(a+b*x^n+c*x^(2n))^(k/2) with (m+1)/n a positive integer
// left Undecided because the image still carried x^6.

// The image is free of x for the whole family, and a power that k does not divide still declines.
func TestDerivativeDividesInnerVarPowersGfvik_Image(t *testing.T) {
	image := func(integrand, g string) (string, bool) {
		f, errs := parser.Parse(integrand)
		if len(errs) > 0 || f == nil {
			t.Fatalf("%s: parse error %v", integrand, errs)
		}
		gp, errs := parser.Parse(g)
		if len(errs) > 0 || gp == nil {
			t.Fatalf("%s: parse error %v", g, errs)
		}
		h, unit, ok := derivativeDividesImageWithUnit(f, gp, "x", "u", "K")
		if !ok || unit != nil {
			return "", false
		}
		return formatExpr(h), true
	}
	for _, tc := range []struct{ integrand, g string }{
		{"x^2*sqrt(a+b*x^3+c*x^6)", "x^3"},
		{"x^14/(a+b*x^3+c*x^6)^(3/2)", "x^3"},
		{"x^7/(a+b*x^2+c*x^4)^(3/2)", "x^2"},
		{"x^9/(a+b*x^2+c*x^4)^(3/2)", "x^2"},
		{"x^3*sqrt(a+b*x^4+c*x^8)", "x^4"},
		{"x^2*sqrt(a+b*x^3+c*x^6)", "b*x^3"},
		{"sqrt(a+b/x^2+c/x^4)/x^3", "x^(-2)"},
	} {
		h, ok := image(tc.integrand, tc.g)
		if !ok {
			t.Fatalf("%s with g = %s: no x-free image", tc.integrand, tc.g)
		}
		if strings.Contains(h, "x") {
			t.Fatalf("%s with g = %s: image %q still carries x", tc.integrand, tc.g, h)
		}
	}
	// x^4 is not a power of x^3: the image keeps x and the candidate declines.
	if h, ok := image("x^2*sqrt(a+b*x^3+c*x^4)", "x^3"); ok {
		t.Fatalf("x^2*sqrt(a+b*x^3+c*x^4) with g = x^3: got image %q", h)
	}
}

// End to end against RUBI's own answers (1.2.2.2 row 981, 1.2.3.2 rows 188, 221, 233); the slower
// siblings (x^8*(...)^(3/2), x^9/(...)^(3/2)) are covered by the image test and the RUBI screen.
func TestDerivativeDividesInnerVarPowersGfvik_RubiRows(t *testing.T) {
	if testing.Short() {
		t.Skip("each case runs the whole pipeline before the post-failure fallback")
	}
	for _, tc := range []struct{ integrand, rubi string }{
		{"x^2*sqrt(a+b*x^3+c*x^6)", "-1/24*(b^2-4*a*c)*atanh(1/2*(b+2*c*x^3)/(sqrt(c)*sqrt(a+b*x^3+c*x^6)))/c^(3/2)+1/12*(b+2*c*x^3)*sqrt(a+b*x^3+c*x^6)/c"},
		{"x^5/sqrt(a+b*x^3+c*x^6)", "-1/6*b*atanh(1/2*(b+2*c*x^3)/(sqrt(c)*sqrt(a+b*x^3+c*x^6)))/c^(3/2)+1/3*sqrt(a+b*x^3+c*x^6)/c"},
		{"x^14/(a+b*x^3+c*x^6)^(3/2)", "1/8*(5*b^2-4*a*c)*atanh(1/2*(b+2*c*x^3)/(sqrt(c)*sqrt(a+b*x^3+c*x^6)))/c^(7/2)+2/3*x^9*(2*a+b*x^3)/((b^2-4*a*c)*sqrt(a+b*x^3+c*x^6))-2/3*b*x^6*sqrt(a+b*x^3+c*x^6)/(c*(b^2-4*a*c))-1/12*(b*(15*b^2-52*a*c)-2*c*(5*b^2-12*a*c)*x^3)*sqrt(a+b*x^3+c*x^6)/(c^3*(b^2-4*a*c))"},
		{"x^7/(a+b*x^2+c*x^4)^(3/2)", "-3/4*b*atanh(1/2*(b+2*c*x^2)/(sqrt(c)*sqrt(a+b*x^2+c*x^4)))/c^(5/2)+x^4*(2*a+b*x^2)/((b^2-4*a*c)*sqrt(a+b*x^2+c*x^4))+1/2*(3*b^2-8*a*c-2*b*c*x^2)*sqrt(a+b*x^2+c*x^4)/(c^2*(b^2-4*a*c))"},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, "x", []string{"a", "b", "c"})
			if err != nil || IsNoElementaryAnswerOutput(got) || strings.Contains(got, "AppellF1(") {
				t.Fatalf("%s: want an elementary answer, got %q (err %v)", tc.integrand, got, err)
			}
			if !RubiResultEquivalent(tc.integrand, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.integrand, got, tc.rubi)
			}
		})
	}
}
