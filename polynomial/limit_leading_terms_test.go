package polynomial

import (
	"testing"

	"ferratica/ast"
)

func quotientOf(t *testing.T, expr string) *ast.BinaryExpr {
	t.Helper()
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		t.Fatal(err)
	}
	div, ok := parsed.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv {
		t.Fatalf("%s is no quotient", expr)
	}
	return div
}

// The route alone, "" being a decline, so that no slow rule can stand in for it.
func TestLimitByLeadingTerms(t *testing.T) {
	const arnoldSin, arnoldAsin = "(sin(tan(x))-tan(sin(x)))", "(asin(atan(x))-atan(asin(x)))"
	for _, c := range []struct{ expr, point, dir, want string }{
		{"(tan(sin(x))-sin(tan(x)))/x^7", "0", "", "1/30"},
		{arnoldAsin + "/x^5", "0", "", "0"},
		{arnoldAsin + "/x^7", "0", "", "-1/30"},
		{arnoldSin + "/" + arnoldAsin, "0", "", "1"}, // V. I. Arnold
		{"(sin(tan(x-1))-tan(sin(x-1)))/(x-1)^7", "1", "", "-1/30"},
		{"(sin(x)-x)^3/(tan(x)-x)^3", "0", "", "-1/8"},
		{"(exp(x+a)-exp(a)*(1+x+x^2/2+x^3/6))/(exp(a)*x^4)", "0", "", "1/24"},
		// Poles: the sides of an odd one differ.
		{arnoldSin + "/x^9", "0", "", limitNegativeInfinity},
		{arnoldSin + "/x^8", "0", "", limitDoesNotExist},
		{arnoldSin + "/x^8", "0", "+", limitNegativeInfinity},
		{arnoldSin + "/x^8", "0", "-", limitPositiveInfinity},
		// A numerator that is 0 without looking so, over a denominator that is not.
		{"(sin(2*x)-2*sin(x)*cos(x))/x^6", "0", "", "0"},
		// A denominator that is 0, or whose leading coefficient is.
		{"x^5/(sin(2*x)-2*sin(x)*cos(x))", "0", "", ""},
		{"x^6/((sin(1)^2+cos(1)^2-1)*x^4+x^5)", "0", "", ""},
		// Low orders and answers that are not rational belong to the other rules.
		{"(sin(x)-x)/x^3", "0", "", ""},
		{"sin(x)/x^9", "0", "", ""},
		{"(cos(x)-1+x^2/2)/(pi*x^4)", "0", "", ""},
		// No whole powers, or no analytic function.
		{"(sqrt(x)-sin(sqrt(x)))^4/x^5", "0", "", ""},
		{"abs(x)^5/x^5", "0", "", ""},
		// The point is on the cut of a root that is not real beside it.
		{"((-1+i*x)^(1/2)-i)^4/x^4", "0", "", ""},
	} {
		div := quotientOf(t, c.expr)
		point, err := parseStandaloneExpr(c.point)
		if err != nil {
			t.Fatal(err)
		}
		if got, ok := limitByLeadingTerms(div.Left, div.Right, "x", point, c.dir); got != c.want || ok != (c.want != "") {
			t.Errorf("limit of %s at %s %s: %q, want %q", c.expr, c.point, c.dir, got, c.want)
		}
	}
}

// limit takes the route, and L'Hopital's rule keeps the quotients of low order with their form.
func TestLimitLeadingTermsRoute(t *testing.T) {
	for _, c := range [][2]string{
		{"(sin(tan(x))-tan(sin(x)))/(asin(atan(x))-atan(asin(x)))", "1"},
		{"(asin(atan(x))-atan(asin(x)))/x^7", "-1/30"},
		{"(sin(x)-x)/x^3", "-1/6"},
		{"(tan(x)-x-x^3/3)/(x^5*pi)", "2 / (15*pi)"},
		{"x^2*sin(1/x)/sin(x)", "0"},
	} {
		if got, err := LimitString(c[0], "x", "0"); err != nil || got != c[1] {
			t.Errorf("limit of %s: %q, %v, want %q", c[0], got, err, c[1])
		}
	}
}
