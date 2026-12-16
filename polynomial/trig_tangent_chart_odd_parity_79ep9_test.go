package polynomial

import (
	"testing"

	"ferratica/ast"
)

// Ferratica-79ep9: integrands of odd total trig parity with the imaginary unit and a radical
// reach the tan chart through the locally constant kappa = cos/(cos^2)^(1/2) (oddParityKappaRewrite).
// sec(c+d*x)^7/(a+i*a*tan(c+d*x))^(7/2) then merges into a linear radical of u over Q(i) and is
// integrated in under a second; the Euler chart took about a minute in the core's Riemann-Roch step
// (RUBI 4.3.1.2 row 387).
func TestTangentChartOddParityKappa79ep9(t *testing.T) {
	runTangentChartMergeRows(t, []tangentChartRow{
		{expr: "sec(c+d*x)^7/(a+i*a*tan(c+d*x))^(7/2)", params: []string{"a", "c", "d"},
			rubi: "8*i*atanh(sec(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*tan(c+d*x))))*sqrt(2)/(a^(7/2)*d)-8*i*sec(c+d*x)/(a^3*d*sqrt(a+i*a*tan(c+d*x)))-2/5*i*sec(c+d*x)^5/(a*d*(a+i*a*tan(c+d*x))^(5/2))-4/3*i*sec(c+d*x)^3/(a^2*d*(a+i*a*tan(c+d*x))^(3/2))"},
		{expr: "sec(c+d*x)^7/(a+i*a*tan(c+d*x))^(5/2)", params: []string{"a", "c", "d"},
			rubi: "2/7*i*a*sec(c+d*x)^7/(d*(a+i*a*tan(c+d*x))^(7/2))"},
		// Variations: a numeric slope, other odd powers, the cot form.
		{expr: "sec(2*x)^5/(a+i*a*tan(2*x))^(5/2)", params: []string{"a"}},
		{expr: "sec(x)^3*sqrt(a+i*a*tan(x))", params: []string{"a"}},
		{expr: "csc(x)^5/(a+i*a*cot(x))^(3/2)", params: []string{"a"}},
	})
}

func TestOddParityKappaRewrite79ep9(t *testing.T) {
	prep := func(s string) (b *tangentChartBuilder, working, theta ast.Expr) {
		expr, _ := parseStandaloneExpr(s)
		w, th, thetaStr, _, ok := oddParityPrepare(expr, "x")
		if !ok {
			t.Fatalf("%s: prepare declined", s)
		}
		return &tangentChartBuilder{thetaStr: thetaStr, variable: "x", uVar: "u"}, w, th
	}
	// Odd parity with i and a radical: rewritten, with kappa^2 = 1 at sample points.
	b, working, theta := prep("sec(c+d*x)^7/(a+i*a*tan(c+d*x))^(7/2)")
	rewritten, kappa, ok := b.oddParityKappaRewrite(working, theta)
	if !ok || rewritten == nil || kappa == nil {
		t.Fatalf("expected the odd-parity rewrite")
	}
	if !oddParitySameValues(tcMul(kappa, kappa), tcOne(), "x") {
		t.Fatalf("kappa^2 is not 1: %s", formatExpr(kappa))
	}
	if !oddParitySameValues(tcMul(kappa, rewritten), working, "x") {
		t.Fatalf("kappa * rewritten does not reproduce the integrand")
	}
	// Even parity, no imaginary unit, or no radical: unchanged.
	for _, s := range []string{
		"sec(c+d*x)^6/(a+i*a*tan(c+d*x))^(7/2)",
		"sec(c+d*x)^7/(a+b*tan(c+d*x))^(7/2)",
		"sec(c+d*x)^7/(a+i*a*tan(c+d*x))^3",
	} {
		b, working, theta := prep(s)
		if _, _, ok := b.oddParityKappaRewrite(working, theta); ok {
			t.Fatalf("%s: expected no rewrite", s)
		}
	}
}
