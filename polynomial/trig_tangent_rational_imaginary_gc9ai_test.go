package polynomial

import (
	"testing"

	"ferratica/ast"
)

// Ferratica-gc9ai: rational functions of tan over Q(i)(params) through the tan chart, with the
// image's poles merged over K into linear factors (tryIntegrateTanRationalOverImaginaryUnit). Row 1099 took
// about 150 s in the core; the route answers in under a second.
func TestTanRationalImaginaryGc9ai(t *testing.T) {
	acdef := []string{"a", "c", "d", "e", "f"}
	runTangentChartMergeRows(t, []tangentChartRow{
		{expr: "1/((a+i*a*tan(e+f*x))^3*(c+d*tan(e+f*x))^3)", params: acdef,
			rubi: "1/8*(c^6+6*i*c^5*d-15*c^4*d^2-20*i*c^3*d^3-105*c^2*d^4+150*i*c*d^5+55*d^6)*x/(a^3*(c-i*d)^3*(c+i*d)^6)-d^4*(15*c^2-18*i*c*d-7*d^2)*log(c*cos(e+f*x)+d*sin(e+f*x))/(a^3*(c+i*d)^6*(i*c+d)^3*f)+1/8*d*(c^3+6*i*c^2*d-17*c*d^2+28*i*d^3)/(a^3*(c-i*d)*(c+i*d)^4*f*(c+d*tan(e+f*x))^2)+(-1/6)/((i*c-d)*f*(a+i*a*tan(e+f*x))^3*(c+d*tan(e+f*x))^2)+1/24*(3*i*c-13*d)/(a*(c+i*d)^2*f*(a+i*a*tan(e+f*x))^2*(c+d*tan(e+f*x))^2)+1/24*(3*c^2+18*i*c*d-55*d^2)/((i*c-d)^3*f*(a^3+i*a^3*tan(e+f*x))*(c+d*tan(e+f*x))^2)+1/8*d*(c^4+6*i*c^3*d-16*c^2*d^2+94*i*c*d^3+55*d^4)/(a^3*(c-i*d)^2*(c+i*d)^5*f*(c+d*tan(e+f*x)))"},
		{expr: "1/((a+i*a*tan(e+f*x))^3*(c+d*tan(e+f*x))^2)", params: acdef,
			rubi: "1/8*(c^5+5*i*c^4*d-10*c^3*d^2-10*i*c^2*d^3-35*c*d^4+25*i*d^5)*x/(a^3*(c-i*d)^2*(c+i*d)^5)+(5*c-3*i*d)*d^4*log(c*cos(e+f*x)+d*sin(e+f*x))/(a^3*(i*c-d)^5*(c-i*d)^2*f)+1/8*d*(c^3+5*i*c^2*d-11*c*d^2+25*i*d^3)/(a^3*(c-i*d)*(c+i*d)^4*f*(c+d*tan(e+f*x)))+(-1/6)/((i*c-d)*f*(a+i*a*tan(e+f*x))^3*(c+d*tan(e+f*x)))+1/24*(3*i*c-11*d)/(a*(c+i*d)^2*f*(a+i*a*tan(e+f*x))^2*(c+d*tan(e+f*x)))+1/8*(c^2+5*i*c*d-12*d^2)/((i*c-d)^3*f*(a^3+i*a^3*tan(e+f*x))*(c+d*tan(e+f*x)))"},
		// Variations: a numeric slope, a cot factor, a numerator in tan.
		{expr: "1/((a+i*a*tan(2*x))^2*(c+d*tan(2*x)))", params: []string{"a", "c", "d"}},
		{expr: "cot(x)/(a+i*a*tan(x))^2", params: []string{"a"}},
		{expr: "(1+tan(x))^2/((a-i*a*tan(x))*(c+d*tan(x))^2)", params: []string{"a", "c", "d"}},
	})
}

func TestTangentChartLinearFactorImageGc9ai(t *testing.T) {
	// a + i*a*u and u - i merge over K; 1 + u^2 splits as (u - i)(u + i).
	img, _ := parseStandaloneExpr("1/((a+i*a*u)^3*(c+d*u)^3*f*(1+u^2))")
	lin, ok := tangentChartLinearFactorImage(img, "u")
	if !ok || !oddParitySameValues(img, lin, "u") {
		t.Fatalf("expected the linear-factor rewrite, got ok=%v %v", ok, lin)
	}
	_, dens, _ := collectMulFactors(cloneExprAST(lin))
	linear := 0
	for _, d := range dens {
		base := d
		if bin, isBin := d.(*ast.BinaryExpr); isBin && bin.Op == ast.BinaryPow {
			base = bin.Left
		}
		if exprMentionsSymbol(base, "u") {
			linear++
		}
	}
	if linear != 3 {
		t.Fatalf("expected three distinct linear factors (u-i, u+i, d*u+c), got %d in %s", linear, formatExpr(lin))
	}
	// A denominator that does not split over Q(i)(params): declined.
	for _, s := range []string{"1/((a+i*a*u)*(u^2+u+1))", "1/((a+i*u)*(u^2+3))"} {
		e, _ := parseStandaloneExpr(s)
		if _, ok := tangentChartLinearFactorImage(e, "u"); ok {
			t.Fatalf("%s: expected a decline", s)
		}
	}
}
