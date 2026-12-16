package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
)

// Ferratica-klwpd: the tan chart over Q(i) (integrate_trig_tangent_chart_merge.go).
//   - Conjugate radicals merge: (a+i*a*tan)^(7/2) (c-i*c*tan)^(5/2) has chart radicands whose product
//     collapses over Q(i), (1+i*u)(1-i*u) = 1+u^2. Kept apart, the inner two-affine rationalization over
//     Q(i) with A, B, a, c ran for more than ten minutes (RUBI 4.3.3.1 rows 816, 817).
//   - A merged factor with complex coefficients outside a real radical is integrated as its real part
//     plus i times its imaginary part (rows 812-822: more than a minute whole, a second split).
//   - A complex image is split by linearity in its parameters and its slope (rows 189, 565).
//   - Constant radicals of the parameters leave the image (row 633's (d^2)^(1/6)).

func runTangentChartMergeRows(t *testing.T, rows []tangentChartRow) {
	t.Helper()
	for _, row := range rows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(row.expr, "x", row.params)
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary answer, got %q (err %v)", row.expr, got, err)
			}
			if row.rubi != "" && !RubiResultEquivalent(row.expr, "x", got, row.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", row.expr, got, row.rubi)
			}
			if row.rubi == "" {
				// The rendered verifier cannot evaluate AppellF1; the route's own certificate for such an
				// answer is the branch-aware complex AD.
				if oddParityHasSpecialFunction(got) {
					if !verifyHypergeometricAnswerByComplexAD(row.expr, got, "x").Certifies() {
						t.Fatalf("%s: complex-AD verification did not certify %q", row.expr, got)
					}
				} else if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v != renderedMatch {
					t.Fatalf("%s: numeric verification gave %v for %q", row.expr, v, got)
				}
			}
			t.Logf("%s (%v): %s", row.expr, time.Since(start), got)
		})
	}
}

func TestTangentChartMergeConjugateRadicalsKlwpd(t *testing.T) {
	abace := []string{"A", "B", "a", "c", "e", "f"}
	runTangentChartMergeRows(t, []tangentChartRow{
		{expr: "(a+i*a*tan(e+f*x))^(7/2)*(A+B*tan(e+f*x))*(c-i*c*tan(e+f*x))^(5/2)", params: abace,
			rubi: "-1/8*a^(7/2)*(6*i*A+B)*c^(5/2)*arctan(sqrt(c)*sqrt(a+i*a*tan(e+f*x))/(sqrt(a)*sqrt(c-i*c*tan(e+f*x))))/f+1/16*a^3*(6*A-i*B)*c^2*sqrt(a+i*a*tan(e+f*x))*sqrt(c-i*c*tan(e+f*x))*tan(e+f*x)/f+1/24*a^2*(6*A-i*B)*c*tan(e+f*x)*(a+i*a*tan(e+f*x))^(3/2)*(c-i*c*tan(e+f*x))^(3/2)/f+1/30*a*(6*i*A+B)*(a+i*a*tan(e+f*x))^(5/2)*(c-i*c*tan(e+f*x))^(5/2)/f+1/6*B*(a+i*a*tan(e+f*x))^(7/2)*(c-i*c*tan(e+f*x))^(5/2)/f"},
		{expr: "(a+i*a*tan(e+f*x))^(7/2)*(A+B*tan(e+f*x))*(c-i*c*tan(e+f*x))^(9/2)", params: abace,
			rubi: "-5/64*a^(7/2)*(8*i*A-B)*c^(9/2)*arctan(sqrt(c)*sqrt(a+i*a*tan(e+f*x))/(sqrt(a)*sqrt(c-i*c*tan(e+f*x))))/f+5/128*a^3*(8*A+i*B)*c^4*sqrt(a+i*a*tan(e+f*x))*sqrt(c-i*c*tan(e+f*x))*tan(e+f*x)/f+5/192*a^2*(8*A+i*B)*c^3*tan(e+f*x)*(a+i*a*tan(e+f*x))^(3/2)*(c-i*c*tan(e+f*x))^(3/2)/f+1/48*a*(8*A+i*B)*c^2*tan(e+f*x)*(a+i*a*tan(e+f*x))^(5/2)*(c-i*c*tan(e+f*x))^(5/2)/f-1/56*(8*i*A-B)*c*(a+i*a*tan(e+f*x))^(7/2)*(c-i*c*tan(e+f*x))^(7/2)/f+1/8*B*(a+i*a*tan(e+f*x))^(7/2)*(c-i*c*tan(e+f*x))^(9/2)/f"},
		{expr: "(a+i*a*tan(e+f*x))^(5/2)*(A+B*tan(e+f*x))/(c-i*c*tan(e+f*x))^(9/2)", params: abace,
			rubi: "-1/9*(i*A+B)*(a+i*a*tan(e+f*x))^(5/2)/(f*(c-i*c*tan(e+f*x))^(9/2))-1/63*(2*i*A-7*B)*(a+i*a*tan(e+f*x))^(5/2)/(c*f*(c-i*c*tan(e+f*x))^(7/2))-1/315*(2*i*A-7*B)*(a+i*a*tan(e+f*x))^(5/2)/(c^2*f*(c-i*c*tan(e+f*x))^(5/2))"},
		{expr: "(a+i*a*tan(e+f*x))^(7/2)*(A+B*tan(e+f*x))/(c-i*c*tan(e+f*x))^(5/2)", params: abace,
			rubi: "2*a^(7/2)*(i*A+6*B)*arctan(sqrt(c)*sqrt(a+i*a*tan(e+f*x))/(sqrt(a)*sqrt(c-i*c*tan(e+f*x))))/(c^(5/2)*f)-a^3*(i*A+6*B)*sqrt(a+i*a*tan(e+f*x))*sqrt(c-i*c*tan(e+f*x))/(c^3*f)-2/3*a^2*(i*A+6*B)*(a+i*a*tan(e+f*x))^(3/2)/(c^2*f*sqrt(c-i*c*tan(e+f*x)))-1/5*(i*A+B)*(a+i*a*tan(e+f*x))^(7/2)/(f*(c-i*c*tan(e+f*x))^(5/2))+2/15*a*(i*A+6*B)*(a+i*a*tan(e+f*x))^(5/2)/(c*f*(c-i*c*tan(e+f*x))^(3/2))"},
		// Variations: other exponents, a numeric slope, numeric radicands.
		{expr: "(a+i*a*tan(x))^(3/2)*(c-i*c*tan(x))^(5/2)", params: []string{"a", "c"}},
		{expr: "(a+i*a*tan(2*x+1))^(3/2)/(c-i*c*tan(2*x+1))^(7/2)", params: []string{"a", "c"}},
		{expr: "(1+i*tan(x))^(5/2)*(3+tan(x))*(2-2*i*tan(x))^(3/2)"},
	})
}

func TestTangentChartParameterSplitKlwpd(t *testing.T) {
	runTangentChartMergeRows(t, []tangentChartRow{
		{expr: "tan(c+d*x)^(5/2)*(A+B*tan(c+d*x))/(a+i*a*tan(c+d*x))^(5/2)", params: []string{"A", "B", "a", "c", "d"},
			rubi: "2*(-1)^(1/4)*B*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/(a^(5/2)*d)+(1/8+1/8*i)*(A-i*B)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/(a^(5/2)*d)-1/4*(i*A-7*B)*sqrt(tan(c+d*x))/(a^2*d*sqrt(a+i*a*tan(c+d*x)))+1/5*(i*A-B)*tan(c+d*x)^(5/2)/(d*(a+i*a*tan(c+d*x))^(5/2))+1/6*(A+3*i*B)*tan(c+d*x)^(3/2)/(a*d*(a+i*a*tan(c+d*x))^(3/2))"},
		{expr: "(A+B*tan(c+d*x))/(cot(c+d*x)^(5/2)*(a+i*a*tan(c+d*x))^(5/2))", params: []string{"A", "B", "a", "c", "d"},
			rubi: "2*(-1)^(1/4)*B*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/(a^(5/2)*d)+(1/8+1/8*i)*(A-i*B)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/(a^(5/2)*d)+1/4*(-i*A+7*B)/(a^2*d*sqrt(cot(c+d*x))*sqrt(a+i*a*tan(c+d*x)))+1/5*(i*A-B)/(d*cot(c+d*x)^(5/2)*(a+i*a*tan(c+d*x))^(5/2))+1/6*(A+3*i*B)/(a*d*cot(c+d*x)^(3/2)*(a+i*a*tan(c+d*x))^(3/2))"},
		// Variations: other exponents, numeric slopes, the cot form.
		{expr: "tan(x)^(3/2)*(A+B*tan(x))/(a+i*a*tan(x))^(3/2)", params: []string{"A", "B", "a"}},
		{expr: "tan(2*x)^(7/2)*(A+B*tan(2*x))/(a+i*a*tan(2*x))^(7/2)", params: []string{"A", "B", "a"}},
		{expr: "(A+B*tan(x))/(cot(x)^(3/2)*(a+i*a*tan(x))^(3/2))", params: []string{"A", "B", "a"}},
	})
}

func TestTangentChartConstantRadicalKlwpd(t *testing.T) {
	runTangentChartMergeRows(t, []tangentChartRow{
		{expr: "(d*sec(e+f*x))^(2/3)/(a+i*a*tan(e+f*x))^(4/3)", params: []string{"a", "d", "e", "f"},
			rubi: "1/2*i*(d*sec(e+f*x))^(2/3)/(f*(a+i*a*tan(e+f*x))^(4/3))-1/6*x*(d*sec(e+f*x))^(2/3)/(2^(2/3)*a^(2/3)*(a-i*a*tan(e+f*x))^(1/3)*(a+i*a*tan(e+f*x))^(1/3))-1/6*i*log(cos(e+f*x))*(d*sec(e+f*x))^(2/3)/(2^(2/3)*a^(2/3)*f*(a-i*a*tan(e+f*x))^(1/3)*(a+i*a*tan(e+f*x))^(1/3))-1/2*i*log(2^(1/3)*a^(1/3)-(a-i*a*tan(e+f*x))^(1/3))*(d*sec(e+f*x))^(2/3)/(2^(2/3)*a^(2/3)*f*(a-i*a*tan(e+f*x))^(1/3)*(a+i*a*tan(e+f*x))^(1/3))+i*arctan((a^(1/3)+2^(2/3)*(a-i*a*tan(e+f*x))^(1/3))/(a^(1/3)*sqrt(3)))*(d*sec(e+f*x))^(2/3)/(2^(2/3)*a^(2/3)*f*sqrt(3)*(a-i*a*tan(e+f*x))^(1/3)*(a+i*a*tan(e+f*x))^(1/3))"},
		{expr: "(d*sec(e+f*x))^(1/3)/(a+b*tan(e+f*x))", params: []string{"a", "b", "d", "e", "f"}},
		// Variation: a numeric slope.
		{expr: "(d*sec(2*x))^(2/3)/(1+tan(2*x))", params: []string{"d"}},
	})
}

func TestTangentChartPowerSplitOverKKlwpd(t *testing.T) {
	cases := []struct {
		m       string
		q       int
		genuine bool
		parts   bool
	}{
		// (1+iu)^7 (1-iu)^5 = (1+u^2)^5 (1+iu)^2: P = (u-i)(u^2+1)^2 up to a constant, T = u^2+1.
		{"(1+i*u)^7*(1-i*u)^5", 2, true, true},
		// (1+iu)^5/(1-iu)^9: P = (u-i)^2/(u+i)^5, T = u^2+1.
		{"(1+i*u)^5/(1-i*u)^9", 2, true, true},
		// u^5/(1+iu)^5 in lowest terms over Q(i): T = u(u-i) is complex, so no real/imaginary parts.
		{"u^5/(1+i*u)^5", 2, true, false},
		// Real: P = (u^2+1)^3, free of i.
		{"(1+i*u)^7*(1-i*u)^7", 2, true, false},
	}
	zero := ast.NewNumberLiteral(new(big.Rat))
	for _, tc := range cases {
		m, _ := parseStandaloneExpr(tc.m)
		p, tExpr, genuine, ok, parts := tangentChartPowerSplitOverK(m, tc.q, "u")
		if !ok || genuine != tc.genuine || (parts != nil) != tc.parts {
			t.Fatalf("%s: ok=%v genuine=%v parts=%v, want genuine=%v parts=%v", tc.m, ok, genuine, parts != nil, tc.genuine, tc.parts)
		}
		// M / (P^q T) is a constant: it takes the same values at u and at u+1.
		ratio := tcDiv(cloneExprAST(m), ast.NewMul(crsrIntPower(p, int64(tc.q)), cloneExprAST(tExpr)))
		shifted := substituteSymbolAST(cloneExprAST(ratio), "u", ast.NewAdd(&ast.Symbol{Name: "u"}, tcOne()))
		if !oddParitySameValues(ratio, shifted, "u") {
			t.Fatalf("%s: M/(P^%d T) is not constant (P=%s, T=%s)", tc.m, tc.q, formatExpr(p), formatExpr(tExpr))
		}
		if parts != nil {
			re, im := ast.Expr(zero), ast.Expr(zero)
			if parts.re != nil {
				re = parts.re
			}
			if parts.im != nil {
				im = parts.im
			}
			recombined := tcDiv(ast.NewAdd(re, tcMul(trigEulerImaginaryUnit(), im)), parts.norm)
			if !oddParitySameValues(p, recombined, "u") || astMentionsImaginaryUnit(re) ||
				astMentionsImaginaryUnit(im) || astMentionsImaginaryUnit(parts.norm) {
				t.Fatalf("%s: parts (%s + i*%s)/%s do not give P = %s with real re, im, norm",
					tc.m, formatExpr(re), formatExpr(im), formatExpr(parts.norm), formatExpr(p))
			}
		}
	}
	// Declines: a parameter in the primitive part, no imaginary unit.
	for _, s := range []string{"(1+i*a*u)^3*(1-i*a*u)", "(1+u)^3"} {
		m, _ := parseStandaloneExpr(s)
		if _, _, _, ok, _ := tangentChartPowerSplitOverK(m, 2, "u"); ok {
			t.Fatalf("%s: expected a decline", s)
		}
	}
}

func TestTangentChartLinearParameterSplitKlwpd(t *testing.T) {
	img, _ := parseStandaloneExpr("(A+B*u)*sqrt(u^2-i*u)/(1+u^2)")
	pieces, coeffs, ok := tangentChartLinearParameterSplit(img, "u")
	if !ok || len(pieces) != 2 || len(coeffs) != 2 {
		t.Fatalf("expected a two-piece split, got ok=%v pieces=%d", ok, len(pieces))
	}
	var sum ast.Expr
	for j := range pieces {
		if exprMentionsSymbol(pieces[j], "A") || exprMentionsSymbol(pieces[j], "B") {
			t.Fatalf("piece %s still mentions a split parameter", formatExpr(pieces[j]))
		}
		term := tcMul(coeffs[j], pieces[j])
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	if !oddParitySameValues(img, sum, "u") {
		t.Fatalf("pieces do not recombine to the image")
	}
	// Not linear: A^2, or a product of two parameter-dependent factors.
	for _, s := range []string{"A^2*u/(1+u^2)", "(A+B*u)*(A-u)/(1+u^2)"} {
		e, _ := parseStandaloneExpr(s)
		if _, _, ok := tangentChartLinearParameterSplit(e, "u"); ok {
			t.Fatalf("%s: expected no split", s)
		}
	}
}

func TestTcExtractConstantRadicalsKlwpd(t *testing.T) {
	img, _ := parseStandaloneExpr("(1/((d^2)^(1/6)*(u^2 + 1)^(1/6)*(a + b*u)))/(f*(1 + u^2))")
	rest, consts := tcExtractConstantRadicals(img, "u")
	if len(consts) != 1 || exprMentionsSymbol(rest, "d") {
		t.Fatalf("expected the constant radical to leave the image, got rest=%s consts=%v", formatExpr(rest), consts)
	}
	if !oddParitySameValues(img, tcMul(rest, consts[0]), "u") {
		t.Fatalf("rest * consts does not reproduce the image")
	}
	// No constant radical: the image is returned unchanged.
	plain, _ := parseStandaloneExpr("(A+B*u)/(d*sqrt(u)*(1+u^2))")
	if rest, consts := tcExtractConstantRadicals(plain, "u"); consts != nil || rest != plain {
		t.Fatalf("expected no change, got rest=%s consts=%v", formatExpr(rest), consts)
	}
}
