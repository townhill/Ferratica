package polynomial

import (
	"math"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-cgdwb. The trig carrier route writes its sin/cos/tan substitution images as
// text, joining operands as "(" + l + op + r + ")". A folded rational literal printed bare is not a
// parse atom there: cos(x)^(7/2) with the exponent held as the literal 7/2 (the constant-ratio
// reduction builds such nodes) became "(sqrt(1-u^2)^7/2)" = (1-u^2)^(7/2)/2. The route then
// integrated a different function. Its trials could never verify, and their swollen models
// (y^4 = (1-u^2)^3 with y^3 in a denominator) held sec(x)^(7/2)/(1+i*tan(x))^4 in residue
// interpolation for more than ten minutes.

// cgdwbLiteral is a folded rational literal node, which the parser never produces for "7/2".
func cgdwbLiteral(num, den int64) ast.Expr {
	return ast.NewNumberLiteral(big.NewRat(num, den))
}

func cgdwbTrig(name string) ast.Expr {
	return ast.NewCall(name, ast.NewVar("x"))
}

// cgdwbLiteralLeafIntegrands are integrands whose exponents and coefficients are literal nodes.
func cgdwbLiteralLeafIntegrands() map[string]ast.Expr {
	return map[string]ast.Expr{
		"cos-seven-halves":          ast.NewPower(cgdwbTrig("cos"), cgdwbLiteral(7, 2)),
		"cos-minus-seven-halves":    ast.NewPower(cgdwbTrig("cos"), cgdwbLiteral(-7, 2)),
		"sin-five-halves-over-frac": ast.NewDiv(ast.NewPower(cgdwbTrig("sin"), cgdwbLiteral(5, 2)), cgdwbLiteral(7, 3)),
		"negative-coefficient":      ast.NewMul(cgdwbLiteral(-3, 2), ast.NewPower(cgdwbTrig("sin"), cgdwbLiteral(3, 2))),
		"minus-negative-literal":    ast.NewSub(cgdwbTrig("cos"), cgdwbLiteral(-1, 2)),
		// The real part of the conjugate split of sec(x)^(7/2)/(1+i*tan(x))^4 after the
		// constant-ratio reduction, already rewritten in sin/cos.
		"conjugate-split-real-part": ast.NewDiv(
			ast.NewAdd(ast.NewSub(
				ast.NewPower(ast.NewDiv(cgdwbTrig("sin"), cgdwbTrig("cos")), cgdwbLiteral(4, 1)),
				ast.NewMul(cgdwbLiteral(6, 1), ast.NewPower(ast.NewDiv(cgdwbTrig("sin"), cgdwbTrig("cos")), cgdwbLiteral(2, 1))),
			), cgdwbLiteral(1, 1)),
			ast.NewMul(
				ast.NewPower(cgdwbTrig("cos"), cgdwbLiteral(7, 2)),
				ast.NewPower(ast.NewAdd(cgdwbLiteral(1, 1), ast.NewPower(ast.NewDiv(cgdwbTrig("sin"), cgdwbTrig("cos")), cgdwbLiteral(2, 1))), cgdwbLiteral(4, 1)),
			),
		),
	}
}

func cgdwbEval(t *testing.T, e ast.Expr, variable string, value float64) float64 {
	t.Helper()
	got, err := evalNumericExprFloat64(e, map[string]float64{variable: value})
	if err != nil || math.IsNaN(got) || math.IsInf(got, 0) {
		t.Fatalf("evaluate %s at %s=%v: %v (%v)", formatExpr(e), variable, value, got, err)
	}
	return got
}

func cgdwbSameValue(a, b float64) bool {
	return math.Abs(a-b) <= 1e-10*math.Max(1, math.Max(math.Abs(a), math.Abs(b)))
}

// TestTrigCarrierImageKeepsLiteralLeavesAtomic checks every carrier image against its definition.
// u = sin(x) at x = asin(u) and u = cos(x) at x = acos(u) put the complementary function at
// +sqrt(1-u^2), the branch both images use. The tangent image includes the Jacobian
// 1/(1+u^2) of x = atan(u), where cos(x) = 1/sqrt(1+u^2) > 0. Every sample u lies in (0, 1),
// so x lies in (0, pi/2), where sin(x) and cos(x) are positive and every half-integer power
// of them is real.
func TestTrigCarrierImageKeepsLiteralLeavesAtomic(t *testing.T) {
	samples := []float64{0.13, 0.29, 0.37, 0.58, 0.71, 0.92}
	for name, integrand := range cgdwbLiteralLeafIntegrands() {
		integrand := integrand
		t.Run(name, func(t *testing.T) {
			for _, mode := range []string{"sin", "cos"} {
				text, ok := substituteTrigPair(integrand, "x", mode, "u")
				if !ok {
					t.Fatalf("%s image declined", mode)
				}
				image, err := parseStandaloneExpr(text)
				if err != nil || image == nil {
					t.Fatalf("%s image %q does not parse: %v", mode, text, err)
				}
				for _, u := range samples {
					x := math.Asin(u)
					if mode == "cos" {
						x = math.Acos(u)
					}
					want := cgdwbEval(t, integrand, "x", x)
					if got := cgdwbEval(t, image, "u", u); !cgdwbSameValue(got, want) {
						t.Fatalf("%s image %q at u=%v: %v, want %v", mode, text, u, got, want)
					}
				}
			}
			text, ok := substituteTangentCarrier(integrand, "x", "u", big.NewRat(1, 1))
			if !ok {
				t.Fatal("tan image declined")
			}
			image, err := parseStandaloneExpr(text)
			if err != nil || image == nil {
				t.Fatalf("tan image %q does not parse: %v", text, err)
			}
			for _, u := range samples {
				want := cgdwbEval(t, integrand, "x", math.Atan(u)) / (1 + u*u)
				if got := cgdwbEval(t, image, "u", u); !cgdwbSameValue(got, want) {
					t.Fatalf("tan image %q at u=%v: %v, want %v", text, u, got, want)
				}
			}
		})
	}
}

// TestTrigCarrierIntegratesLiteralExponentIntegrands runs the whole route on elementary integrands
// held with literal exponents. Before the fix every chart integrated a corrupted image, so the
// numeric gate rejected each primitive and the route declined.
func TestTrigCarrierIntegratesLiteralExponentIntegrands(t *testing.T) {
	cases := []struct {
		name      string
		integrand ast.Expr
	}{
		// sin(x)*cos(x)^(3/2) = -(2/5) d/dx cos(x)^(5/2)
		{"sin-cos-three-halves", ast.NewMul(cgdwbTrig("sin"), ast.NewPower(cgdwbTrig("cos"), cgdwbLiteral(3, 2)))},
		// cos(x)*sin(x)^(5/2) = (2/7) d/dx sin(x)^(7/2)
		{"cos-sin-five-halves", ast.NewMul(cgdwbTrig("cos"), ast.NewPower(cgdwbTrig("sin"), cgdwbLiteral(5, 2)))},
		// sin(x)/cos(x)^(7/2) = (2/5) d/dx cos(x)^(-5/2)
		{"sin-over-cos-seven-halves", ast.NewMul(cgdwbTrig("sin"), ast.NewPower(cgdwbTrig("cos"), cgdwbLiteral(-7, 2)))},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			text := strings.TrimSpace(formatExpr(tc.integrand))
			got, ok := tryIntegrateTrigOddCofactorSubstitution(tc.integrand, "x")
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("carrier route declined %s", text)
			}
			if !verifyAntiderivativeNumeric(text, got, "x", nil) {
				t.Fatalf("carrier primitive %q does not differentiate to %s", got, text)
			}
		})
	}
}

// TestTrigRadicalQuotientSplitDeclinesWithoutQuotient pins the dedupe of the quotient-split route.
// When it splits no quotient, its reduction and inner request are the constant-ratio route's, which
// runs earlier in the same substitution block, so it declines. On a genuine quotient it still answers
// (TestTrigRadicalQuotientSplitMdz9k).
func TestTrigRadicalQuotientSplitDeclinesWithoutQuotient(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(1-sin(x)^2)*cos(x)",
		"sqrt(4*cos(x)^2)*sin(x)",
		"sin(x)/sqrt(9-9*cos(x)^2)",
	} {
		parsed, err := parseStandaloneExpr(integrand)
		if err != nil || parsed == nil {
			t.Fatalf("%s: parse %v", integrand, err)
		}
		plain, ok := tryIntegrateConstantRatioSquareRadicand(parsed, "x", nil, nil)
		if !ok {
			t.Fatalf("%s: the constant-ratio route declined", integrand)
		}
		if v := verifyRenderedAnswerNumeric(integrand, plain, "x"); v != renderedMatch {
			t.Fatalf("%s: constant-ratio answer not verified (%s): %s", integrand, v, plain)
		}
		if out, ok := tryIntegrateTrigRadicalQuotientSplit(parsed, "x", nil, nil); ok {
			t.Fatalf("%s: quotient split repeated the constant-ratio reduction: %s", integrand, out)
		}
	}
}
