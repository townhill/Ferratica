package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// TestSquarefreeSquarePartMonicLayers pins P = S^2 * Q with monic layers (the dubei fix of
// radicalCompositumSplitRadicand, applied to squarefreeSquarePart): the identity is exact, S is monic, Q
// has content lc(P), and no parameter denominator leaks into Q from the unit Squarefree leaves on a
// non-monic layer. Built from the layers as returned, ((a-b)x+a+b)^7 (x^2+1) gave a Q with (a-b)^35
// denominators and (a x+1)^8 (x+2) gave Q = (x+2)/a^56.
func TestSquarefreeSquarePartMonicLayers(t *testing.T) {
	x := NewPolyVar("x")
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := func(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }
	pow := func(p *PolyMV, n int) *PolyMV {
		out := c(1)
		for i := 0; i < n; i++ {
			out = out.Mul(p)
		}
		return out
	}
	x2 := x.Mul(x)
	amb := a.Sub(b)
	cases := []struct {
		name       string
		P          *PolyMV
		degS, degQ int
		wantQ      *PolyMV // exact Q when pinned, else nil
	}{
		// a non-monic parametric layer of odd and of even multiplicity
		{"((a-b)x+a+b)^7 (x^2+1)", pow(amb.Mul(x).Add(a).Add(b), 7).Mul(x2.Add(c(1))), 3, 3,
			pow(amb, 6).Mul(amb.Mul(x).Add(a).Add(b)).Mul(x2.Add(c(1)))},
		{"((a-b)x^2+a+b)^5 (x^2+1)", pow(amb.Mul(x2).Add(a).Add(b), 5).Mul(x2.Add(c(1))), 4, 4, nil},
		{"(a x+1)^8 (x+2)", pow(a.Mul(x).Add(c(1)), 8).Mul(x.Add(c(2))), 4, 1, pow(a, 8).Mul(x.Add(c(2)))},
		{"(a x^2+b)^4 (x+1)", pow(a.Mul(x2).Add(b), 4).Mul(x.Add(c(1))), 4, 1, nil},
		{"(b x^2+a)^3 (a x+b)^2 (x-1)", pow(b.Mul(x2).Add(a), 3).Mul(pow(a.Mul(x).Add(b), 2)).Mul(x.Sub(c(1))), 3, 3, nil},
		{"a (x+b)^3 (x-a)", a.Mul(pow(x.Add(b), 3)).Mul(x.Sub(a)), 1, 2, nil},
		// numeric variations, including a negative leading coefficient
		{"(2x+1)^3 (x^2+1)", pow(c(2).Mul(x).Add(c(1)), 3).Mul(x2.Add(c(1))), 1, 3,
			c(4).Mul(c(2).Mul(x).Add(c(1))).Mul(x2.Add(c(1)))},
		{"(3x+2)^2 (5x^2+1)", pow(c(3).Mul(x).Add(c(2)), 2).Mul(c(5).Mul(x2).Add(c(1))), 1, 2,
			c(9).Mul(c(5).Mul(x2).Add(c(1)))},
		{"-(x-1)^2 (x-2)", c(-1).Mul(pow(x.Sub(c(1)), 2)).Mul(x.Sub(c(2))), 1, 1, c(2).Sub(x)},
		{"(x-2)(x+1)^3", x.Sub(c(2)).Mul(pow(x.Add(c(1)), 3)), 1, 2, nil},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			P, err := PolyMVToPolyOverFieldSafe(tc.P, "x")
			if err != nil {
				t.Fatal(err)
			}
			S, Q, ok := squarefreeSquarePart(P)
			if !ok {
				t.Fatalf("squarefreeSquarePart declined")
			}
			if d := S.Mul(S).Mul(Q).Sub(P); !d.IsZero() {
				t.Fatalf("S^2 * Q != P: difference %s", d.String())
			}
			if S.Degree() != tc.degS || Q.Degree() != tc.degQ {
				t.Fatalf("deg S = %d, deg Q = %d, want %d, %d (S = %s, Q = %s)", S.Degree(), Q.Degree(), tc.degS, tc.degQ, S.String(), Q.String())
			}
			if !rationalFuncEqual(S.LeadingCoeff(), NewRationalOne()) {
				t.Fatalf("S is not monic: S = %s", S.String())
			}
			if !rationalFuncEqual(Q.LeadingCoeff(), P.LeadingCoeff()) {
				t.Fatalf("lc(Q) = %s, want lc(P) = %s", Q.LeadingCoeff().String(), P.LeadingCoeff().String())
			}
			coeffs := []*RationalFunc{Q.Const}
			for term := Q.Head; term != nil; term = term.Next {
				coeffs = append(coeffs, term.Coeff)
			}
			for _, co := range coeffs {
				if co != nil && !co.Den.IsConstant() {
					t.Fatalf("parameter denominator leaked into Q: coefficient %s of %s", co.String(), Q.String())
				}
			}
			if tc.wantQ != nil {
				want, werr := PolyMVToPolyOverFieldSafe(tc.wantQ, "x")
				if werr != nil {
					t.Fatal(werr)
				}
				if d := Q.Sub(want); !d.IsZero() {
					t.Fatalf("Q = %s, want %s", Q.String(), want.String())
				}
			}
		})
	}
}

// Integrand-level variations through the square-factor route (sfz4) on radicands with a non-monic layer
// of multiplicity >= 3. Built from Squarefree's layers as returned, the route rendered radicands such as
// sqrt(((x^2+2*x)*a+x+2)/a^16) for sqrt((a*x+1)^5*(x+2)) and sqrt((1/8)*x^2+(7/16)*x+3/16) for
// 1/sqrt((2*x+1)^3*(x+3)), and the reduced integrands were slow: sqrt((a*x+1)^5*(x+2)) took 3 min
// through the route and (1/x+x)/sqrt((x-2)*(a*x+1)^5) 52 s. With monic layers they take 0.6 s and 12 s,
// and every radicand the route renders is division-free (P and Q are in Z[params][x]).
var squareFactorRadicalMonicRouteCases = []string{
	"sqrt((a*x+1)^5*(x+2))",
	"1/sqrt((a*x+1)^3*(x+2))",
	"(x+1)/sqrt(((a-b)*x+a+b)^5*(x+2))",
	"sqrt((a*x^2+b)^2*(x^2+1))",
	"(1/x+x)/sqrt((x-2)*(a*x+1)^3)",
	"(1/x+x)/sqrt((x-2)*(a*x+1)^5)",
	"1/sqrt((2*x+1)^3*(x+3))",
	"(1/x+x)/sqrt((x-2)*(3*x+1)^5)",
}

// End-to-end rows the generic pipeline leaves to the square-factor route. (1/x+x)/sqrt((x-2)*(a*x+1)^5)
// is pinned at the route level only: end to end it still takes over a minute, in the exact certificate and
// the radical transport of the finished answer (radicalTransportCertifiesExactlyWith), not in the split.
var squareFactorRadicalMonicPipelineCases = []string{
	"(1/x+x)/sqrt((x-2)*(a*x+1)^3)",
	"(1/x+x)/sqrt((x-2)*(2*x+1)^3)",
}

// sqrtRadicandsDivisionFree reports whether every sqrt radicand in e is free of division, of negative
// powers and of non-integer number literals, and returns the first offending radicand otherwise.
func sqrtRadicandsDivisionFree(e ast.Expr) (string, bool) {
	var divFree func(ast.Expr) bool
	divFree = func(n ast.Expr) bool {
		switch v := n.(type) {
		case *ast.NumberLiteral:
			return v.Value == nil || v.Value.IsInt()
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryDiv {
				return false
			}
			if v.Op == ast.BinaryPow {
				lit, isLit := v.Right.(*ast.NumberLiteral)
				return isLit && lit.Value != nil && lit.Value.IsInt() && lit.Value.Sign() >= 0 && divFree(v.Left)
			}
			return divFree(v.Left) && divFree(v.Right)
		case *ast.UnaryExpr:
			return divFree(v.Expr)
		case *ast.CallExpr:
			for _, a := range v.Args {
				if !divFree(a) {
					return false
				}
			}
		}
		return true
	}
	bad := ""
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if bad != "" || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && strings.ToLower(v.Callee.Name) == "sqrt" && len(v.Args) == 1 && !divFree(v.Args[0]) {
				bad = formatExpr(v.Args[0])
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(e)
	return bad, bad == ""
}

// squareFactorMonicCheckRouteAnswer checks a route-level answer the way the route accepts it, on the real
// branch: the direct candidate S*sqrt(Q) is branch-local by design (sqrt(S^2 Q) = |S| sqrt(Q)), so the
// both-sign complex sweep does not apply to it. It uses the dense real-sample check (its own sample
// sequence, 40 agreeing samples) and a 101/100 tamper control. The base check verifyAntiderivativeNumeric
// seeds its samples by the string lengths, and on the correct primitive of
// (x+1)/sqrt(((a-b)*x+a+b)^5*(x+2)) one seed reports a disagreement.
func squareFactorMonicCheckRouteAnswer(t *testing.T, integrand string, parsed ast.Expr, answer string) {
	t.Helper()
	params := collectFreeParams(parsed, "x")
	if v := verifyAntiderivativeNumericVerdictDense(integrand, answer, "x", params); v != numericDerivativePass {
		t.Fatalf("primitive for %q = %q: dense numeric derivative verdict %v, want a Pass", integrand, answer, v)
	}
	if verifyAntiderivativeNumericVerdictDense(integrand, "(101/100)*("+answer+")", "x", params) == numericDerivativePass {
		t.Fatalf("primitive for %q: the 101/100 tamper control passed", integrand)
	}
}

// squareFactorMonicCheckPipelineAnswer requires the both-sign complex Match of an end-to-end answer (every
// parameter at both signs, verifyRenderedAnswerNumeric) and that a 101/100 tamper does not match.
func squareFactorMonicCheckPipelineAnswer(t *testing.T, integrand, answer string) {
	t.Helper()
	if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v != renderedMatch {
		t.Fatalf("primitive for %q = %q: both-sign complex numeric verdict %v, want a Match", integrand, answer, v)
	}
	if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+answer+")", "x") == renderedMatch {
		t.Fatalf("primitive for %q: the 101/100 tamper control matched", integrand)
	}
}

func init() {
	for _, integrand := range squareFactorRadicalMonicRouteCases {
		integrand := integrand
		BLRegisterSubprocCase(blPolySubprocKey("square-factor-radical-monic-route", integrand), func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", integrand, errs)
			}
			got, ok := tryIntegrateSquareFactorRadicalReduction(parsed, "x", nil)
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("square-factor route declined %q", integrand)
			}
			squareFactorMonicCheckRouteAnswer(t, integrand, parsed, got)
			gotAST, gerrs := parser.Parse(got)
			if len(gerrs) > 0 || gotAST == nil {
				t.Fatalf("answer %q does not parse: %v", got, gerrs)
			}
			if bad, free := sqrtRadicandsDivisionFree(gotAST); !free {
				t.Fatalf("primitive for %q = %q renders the radicand %q with a division: a Squarefree unit leaked into S or Q", integrand, got, bad)
			}
		})
	}
	for _, integrand := range squareFactorRadicalMonicPipelineCases {
		integrand := integrand
		BLRegisterSubprocCase(blPolySubprocKey("square-factor-radical-monic-pipeline", integrand), func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
			}
			if strings.TrimSpace(got) == "" || strings.Contains(got, "Non-elementary") {
				t.Fatalf("expected an elementary primitive for %q, got %q", integrand, got)
			}
			squareFactorMonicCheckPipelineAnswer(t, integrand, got)
		})
	}
}

func TestSquareFactorRadicalRouteMonicLayers(t *testing.T) {
	for _, integrand := range squareFactorRadicalMonicRouteCases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("square-factor-radical-monic-route", integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}

func TestSquareFactorRadicalPipelineMonicLayers(t *testing.T) {
	for _, integrand := range squareFactorRadicalMonicPipelineCases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("square-factor-radical-monic-pipeline", integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
