package polynomial

// Ferratica-wo3yb: the RUBI 1.1.3.2 row (a+b/x^(3/2))^(2/3) (batch 04, the last undecided
// elementary row) and its family, differential binomials c*x^m*(a+b*x^n)^p in Chebyshev's Case 2 or 3
// (Boyadzhiev, Special Techniques for Solving Integrals, §1.4 pp.12-16), are decided by the
// post-decline symbolic Chebyshev substitution of integrate_symbolic_chebyshev_binomial.go.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

const symbolicChebyshevMethodWo3yb = "symbolic-chebyshev-binomial-after-decline"

// The matcher takes c*x^m*R^p with R = a + b*x^n exactly as written, and nothing that would need a
// monomial moved through a fractional power.
func TestMatchSymbolicChebyshevBinomialGateWo3yb(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		want      bool
		m, n, p   string
		chebCase  int // 0: matched but not Case 2 or 3 (no image)
	}{
		{"(a+b/x^(3/2))^(2/3)", true, "0", "-3/2", "2/3", 3},
		{"x*(a+b/x^3)^(2/3)", true, "1", "-3", "2/3", 3},
		{"x*((a*x^3+b)/x^3)^(2/3)", true, "1", "-3", "2/3", 3},
		{"cbrt(a+b/x^(3/2))^2/sqrt(x)", true, "-1/2", "-3/2", "2/3", 0}, // (m+1)/n + p = 1/3
		{"(a+b/x^(3/2))^(1/3)/sqrt(x)", true, "-1/2", "-3/2", "1/3", 3},
		{"x^2*(a+b/x^(3/2))^(1/3)", true, "2", "-3/2", "1/3", 2},
		{"1/(x^2*(a-b*x^3)^(2/3))", true, "-2", "3", "-2/3", 3},
		{"3*(a+b/x^(3/2))^(2/3)/b", true, "0", "-3/2", "2/3", 3},
		{"(a+b/x^(3/2))^(4/3)", true, "0", "-3/2", "4/3", 0},    // non-elementary (Chebyshev)
		{"(x^2*(a+b*x))^(1/3)", false, "", "", "", 0},           // a monomial inside the fractional power
		{"sqrt(x^3)*sqrt(a+b*x)", false, "", "", "", 0},         // sqrt(x^3) is not x^(3/2) for x < 0
		{"(a+b*x+c*x^2)^(1/2)", false, "", "", "", 0},           // three terms
		{"x*(a+sqrt(b)/x^3)^(2/3)", false, "", "", "", 0},       // a radical coefficient
		{"x*(a+b/x^3)^2", false, "", "", "", 0},                 // p an integer (Case 1)
		{"(a+b/x^3)^(2/3)*(c+d*x)^(1/2)", false, "", "", "", 0}, // two binomials
		{"(a+b*x^2)^(2/3)*sin(x)", false, "", "", "", 0},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			in, ok := matchSymbolicChebyshevBinomial(parsed, "x")
			if ok != tc.want {
				t.Fatalf("matchSymbolicChebyshevBinomial = %v, want %v", ok, tc.want)
			}
			if !ok {
				return
			}
			for _, f := range []struct {
				name string
				got  *big.Rat
				want string
			}{{"m", in.m, tc.m}, {"n", in.n, tc.n}, {"p", in.p, tc.p}} {
				if f.got.RatString() != f.want {
					t.Fatalf("%s = %s, want %s", f.name, f.got.RatString(), f.want)
				}
			}
			_, _, chebCase, ok := symbolicChebyshevImage(in, "x")
			if tc.chebCase == 0 {
				if ok {
					t.Fatalf("symbolicChebyshevImage built Case %d, want a decline", chebCase)
				}
				return
			}
			if !ok || chebCase != tc.chebCase {
				t.Fatalf("symbolicChebyshevImage = (case %d, %v), want case %d", chebCase, ok, tc.chebCase)
			}
		})
	}
}

// The image of the row is 2*u^4/(u^3-b) with u = (a+b/x^(3/2))^(1/3)*x^(1/2) (Case 3, k = 0), and the
// Case-2 image of x^2*(a+b/x^(3/2))^(1/3) (s = -2) is -2*b^2*u^3/(u^3-a)^3 with u = (a+b/x^(3/2))^(1/3).
func TestSymbolicChebyshevImageWo3yb(t *testing.T) {
	for _, tc := range []struct {
		integrand, image, uBack string
	}{
		{"(a+b/x^(3/2))^(2/3)", "(2*x^4)/(x^3 - b)", "(a + b/x^(3/2))^(1/3)*x^(1/2)"},
		{"x^2*(a+b/x^(3/2))^(1/3)", "((-2)*b^2*x^3)/(x^3 - a)^3", "(a + b/x^(3/2))^(1/3)"},
	} {
		parsed, errs := parser.Parse(tc.integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", tc.integrand, errs)
		}
		in, ok := matchSymbolicChebyshevBinomial(parsed, "x")
		if !ok {
			t.Fatalf("%q did not match", tc.integrand)
		}
		image, uBack, _, ok := symbolicChebyshevImage(in, "x")
		if !ok {
			t.Fatalf("%q: no image", tc.integrand)
		}
		if got := formatExpr(image); got != tc.image {
			t.Errorf("%q: image %q, want %q", tc.integrand, got, tc.image)
		}
		if got := formatExpr(uBack); got != tc.uBack {
			t.Errorf("%q: u = %q, want %q", tc.integrand, got, tc.uBack)
		}
	}
}

// The RUBI row and its family through the harness entry point: decided by this hook, matching the
// integrand at complex samples with every parameter at both signs; the answer scaled by 101/100 does
// not (negative control).
func TestSymbolicChebyshevBinomialRubiRowAndFamilyWo3yb(t *testing.T) {
	for _, row := range []string{
		"(a+b/x^(3/2))^(2/3)", // RUBI 1.1.3.2 #2392
		"x*(a+b/x^3)^(2/3)",   // its image under x = y^2, as a request of its own
		"x*((a*x^3+b)/x^3)^(2/3)",
		"x*(a-b/x^3)^(2/3)",
		"(a+b/x^(3/2))^(1/3)/sqrt(x)",
		"(a+b/x^(3/2))^(5/3)",
		"3*(a+b/x^(3/2))^(2/3)/b",
		"(a+b/x^4)^(1/4)",
		"(a+b/x^(5/2))^(2/5)",
		"x^2*(a+b/x^(3/2))^(1/3)", // Case 2
	} {
		row := row
		t.Run(row, func(t *testing.T) {
			out, err := integrateStringOutcome(row, "x", []string{"a", "b"}, AlgebraicLogDisplayExplicit)
			if err != nil || out == nil {
				t.Fatalf("integrateStringOutcome(%q): %v", row, err)
			}
			got := publicIntegrationText(out)
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row, got)
			}
			if c := out.Certificate; c == nil || c.Method != symbolicChebyshevMethodWo3yb {
				t.Fatalf("%q: certificate %+v, want the post-decline symbolic Chebyshev substitution", row, c)
			}
			if out.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("%q: semantics %v, want proved elementary", row, out.Semantics)
			}
			if v := verifyRenderedAnswerNumeric(row, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %.300s", row, v, got)
			}
			if v := verifyRenderedAnswerNumeric(row, "(101/100)*("+got+")", "x"); v == renderedMatch {
				t.Fatalf("%q: the verifier accepted the answer scaled by 101/100", row)
			}
		})
	}
}

// Real-line check: D(answer) equals the integrand at real x of BOTH signs (x^(1/2) and x^(3/2) take
// their principal values from above for x < 0, the project's convention), for parameter values of
// every sign pattern. Root sums are expanded over numerically recovered roots and every value is
// read with the ve7d1 evaluator.
func TestSymbolicChebyshevBinomialRealLineWo3yb(t *testing.T) {
	bindings := []map[string]*big.Rat{
		{"a": big.NewRat(2, 1), "b": big.NewRat(3, 1)},
		{"a": big.NewRat(-2, 1), "b": big.NewRat(3, 1)},
		{"a": big.NewRat(2, 1), "b": big.NewRat(-3, 1)},
		{"a": big.NewRat(-3, 2), "b": big.NewRat(-7, 10)},
	}
	xs := []float64{0.3, 1.1, 2.7, -0.4, -1.3, -3.1}
	for _, row := range []string{
		"(a+b/x^(3/2))^(2/3)",
		"x*(a+b/x^3)^(2/3)",
		"(a+b/x^(3/2))^(1/3)/sqrt(x)",
		"(a+b/x^4)^(1/4)",
		"x^2*(a+b/x^(3/2))^(1/3)",
	} {
		row := row
		t.Run(row, func(t *testing.T) {
			got, err := IntegrateStringWithParams(row, "x", []string{"a", "b"})
			if err != nil || isNonElementaryOutputString(got) {
				t.Fatalf("IntegrateStringWithParams(%q) = %q, %v", row, got, err)
			}
			for _, binding := range bindings {
				if bad := wo3ybRealLineMismatches(t, row, got, binding, xs); len(bad) > 0 {
					t.Fatalf("%q at %v: wrong on the real line:\n  %s\nanswer: %.300s", row, binding, strings.Join(bad, "\n  "), got)
				}
			}
			// Negative control: the evaluator sees the scaled answer as wrong.
			if bad := wo3ybRealLineMismatches(t, row, "(101/100)*("+got+")", bindings[0], xs); len(bad) == 0 {
				t.Fatalf("%q: the real-line check accepted the answer scaled by 101/100", row)
			}
		})
	}
}

// Numeric coefficients: main returns an error for (2+3/x^4)^(1/4) and no answer for
// (2+3/x^(3/2))^(1/3)/sqrt(x); the hook decides both with explicit radicals, right on the real line.
// Since the exact core changes the generator of a radicand with an x-denominator, it integrates the image
// 2*(2+3/y^3)^(1/3) of the second row, so the nested linear-radical route answers it first, verified;
// and the core answers the other rows. The hook replaced those answers while they were unverified; the
// kernel-substitution certificate (Ferratica-l006o) now proves them exactly, so they ship as they
// are, sums of logs with complex coefficients. Either way the answer must be right on the real line.
func TestSymbolicChebyshevBinomialNumericCoefficientsWo3yb(t *testing.T) {
	for _, row := range []string{
		"(2+3/x^4)^(1/4)",
		"(2+3/x^(3/2))^(1/3)/sqrt(x)",
		"(-2+3/x^4)^(1/4)",
		"(3+5/x^4)^(1/4)",
		"(2-7/x^3)^(1/3)",
	} {
		row := row
		t.Run(row, func(t *testing.T) {
			out, err := integrateStringOutcome(row, "x", nil, AlgebraicLogDisplayExplicit)
			if err != nil || out == nil {
				t.Fatalf("integrateStringOutcome(%q): %v", row, err)
			}
			got := publicIntegrationText(out)
			coreProved := func(c *IntegrationCertificate) bool {
				return c.Method == "algebraic" && c.Verified && c.Verification != nil &&
					strings.Contains(c.Verification.Details, "kernel-substitution certificate")
			}
			if c := out.Certificate; c == nil || (c.Method != symbolicChebyshevMethodWo3yb && !coreProved(c) &&
				!(row == "(2+3/x^(3/2))^(1/3)/sqrt(x)" && c.Method == "nested-linear-radical-reparametrization" && c.Verified)) {
				t.Fatalf("%q: certificate %+v (answer %.200s), want the symbolic Chebyshev substitution or a proved core answer", row, c, got)
			}
			if bad := wo3ybRealLineMismatches(t, row, got, nil, []float64{0.3, 1.1, 2.7, -0.4, -1.3, -3.1}); len(bad) > 0 {
				t.Fatalf("%q: wrong on the real line:\n  %s\nanswer: %.300s", row, strings.Join(bad, "\n  "), got)
			}
			if v := verifyRenderedAnswerNumeric(row, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %.300s", row, v, got)
			}
			if v := verifyRenderedAnswerNumeric(row, "(101/100)*("+got+")", "x"); v == renderedMatch {
				t.Fatalf("%q: the verifier accepted the answer scaled by 101/100", row)
			}
		})
	}
}

// Rows that other routes answer keep their answers: the hook runs only after every route declined.
func TestSymbolicChebyshevBinomialLeavesAnsweredRowsWo3yb(t *testing.T) {
	for _, row := range []string{
		"x^4*(a+b/x^3)^(2/3)",       // radical-exact-part-rde
		"(a+b/x^(3/2))^(-1/3)",      // nested linear reparametrization
		"(a+b*x^(3/2))^(2/3)/x",     // nested linear reparametrization
		"x^2*(a+b/x^3)^(1/3)",       // derivative divides
		"1/(a+b*x^(3/2))^(2/3)",     // RUBI 1.1.3.2 #2271
		"1/(x*(a+b*x^(3/2))^(2/3))", // RUBI 1.1.3.2 #2278
	} {
		out, err := integrateStringOutcome(row, "x", []string{"a", "b"}, AlgebraicLogDisplayExplicit)
		if err != nil || out == nil {
			t.Fatalf("integrateStringOutcome(%q): %v", row, err)
		}
		if c := out.Certificate; c != nil && c.Method == symbolicChebyshevMethodWo3yb {
			t.Errorf("%q: answered by the post-decline hook, want the earlier route", row)
		}
	}
}

// wo3ybRealLineMismatches compares D(answer) with the integrand at the real points xs, with the
// parameters bound to binding. A root sum Σ_{z: P(z)=0} c(z)*log(v(z)) is expanded over the roots of
// P recovered numerically (rsRecoverBindingRoots), so the ve7d1 evaluator reads every value with
// the project's real-line semantics (a negative real on a cut is read from above).
func wo3ybRealLineMismatches(t *testing.T, integrand, answer string, binding map[string]*big.Rat, xs []float64) []string {
	t.Helper()
	iAST := wo3ybBind(ve7d1Parse(t, integrand), binding)
	aAST := wo3ybBind(wo3ybExpandRootSums(t, answer, binding), binding)
	var bad []string
	for _, x := range xs {
		z := complex(x, 0)
		want, err := ve7d1Eval(iAST, z)
		if err != nil {
			t.Fatalf("integrand %q at %v: %v", integrand, x, err)
		}
		got, err := ve7d1Derivative(aAST, z)
		if err != nil {
			t.Fatalf("answer at %v: %v\nanswer: %.300s", x, err, answer)
		}
		if cmplx.Abs(got-want) > 1e-5*math.Max(1, cmplx.Abs(want)) {
			bad = append(bad, fmt.Sprintf("x=%v: D(answer)=%v, integrand=%v", x, got, want))
		}
	}
	return bad
}

// wo3ybExpandRootSums parses answer, replacing each root-sum block by the explicit sum of its terms
// over the numerically recovered roots of its defining polynomial.
func wo3ybExpandRootSums(t *testing.T, answer string, binding map[string]*big.Rat) ast.Expr {
	t.Helper()
	if !answerHasRootSum(answer) {
		return ve7d1Parse(t, answer)
	}
	expr, blocks, err := rsBuildEnvExpr(answer)
	if err != nil {
		t.Fatalf("root-sum answer %q: %v", answer, err)
	}
	cb := map[string]complex128{}
	for name, v := range binding {
		f, _ := v.Float64()
		cb[name] = complex(f, 0)
	}
	roots, ok := rsRecoverBindingRoots(blocks, cb, "x")
	if !ok {
		t.Fatalf("root-sum answer %q: roots not recovered at %v", answer, binding)
	}
	var expand func(ast.Expr) ast.Expr
	expand = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, rsRootSumPlaceholder) && len(n.Args) == 1 {
				lit, ok := n.Args[0].(*ast.NumberLiteral)
				if !ok {
					t.Fatalf("root-sum placeholder with a non-literal index")
				}
				idx, _ := lit.Value.Float64()
				blk := blocks[int(idx)]
				var sum ast.Expr
				for _, r := range roots[int(idx)].r64 {
					zLit := ast.NewComplex(big.NewFloat(real(r)), big.NewFloat(imag(r)))
					term := ast.NewMul(substituteSymbolAST(cloneExprAST(blk.coeff), blk.zVar, zLit),
						ast.NewCall("log", substituteSymbolAST(cloneExprAST(blk.arg), blk.zVar, zLit)))
					sum = wo3ybAddTerm(sum, term)
				}
				return sum
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = expand(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: expand(n.Left), Right: expand(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: expand(n.Expr)}
		}
		return e
	}
	return expand(expr)
}

func wo3ybAddTerm(sum, term ast.Expr) ast.Expr {
	if sum == nil {
		return term
	}
	return ast.NewAdd(sum, term)
}

// wo3ybBind replaces each parameter by its rational value.
func wo3ybBind(e ast.Expr, binding map[string]*big.Rat) ast.Expr {
	for name, v := range binding {
		e = substituteSymbolAST(e, name, ast.NewNumberLiteral(new(big.Rat).Set(v)))
	}
	return e
}
