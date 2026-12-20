package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Interval-continuity regression for the explicit-root display of rational antiderivatives
// (Ferratica-t9nj8, review docs/reviews/2026-10-10-bronstein-trager/review.md §R1).
//
// WHY NOT A DERIVATIVE CHECK. The defect was a formula whose derivative is the integrand at every
// point where it is analytic, but which jumps by 2πi·α across a principal-log cut at a real x that
// is not a pole: before the fix, Re(F(2) - F(0)) for (x+2)/(x^3-x^2+1) was -9.26520580180012
// while ∫_0^2 is 4.49568906629150, and for (-1-2x)/(x^4+1) on [-3,3] it was 2.24600320216431
// instead of -2.19687973599406 (70-digit mpmath, review §R1). Pointwise residuals were zero. So
// this test evaluates the PRINTED formula on a fine grid of each pole-free interval and asserts
//
//   - no jump: |Re F(x_{i+1}) - Re F(x_i)| <= 1.5·h·max|f| + slack (a Lipschitz bound), and
//     Im F locally constant (it may carry iπα per real residue α with x < β);
//   - Re(F(b) - F(a)) equals an independent Gauss-Legendre quadrature of f to 1e-8;
//   - F' = f at a few interior points (the branch-blind local check, kept as a sanity check).
//
// Every constant subexpression of the formula is folded with the 256-bit evaluator of the
// rendered-answer verifier, and the result is evaluated by complex AD (cdEval), under the
// repository's root convention: principal sqrt/log/powers and principal cbrt, of constants too
// (Ferratica-2je1n: the emitter prints the real cube root Cardano's u + v requires as
// -cbrt(-r) when r < 0, so the answer is checked exactly as printed).

type t9nj8Case struct {
	integrand string
	intervals [][2]float64
	// wantArctan: the display must be the real LogToReal form (contains arctan, no Σ). Only roots
	// with a real-radical split (Cardano with one real root, binomial cubics) get it; Ferrari
	// quartics keep the monic complex form, which the interval checks cover just the same.
	wantArctan bool
	// allowSigma: the implicit RootSum form is an acceptable (continuous) rendering.
	allowSigma bool
}

func t9nj8PrepAnswer(t *testing.T, answer string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(answer)
	if len(errs) > 0 || e == nil {
		t.Fatalf("answer does not parse: %v\n%s", errs, answer)
	}
	return t9nj8FoldConstants(t, rsCubeRootsAsPowers(e), "x")
}

// t9nj8FoldConstants replaces every subtree free of the variable by its value, computed at 256 bits
// (rsBigEnv: exact algebraic operations, principal branches), so that the grid evaluation below is
// cheap and does not re-derive the Cardano/Ferrari constants in float64 at every point.
func t9nj8FoldConstants(t *testing.T, e ast.Expr, variable string) ast.Expr {
	t.Helper()
	syms := map[string]bool{}
	collectSymbolNames(e, syms)
	if !syms[variable] {
		if _, isNum := e.(*ast.NumberLiteral); isNum {
			return e
		}
		env, ok := newRsBigEnv(nil)
		if !ok {
			t.Fatalf("constant folding: environment")
		}
		d, ok := env.evalTop(e)
		if !ok {
			t.Fatalf("constant folding: %s does not evaluate", formatExpr(e))
		}
		v, ok := d.v.c128()
		if !ok {
			t.Fatalf("constant folding: %s is not finite", formatExpr(e))
		}
		return &ast.ComplexLiteral{Real: big.NewFloat(real(v)), Imag: big.NewFloat(imag(v))}
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: t9nj8FoldConstants(t, n.Left, variable), Right: t9nj8FoldConstants(t, n.Right, variable)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: t9nj8FoldConstants(t, n.Expr, variable)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = t9nj8FoldConstants(t, a, variable)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// t9nj8EvalAt returns F(x) and F'(x) (forward-mode complex AD, principal branches).
func t9nj8EvalAt(e ast.Expr, variable string, x float64) (complex128, complex128, bool) {
	d, err := cdEval(e, variable, map[string]complex128{variable: complex(x, 0)})
	if err != nil {
		return 0, 0, false
	}
	return d.v, d.d, true
}

func t9nj8Integrand(t *testing.T, integrand string) func(float64) float64 {
	t.Helper()
	e, errs := parser.Parse(integrand)
	if len(errs) > 0 || e == nil {
		t.Fatalf("integrand does not parse: %v", errs)
	}
	return func(x float64) float64 {
		v, err := cdEval(e, "x", map[string]complex128{"x": complex(x, 0)})
		if err != nil {
			return math.NaN()
		}
		return real(v.v)
	}
}

// t9nj8Quadrature is composite 8-point Gauss-Legendre on n panels.
func t9nj8Quadrature(f func(float64) float64, a, b float64, n int) float64 {
	nodes := []float64{0.1834346424956498, 0.5255324099163290, 0.7966664774136267, 0.9602898564975363}
	weights := []float64{0.3626837833783620, 0.3137066458778873, 0.2223810344533745, 0.1012285362903763}
	h := (b - a) / float64(n)
	sum := 0.0
	for k := 0; k < n; k++ {
		mid, half := a+(float64(k)+0.5)*h, h/2
		for i, xi := range nodes {
			sum += weights[i] * half * (f(mid-half*xi) + f(mid+half*xi))
		}
	}
	return sum
}

// t9nj8CheckInterval runs the continuity, quadrature and derivative checks on [a, b].
func t9nj8CheckInterval(t *testing.T, label string, ans ast.Expr, f func(float64) float64, a, b float64) {
	t.Helper()
	const n = 3000
	h := (b - a) / n
	maxF := 0.0
	for i := 0; i <= 4*n; i++ {
		v := math.Abs(f(a + (b-a)*float64(i)/float64(4*n)))
		if math.IsNaN(v) || math.IsInf(v, 0) {
			t.Fatalf("%s: [%g,%g] contains a pole of the integrand (test setup error)", label, a, b)
		}
		if v > maxF {
			maxF = v
		}
	}
	prev, _, ok := t9nj8EvalAt(ans, "x", a)
	if !ok {
		t.Fatalf("%s: answer does not evaluate at x=%g", label, a)
	}
	first := prev
	for i := 1; i <= n; i++ {
		x := a + h*float64(i)
		cur, _, ok := t9nj8EvalAt(ans, "x", x)
		if !ok {
			t.Fatalf("%s: answer does not evaluate at x=%g", label, x)
		}
		if dr := math.Abs(real(cur) - real(prev)); dr > 1.5*h*maxF+1e-9 {
			t.Fatalf("%s: Re F jumps by %.6g between x=%.6f and x=%.6f (Lipschitz bound %.3g)", label, dr, x-h, x, 1.5*h*maxF)
		}
		if di := math.Abs(imag(cur) - imag(prev)); di > 1e-6 {
			t.Fatalf("%s: Im F jumps by %.6g between x=%.6f and x=%.6f", label, di, x-h, x)
		}
		prev = cur
	}
	got := real(prev - first)
	want := t9nj8Quadrature(f, a, b, 400)
	if math.Abs(got-want) > 1e-8*(1+math.Abs(want)) {
		t.Fatalf("%s: Re(F(%g)-F(%g)) = %.15g, quadrature %.15g (diff %.3g)", label, b, a, got, want, got-want)
	}
	for _, s := range []float64{0.17, 0.5, 0.83} {
		x := a + s*(b-a)
		_, d, ok := t9nj8EvalAt(ans, "x", x)
		if !ok {
			t.Fatalf("%s: derivative does not evaluate at x=%g", label, x)
		}
		fx := f(x)
		if cmplx.Abs(d-complex(fx, 0)) > 1e-8*(1+math.Abs(fx)) {
			t.Fatalf("%s: F'(%g) = %v, f = %g", label, x, d, fx)
		}
	}
}

func t9nj8Run(t *testing.T, cases []t9nj8Case) {
	t.Helper()
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			ans, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if strings.Contains(ans, "Σ") || strings.Contains(ans, "RootSum") {
				if !tc.allowSigma {
					t.Fatalf("expected an explicit rendering, got the implicit form: %s", ans)
				}
				return
			}
			if IsNoElementaryAnswerOutput(ans) || strings.Contains(ans, "Undecided") {
				t.Fatalf("expected an elementary answer, got %s", ans)
			}
			if tc.wantArctan && !strings.Contains(ans, "arctan") {
				t.Fatalf("expected the real LogToReal form (log + arctan), got %s", ans)
			}
			e := t9nj8PrepAnswer(t, ans)
			f := t9nj8Integrand(t, tc.integrand)
			for _, iv := range tc.intervals {
				t9nj8CheckInterval(t, tc.integrand, e, f, iv[0], iv[1])
			}
		})
	}
}

// The five inputs of review §R1.
func TestExplicitRootDisplayContinuity_ReviewR1Cases(t *testing.T) {
	t9nj8Run(t, []t9nj8Case{
		// Only real pole -0.7549; old display: Re(F(2)-F(0)) = -9.2652 vs 4.4957.
		{integrand: "(x+2)/(x^3-x^2+1)", intervals: [][2]float64{{0, 2}, {-3, -1}}, wantArctan: true},
		// No real pole; old display: 2.2460 vs -2.1969 on [-3,3].
		{integrand: "(-1-2*x)/(x^4+1)", intervals: [][2]float64{{-3, 3}}},
		{integrand: "1/(x^4+x+1)", intervals: [][2]float64{{-3, 3}}},
		// x^5+x+1 = (x^2+x+1)(x^3-x^2+1): real pole -0.7549 only.
		{integrand: "1/(x^5+x+1)", intervals: [][2]float64{{-0.5, 3}, {-3, -1}}, wantArctan: true},
		{integrand: "1/(2*x^4+3*x+5)", intervals: [][2]float64{{-3, 3}}},
	})
}

// Variations: other irreducible cubics (one and three real roots), quartics with 0/2/4 real
// roots, scaled denominators, numerators of several degrees, an irreducible quintic.
func TestExplicitRootDisplayContinuity_Variations(t *testing.T) {
	t9nj8Run(t, []t9nj8Case{
		// Cubics with one real root (Cardano Δ > 0, real-radical a + ib split).
		{integrand: "1/(x^3+x+1)", intervals: [][2]float64{{-0.6, 3}, {-3, -0.8}}, wantArctan: true},
		{integrand: "x^2/(x^3+x+1)", intervals: [][2]float64{{-0.6, 3}}, wantArctan: true},
		{integrand: "(x^2+3)/(x^3-2*x+5)", intervals: [][2]float64{{-2, 3}}, wantArctan: true},
		{integrand: "1/(3*x^3+2*x+7)", intervals: [][2]float64{{-1, 3}, {-4, -1.4}}, wantArctan: true},
		// Binomial cubic (already monic arguments; now in real form).
		{integrand: "x/(x^3+2)", intervals: [][2]float64{{-1.2, 3}}, wantArctan: true},
		// Cubic with three real roots (casus irreducibilis): real residues, log form only.
		{integrand: "1/(x^3-3*x+1)", intervals: [][2]float64{{-1.8, 0.3}, {0.4, 1.5}, {1.6, 4}}},
		{integrand: "(x+1)/(x^3-3*x+1)", intervals: [][2]float64{{0.4, 1.5}}},
		// Quartics with 0 real roots (Ferrari: no real-radical split, monic complex form).
		{integrand: "(x^3+2)/(x^4+x+1)", intervals: [][2]float64{{-3, 3}}},
		{integrand: "(2*x^2-x+5)/(2*x^4+3*x+5)", intervals: [][2]float64{{-3, 3}}},
		{integrand: "1/(x^4+x^2+x+1)", intervals: [][2]float64{{-3, 3}}},
		// Quartic with 2 real roots (-0.7245, 1.2207).
		{integrand: "1/(x^4-x-1)", intervals: [][2]float64{{-0.7, 1.2}, {1.3, 3}, {-3, -0.75}}},
		// Quartic with 4 real roots.
		{integrand: "1/(x^4-4*x^2+x+1)", intervals: [][2]float64{{1.05, 1.45}, {-1.4, -0.6}}, allowSigma: true},
		// Irreducible quintic: no radical roots, implicit form is expected and continuous.
		{integrand: "1/(x^5-x+1)", allowSigma: true},
	})
}

// Regression guards for renderings that were already continuous and must stay correct.
func TestExplicitRootDisplayContinuity_Guards(t *testing.T) {
	t9nj8Run(t, []t9nj8Case{
		{integrand: "1/(x^2+x+1)", intervals: [][2]float64{{-3, 3}}},
		{integrand: "(2*x+3)/(x^2+2*x+5)", intervals: [][2]float64{{-4, 4}}},
		{integrand: "1/(x^3-x)", intervals: [][2]float64{{0.2, 0.8}, {1.2, 3}}},
		{integrand: "1/(x^4+1)", intervals: [][2]float64{{-3, 3}}},
		{integrand: "1/(x^4-2)", intervals: [][2]float64{{-1, 1}}},
	})
}

// The real/imaginary split of Cardano roots must match the roots under the repository's
// real-cube-root convention, and conjugate pairing must identify (r1, r2) for Δ > 0.
func TestExplicitRootRealImagParts_CardanoAndBinomial(t *testing.T) {
	for _, p := range []string{"z^3 - z^2 + 1", "z^3 + z + 1", "3*z^3 + 2*z + 7", "z^3 + 2", "z^3 - 5"} {
		poly := t9nj8ParseZPoly(t, p)
		res := BuildExactRootExpressions(poly)
		if !res.Supported || len(res.Roots) != 3 {
			t.Fatalf("%s: roots unsupported", p)
		}
		for _, r := range res.Roots {
			if r.RealPart == "" || r.ImagPart == "" {
				t.Fatalf("%s: missing real/imag parts for %s", p, r.Branch)
			}
			v, ok := erEvalConstantExpr(r.Expr)
			a, okA := erEvalConstantExpr(r.RealPart)
			b, okB := erEvalConstantExpr(r.ImagPart)
			if !ok || !okA || !okB {
				t.Fatalf("%s: %s does not evaluate", p, r.Branch)
			}
			if cmplx.Abs(complex(real(a), real(b))-v) > 1e-12*(1+cmplx.Abs(v)) || math.Abs(imag(a))+math.Abs(imag(b)) > 1e-12 {
				t.Fatalf("%s: %s: parts (%v, %v) do not match the root %v", p, r.Branch, a, b, v)
			}
		}
	}
	// Three real roots: no real-radical split is claimed.
	if res := BuildExactRootExpressions(t9nj8ParseZPoly(t, "z^3 - 3*z + 1")); res.Roots[1].RealPart != "" {
		t.Fatalf("casus irreducibilis must not claim real-radical parts")
	}
}

func t9nj8ParseZPoly(t *testing.T, s string) *PolyOverField {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", s, errs)
	}
	rat, ok := astRatPoly(e, "z")
	if !ok {
		t.Fatalf("not a rational polynomial in z: %s", s)
	}
	return ratCoeffsToPolyOverField(rat, "z")
}

// An Euler-substituted image: the radical route integrates a rational function of
// u = sqrt(x^2+x) - x through this formatter and the radical-branch transport rewrites the answer in
// the integrand's radical sqrt(x/(x+1)). The real form's sqrt(-1) once made that transport decline
// (Kummer-dependent with the Ferrari constant sqrt(-1/256)), so the answer became Undecided
// (TestRadicalBranchTransportFamily). The answer must stay elementary and continuous on both real
// components of the domain.
func TestExplicitRootDisplayContinuity_EulerImage(t *testing.T) {
	t9nj8Run(t, []t9nj8Case{
		{integrand: "sqrt(x/(x+1))/(x^2+1)", intervals: [][2]float64{{0.1, 3}, {-4, -1.2}}},
	})
}
