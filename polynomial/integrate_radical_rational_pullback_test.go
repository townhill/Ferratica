package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
	"time"
)

var radicalPullbackReported = []string{
	"(2-(1+k)*x)/(((1-x)*x*(1-k*x))^(1/3)*(1-(1+k)*x))",
	"(1-k*x)/((1+(-2+k)*x)*((1-x)*x*(1-k*x))^(2/3))",
	"sqrt(1+p*x^2+x^4)/(1-x^4)",
	"sqrt(1+p*x^2-x^4)/(1+x^4)",
	"(a+b*x)/((2-x^2)*(-1+x^2)^(1/4))",
}

// replaceOmegaCallsExact rewrites every omega(n,k) call -- the exact n-th root of
// unity of branch k, as rendered by buildBinomialRoots for degree>=5 -- to a literal
// complex constant, so cdEval (which only understands single-argument calls) can
// evaluate an answer whose root sum reduced to an explicit binomial equation instead
// of a generic Σ block (e.g. the numeric-coefficient higher-root-index cases). This
// does not change what the answer MEANS: omega(n,k) = exp(2*pi*i*k/n) is exact and
// independent of every differentiation variable, so its derivative is always zero.
func replaceOmegaCallsExact(e ast.Expr) ast.Expr {
	switch v := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: v.Op, Left: replaceOmegaCallsExact(v.Left), Right: replaceOmegaCallsExact(v.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: v.Op, Expr: replaceOmegaCallsExact(v.Expr)}
	case *ast.CallExpr:
		if v.Callee != nil && strings.ToLower(v.Callee.Name) == "omega" && len(v.Args) == 2 {
			if nLit, ok := v.Args[0].(*ast.NumberLiteral); ok && nLit.Value != nil && nLit.Value.IsInt() {
				if kLit, ok := v.Args[1].(*ast.NumberLiteral); ok && kLit.Value != nil && kLit.Value.IsInt() {
					order := nLit.Value.Num().Int64()
					branch := kLit.Value.Num().Int64()
					if order > 0 {
						angle := 2 * math.Pi * float64(branch) / float64(order)
						return ast.NewComplex(big.NewFloat(math.Cos(angle)), big.NewFloat(math.Sin(angle)))
					}
				}
			}
		}
		args := make([]ast.Expr, len(v.Args))
		for i, a := range v.Args {
			args[i] = replaceOmegaCallsExact(a)
		}
		return &ast.CallExpr{Callee: v.Callee, Args: args}
	default:
		return e
	}
}

// Differentiate the printed answer independently, including every complex
// residue orbit and any coefficient outside the root-sum block.
func assertRadicalPullbackDerivative(t *testing.T, input, answer string, params map[string]float64) {
	t.Helper()
	rest, blocks, err := extractNumericRootSums(answer)
	if err != nil {
		t.Fatal(err)
	}
	roots := make([][]complex128, len(blocks))
	cs := make([][]complex128, len(blocks))
	for i, b := range blocks {
		var ok bool
		roots[i], cs[i], ok = rootSumOrbitComplex(b, params)
		if !ok {
			t.Fatalf("cannot evaluate orbit: %s", answer)
		}
		rest = strings.Replace(rest, "%s", fmt.Sprintf("pullbackblock%d", i), 1)
	}
	out, errs := parser.Parse(rest)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	out = replaceOmegaCallsExact(out)
	in, errs := parser.Parse(input)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	for _, x := range []complex128{0.23 + 0.17i, -0.7 + 0.31i, 1.4 - 0.24i, -1.8 - 0.37i, 0.61 - 0.13i} {
		env := map[string]complex128{"x": x}
		for k, v := range params {
			env[k] = complex(v, 0)
		}
		for i := range blocks {
			env[fmt.Sprintf("pullbackblock%d", i)] = 0
		}
		plain, err := cdEval(out, "x", env)
		if err != nil {
			t.Fatal(err)
		}
		got := plain.d
		for i, b := range blocks {
			weight, err := cdEval(out, fmt.Sprintf("pullbackblock%d", i), env)
			if err != nil {
				t.Fatal(err)
			}
			for j, z := range roots[i] {
				env[b.zVar] = z
				v, err := cdEval(b.arg, "x", env)
				if err != nil {
					t.Fatal(err)
				}
				got += weight.d * cs[i][j] * v.d / v.v
			}
		}
		want, err := cdEval(in, "x", env)
		if err != nil {
			t.Fatal(err)
		}
		if cmplx.Abs(got-want.v) > 2e-8*(1+cmplx.Abs(want.v)) {
			t.Fatalf("x=%v params=%v: got %v want %v; %s", x, params, got, want.v, answer)
		}
	}
}
func TestRadicalRationalPullbackReported(t *testing.T) {
	for _, s := range radicalPullbackReported {
		t.Run(s, func(t *testing.T) {
			e, errs := parser.Parse(s)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			direct, ok := tryIntegrateRadicalRationalPullback(e, "x")
			if !ok {
				t.Fatal("declined")
			}
			answer, err := IntegrateString(s, "x", NoOpTracer{})
			if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("%s: %v", answer, err)
			}
			for _, params := range []map[string]float64{{"k": 2, "p": 1, "a": 3, "b": 2}, {"k": -2, "p": 3, "a": -1, "b": 4}, {"k": 0.5, "p": -3, "a": 2, "b": -3}} {
				assertRadicalPullbackDerivative(t, s, direct, params)
				assertRadicalPullbackDerivative(t, s, answer, params)
			}
		})
	}
}
func TestRadicalRationalPullbackFamilies(t *testing.T) {
	for _, s := range radicalPullbackReported {
		for _, replacement := range []string{"(2*x+1)", "(x-2)"} {
			input := "-3*(" + replaceFreshStandaloneIdentifier(s, "x", replacement) + ")"
			t.Run(input, func(t *testing.T) {
				e, errs := parser.Parse(input)
				if len(errs) > 0 {
					t.Fatal(errs)
				}
				answer, ok := tryIntegrateRadicalRationalPullback(e, "x")
				if !ok {
					t.Fatal("declined")
				}
				assertRadicalPullbackDerivative(t, input, answer, map[string]float64{"k": 3, "p": 5, "a": 2, "b": 7})
			})
		}
	}
}
func TestRadicalRationalPullbackDeclines(t *testing.T) {
	for _, s := range []string{
		"1/sqrt(1+x^4)", "1/((x*(1-x)*(1-k*x))^(1/3))", "(a+b*x)/((3-x^2)*(x^2-1)^(1/4))", "sin(x)", "1/(1+x^2)",
		// Chebyshev-nonelementary shapes that only became reachable once the
		// q<=4 / deg(g)<=4 caps were removed; the route must still decline
		// them via the proportionality test rather than by a size cap.
		"1/(1+x^5)^(2/5)", "x/(1+x^6)^(1/6)", "1/sqrt(1+x^5)",
	} {
		e, errs := parser.Parse(s)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		if a, ok := tryIntegrateRadicalRationalPullback(e, "x"); ok {
			t.Fatalf("unexpected descent: %s -> %s", s, a)
		}
	}
}

func TestRadicalRationalPullbackSpecializations(t *testing.T) {
	for i, input := range radicalPullbackReported {
		values := []string{"-2", "0", "1", "2"}
		param := "k"
		if i >= 2 {
			param = "p"
		}
		if i == 4 {
			param = "a"
		}
		for _, v := range values {
			s := replaceFreshStandaloneIdentifier(input, param, "("+v+")")
			t.Run(s, func(t *testing.T) {
				e, errs := parser.Parse(s)
				if len(errs) > 0 {
					t.Fatal(errs)
				}
				answer, ok := tryIntegrateRadicalRationalPullback(e, "x")
				if !ok {
					t.Fatal("declined")
				}
				assertRadicalPullbackDerivative(t, s, answer, map[string]float64{"b": 3})
			})
		}
	}
}

// radicalPullbackIntegrateBounded runs IntegrateString under a hard wall-clock bound so a
// hang in the exact core -- which the q<=4 / deg(g)<=4 caps used to route around this
// descent to reach (Ferratica-4ynj) -- fails the test instead of blocking it.
func radicalPullbackIntegrateBounded(t *testing.T, expr, variable string) (string, error) {
	t.Helper()
	type result struct {
		value string
		err   error
	}
	ch := make(chan result, 1)
	go func() {
		v, err := IntegrateString(expr, variable, NoOpTracer{})
		ch <- result{value: v, err: err}
	}()
	select {
	case r := <-ch:
		return r.value, r.err
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatalf("%s: hung (>60s)", expr)
		return "", nil
	}
}

// TestRadicalRationalPullbackHigherRootIndex pins Ferratica-4ynj: with the q<=4
// and deg(g)<=4 caps removed from tryIntegrateRadicalRationalPullback, root index n and
// radicand degree gd=n both now reach n=5,6,7. The descent proof (radicalPullbackCompose,
// remainder proportionality modulo h^n-z*g over K(z)) never depended on either bound, and
// by the substitution u=x/(a+b*x^n)^(1/n) both shapes below are elementary for every
// n>=2 (see the route's package doc comment for the derivation).
func TestRadicalRationalPullbackHigherRootIndex(t *testing.T) {
	// ad-bc must stay well away from 0: at ad=bc, c+d*x^n becomes proportional
	// to a+b*x^n and the integrand degenerates, and float64 root-sum
	// evaluation loses precision near that locus (Ferratica-kiet).
	// The previous sets had ad-bc = -0.11 and 0.07; these have ad-bc = -0.49,
	// -4.53, -1.75, and still include negative a, b, c and d.
	pullbackParams := []map[string]float64{
		{"a": 2.3, "b": 1.7, "c": 1.1, "d": 0.6},    // ad-bc = -0.49
		{"a": -1.3, "b": 2.9, "c": 0.8, "d": 1.7},   // ad-bc = -4.53
		{"a": 0.7, "b": -0.4, "c": -2.1, "d": -1.3}, // ad-bc = -1.75
	}
	for _, n := range []int{5, 6, 7} {
		np1 := fmt.Sprintf("(%d/%d)", n+1, n)
		// Every case must succeed. The symbolic exponent-(n+1)/n shape at n=6,7 used to be
		// tolerated as a decline: the rational integrator's square-free factorization hit the
		// subresultant coefficient-work budget over Q(a,b,c,d) (Ferratica-52vd), fixed
		// by the specialization coprimality certificate and Brown's modular gcd.
		cases := []struct {
			name     string
			symbolic string
			numeric  string
		}{
			{
				name:     fmt.Sprintf("n=%d/exponent-1", n),
				symbolic: fmt.Sprintf("1/((a+b*x^%d)^(1/%d)*(c+d*x^%d))", n, n, n),
				numeric:  fmt.Sprintf("1/((2+3*x^%d)^(1/%d)*(5+7*x^%d))", n, n, n),
			},
			{
				name:     fmt.Sprintf("n=%d/exponent-(n+1)", n),
				symbolic: fmt.Sprintf("1/((a+b*x^%d)^%s*(c+d*x^%d))", n, np1, n),
				numeric:  fmt.Sprintf("1/((2+3*x^%d)^%s*(5+7*x^%d))", n, np1, n),
			},
		}
		for _, c := range cases {
			t.Run(c.name+"/symbolic", func(t *testing.T) {
				e, errs := parser.Parse(c.symbolic)
				if len(errs) > 0 {
					t.Fatal(errs)
				}
				// The route must answer and its answer must verify; so must
				// the full orchestrator entry point.
				direct, ok := tryIntegrateRadicalRationalPullback(e, "x")
				if !ok {
					t.Fatal("declined")
				}
				for _, params := range pullbackParams {
					assertRadicalPullbackDerivative(t, c.symbolic, direct, params)
				}
				answer, err := radicalPullbackIntegrateBounded(t, c.symbolic, "x")
				if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
					t.Fatalf("%s: answer=%q err=%v", c.symbolic, answer, err)
				}
				for _, params := range pullbackParams {
					assertRadicalPullbackDerivative(t, c.symbolic, answer, params)
				}
			})
			t.Run(c.name+"/numeric", func(t *testing.T) {
				e, errs := parser.Parse(c.numeric)
				if len(errs) > 0 {
					t.Fatal(errs)
				}
				direct, ok := tryIntegrateRadicalRationalPullback(e, "x")
				if !ok {
					t.Fatal("declined")
				}
				answer, err := radicalPullbackIntegrateBounded(t, c.numeric, "x")
				if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
					t.Fatalf("%s: answer=%q err=%v", c.numeric, answer, err)
				}
				params := map[string]float64{}
				assertRadicalPullbackDerivative(t, c.numeric, direct, params)
				assertRadicalPullbackDerivative(t, c.numeric, answer, params)
			})
		}
	}
}

// TestRadicalPullbackParametricSquarefree pins Ferratica-52vd: over Q(a,b,c,d) the
// rational integrator's square-free factorization used to exceed the subresultant
// coefficient-work budget at degree 10, so the pullback descent of x^n/((a+b*x^n)^(1/n)*(c+d*x^n))
// declined although the integral is elementary: with u = x/(a+b*x^n)^(1/n) it is
// (1/d)*int du/(1-b*u^n) - (c/d)*int du/(c+(a*d-b*c)*u^n). The specialization coprimality
// certificate (MCA Cor 6.20 + Lemma 6.25) and Brown's modular gcd (Brown 1971 Algorithm M/P)
// now decide both the rational integral and every sibling; each answer is differentiated by
// complex AD at parameter sets that include negative a, b, c, d.
func TestRadicalPullbackParametricSquarefree(t *testing.T) {
	params := []map[string]float64{
		{"a": 2.3, "b": 1.7, "c": 1.1, "d": 0.6},
		{"a": -1.3, "b": 2.9, "c": 0.8, "d": 1.7},
		{"a": 0.7, "b": -0.4, "c": -2.1, "d": -1.3},
	}
	rational := "a*x^5/((1-b*x^5)*(c+(a*d-b*c)*x^5))"
	t.Run(rational, func(t *testing.T) {
		answer, err := radicalPullbackIntegrateBounded(t, rational, "x")
		if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
			t.Fatalf("answer=%q err=%v", answer, err)
		}
		for _, p := range params {
			assertRadicalPullbackDerivative(t, rational, answer, p)
		}
	})
	for _, n := range []int{3, 4, 5, 6} {
		expr := fmt.Sprintf("x^%d/((a+b*x^%d)^(1/%d)*(c+d*x^%d))", n, n, n, n)
		t.Run(expr, func(t *testing.T) {
			e, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			direct, ok := tryIntegrateRadicalRationalPullback(e, "x")
			if !ok {
				t.Fatal("pullback descent declined")
			}
			for _, p := range params {
				assertRadicalPullbackDerivative(t, expr, direct, p)
			}
			answer, err := radicalPullbackIntegrateBounded(t, expr, "x")
			if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("answer=%q err=%v", answer, err)
			}
			for _, p := range params {
				assertRadicalPullbackDerivative(t, expr, answer, p)
			}
		})
	}
}
