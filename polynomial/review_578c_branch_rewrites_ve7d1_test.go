package polynomial

// Branch (principal-value) rewrites that were folded unconditionally:
//
//   - Ferratica-ve7d1: log(exp(u)) -> u needs Im u in (-pi, pi]; the guard accepted every
//     call whose arguments passed, so log(exp(4*sqrt(-1))) (value (4-2*pi)*i) folded to 4*sqrt(-1),
//     and the verifier, which applies the same fold to both sides, certified it.
//   - Ferratica-jr29g: sqrt(1/z) -> 1/sqrt(z) and sqrt(cot u) -> 1/sqrt(tan u) are wrong
//     exactly when z (resp. tan u) is a negative real (Corless-Jeffrey, The Unwinding Number,
//     p.32, Aslaksen test 3: sqrt(1/z) = exp(pi*i*K(-ln z))/sqrt(z)). The integrator ships the
//     rewritten integrand's answer, so int sqrt(cot(x)) was wrong for tan(x) < 0.
//
// Semantics (decided by the project): variables and parameters are REAL, functions take their
// principal complex values, the value on the cut of sqrt is the one from above (sqrt(-1) = i).

import (
	"fmt"
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// ve7d1Snap turns a zero imaginary part of either sign into +0, so that a negative real is read
// from the upper side of the cut (cmplx.Sqrt(complex(-2, -0.0)) is -i*sqrt(2), the lower side).
func ve7d1Snap(z complex128) complex128 {
	if imag(z) == 0 {
		return complex(real(z), 0)
	}
	return z
}

// ve7d1Eval evaluates e at x with principal branches. Every intermediate value is snapped, so
// real-line evaluation follows the project's semantics (sqrt of a negative real is +i*sqrt).
func ve7d1Eval(e ast.Expr, x complex128) (complex128, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return complex(f, 0), nil
	case *ast.ComplexLiteral:
		re, _ := n.Real.Float64()
		im, _ := n.Imag.Float64()
		return complex(re, im), nil
	case *ast.Symbol:
		switch strings.ToLower(n.Name) {
		case "x":
			return x, nil
		case "pi":
			return complex(math.Pi, 0), nil
		case "e":
			return complex(math.E, 0), nil
		case "i":
			return complex(0, 1), nil
		}
		return 0, fmt.Errorf("unbound symbol %s", n.Name)
	case *ast.UnaryExpr:
		v, err := ve7d1Eval(n.Expr, x)
		if err != nil {
			return 0, err
		}
		if n.Op == ast.UnaryMinus {
			return ve7d1Snap(-v), nil
		}
		return v, nil
	case *ast.BinaryExpr:
		l, err := ve7d1Eval(n.Left, x)
		if err != nil {
			return 0, err
		}
		r, err := ve7d1Eval(n.Right, x)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return ve7d1Snap(l + r), nil
		case ast.BinarySub:
			return ve7d1Snap(l - r), nil
		case ast.BinaryMul:
			return ve7d1Snap(l * r), nil
		case ast.BinaryDiv:
			if r == 0 {
				return 0, fmt.Errorf("division by zero")
			}
			return ve7d1Snap(l / r), nil
		case ast.BinaryPow:
			if imag(r) == 0 && real(r) == math.Trunc(real(r)) && math.Abs(real(r)) <= 64 {
				k := int(real(r))
				out := complex(1, 0)
				base := l
				if k < 0 {
					base = ve7d1Snap(1 / l)
					k = -k
				}
				for i := 0; i < k; i++ {
					out = ve7d1Snap(out * base)
				}
				return out, nil
			}
			return ve7d1Snap(cmplx.Pow(l, r)), nil
		}
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 2 && strings.EqualFold(n.Callee.Name, "nthroot") {
			// nthroot(k, u) is the principal power u^(1/k) = exp(Log u / k).
			k, err := ve7d1Eval(n.Args[0], x)
			if err != nil {
				return 0, err
			}
			u, err := ve7d1Eval(n.Args[1], x)
			if err != nil {
				return 0, err
			}
			if k == 0 {
				return 0, fmt.Errorf("nthroot of order 0")
			}
			if u == 0 {
				return 0, nil
			}
			return ve7d1Snap(cmplx.Exp(cmplx.Log(u) / k)), nil
		}
		if n.Callee == nil || len(n.Args) != 1 {
			return 0, fmt.Errorf("unsupported call %v", n.Callee)
		}
		v, err := ve7d1Eval(n.Args[0], x)
		if err != nil {
			return 0, err
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			return ve7d1Snap(cmplx.Sqrt(v)), nil
		case "log", "ln":
			if v == 0 {
				return 0, fmt.Errorf("log(0)")
			}
			return ve7d1Snap(cmplx.Log(v)), nil
		case "exp":
			return ve7d1Snap(cmplx.Exp(v)), nil
		case "sin":
			return ve7d1Snap(cmplx.Sin(v)), nil
		case "cos":
			return ve7d1Snap(cmplx.Cos(v)), nil
		case "tan":
			return ve7d1Snap(cmplx.Tan(v)), nil
		case "cot":
			t := ve7d1Snap(cmplx.Tan(v))
			if t == 0 {
				return 0, fmt.Errorf("cot at a pole")
			}
			return ve7d1Snap(1 / t), nil
		case "sec":
			return ve7d1Snap(1 / ve7d1Snap(cmplx.Cos(v))), nil
		case "csc":
			return ve7d1Snap(1 / ve7d1Snap(cmplx.Sin(v))), nil
		case "atan", "arctan":
			return ve7d1Snap(cmplx.Atan(v)), nil
		case "asin", "arcsin":
			return ve7d1Snap(cmplx.Asin(v)), nil
		case "cbrt":
			// The principal cube root is z^(1/3) = exp(Log z / 3), the repo's convention
			// (cdPowConst): cbrt(-8) = 1 + i*sqrt(3), not -2.
			if v == 0 {
				return 0, nil
			}
			return ve7d1Snap(cmplx.Exp(cmplx.Log(v) / 3)), nil
		case "abs":
			return complex(cmplx.Abs(v), 0), nil
		case "sinh":
			return ve7d1Snap(cmplx.Sinh(v)), nil
		case "cosh":
			return ve7d1Snap(cmplx.Cosh(v)), nil
		case "tanh":
			return ve7d1Snap(cmplx.Tanh(v)), nil
		case "sech":
			return ve7d1Snap(1 / ve7d1Snap(cmplx.Cosh(v))), nil
		}
		return 0, fmt.Errorf("unsupported function %s", n.Callee.Name)
	}
	return 0, fmt.Errorf("unsupported node %T", e)
}

func ve7d1Parse(t *testing.T, s string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return parsed
}

// ve7d1Derivative is the central difference of f along the real direction. f is analytic in the
// evaluated branch, so this is the derivative of the branch the real-line evaluation selects.
func ve7d1Derivative(f ast.Expr, x complex128) (complex128, error) {
	const h = 1e-6
	fp, err := ve7d1Eval(f, x+complex(h, 0))
	if err != nil {
		return 0, err
	}
	fm, err := ve7d1Eval(f, x-complex(h, 0))
	if err != nil {
		return 0, err
	}
	return (fp - fm) / complex(2*h, 0), nil
}

// ve7d1Mismatches returns the sample points at which D(answer) differs from the integrand.
func ve7d1Mismatches(t *testing.T, integrand, answer string, xs []complex128) []string {
	t.Helper()
	iAST := ve7d1Parse(t, integrand)
	aAST := ve7d1Parse(t, answer)
	var bad []string
	for _, x := range xs {
		want, err := ve7d1Eval(iAST, x)
		if err != nil {
			t.Fatalf("integrand %q at %v: %v", integrand, x, err)
		}
		got, err := ve7d1Derivative(aAST, x)
		if err != nil {
			t.Fatalf("answer %q at %v: %v", answer, x, err)
		}
		if cmplx.Abs(got-want) > 1e-6*math.Max(1, cmplx.Abs(want)) {
			bad = append(bad, fmt.Sprintf("x=%v: D(answer)=%v, integrand=%v", x, got, want))
		}
	}
	return bad
}

func ve7d1Compact(s string) string {
	return strings.Join(strings.Fields(s), "")
}

// ---------------------------------------------------------------------------------------------
// Bug A: log(exp(u)) -> u
// ---------------------------------------------------------------------------------------------

// The guard decides, from the shape of u alone, that Im u is 0 for every real value of every
// symbol, or that u = log(w) (Corless-Jeffrey Thm 2, p.30: K(ln w) = 0 for all w).
func TestIsGuaranteedPrincipalLogExpArgument_ve7d1(t *testing.T) {
	yes := []string{
		"x", "2*x+1", "4*pi", "e", "x/3 - 7", "-x", "+x",
		"sin(x)", "cos(x)/2", "tan(x)", "sec(x)", "csc(x)", "cot(x)",
		"sinh(x)", "cosh(x)", "tanh(x)", "sech(x)", "csch(x)", "coth(x)",
		"atan(x)", "arctan(x)", "acot(x)", "arccot(x)", "asinh(x)", "arcsinh(x)",
		"abs(x)", "sign(x)", "erf(x)", "exp(x)", "exp(sin(x))",
		"x^2", "x^(-3)", "(x+1)^4", "2^x", "pi^x", "e^x", "2^(sin(x))",
		"sqrt(2)", "sqrt(pi)", "log(2)", "ln(pi)", "cbrt(5)", "2^(1/2)", "sqrt(2*pi/3)", "sqrt(e)",
		"3*sqrt(2)*x", "log(2)*x + sin(x)",
		// Theorem 2, p.30: K(ln w) = 0 for every w.
		"log(x)", "ln(x+1)", "log(-5)", "log(sqrt(-1))",
	}
	no := []string{
		"4*sqrt(-1)", "sqrt(-1)*x", "sqrt(x)", "sqrt(-2)", "sqrt(x^2-1)", "x^(1/2)", "(-8)^(1/3)", "(-2)^x", "x^y",
		"asin(2)", "arcsin(x)", "acos(x)", "arccos(x)", "acosh(x)", "atanh(x)", "arctanh(x)", "asec(x)", "arg(x)",
		"log(x)*2", "2*log(x)", "log(x)+log(x)", "x*log(x)", "log(x)^2",
		"i", "I", "x*i", "2+3*i", "exp(sqrt(-1))", "sin(sqrt(-1))", "abs(sqrt(-1))", "2^(x*i)", "cbrt(x)", "log(x+1)/log(x)",
		"foo(x)", "sqrt(x, y)",
	}
	for _, s := range yes {
		parsed, errs := parser.Parse(s)
		if len(errs) > 0 {
			continue // an input the parser rejects says nothing about the guard
		}
		if !isGuaranteedPrincipalLogExpArgument(parsed) {
			t.Errorf("isGuaranteedPrincipalLogExpArgument(%s) = false, want true", s)
		}
	}
	for _, s := range no {
		parsed, errs := parser.Parse(s)
		if len(errs) > 0 {
			continue
		}
		if isGuaranteedPrincipalLogExpArgument(parsed) {
			t.Errorf("isGuaranteedPrincipalLogExpArgument(%s) = true, want false (not provably real, not a log call)", s)
		}
	}
}

// The public simplify output of log(exp(u)) must denote log(exp(u)). A non-real u is never folded;
// a provably real u still is.
func TestSimplifyLogExpFoldsOnlyRealArguments_ve7d1(t *testing.T) {
	type tc struct {
		in      string
		folded  string // want exactly this (compacted) text when the fold is proved
		notText string // else the output must not be this text
		xs      []float64
	}
	folds := []tc{
		{in: "log(exp(x))", folded: "x"},
		{in: "log(exp(4*pi))", folded: "4*pi"},
		{in: "log(exp(2*x+1))", folded: "2*x+1"},
		{in: "log(exp(sin(x)))", folded: "sin(x)"},
		{in: "log(exp(log(x)))", folded: "log(x)"},
	}
	for _, c := range folds {
		out, err := SimplifyStringWithRenderMode(c.in, "x", OutputSyntaxText)
		if err != nil {
			t.Errorf("simplify(%s): %v", c.in, err)
			continue
		}
		if ve7d1Compact(out) != c.folded {
			t.Errorf("simplify(%s) = %q, want the fold %q", c.in, out, c.folded)
		}
	}

	notFolded := []tc{
		{in: "log(exp(4*sqrt(-1)))", notText: "4*sqrt(-1)", xs: []float64{0}},
		{in: "log(exp(7*sqrt(-1)))", notText: "7*sqrt(-1)", xs: []float64{0}},
		{in: "log(exp(-5*sqrt(-1)))", notText: "-5*sqrt(-1)", xs: []float64{0}},
		{in: "log(exp(4*i))", notText: "4*i", xs: []float64{0}},
		{in: "log(exp(sqrt(x)))", notText: "sqrt(x)", xs: []float64{-30, -12, 4}},
		{in: "log(exp(2*log(x)))", notText: "2*log(x)", xs: []float64{-3, 2}},
		{in: "log(exp(asin(2)))", notText: "arcsin(2)"},
	}
	for _, c := range notFolded {
		out, err := SimplifyStringWithRenderMode(c.in, "x", OutputSyntaxText)
		if err != nil {
			t.Errorf("simplify(%s): %v", c.in, err)
			continue
		}
		if ve7d1Compact(out) == c.notText || ve7d1Compact(out) == "asin(2)" {
			t.Errorf("simplify(%s) = %q: folded to its argument, which is not provably real", c.in, out)
			continue
		}
		inAST, outAST := ve7d1Parse(t, c.in), ve7d1Parse(t, out)
		for _, x := range c.xs {
			want, err := ve7d1Eval(inAST, complex(x, 0))
			if err != nil {
				t.Fatalf("%s at %v: %v", c.in, x, err)
			}
			got, err := ve7d1Eval(outAST, complex(x, 0))
			if err != nil {
				t.Errorf("simplify(%s) = %q does not evaluate at %v: %v", c.in, out, x, err)
				continue
			}
			if cmplx.Abs(got-want) > 1e-9 {
				t.Errorf("simplify(%s) = %q: value %v at x=%v, want %v", c.in, out, got, x, want)
			}
		}
	}
}

// The verifier applies the same normalisation to both sides, so a fold the guard cannot prove made
// it certify a wrong antiderivative.
func TestVerifyLogExpOfNonRealIsNotCertified_ve7d1(t *testing.T) {
	for _, tc := range []struct{ integrand, answer string }{
		{"log(exp(4*sqrt(-1)))", "4*sqrt(-1)*x"},
		{"log(exp(7*sqrt(-1)))", "7*sqrt(-1)*x"},
		{"log(exp(4*i))", "4*i*x"},
	} {
		if v := VerifyByDifferentiation(tc.integrand, tc.answer, "x"); v.Certifies() {
			t.Errorf("VerifyByDifferentiation(%s, %s) certifies: %s", tc.integrand, tc.answer, v.Details)
		}
	}
	// Controls: a provably real argument still folds, and an unrelated radical still verifies.
	if v := VerifyByDifferentiation("log(exp(x))", "x^2/2", "x"); !v.Certifies() {
		t.Errorf("control log(exp(x)) -> x^2/2 should certify: %s", v.Details)
	}
	if v := VerifyByDifferentiation("1/sqrt(x)", "2*sqrt(x)", "x"); !v.Certifies() {
		t.Errorf("control 1/sqrt(x) -> 2*sqrt(x) should certify: %s", v.Details)
	}
}

// ---------------------------------------------------------------------------------------------
// Bug B: sqrt(1/z) -> 1/sqrt(z), sqrt(cot u) -> 1/sqrt(tan u)
// ---------------------------------------------------------------------------------------------

// shippedSqrtCotAnswer is the answer integrate "sqrt(cot(x))" returned before the fix. It
// differentiates to 1/sqrt(tan(x)) = -sqrt(cot(x)) wherever tan(x) < 0.
const shippedSqrtCotAnswer = "(2*((1/2)*arctan(sqrt(2)*sqrt(tan(x)) + 1) - (1/2)*arctan((-sqrt(2))*sqrt(tan(x)) + 1) + (1/4)*log((2*sqrt(tan(x))^2 + 2*sqrt(2)*sqrt(tan(x)) + 2)/(2*sqrt(tan(x))^2 - 2*sqrt(2)*sqrt(tan(x)) + 2))))/sqrt(2)"

func ve7d1Reals(vs ...float64) []complex128 {
	out := make([]complex128, len(vs))
	for i, v := range vs {
		out[i] = complex(v, 0)
	}
	return out
}

// The evaluator itself: it reads the shipped answer as wrong exactly where tan(x) < 0.
func TestVe7d1EvaluatorSeesTheShippedSqrtCotAnswerWrong(t *testing.T) {
	if v, err := ve7d1Eval(ve7d1Parse(t, "sqrt(-1)"), 0); err != nil || v != complex(0, 1) {
		t.Fatalf("sqrt(-1) = %v (%v), want +i", v, err)
	}
	if bad := ve7d1Mismatches(t, "sqrt(cot(x))", shippedSqrtCotAnswer, ve7d1Reals(0.4, 1.3)); len(bad) != 0 {
		t.Errorf("shipped answer should be right where tan(x) > 0: %v", bad)
	}
	if bad := ve7d1Mismatches(t, "sqrt(cot(x))", shippedSqrtCotAnswer, ve7d1Reals(2.0, 2.6, 3.0)); len(bad) != 3 {
		t.Errorf("shipped answer should be wrong at all three points with tan(x) < 0, got %v", bad)
	}
}

// Public simplify is read as an identity, so it must not turn sqrt(1/z) into 1/sqrt(z).
func TestSimplifyDoesNotReciprocateSqrt_ve7d1(t *testing.T) {
	type tc struct {
		in  string
		bad []string // outputs that are the rejected reciprocal presentation
		xs  []float64
	}
	for _, c := range []tc{
		{in: "sqrt(1/(-1))", bad: []string{"1/sqrt(-1)"}, xs: []float64{0}},
		{in: "sqrt(1/(-4))", bad: []string{"1/sqrt(-4)", "1/(2*sqrt(-1))"}, xs: []float64{0}},
		{in: "sqrt(1/x)", bad: []string{"1/sqrt(x)", "x^(-1/2)"}, xs: []float64{-6.3, -2, -0.5, 0.4, 3}},
		{in: "sqrt(1/(x+1))", bad: []string{"1/sqrt(x+1)"}, xs: []float64{-6.3, -2, -1.5, 0.4, 3}},
		{in: "sqrt(1/tan(x))", bad: []string{"1/sqrt(tan(x))"}, xs: []float64{2.0, 2.6, 3.0, 0.4, 1.3}},
		{in: "sqrt(cot(x))", bad: []string{"1/sqrt(tan(x))", "1 / sqrt(tan(x))"}, xs: []float64{2.0, 2.6, 3.0, 0.4, 1.3}},
		{in: "sqrt(cot(2*x))", bad: []string{"1/sqrt(tan(2*x))"}, xs: []float64{1.0, 1.3, 1.5, 0.2, 0.65}},
	} {
		out, err := SimplifyStringWithRenderMode(c.in, "x", OutputSyntaxText)
		if err != nil {
			t.Errorf("simplify(%s): %v", c.in, err)
			continue
		}
		for _, bad := range c.bad {
			if ve7d1Compact(out) == ve7d1Compact(bad) {
				t.Errorf("simplify(%s) = %q: the reciprocal presentation is wrong where the radicand is negative", c.in, out)
			}
		}
		inAST, outAST := ve7d1Parse(t, c.in), ve7d1Parse(t, out)
		for _, x := range c.xs {
			want, err := ve7d1Eval(inAST, complex(x, 0))
			if err != nil {
				t.Fatalf("%s at %v: %v", c.in, x, err)
			}
			got, err := ve7d1Eval(outAST, complex(x, 0))
			if err != nil {
				t.Errorf("simplify(%s) = %q does not evaluate at %v: %v", c.in, out, x, err)
				continue
			}
			if cmplx.Abs(got-want) > 1e-9*math.Max(1, cmplx.Abs(want)) {
				t.Errorf("simplify(%s) = %q: value %v at x=%v, want %v", c.in, out, got, x, want)
			}
		}
	}
	// Control: a positive rational radicand still evaluates.
	out, err := SimplifyStringWithRenderMode("sqrt(1/4)", "x", OutputSyntaxText)
	if err != nil || ve7d1Compact(out) != "1/2" {
		t.Errorf("simplify(sqrt(1/4)) = %q (%v), want 1/2", out, err)
	}
}

// The verifier must not rewrite both sides the same wrong way.
func TestVerifyDoesNotCertifyWrongSqrtCotAnswer_ve7d1(t *testing.T) {
	if v := VerifyByDifferentiation("sqrt(cot(x))", shippedSqrtCotAnswer, "x"); v.Certifies() {
		t.Errorf("the shipped sqrt(cot(x)) answer, wrong where tan(x) < 0, is certified: %s", v.Details)
	}
	if v := VerifyByDifferentiation("sqrt(1/tan(x))", shippedSqrtCotAnswer, "x"); v.Certifies() {
		t.Errorf("the shipped answer is certified for sqrt(1/tan(x)): %s", v.Details)
	}
}

// ve7d1BothSigns fails the test unless the real radicand takes both signs, at least twice each, on
// the real sample points: the family is only exercised if the sign change of the radicand is.
func ve7d1BothSigns(t *testing.T, radicand string, xs []complex128) {
	t.Helper()
	r := ve7d1Parse(t, radicand)
	pos, neg := 0, 0
	for _, x := range xs {
		if imag(x) != 0 {
			continue
		}
		v, err := ve7d1Eval(r, x)
		if err != nil {
			continue
		}
		if real(v) > 0 {
			pos++
		} else if real(v) < 0 {
			neg++
		}
	}
	if pos < 2 || neg < 2 {
		t.Fatalf("sample points for radicand %s have %d positive and %d negative values, want at least 2 of each", radicand, pos, neg)
	}
}

// Integration must return an antiderivative on every real interval and off the real axis, with
// the integrand's own radical. Each case lists points on both sides of the sign change of tan.
func TestIntegrateSqrtCotFamilyIsRightWhereTanIsNegative_ve7d1(t *testing.T) {
	type tc struct {
		integrand string
		radicand  string // the radicand whose sign the points must straddle
		xs        []complex128
		radical   string // the integrand's own radical the answer must be spelled in ("" = no check)
	}
	cot1 := append(ve7d1Reals(0.4, 1.3, 2.0, 2.6, 3.0), complex(2.0, 0.3), complex(2.0, -0.3), complex(0.4, 0.3), complex(-1.1, 0.2), complex(2.6, -0.15))
	cot2 := append(ve7d1Reals(0.2, 0.65, 1.0, 1.3, 1.5), complex(1.0, 0.15), complex(1.0, -0.15), complex(0.2, 0.15), complex(-0.55, 0.1))
	wide := append(ve7d1Reals(0.3, 0.9, 1.7, 2.2, 2.9, 3.7, 4.4, 5.3, -0.8, -2.0, -2.6), complex(2.0, 0.3), complex(-1.1, -0.2), complex(4.0, 0.25))
	sin1 := append(ve7d1Reals(0.4, 1.3, 2.0, 3.5, 4.0, 5.0, -0.6, -2.0), complex(4.0, 0.3), complex(-1.0, -0.2))
	for _, c := range []tc{
		{"sqrt(cot(x))", "tan(x)", cot1, "sqrt(cot(x))"},
		{"sqrt(1/tan(x))", "tan(x)", cot1, "sqrt(1/tan(x))"},
		{"1/sqrt(cot(x))", "tan(x)", cot1, "sqrt(cot(x))"},
		{"sqrt(cot(2*x))", "tan(2*x)", cot2, "sqrt(cot(2*x))"},
		// Variations of the family: other arguments, other shapes of the reciprocal radicand.
		{"sqrt(cot(3*x+1))", "tan(3*x+1)", wide, "sqrt(cot(3*x + 1))"},
		{"sqrt(cot(x/2))", "tan(x/2)", wide, "sqrt(cot(x/2))"},
		{"sqrt(1/tan(2*x))", "tan(2*x)", wide, "sqrt(1/tan(2*x))"},
		{"1/sqrt(cot(2*x))", "tan(2*x)", wide, "sqrt(cot(2*x))"},
		{"cot(x)^(1/2)", "tan(x)", cot1, ""},
		{"sqrt(cot(x))/sin(x)^2", "tan(x)", wide, "sqrt(cot(x))"},
		{"sqrt(cot(x))*sec(x)^2", "tan(x)", wide, "sqrt(cot(x))"},
		{"cos(x)*sqrt(1/sin(x))", "sin(x)", sin1, "sqrt(1/sin(x))"},
		// Controls: these were right and must stay right.
		{"sqrt(tan(x))", "tan(x)", cot1, ""},
		{"sqrt(1/cot(x))", "tan(x)", cot1, ""},
	} {
		c := c
		t.Run(strings.NewReplacer("/", "_", "*", "x", "(", "_", ")", "_", "^", "p").Replace(c.integrand), func(t *testing.T) {
			ve7d1BothSigns(t, c.radicand, c.xs)
			got, err := IntegrateString(c.integrand, "x")
			if err != nil {
				t.Fatalf("integrate(%s): %v", c.integrand, err)
			}
			if strings.Contains(strings.ToLower(got), "non-elementary") || strings.Contains(strings.ToLower(got), "undecided") {
				t.Fatalf("integrate(%s) = %q: no formula", c.integrand, got)
			}
			if bad := ve7d1Mismatches(t, c.integrand, got, c.xs); len(bad) != 0 {
				t.Errorf("integrate(%s) = %s\nD(answer) differs from the integrand at:\n  %s", c.integrand, got, strings.Join(bad, "\n  "))
			}
			// The answer is written in the integrand's own radical, so the exact field certificate
			// of the finished string holds (no sqrt(Z) beside sqrt(1/Z)).
			if c.radical != "" {
				if !strings.Contains(got, c.radical) {
					t.Errorf("integrate(%s) = %s: not spelled with the integrand's own radical %s", c.integrand, got, c.radical)
				}
				if v := VerifyByDifferentiation(c.integrand, got, "x"); !v.Certifies() {
					t.Errorf("VerifyByDifferentiation(%s, answer) = %v (%s), want a certificate for the transported answer", c.integrand, v.Kind(), v.Details)
				}
			}
		})
	}
}

// The transport itself, on a pair the integrator does not produce: cos(x)*sqrt(1/sin(x)) is
// presented as cos(x)/sqrt(sin(x)), whose antiderivative 2*sqrt(sin(x)) is wrong where sin(x) < 0.
// F(s) -> F(1/w) with w = sqrt(1/sin(x)) is an exact antiderivative (s^2 = 1/w^2).
func TestTransportUndoesReciprocalRadicalPresentation_ve7d1(t *testing.T) {
	xs := append(ve7d1Reals(0.4, 1.3, 2.0, 3.5, 4.0, 5.0, -0.6, -2.0), complex(4.0, 0.3), complex(-1.0, -0.2))
	integrand := "cos(x)*sqrt(1/sin(x))"
	if bad := ve7d1Mismatches(t, integrand, "2*sqrt(sin(x))", ve7d1Reals(3.5, 4.0, 5.0)); len(bad) != 3 {
		t.Fatalf("the untransported answer should be wrong at the three points with sin(x) < 0: %v", bad)
	}
	out, ok := transportAnswerRadicalsToIntegrand("2*sqrt(sin(x))", integrand, "x")
	if !ok {
		t.Fatalf("transport declined the reciprocal radical presentation")
	}
	if !strings.Contains(out, "sqrt(1/sin(x))") || strings.Contains(out, "sqrt(sin(x))") {
		t.Errorf("transported answer %q should be spelled with the integrand's radical sqrt(1/sin(x)) only", out)
	}
	if bad := ve7d1Mismatches(t, integrand, out, xs); len(bad) != 0 {
		t.Errorf("transported answer %s differs from the integrand at:\n  %s", out, strings.Join(bad, "\n  "))
	}
	// Nothing to undo: an answer already in the integrand's radical, or an unrelated radicand.
	if out, ok := transportAnswerRadicalsToIntegrand("2/sqrt(1/sin(x))", integrand, "x"); ok {
		t.Errorf("an answer already in the integrand's radical was rewritten to %q", out)
	}
	if out, ok := transportAnswerRadicalsToIntegrand("2*sqrt(sin(x))", "cos(x)/sqrt(sin(x))", "x"); ok {
		t.Errorf("a plain sqrt(sin(x)) integrand has no reciprocal presentation to undo, got %q", out)
	}
}

// The exact certificate rests on the field reading sqrt(Z) and sqrt(1/Z) as one element, which is
// false where Z is a negative real. An integrand or answer holding both is not certified.
func TestVerifyWithReciprocalRadicandsIsNotCertified_ve7d1(t *testing.T) {
	for _, tc := range []struct{ integrand, answer string }{
		{"cos(x)*sqrt(1/sin(x))", "2*sqrt(sin(x))"},
		{"sqrt(tan(x))*sqrt(cot(x))", "x"},
		{"sqrt(cot(x))", "2*sqrt(tan(x))"},
	} {
		if v := VerifyByDifferentiation(tc.integrand, tc.answer, "x"); v.Certifies() {
			t.Errorf("VerifyByDifferentiation(%s, %s) certifies: %s", tc.integrand, tc.answer, v.Details)
		}
	}
	// Controls: one radical per radicand, or rational radicands the component route decides.
	for _, tc := range []struct{ integrand, answer string }{
		{"cos(x)*sqrt(1/sin(x))", "2/sqrt(1/sin(x))"},
		{"cos(x)/sqrt(sin(x))", "2*sqrt(sin(x))"},
		{"sqrt(1/x)", "2*x*sqrt(1/x)"},
	} {
		if v := VerifyByDifferentiation(tc.integrand, tc.answer, "x"); !v.Certifies() {
			t.Errorf("control VerifyByDifferentiation(%s, %s) = %v: %s", tc.integrand, tc.answer, v.Kind(), v.Details)
		}
	}
}

// The integrator's answer for sqrt(1/x) was already transported back; it stays right on x < 0.
func TestIntegrateSqrtReciprocalControlsStayRight_ve7d1(t *testing.T) {
	xs := append(ve7d1Reals(-6.3, -2, -0.5, 0.4, 3), complex(-2, 0.3), complex(1.5, -0.2))
	for _, integrand := range []string{"sqrt(1/x)", "sqrt(1/(x+1))"} {
		got, err := IntegrateString(integrand, "x")
		if err != nil {
			t.Errorf("integrate(%s): %v", integrand, err)
			continue
		}
		pts := xs
		if integrand == "sqrt(1/(x+1))" {
			pts = append(ve7d1Reals(-6.3, -3, -1.5, 0.4, 3), complex(-3, 0.3), complex(1.5, -0.2))
		}
		if bad := ve7d1Mismatches(t, integrand, got, pts); len(bad) != 0 {
			t.Errorf("integrate(%s) = %s\nD(answer) differs from the integrand at:\n  %s", integrand, got, strings.Join(bad, "\n  "))
		}
	}
}

// The FieldBuilder reads Log(exp(c*u)) = c*u + (constant) from the structure theorem. The
// constant is dropped only when c*u is provably real (singlePrincipalLogRewriteKind,
// isGuaranteedRealExprAST); otherwise it stays as a locally constant dependent-log symbol, since
// Log(exp(z)) = z + 2*pi*i*K(z) (Corless-Jeffrey eq. (5), p.29).
func TestFieldBuilderLogExpDropsTheConstantOnlyForRealExponents_ve7d1(t *testing.T) {
	for _, c := range []struct {
		in, u string
		folds bool
	}{
		{"log(exp(2*x))", "2*x", true},
		{"log(exp(x^2 + 1))", "x^2 + 1", true},
		{"log(exp(sqrt(x)))", "sqrt(x)", false},
		{"log(exp(sqrt(-2)*x))", "sqrt(-2)*x", false},
		{"log(exp(sqrt(-1)*x))", "sqrt(-1)*x", false},
	} {
		builder := NewFieldBuilder("x")
		got := buildInBuilder(t, builder, c.in)
		want := buildInBuilder(t, builder, c.u)
		diff := got.Sub(want).Simplify()
		if folded := IsZeroInField(diff, builder.Field); folded != c.folds {
			t.Errorf("builder reads %s - (%s) as %s (zero in the field: %v), want folded = %v", c.in, c.u, diff.String(), folded, c.folds)
		}
		if !c.folds && !strings.Contains(diff.String(), "clogd") {
			t.Errorf("builder reads %s - (%s) as %s, want a locally constant dependent-log symbol (clogd...)", c.in, c.u, diff.String())
		}
	}
}
