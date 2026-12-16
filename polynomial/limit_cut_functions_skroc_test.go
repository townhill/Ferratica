package polynomial

// Ferratica-skroc: the remaining principal-branch wrong answers of the finite-point limit
// engine, after the printer fix (4mlmc) and the real-point square root (rzjxy).
//
//   - log(-1+i*x) at 0 returned log(-1) for every direction (the sides are +i*pi and -i*pi), as did
//     log((x+i)^2) and, at -infinity, log(-1+i/x) (true value -i*pi).
//   - Principal powers R^e with a rational non-integer exponent declined where the root is
//     decidable per side, and a parameter in R(p) (sqrt(-a^2-1+i*x), sqrt((x+i)^2/a)) was read as
//     if the sign of R(p) were known.
//   - asin, acos, atan, ... returned their value AT a point of the cut (asin(2+i*x) at 0).
//   - At a NON-REAL limit point a radicand on the cut returned the value from above
//     (sqrt(x-i-1) at i-1 gave sqrt(-2)).
//
// Semantics (decided by the project): variables and parameters are REAL unless the limit point is
// non-real; functions take their principal values, with the cut closed on the side the principal
// value is read from (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), p.28 and
// p.30-31; NIST Handbook Figs 4.23.1 and 4.37.1 for the cuts of the inverse functions).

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

// skrocEval is an independent principal-value evaluator for the printed answers of these tests
// (numbers, i, pi, e, parameters, + - * / ^, sqrt, log, exp). Signed zeros are normalised after
// every operation so that a value exactly on a cut is read from above, as the project reads it.
func skrocEval(e ast.Expr, env map[string]complex128) (complex128, bool) {
	norm := func(v complex128) complex128 {
		if imag(v) == 0 {
			return complex(real(v), 0)
		}
		return v
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return 0, false
		}
		f, _ := new(big.Float).SetRat(n.Value).Float64()
		return complex(f, 0), true
	case *ast.ComplexLiteral:
		if n == nil || n.Real == nil || n.Imag == nil {
			return 0, false
		}
		re, _ := n.Real.Float64()
		im, _ := n.Imag.Float64()
		return complex(re, im), true
	case *ast.Symbol:
		switch strings.ToLower(n.Name) {
		case "i":
			return 1i, true
		case "pi":
			return complex(math.Pi, 0), true
		case "e":
			return complex(math.E, 0), true
		}
		v, ok := env[n.Name]
		return v, ok
	case *ast.UnaryExpr:
		v, ok := skrocEval(n.Expr, env)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return norm(-v), true
		}
		return v, true
	case *ast.BinaryExpr:
		l, okL := skrocEval(n.Left, env)
		r, okR := skrocEval(n.Right, env)
		if !okL || !okR {
			return 0, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return norm(l + r), true
		case ast.BinarySub:
			return norm(l - r), true
		case ast.BinaryMul:
			return norm(l * r), true
		case ast.BinaryDiv:
			if r == 0 {
				return 0, false
			}
			return norm(l / r), true
		case ast.BinaryPow:
			if imag(r) == 0 && real(r) == math.Trunc(real(r)) && math.Abs(real(r)) <= 64 {
				k := int(real(r))
				out := complex(1, 0)
				for i := 0; i < int(math.Abs(float64(k))); i++ {
					out = norm(out * l)
				}
				if k < 0 {
					out = norm(1 / out)
				}
				return out, true
			}
			if l == 0 {
				return 0, true
			}
			return norm(cmplx.Exp(r * cmplx.Log(l))), true
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return 0, false
		}
		v, ok := skrocEval(n.Args[0], env)
		if !ok {
			return 0, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			return norm(cmplx.Sqrt(norm(v))), true
		case "log", "ln":
			return norm(cmplx.Log(norm(v))), true
		case "exp":
			return norm(cmplx.Exp(v)), true
		case "cbrt":
			// The real cube root for a positive real, which is all the rows below read.
			return norm(cmplx.Pow(v, 1.0/3)), true
		}
	}
	return 0, false
}

func skrocValue(t *testing.T, text string, env map[string]complex128) complex128 {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("%q does not parse: %v", text, errs)
	}
	v, ok := skrocEval(parsed, env)
	if !ok {
		t.Fatalf("%q is not evaluable by the test oracle (env %v)", text, env)
	}
	return v
}

// skrocRow is one limit with the answers it must have. A one-sided or two-sided answer of "" is
// not checked, skrocDecline requires an error, limitDoesNotExist the repo's verdict, and anything
// else is a closed form read at every parameter binding in envs.
type skrocRow struct {
	expr, point string
	right, left string
	two         string
	envs        []map[string]complex128
}

const skrocDecline = "decline"

var skrocParamEnvs = []map[string]complex128{{"a": 2}, {"a": -1.5}, {"a": 0.25}}

func skrocCheck(t *testing.T, label, got string, err error, want string, envs []map[string]complex128) {
	t.Helper()
	switch want {
	case "":
		return
	case skrocDecline:
		if err == nil {
			t.Errorf("%s = %q, want a decline", label, got)
		}
		return
	}
	if err != nil {
		t.Errorf("%s: unexpected error %v (want %q)", label, err, want)
		return
	}
	if want == limitDoesNotExist {
		if got != limitDoesNotExist {
			t.Errorf("%s = %q, want %q", label, got, limitDoesNotExist)
		}
		return
	}
	if len(envs) == 0 {
		envs = []map[string]complex128{{}}
	}
	for _, env := range envs {
		g, w := skrocValue(t, got, env), skrocValue(t, want, env)
		if cmplx.Abs(g-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("%s = %q has value %v at %v, want %v (%q)", label, got, g, env, w, want)
		}
	}
}

func skrocRun(t *testing.T, rows []skrocRow) {
	t.Helper()
	for _, r := range rows {
		t.Run(fmt.Sprintf("%s@%s", r.expr, r.point), func(t *testing.T) {
			got, err := w8caqLimit(t, r.expr, "x", r.point)
			skrocCheck(t, "two-sided limit of "+r.expr+" at "+r.point, got, err, r.two, r.envs)
			if r.point == "inf" || r.point == "-inf" {
				return
			}
			for _, side := range []struct{ dir, want string }{{"+", r.right}, {"-", r.left}} {
				one, oerr := w8caqLimit(t, r.expr, "x", r.point, side.dir)
				skrocCheck(t, fmt.Sprintf("limit of %s at %s from %s", r.expr, r.point, side.dir), one, oerr, side.want, r.envs)
			}
		})
	}
}

// --- log and principal powers --------------------------------------------------------------

func Test_skroc_LogOnTheCutAtARealPoint(t *testing.T) {
	skrocRun(t, []skrocRow{
		// The reported rows, each direction.
		{expr: "log(-1+i*x)", point: "0", right: "i*pi", left: "-i*pi", two: limitDoesNotExist},
		{expr: "log(-1-i*x)", point: "0", right: "-i*pi", left: "i*pi", two: limitDoesNotExist},
		{expr: "ln(-1+i*x)", point: "0", right: "i*pi", left: "-i*pi", two: limitDoesNotExist},
		{expr: "log((x+i)^2)", point: "0", right: "i*pi", left: "-i*pi", two: limitDoesNotExist},
		{expr: "log((x-i)^2)", point: "0", right: "-i*pi", left: "i*pi", two: limitDoesNotExist},
		// Im R of one sign on both sides: the value is read from that side.
		{expr: "log(-1+i*x^2)", point: "0", right: "i*pi", left: "i*pi", two: "i*pi"},
		{expr: "log(-1-i*x^2)", point: "0", right: "-i*pi", left: "-i*pi", two: "-i*pi"},
		{expr: "log(-2+i*x^3)", point: "0", right: "log(2)+i*pi", left: "log(2)-i*pi", two: limitDoesNotExist},
		{expr: "log(-4-i*x)", point: "0", right: "log(4)-i*pi", left: "log(4)+i*pi", two: limitDoesNotExist},
		// Shifted and symbolic real points.
		{expr: "log((x-3+i)^2)", point: "3", right: "i*pi", left: "-i*pi", two: limitDoesNotExist},
		{expr: "log(-1+i*(x-1/2))", point: "1/2", right: "i*pi", left: "-i*pi", two: limitDoesNotExist},
		{expr: "log((x-k+i)^2)", point: "k", right: "i*pi", left: "-i*pi", two: limitDoesNotExist},
		// Parameter in R(p), proved negative: decided at every a.
		{expr: "log(-a^2-1+i*x)", point: "0", right: "log(a^2+1)+i*pi", left: "log(a^2+1)-i*pi", two: limitDoesNotExist, envs: skrocParamEnvs},
		// The sign of Im R, or of R(p), is not decided: decline.
		{expr: "log(-1+i*a*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "log(a+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		// Composites: each side is read separately, then combined.
		{expr: "log(-1+i*x)+1", point: "0", right: "1+i*pi", left: "1-i*pi", two: limitDoesNotExist},
		{expr: "log(-1+i*x)^2", point: "0", right: "-pi^2", left: "-pi^2", two: "-pi^2"},
		{expr: "x*log(-1+i*x)", point: "0", right: "0", left: "0", two: "0"},
		// Real radicand, or off the cut: unchanged.
		{expr: "log(x)", point: "-1", right: "i*pi", left: "i*pi", two: "i*pi"},
		{expr: "log(-1-x^2)", point: "0", right: "i*pi", left: "i*pi", two: "i*pi"},
		{expr: "log(i+x)", point: "0", right: "i*pi/2", left: "i*pi/2", two: "i*pi/2"},
		{expr: "log(-1+i*a+i*x)", point: "0", two: "log(-1+i*a)", envs: skrocParamEnvs},
	})
}

// The infinity path substitutes x = 1/t (or -1/t) and takes t -> 0 from the right, so it runs the
// same one-sided resolution: sqrt already gave -i at -infinity, log gave log(-1).
func Test_skroc_LogAndSqrtOnTheCutAtInfinity(t *testing.T) {
	skrocRun(t, []skrocRow{
		{expr: "log(-1+i/x)", point: "inf", two: "i*pi"},
		{expr: "log(-1+i/x)", point: "-inf", two: "-i*pi"},
		{expr: "log(-1-i/x)", point: "inf", two: "-i*pi"},
		{expr: "log(-1-i/x)", point: "-inf", two: "i*pi"},
		{expr: "sqrt(-1+i/x)", point: "inf", two: "i"},
		{expr: "sqrt(-1+i/x)", point: "-inf", two: "-i"},
		{expr: "ln(-4+i/x)", point: "-inf", two: "log(4)-i*pi"},
		// Composites and powers read the same one-sided values.
		{expr: "1+log(-1+i/x)", point: "-inf", two: "1-i*pi"},
		{expr: "2*log(-1+i/x)", point: "-inf", two: "-2*i*pi"},
		{expr: "log(-1+i/x)^2", point: "-inf", two: "-pi^2"},
		{expr: "(-1+i/x)^(1/3)", point: "inf", two: "exp(i*pi/3)"},
		{expr: "(-1+i/x)^(1/3)", point: "-inf", two: "exp(-i*pi/3)"},
		// An inverse function whose argument tends to a point of its cut declines.
		{expr: "asin(2+i/x)", point: "inf", two: skrocDecline},
		{expr: "atan(i+i/x)", point: "-inf", two: skrocDecline},
	})
}

// R^e = exp(e*log R) = (-R)^e * exp(+-i*pi*e), the sign being that of Im R.
func Test_skroc_RationalPowerOnTheCutAtARealPoint(t *testing.T) {
	skrocRun(t, []skrocRow{
		{expr: "(-1+i*x)^(1/3)", point: "0", right: "exp(i*pi/3)", left: "exp(-i*pi/3)", two: limitDoesNotExist},
		{expr: "(-1-i*x)^(1/3)", point: "0", right: "exp(-i*pi/3)", left: "exp(i*pi/3)", two: limitDoesNotExist},
		{expr: "(-1+i*x^3)^(1/3)", point: "0", right: "exp(i*pi/3)", left: "exp(-i*pi/3)", two: limitDoesNotExist},
		{expr: "(-1-i*x^2)^(1/3)", point: "0", right: "exp(-i*pi/3)", left: "exp(-i*pi/3)", two: "exp(-i*pi/3)"},
		{expr: "(-1+i*x^2)^(1/3)", point: "0", right: "exp(i*pi/3)", left: "exp(i*pi/3)", two: "exp(i*pi/3)"},
		{expr: "((x+i)^2)^(3/2)", point: "0", right: "-i", left: "i", two: limitDoesNotExist},
		{expr: "(-1+i*x)^(-1/3)", point: "0", right: "exp(-i*pi/3)", left: "exp(i*pi/3)", two: limitDoesNotExist},
		{expr: "(-8+i*x)^(2/3)", point: "0", right: "4*exp(2*i*pi/3)", left: "4*exp(-2*i*pi/3)", two: limitDoesNotExist},
		{expr: "(-a^2-1+i*x)^(1/3)", point: "0", right: "(a^2+1)^(1/3)*exp(i*pi/3)", left: "(a^2+1)^(1/3)*exp(-i*pi/3)", two: limitDoesNotExist, envs: skrocParamEnvs},
		{expr: "(-1+i*a*x)^(1/3)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
	})
}

// The answer that stood before (the principal (-1)^(1/3), read from above on both sides) keeps its text.
func Test_skroc_PowerFromAboveKeepsItsText(t *testing.T) {
	got, err := w8caqLimit(t, "(-1+i*x^2)^(1/3)", "x", "0")
	if err != nil || got != "exp((1/3)*log(-1))" {
		t.Errorf("limit of (-1+i*x^2)^(1/3) at 0 = %q (%v), want exp((1/3)*log(-1))", got, err)
	}
}

// --- a parameter in R(p) ---------------------------------------------------------------------

func Test_skroc_ParametricRadicandValueAtThePoint(t *testing.T) {
	skrocRun(t, []skrocRow{
		// R(p) = -a^2-1 < 0 for every real a: the sides are +-i*sqrt(a^2+1).
		{expr: "sqrt(-a^2-1+i*x)", point: "0", right: "i*sqrt(a^2+1)", left: "-i*sqrt(a^2+1)", two: limitDoesNotExist, envs: skrocParamEnvs},
		{expr: "sqrt(-a^4-2*a^2-3-i*x)", point: "0", right: "-i*sqrt(a^4+2*a^2+3)", left: "i*sqrt(a^4+2*a^2+3)", two: limitDoesNotExist, envs: skrocParamEnvs},
		// R(p) = a^2+1 > 0 for every real a: off the cut, continuous.
		{expr: "sqrt(a^2+1+i*x)", point: "0", right: "sqrt(a^2+1)", left: "sqrt(a^2+1)", two: "sqrt(a^2+1)", envs: skrocParamEnvs},
		// R(p) has a nonzero imaginary part: off the cut for generic a.
		{expr: "sqrt(-1+i*a+i*x)", point: "0", two: "sqrt(-1+i*a)", envs: skrocParamEnvs},
		// The sign of R(p) is not proved: decline.
		{expr: "sqrt((x+i)^2/a)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "sqrt(a-1+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "sqrt(a+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "sqrt(a^2-1+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		// R(p) = -a^2 <= 0 vanishes at a = 0: not strictly negative, so not decided.
		{expr: "sqrt(-a^2+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
	})
}

func Test_skroc_PolynomialSignProver(t *testing.T) {
	cases := []struct {
		src    string
		sign   int
		strict bool
		ok     bool
	}{
		{"-a^2-1", -1, true, true},
		{"a^2+1", 1, true, true},
		{"-a^4-b^2-3", -1, true, true},
		{"a^2*b^2+2", 1, true, true},
		{"a^2", 1, false, true},
		{"-a^2*b^2", -1, false, true},
		{"0", 0, false, true},
		{"-3", -1, true, true},
		{"a-1", 0, false, false},
		{"a", 0, false, false},
		{"a^2-1", 0, false, false},
		{"a^2-a^2*b^2+1", 0, false, false},
		{"a*b+1", 0, false, false},
	}
	for _, c := range cases {
		parsed, err := parseStandaloneExpr(c.src)
		if err != nil {
			t.Fatalf("parse %q: %v", c.src, err)
		}
		conv := &cutConv{}
		rat := conv.conv(parsed)
		if conv.failed || len(rat.d) != 1 {
			t.Fatalf("%q is not a parameter polynomial for the model", c.src)
		}
		q := cutQ{}
		if len(rat.n) == 1 {
			q = rat.n[0].re
		}
		sign, strict, ok := cutQSignOf(q)
		if ok != c.ok || (ok && (sign != c.sign || strict != c.strict)) {
			t.Errorf("cutQSignOf(%s) = (%d, strict=%v, ok=%v), want (%d, strict=%v, ok=%v)", c.src, sign, strict, ok, c.sign, c.strict, c.ok)
		}
	}
}

// --- inverse trigonometric and hyperbolic functions ------------------------------------------

// A decline-only rule: an argument that is not provably real and whose exact value at the point
// lies on the function's closed cut blocks the limit (NIST Handbook Figs 4.23.1 and 4.37.1).
func Test_skroc_InverseFunctionsOnTheirCutAtARealPoint(t *testing.T) {
	// name -> spellings, with an argument on the cut at 0 and one off it.
	groups := []struct {
		names    []string
		onCut    []string
		offCut   []string
		describe string
	}{
		{[]string{"asin", "arcsin", "acos", "arccos"}, []string{"2+i*x", "-2+i*x", "1+i*x", "2+i*x^2"}, []string{"1/2+i*x", "i+x"}, "(-inf,-1] U [1,inf)"},
		{[]string{"atanh", "arctanh", "artanh"}, []string{"2+i*x", "-3/2+i*x", "1+i*x"}, []string{"1/2+i*x", "i+x"}, "(-inf,-1] U [1,inf)"},
		{[]string{"atan", "arctan"}, []string{"i+i*x+x", "2*i+x", "-2*i+x", "i*(2+x)"}, []string{"i/2+x", "1/2+i*x", "2+i*x"}, "imaginary axis |Im| >= 1"},
		{[]string{"asinh", "arcsinh", "arsinh"}, []string{"2*i+x", "i+x", "i*(2+x)"}, []string{"i/2+x", "2+i*x"}, "imaginary axis |Im| >= 1"},
		{[]string{"arcsec", "asec", "arccsc", "acsc"}, []string{"1/2+i*x", "-1/2+i*x", "1+i*x", "i*x"}, []string{"2+i*x", "i+x"}, "[-1,1]"},
		{[]string{"arccoth", "acoth", "arcoth"}, []string{"1/2+i*x", "-1+i*x", "i*x"}, []string{"2+i*x", "i+x"}, "[-1,1]"},
		{[]string{"arccot", "acot", "arccsch", "acsch", "arcsch"}, []string{"i/2+x", "i+x", "i*(1/2+x)"}, []string{"2*i+x", "1/2+i*x", "2+i*x"}, "imaginary segment [-i,i]"},
		{[]string{"acosh", "arccosh", "arcosh"}, []string{"1/2+i*x", "1+i*x", "-3+i*x", "i*x"}, []string{"2+i*x", "i+x"}, "(-inf,1]"},
		{[]string{"asech", "arcsech", "arsech"}, []string{"1+i*x", "-1/2+i*x", "2+i*x", "i*x"}, []string{"1/2+i*x", "i+x"}, "(-inf,0] U [1,inf)"},
	}
	for _, g := range groups {
		for _, name := range g.names {
			for _, arg := range g.onCut {
				expr := fmt.Sprintf("%s(%s)", name, arg)
				t.Run(expr+"@0", func(t *testing.T) {
					for _, dir := range []string{"", "+", "-"} {
						var got string
						var err error
						if dir == "" {
							got, err = w8caqLimit(t, expr, "x", "0")
						} else {
							got, err = w8caqLimit(t, expr, "x", "0", dir)
						}
						if err == nil {
							t.Errorf("limit of %s at 0 (dir %q) = %q, want a decline: the argument is on the cut %s", expr, dir, got, g.describe)
						}
					}
				})
			}
			for _, arg := range g.offCut {
				expr := fmt.Sprintf("%s(%s)", name, arg)
				t.Run(expr+"@0", func(t *testing.T) {
					got, err := w8caqLimit(t, expr, "x", "0")
					if err != nil || got == limitDoesNotExist {
						t.Errorf("limit of %s at 0 = %q (%v), want its value: the argument is off the cut %s", expr, got, err, g.describe)
					}
				})
			}
		}
	}
}

func Test_skroc_InverseFunctionsShiftedSymbolicAndParametric(t *testing.T) {
	declines := []skrocRow{
		{expr: "asin(2+i*(x-3))", point: "3", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "atan(i+i*(x-1/2)+(x-1/2))", point: "1/2", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "acos(2+i*(x-k))", point: "k", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "atan(i+i*(x-k)+(x-k))", point: "k", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		// A real parameter: |a| >= 1 is possible, so it is not proved off the cut.
		{expr: "asin(a+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "acosh(a+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		// The same parameter inside a call the rational model cannot read: the value at the point
		// (a) is real and cannot be placed on the axis, so every cut meeting the real axis declines.
		{expr: "asin(a*cos(x)+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		// acot's cut is the imaginary segment [-i, i]: the real value a meets it only at a = 0, so
		// a*cos(x)+i*x is off the cut for generic a, by the rule of the rational model (a nonzero
		// transverse polynomial), and the limit is arccot(a). Contrast atan(a*i*cos(x)+x) below.
		{expr: "sqrt(a*cos(x)+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		{expr: "log(a*exp(x)+i*x)", point: "0", right: skrocDecline, left: skrocDecline, two: skrocDecline},
		// Composite: the inverse function sits inside a larger expression.
		{expr: "1+asin(2+i*x)", point: "0", two: skrocDecline},
		{expr: "x*asin(2+i*x)", point: "0", two: skrocDecline},
	}
	skrocRun(t, declines)
	for _, src := range []string{"asin(i*a+x)", "atan(a+i*x)", "asin(1/2+i*(x-k))"} {
		point := "0"
		if strings.Contains(src, "k") {
			point = "k"
		}
		got, err := w8caqLimit(t, src, "x", point)
		if err != nil || got == limitDoesNotExist {
			t.Errorf("limit of %s at %s = %q (%v), want its generic value (the argument is off the axis, or off the cut)", src, point, got, err)
		}
	}
	// A provably real argument is continuous through the cut: not touched.
	for _, src := range []string{"asin(2*x)", "acos(x)", "atanh(x)"} {
		got, err := w8caqLimit(t, src, "x", "1")
		if err != nil && got != "" {
			t.Errorf("limit of %s at 1: %v", src, err)
		}
	}
}

// --- a non-real limit point ------------------------------------------------------------------

func Test_skroc_NonRealPointRadicandOnTheCutDeclines(t *testing.T) {
	skrocRun(t, []skrocRow{
		// The reported row: x - i - 1 takes every value near -2, both sides of the cut.
		{expr: "sqrt(x-i-1)", point: "i-1", two: skrocDecline},
		{expr: "log(x-i-1)", point: "i-1", two: skrocDecline},
		{expr: "(x-i-1)^(1/3)", point: "i-1", two: skrocDecline},
		{expr: "(x-i-1)^(3/2)", point: "i-1", two: skrocDecline},
		{expr: "sqrt(x^2-1)", point: "i", two: skrocDecline},
		{expr: "log(x^2)", point: "i", two: skrocDecline},
		{expr: "sqrt(x^2-2*x)", point: "1+i", two: skrocDecline},
		{expr: "asin(x-i+2)", point: "i", two: skrocDecline},
		{expr: "acos(x-i-2)", point: "i", two: skrocDecline},
		{expr: "atanh(x-i+3/2)", point: "i", two: skrocDecline},
		{expr: "atan(x-1)", point: "1+i", two: skrocDecline},
		{expr: "asinh(x-1)", point: "1+i", two: skrocDecline},
		{expr: "acot(x-1)", point: "1+i", two: skrocDecline},
		{expr: "acosh(x-i)", point: "i", two: skrocDecline},
		// Off the cut (or at its branch value 0): the value.
		{expr: "sqrt(x+1)", point: "i", two: "sqrt(1+i)"},
		{expr: "log(x)", point: "i", two: "i*pi/2"},
		{expr: "log(x)", point: "-1+i", two: "log(-1+i)"},
		{expr: "sqrt(x-i)", point: "i", two: "0"},
		{expr: "sqrt(x^2)", point: "1+i", two: "1+i"},
		{expr: "sqrt(x^2)", point: "-1+i", two: "1-i"},
	})
	for _, c := range []struct{ expr, point string }{{"asin(x)", "i"}, {"atan(x)", "1/2+i/2"}, {"acosh(x)", "i"}} {
		got, err := w8caqLimit(t, c.expr, "x", c.point)
		if err != nil || got == limitDoesNotExist {
			t.Errorf("limit of %s at %s = %q (%v), want its value: the point is off the cut", c.expr, c.point, got, err)
		}
	}
}

// --- combineOneSidedLimits: exact equality, high-precision difference --------------------------

// float64 cancels sqrt(10^40+2*10^20+1) - 10^20 - 1 to -10^20 although it is exactly 0, so the two
// closed forms below look 10^20 apart in double precision and are equal.
func Test_skroc_CombineOneSidedLimitsDoesNotFakeADifference(t *testing.T) {
	right := "(sqrt(10^40+2*10^20+1) - 10^20 - 1)*10^20 + 1/2 + i"
	left := "1/2 + i"
	if got, ok := combineOneSidedLimits(right, left); ok && got == limitDoesNotExist {
		t.Errorf("combineOneSidedLimits(%q, %q) claims %q: the two are equal", right, left, got)
	}
	// The PR #292 review row: the same cancellation at 10^100 defeats any fixed precision (256 bits
	// put it about 10^123 away from 0), so only a rigorous enclosure may decide it, and it cannot
	// separate two equal values.
	for _, big := range []string{
		"(sqrt(10^200+2*10^100+1) - 10^100 - 1)*10^100 + 1/2 + i",
		"(sqrt(10^400+2*10^200+1) - 10^200 - 1)*10^200 + 1/2 + i",
		"1/2 + (sqrt(10^200+2*10^100+1) - 10^100 - 1)*10^100 + i",
		"1/2 + i*(1 + (sqrt(10^200+2*10^100+1) - 10^100 - 1)*10^100)",
	} {
		if got, ok := combineOneSidedLimits(big, left); ok && got == limitDoesNotExist {
			t.Errorf("combineOneSidedLimits(%q, %q) claims %q: the two are equal", big, left, got)
		}
	}
	// A real difference far below double precision may be certified (the enclosures are rigorous),
	// but the two sides are never called equal.
	tiny := "(sqrt(10^40+2*10^20+1) - 10^20 - 1)*10^20 + 1/2 + 1/10^45 + i"
	if got, ok := combineOneSidedLimits(tiny, left); ok && got != limitDoesNotExist {
		t.Errorf("combineOneSidedLimits(%q, %q) = %q for a 1e-45 gap: the two differ", tiny, left, got)
	}
	// A clear difference between closed forms is certified.
	if got, ok := combineOneSidedLimits("(sqrt(2))*i", "(-sqrt(2))*i"); !ok || got != limitDoesNotExist {
		t.Errorf("combineOneSidedLimits of +-i*sqrt(2) = (%q, %v), want %q", got, ok, limitDoesNotExist)
	}
	if got, ok := combineOneSidedLimits("i*pi", "-i*pi"); !ok || got != limitDoesNotExist {
		t.Errorf("combineOneSidedLimits of +-i*pi = (%q, %v), want %q", got, ok, limitDoesNotExist)
	}
}

// --- the comparison of complex one-sided limits uses exact rules and rigorous enclosures --------

func skrocCompareName(c limitComplexCompare) string {
	switch c {
	case limitComplexEqual:
		return "equal"
	case limitComplexDiffer:
		return "different"
	}
	return "undecided"
}

// The PR #292 review rows. evalStandaloneComplexConstExpr is not a certified decomposition:
// complexPrincipalSqrtExpr picks the branch of a square root with realExprSign (80 digits), so
// the two radicals below, exactly equal because sqrt(1+q) - 1 = q/(sqrt(1+q)+1), were called
// different. Neither may be called different now.
func Test_skroc_CompareNeverCallsEqualValuesDifferent(t *testing.T) {
	codex := func(q string) (string, string) {
		// sqrt(-1+i*(sqrt(1+q)-1-q/10)) and sqrt(-1+i*(q/(sqrt(1+q)+1)-q/10)).
		a := fmt.Sprintf("sqrt(-1+i*(sqrt(1+%s)-1-%s/10))", q, q)
		b := fmt.Sprintf("sqrt(-1+i*(%s/(sqrt(1+%s)+1)-%s/10))", q, q, q)
		return a, b
	}
	for _, q := range []string{"1/10^200", "1/10^30", "1/10^12", "1/10^5"} {
		a, b := codex(q)
		if got := limitComplexTextsCompare(a, b); got == limitComplexDiffer {
			t.Errorf("q = %s: the two radicals are exactly equal, compared %s", q, skrocCompareName(got))
		}
		if _, ok := combineOneSidedLimits(a, b); ok {
			if out, _ := combineOneSidedLimits(a, b); out == limitDoesNotExist {
				t.Errorf("q = %s: combineOneSidedLimits claims %q for two equal values", q, out)
			}
		}
	}
	// Real constants: the cancellation is exactly 0 and the enclosure cannot separate it.
	for _, text := range []string{
		"(sqrt(10^200+2*10^100+1) - 10^100 - 1)*10^100 + 1/2",
		"(sqrt(10^40+2*10^20+1) - 10^20 - 1)*10^20 + 1/2",
	} {
		if got := limitComplexTextsCompare(text, "1/2"); got == limitComplexDiffer {
			t.Errorf("%q is exactly 1/2, compared %s", text, skrocCompareName(got))
		}
	}
}

func Test_skroc_CompareExactRules(t *testing.T) {
	cases := []struct {
		a, b string
		want limitComplexCompare
	}{
		// 1. Gaussian rationals, with square roots that collapse.
		{"i", "-i", limitComplexDiffer},
		{"1/2 + i/2", "(1+i)/2", limitComplexEqual},
		{"sqrt(-1)", "i", limitComplexEqual},
		{"sqrt(-(i^2))*i", "i", limitComplexEqual},
		{"sqrt(3+4*i)", "2+i", limitComplexEqual},
		{"sqrt(-3+4*i)", "1+2*i", limitComplexEqual},
		{"sqrt(3-4*i)", "2-i", limitComplexEqual},
		{"sqrt(-4)", "2*i", limitComplexEqual},
		// 2. Phases exp(r*i*pi).
		{"exp(i*pi/3)", "exp(-i*pi/3)", limitComplexDiffer},
		{"exp((1/3)*i*pi)", "exp((-1/3)*i*pi)", limitComplexDiffer},
		{"exp(i*pi/3)", "exp(7*i*pi/3)", limitComplexEqual},
		{"exp((1/3)*i*pi)", "exp((7/3)*i*pi)", limitComplexEqual},
		{"exp(i*pi/2)", "i", limitComplexEqual},
		{"exp(i*pi/3)", "1/2+i/2", limitComplexDiffer},
		{"exp(i*pi)", "-1", limitComplexEqual},
		{"exp(3*i*pi/2)", "-i", limitComplexEqual},
		{"exp(i*pi/4)", "1+i", limitComplexDiffer},
		{"4*exp((2/3)*i*pi)", "4*exp((-2/3)*i*pi)", limitComplexDiffer},
		{"-exp(i*pi/3)", "exp(4*i*pi/3)", limitComplexEqual},
		{"2*exp(i*pi/3)", "3*exp(i*pi/3)", limitComplexDiffer},
		{"exp(i*pi/3)/2", "exp(i*pi/3)*(1/2)", limitComplexEqual},
		// 3. Formal equality in pi, e and the parameters.
		{"(i*pi)^2", "(-i*pi)^2", limitComplexEqual},
		{"a*i+a", "a*(1+i)", limitComplexEqual},
		// 4. Real and imaginary parts apart by rigorous enclosures.
		{"i*pi", "-i*pi", limitComplexDiffer},
		{"(sqrt(2))*i", "(-sqrt(2))*i", limitComplexDiffer},
		{"log(2)+i*pi", "log(2)-i*pi", limitComplexDiffer},
		{"i*pi+log(-(i^2))", "(-i)*pi+log(-(i^2))", limitComplexDiffer},
		{"sqrt(2)", "1.414", limitComplexDiffer},
		{"sqrt(2)", "707/500", limitComplexDiffer},
		{"1/2+i", "1/2+i*sqrt(2)", limitComplexDiffer},
		{"pi", "22/7", limitComplexDiffer},
		// 5. A parameter: the difference is nonzero for every real value of it.
		{"i*sqrt(a^2+1)", "-i*sqrt(a^2+1)", limitComplexDiffer},
		{"cbrt(a^2 + 1)*exp((1/3)*i*pi)", "cbrt(a^2 + 1)*exp((-1/3)*i*pi)", limitComplexDiffer},
		// Undecided: a may be 0; equal values spelled in unlike ways.
		{"a*i", "-a*i", limitComplexUndecided},
		{"sqrt(2)*i", "sqrt(8)/2*i", limitComplexUndecided},
		{"sqrt(2)", "2/sqrt(2)", limitComplexUndecided},
	}
	for _, c := range cases {
		if got := limitComplexTextsCompare(c.a, c.b); got != c.want {
			t.Errorf("limitComplexTextsCompare(%q, %q) = %s, want %s", c.a, c.b, skrocCompareName(got), skrocCompareName(c.want))
		}
		if got := limitComplexTextsCompare(c.b, c.a); got != c.want {
			t.Errorf("limitComplexTextsCompare(%q, %q) = %s, want %s (swapped)", c.b, c.a, skrocCompareName(got), skrocCompareName(c.want))
		}
	}
	// combineOneSidedLimits: different is "Does not exist", equal is the value, undecided declines.
	for _, c := range []struct{ a, b string }{
		{"(sqrt(2))*i", "(-sqrt(2))*i"}, {"i*pi", "-i*pi"}, {"exp(i*pi/3)", "exp(-i*pi/3)"}, {"sqrt(2)", "1.414"},
	} {
		if got, ok := combineOneSidedLimits(c.a, c.b); !ok || got != limitDoesNotExist {
			t.Errorf("combineOneSidedLimits(%q, %q) = (%q, %v), want %q", c.a, c.b, got, ok, limitDoesNotExist)
		}
	}
	if got, ok := combineOneSidedLimits("exp(i*pi/3)", "exp(7*i*pi/3)"); !ok || got != "exp(i*pi/3)" {
		t.Errorf("combineOneSidedLimits of equal phases = (%q, %v), want the value", got, ok)
	}
}

// The canonical printer rewrites only an exact Gaussian rational, never through the evaluator whose
// branch choice is approximate.
func Test_skroc_CanonicalComplexConstantIsExact(t *testing.T) {
	cases := []struct{ in, want string }{
		{"sqrt(-(i^2))*i", "i"},
		{"sqrt(i^2 + 2*i + 1)", "1 + i"},
		{"1 + (1)*i", "1 + i"},
		{"sqrt(3+4*i)", "2 + i"},
		{"sqrt(1/4)*i", "(1/2)*i"},
		{"(-i)*sqrt(-(i^2))", "-i"},
		{"-2*i", "-2*i"},
		{"(-2)*i", "-2*i"},
		{"-((2*i))", "-2*i"},
		{"sqrt(-4)*(-i)", "2"},
		{"1/2 - i/2", "1/2 - (1/2)*i"},
		{"-i/2", "-(1/2)*i"},
		// Not an exact Gaussian rational: as printed.
		{"exp((1/3)*i*pi)", "exp((1/3)*i*pi)"},
		{"(sqrt(2))*i", "(sqrt(2))*i"},
		{"i*pi + log(1)", "i*pi + log(1)"},
		{"sqrt(-1+i*(sqrt(1+1/10^200)-1-1/(10*10^200)))", "sqrt(-1+i*(sqrt(1+1/10^200)-1-1/(10*10^200)))"},
		{"sqrt(i)", "sqrt(i)"},
		{limitDoesNotExist, limitDoesNotExist},
	}
	for _, c := range cases {
		if got := limitCanonicalComplexConstant(c.in); got != c.want {
			t.Errorf("limitCanonicalComplexConstant(%q) = %q, want %q", c.in, got, c.want)
		}
	}
}

// The log growth-hierarchy guard and the cut fallback let a value through as off the cut only when
// it is PROVED off (exact, or a rigorous enclosure), never from a float64 reading.
func Test_skroc_OffTheCutIsProvedNeverApproximated(t *testing.T) {
	proved := []string{"i", "2", "sqrt(2)", "sin(1)", "1 + i", "-i", "pi", "exp(1)", "log(2)", "sqrt(2)*i"}
	for _, text := range proved {
		if !limitCutConstantProvablyOffNegativeAxis(text) {
			t.Errorf("limitCutConstantProvablyOffNegativeAxis(%q) = false, want true", text)
		}
	}
	notProved := []string{
		"-1", "-sqrt(2)", "-1/2", "a", "-a^2", "cos(pi)",
		// exactly -1/2 after a cancellation of 10^123 that a double-precision reading puts far off
		// the axis (it reads the first part as -1e20 and the value as real and negative; the point
		// is that a reading of the parts is never a proof of anything).
		"-1/2 + (sqrt(10^40+2*10^20+1) - 10^20 - 1)*10^20",
		"-1/2 + (sqrt(10^200+2*10^100+1) - 10^100 - 1)*10^100",
		// the imaginary part is exactly 0 but only through that cancellation
		"-1 + i*(sqrt(10^40+2*10^20+1) - 10^20 - 1)*10^20",
		"-1 + i*(sqrt(10^200+2*10^100+1) - 10^100 - 1)*10^100",
	}
	for _, text := range notProved {
		if limitCutConstantProvablyOffNegativeAxis(text) {
			t.Errorf("limitCutConstantProvablyOffNegativeAxis(%q) = true, but the value is on the axis or unreadable", text)
		}
	}
}

// A radicand whose imaginary part at the point is exactly 0 through a cancellation that float64
// cannot see: the earlier fallback read it as far from the axis and returned the value from above.
// The radicand is -1 + i*x on the cut, so the sides at 0 are +i and -i.
func Test_skroc_CutFallbackDoesNotTrustAFloatReading(t *testing.T) {
	for _, z := range []string{
		"(sqrt(10^40+2*10^20+1)-10^20-1)*10^20",
		"(sqrt(10^200+2*10^100+1)-10^100-1)*10^100",
	} {
		expr := fmt.Sprintf("sqrt(-1+i*(%s+x))", z)
		got, err := w8caqLimit(t, expr, "x", "0")
		if err == nil && got != limitDoesNotExist {
			t.Errorf("two-sided limit of %s at 0 = %q, want a decline or %q (the radicand is -1 + i*x)", expr, got, limitDoesNotExist)
		}
		got, err = w8caqLimit(t, "log(-1+i*("+z+"+x))", "x", "0", "-")
		if err == nil && skrocValue(t, got, nil) != complex(0, -math.Pi) {
			t.Errorf("limit of log(-1+i*(z+x)) at 0 from the left = %q, want -i*pi or a decline", got)
		}
	}
}

// The nonzero prover recurses into the comparison of what two terms leave after their common
// factors (limitCommonFactorSumNonzero), so it must terminate, and it must never prove a sum that
// is exactly zero nonzero.
func Test_skroc_NonzeroProverTerminatesAndNeverProvesAZero(t *testing.T) {
	zeros := []string{
		"i*sqrt(a^2+1) - i*sqrt(a^2+1)",
		"i*sqrt(a^2+1) + (-i)*sqrt(a^2+1)",
		"cbrt(a^2+1)*exp(i*pi/3) - cbrt(a^2+1)*exp(7*i*pi/3)",
		"a*i - a*i",
		"exp(i*pi/3) - exp(7*i*pi/3)",
		"sqrt(2)*i - sqrt(2)*i",
		"a*b*c*d*sqrt(a^2+1) - a*b*c*d*sqrt(a^2+1)",
		"a*b*c*d*sqrt(a^2+1)*exp(i*pi/3) - a*b*c*d*sqrt(a^2+1)*exp(i*pi/3)",
	}
	for _, src := range zeros {
		parsed, err := parseStandaloneExpr(src)
		if err != nil {
			t.Fatalf("parse %q: %v", src, err)
		}
		if limitConstantProvablyNonzero(parsed) {
			t.Errorf("limitConstantProvablyNonzero(%q) = true for a sum that is exactly 0", src)
		}
	}
	nonzeros := []string{
		"i*sqrt(a^2+1) - (-i)*sqrt(a^2+1)",
		"i*sqrt(a^2+1) + i*sqrt(a^2+1)",
		"sqrt(a^2+1)*exp(i*pi/3) - sqrt(a^2+1)*exp(-i*pi/3)",
		"sqrt(a^2+1)*sqrt(a^4+1)*exp(i*pi/3) - sqrt(a^2+1)*sqrt(a^4+1)*exp(-i*pi/3)",
	}
	for _, src := range nonzeros {
		parsed, err := parseStandaloneExpr(src)
		if err != nil {
			t.Fatalf("parse %q: %v", src, err)
		}
		if !limitConstantProvablyNonzero(parsed) {
			t.Errorf("limitConstantProvablyNonzero(%q) = false, want true", src)
		}
	}
}

// The real/imaginary split reads sqrt, cbrt and log of a real argument as real, which is right only
// on the real principal domain: sqrt(-2) splits as (sqrt(-2), 0), i*sqrt(-2) as (0, sqrt(-2)). A
// part may be compared only when BOTH parts of the value are enclosed (the enclosure refuses the
// out-of-domain call), or an exact but wrong 0 "proves" a difference or an off-cut position.
func Test_skroc_SplitIsTrustedOnlyWhenBothPartsAreEnclosed(t *testing.T) {
	for _, pair := range [][2]string{
		{"sqrt(-2)", "i*sqrt(2)"},
		{"i*sqrt(-2)", "-sqrt(2)"},
		{"sqrt(-2) + 1", "1 + i*sqrt(2)"},
		{"log(-2)", "log(2) + i*pi"},
		{"sqrt(-1)*sqrt(-1)", "-1"},
	} {
		pa, errA := parseStandaloneExpr(pair[0])
		pb, errB := parseStandaloneExpr(pair[1])
		if errA != nil || errB != nil {
			t.Fatalf("parse %q / %q: %v %v", pair[0], pair[1], errA, errB)
		}
		if got := limitComplexTextsCompare(pair[0], pair[1]); got == limitComplexDiffer {
			t.Errorf("limitComplexTextsCompare(%q, %q) = differ; the two are equal", pair[0], pair[1])
		}
		if sa, okA := limitRealImagSplit(pa); okA {
			if sb, okB := limitRealImagSplit(pb); okB && limitSplitsProvablyDiffer(sa, sb) {
				t.Errorf("limitSplitsProvablyDiffer(%q, %q) = true; the two are equal", pair[0], pair[1])
			}
		}
	}
	// Values ON the negative real axis whose split carries a wrong exact part.
	for _, src := range []string{"i*sqrt(-2)", "-1 + sqrt(-1) - i", "sqrt(-1)*sqrt(-4)", "-sqrt(4) + sqrt(-1) - i"} {
		v, err := parseStandaloneExpr(src)
		if err != nil {
			t.Fatalf("parse %q: %v", src, err)
		}
		if limitCutValueProvablyOffCut(v, limitCutSpecNegReal) {
			t.Errorf("limitCutValueProvablyOffCut(%q) = true; the value is a negative real, on the cut", src)
		}
	}
	// Controls: genuinely off the cut, every part enclosed.
	for _, src := range []string{"sqrt(2) + i", "sqrt(2)", "exp(1) - 2*i", "-1 + i*sqrt(3)"} {
		v, err := parseStandaloneExpr(src)
		if err != nil {
			t.Fatalf("parse %q: %v", src, err)
		}
		if !limitCutValueProvablyOffCut(v, limitCutSpecNegReal) {
			t.Errorf("limitCutValueProvablyOffCut(%q) = false; it is off the cut", src)
		}
	}
}

// Independent review of ab418469b (PR #292): three ways a certified verdict was still wrong.
func Test_skroc_ReviewFindingsAb41846(t *testing.T) {
	// 1. pi and e are the constants only as the builder spells them (exactly "pi" and "e"); E, Pi and
	// PI are ordinary real parameters and may be 0 or negative.
	for _, pair := range [][2]string{{"E", "0"}, {"Pi", "0"}, {"PI", "0"}, {"E*i", "-E*i"}} {
		if got := limitComplexTextsCompare(pair[0], pair[1]); got == limitComplexDiffer {
			t.Errorf("limitComplexTextsCompare(%q, %q) = differ; %s is a parameter and may be 0", pair[0], pair[1], pair[0])
		}
	}
	if got := limitComplexTextsCompare("e", "0"); got != limitComplexDiffer {
		t.Errorf("limitComplexTextsCompare(e, 0) = %v, want differ (Euler's number)", got)
	}
	notDNE := []struct{ expr, point string }{
		{"E*(abs(x)+x)/(2*x)", "0"}, {"Pi*abs(x)/x", "0"}, {"E*abs(x)/x", "0"},
	}
	for _, row := range notDNE {
		if got, err := LimitString(row.expr, "x", row.point); err == nil && got == limitDoesNotExist {
			t.Errorf("limit of %s at %s = %q: for the parameter value 0 the limit is 0", row.expr, row.point, got)
		}
	}
	if got, err := LimitString("e*abs(x)/x", "x", "0"); err != nil || got != limitDoesNotExist {
		t.Errorf("limit of e*abs(x)/x at 0 = (%q, %v), want %q", got, err, limitDoesNotExist)
	}
	// A parameter on the cut of sqrt/log (E < 0) or of arctan/arcsinh/arccot (i*a with |a| >= 1)
	// cannot be read from one side: these decline.
	for _, row := range []struct{ expr, point string }{
		{"log(E+i/x)", "-inf"}, {"log(Pi+i/x)", "-inf"},
		{"sqrt(E*cos(x)+i*x)", "0"}, {"sqrt(Pi*cos(x)+i*x)", "0"}, {"log(E*cos(x)+i*x)", "0"},
		// 2. imaginary parametric values.
		{"atan(a*i*cos(x)+x)", "0"}, {"asinh(a*i*cos(x)+x)", "0"}, {"acot(a*i*cos(x)+x)", "0"},
		{"atan(E*i*cos(x)+x)", "0"},
	} {
		if got, err := LimitString(row.expr, "x", row.point); err == nil {
			t.Errorf("limit of %s at %s = %q, want a decline", row.expr, row.point, got)
		}
	}
	// Control: a parametric value off the cut by a nonzero transverse part keeps its answer.
	if _, err := LimitString("sqrt(a+i+sin(x))", "x", "0"); err != nil {
		t.Errorf("limit of sqrt(a+i+sin(x)) at 0 declined: %v (Im = 1, off the cut for every real a)", err)
	}
	// 3. 0*X and 0/X are 0 only for a defined X (nonzero for the quotient).
	for _, pair := range [][2]string{
		{"0*log(0)", "1"}, {"0/(sqrt(2)-sqrt(2))", "1"}, {"0*tan(pi/2)", "1"}, {"0*(1/(sqrt(2)-sqrt(2)))", "1"},
	} {
		if got := limitComplexTextsCompare(pair[0], pair[1]); got == limitComplexDiffer {
			t.Errorf("limitComplexTextsCompare(%q, %q) = differ; the first is undefined", pair[0], pair[1])
		}
	}
	if got := limitComplexTextsCompare("sqrt(2)+0*sqrt(3)+i*0*sqrt(5)", "3"); got != limitComplexDiffer {
		t.Errorf("limitComplexTextsCompare(sqrt(2)+0*sqrt(3)+..., 3) = %v, want differ (the zeros are defined)", got)
	}
}
