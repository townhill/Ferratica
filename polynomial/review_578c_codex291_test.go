package polynomial

// Review of PR #291 (Ferratica-w8caq): two findings on the finite-point limit engine.
//
//  1. Stand-in capture. A variable-free abs(a) or sign(a) is carried through the limit routes as a
//     fresh symbol and put back in the answer. The name was fresh only against the integrand and
//     the variable, so a limit POINT that used it lost its own symbol on restoration:
//     abs(a)*x at k came back abs(a)^2 (true k*abs(a)) and sign(a)+x at k came back 2*sgn(a)
//     (true sgn(a)+k).
//  2. sqrt(s^2) at a complex point. The rewrite sqrt(s^2) -> abs(s) is the rule for a REAL variable.
//     At a non-real limit point the variable is complex: sqrt(x^2) at 1+i was "unable" (true value
//     1+i) and the same rewrite had no meaning at i, where x^2 is on the cut. The exact rule is
//     Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), p.32, Aslaksen test 2:
//     sqrt(z^2) = z iff -pi/2 < arg z <= pi/2, so for s continuous at p with Re s(p) != 0,
//     sqrt(s(x)^2) = sigma*s(x) near p with sigma = sign(Re s(p)); at Re s(p) = 0 nothing is rewritten.
//
// Every complex-point row is checked against an oracle that does not use the engine: the principal
// sqrt evaluated on a ring of points around p (a value is a limit only if all of them agree, and a
// declined row must be a point where they do not).

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"
	"testing"

	"ferratica/ast"
)

// codex291Eval evaluates a text at the given real parameter values, reading sgn and sign as the
// sign of a real argument.
func codex291Eval(t *testing.T, text string, bindings map[string]float64) complex128 {
	t.Helper()
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("parse %q: %v", text, err)
	}
	for name, v := range bindings {
		parsed = substituteSymbolAST(parsed, name, ast.NewNumberLiteral(new(big.Rat).SetFloat64(v)))
	}
	parsed = codex291ResolveSign(t, parsed)
	val, err := ve7d1Eval(parsed, 0)
	if err != nil {
		t.Fatalf("evaluate %q: %v", text, err)
	}
	return val
}

func codex291ResolveSign(t *testing.T, e ast.Expr) ast.Expr {
	t.Helper()
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: codex291ResolveSign(t, n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: codex291ResolveSign(t, n.Left), Right: codex291ResolveSign(t, n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = codex291ResolveSign(t, a)
		}
		name := strings.ToLower(n.Callee.Name)
		if (name == "sgn" || name == "sign") && len(args) == 1 {
			v, err := ve7d1Eval(args[0], 0)
			if err != nil {
				t.Fatalf("sign argument: %v", err)
			}
			s := 0.0
			switch {
			case real(v) > 0:
				s = 1
			case real(v) < 0:
				s = -1
			}
			return ast.NewNumberLiteral(new(big.Rat).SetFloat64(s))
		}
		return ast.NewCall(n.Callee.Name, args...)
	}
	return e
}

func codex291Close(a, b complex128) bool {
	return cmplx.Abs(a-b) <= 1e-9*math.Max(1, cmplx.Abs(b))
}

// ---------------------------------------------------------------------------------------------
// Finding 1: the stand-in for abs(a)/sign(a) never shares a name with a symbol of the limit point.
// ---------------------------------------------------------------------------------------------

func Test578c_codex291_StandInsNeverCaptureThePointSymbols(t *testing.T) {
	bindings := map[string]float64{"a": -3, "b": 5, "k": 2, "k1": 7, "k2": 11, "c": 13}
	cases := []struct{ expr, point, want string }{
		// The two reported rows.
		{"abs(a)*x", "k", "k*abs(a)"},
		{"sign(a)+x", "k", "sgn(a)+k"},
		// The point is the parameter itself, or an expression in it.
		{"abs(a)*x", "a", "abs(a)*a"},
		{"sign(a)+x", "a", "sgn(a)+a"},
		{"abs(a)*x", "k+1", "abs(a)*(k+1)"},
		{"sign(a)*x", "k+1", "sgn(a)*(k+1)"},
		{"abs(a)*x", "2*k", "2*k*abs(a)"},
		{"abs(a)+x^2", "2*k", "abs(a)+4*k^2"},
		// The point's symbol is each stand-in name that would be generated: k, then k1, then k2.
		{"abs(a)*x", "k1", "k1*abs(a)"},
		{"abs(a)*x+sign(b)", "k", "k*abs(a)+sgn(b)"},
		{"abs(a)*x+sign(b)", "k+k1", "(k+k1)*abs(a)+sgn(b)"},
		{"abs(a)*x+sign(b)+abs(c)", "k+k1", "(k+k1)*abs(a)+sgn(b)+abs(c)"},
		{"abs(a)*x+sign(b)*x^2+abs(c)", "k2", "k2*abs(a)+sgn(b)*k2^2+abs(c)"},
		// A parameter of the integrand that is called k, with the point also naming it.
		{"abs(k)*x", "k", "abs(k)*k"},
		{"abs(k)*x+sign(a)", "k1", "abs(k)*k1+sgn(a)"},
		// A point that does not use any stand-in name still works (no regression).
		{"abs(a)*x", "2", "2*abs(a)"},
		{"sign(a)+x", "5", "sgn(a)+5"},
		{"abs(a)*x", "b", "abs(a)*b"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s): %v; want %q", c.expr, c.point, err, c.want)
			}
			gv, wv := codex291Eval(t, got, bindings), codex291Eval(t, c.want, bindings)
			if !codex291Close(gv, wv) {
				t.Fatalf("LimitString(%q, x, %s) = %q = %v, want %q = %v", c.expr, c.point, got, gv, c.want, wv)
			}
		})
	}
}

// The stand-in names themselves: against every expression they can meet.
func Test578c_codex291_StandInNameIsFreshAgainstThePoint(t *testing.T) {
	cases := []struct{ expr, point string }{
		{"abs(a)*x", "k"},
		{"sign(a)+x", "k"},
		{"abs(a)*x", "k1"},
		{"abs(a)*x", "k+k1"},
		{"abs(a)*x+sign(b)", "k"},
		{"abs(a)*x+sign(b)+abs(c)", "k+k1"},
		{"abs(a)*x+sign(b)+abs(c)", "k+k2"},
		{"abs(k)*x+sign(k1)", "k2"},
		{"abs(a)*x", "a"},
		{"abs(a)*x", "2*k+1"},
		{"abs(a)*x", "1+i"},
		{"abs(a)*x", "3"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			expr := w8caqParse(t, c.expr)
			point := w8caqParse(t, c.point)
			abstracted, standIns := limitAbstractConstantNonAnalyticCalls(expr, "x", point)
			if len(standIns) == 0 {
				t.Fatalf("no stand-in for %s", c.expr)
			}
			occupied := map[string]bool{"x": true}
			collectSymbolNames(expr, occupied)
			collectSymbolNames(point, occupied)
			seen := map[string]bool{}
			inAbstracted := map[string]bool{}
			collectSymbolNames(abstracted, inAbstracted)
			for _, si := range standIns {
				if occupied[si.name] {
					t.Fatalf("stand-in %q is a symbol of the integrand, the variable or the point %q", si.name, c.point)
				}
				if seen[si.name] {
					t.Fatalf("stand-in %q is used twice", si.name)
				}
				seen[si.name] = true
				if !inAbstracted[si.name] {
					t.Fatalf("stand-in %q does not occur in the abstracted expression %s", si.name, formatExpr(abstracted))
				}
			}
			// A nil point (no symbols) is accepted and still fresh against the integrand.
			_, noPoint := limitAbstractConstantNonAnalyticCalls(expr, "x", nil)
			names := make([]string, 0, len(noPoint))
			for _, si := range noPoint {
				names = append(names, si.name)
			}
			sort.Strings(names)
			for _, n := range names {
				if collectSymbolNameSet(expr)[n] {
					t.Fatalf("stand-in %q (nil point) is a symbol of the integrand", n)
				}
			}
		})
	}
}

// The other fresh names of the limit path (the reciprocal variable s of tryLimitViaReciprocalApproach,
// the path variable t of the complex-path probe, the shift l of finitePointLeadingTerm, the
// infinity variable t of limitAtInfinityStringWithTrace) are chosen against the integrand AND the
// point, or are only ever read against an integrand that already holds every symbol they meet. A
// limit whose POINT is named like each of them must still answer correctly.
func Test578c_codex291_AuxVariablesAreFreshAgainstThePoint(t *testing.T) {
	bindings := map[string]float64{"s": 2, "t": 3, "l": 5, "a": 7}
	cases := []struct {
		expr, point, dir string
		want             string
	}{
		// sVar = "s" (tryLimitViaReciprocalApproach): the point is s.
		{"exp(1/(x-s))", "s", "+", limitPositiveInfinity},
		{"exp(1/(x-s))", "s", "-", "0"},
		{"log(x-s)", "s", "+", limitNegativeInfinity},
		// pathVar = "t" and shiftVar = "l": the point is t, l.
		{"abs(x-t)", "t", "+", "0"},
		{"abs(x-l)/(x-l)", "l", "+", "1"},
		{"abs(x-l)/(x-l)", "l", "-", "-1"},
		{"abs(x-t)/(x-t)", "t", "-", "-1"},
		{"(x-s)^2/abs(x-s)", "s", "", "0"},
		// tVar = "t" (infinity): a parameter named t.
		{"x*sin(t/x)", "inf", "", "t"},
		{"x*sin(s/x)", "-inf", "", "s"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s%s", c.expr, c.point, c.dir), func(t *testing.T) {
			got, err := w8caqRun(t, c.expr, c.point, c.dir)
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s, %q): %v; want %q", c.expr, c.point, c.dir, err, c.want)
			}
			if got == c.want {
				return
			}
			if c.want == limitPositiveInfinity || c.want == limitNegativeInfinity || c.want == limitDoesNotExist || got == limitPositiveInfinity || got == limitNegativeInfinity || got == limitDoesNotExist {
				t.Fatalf("LimitString(%q, x, %s, %q) = %q, want %q", c.expr, c.point, c.dir, got, c.want)
			}
			if !codex291Close(codex291Eval(t, got, bindings), codex291Eval(t, c.want, bindings)) {
				t.Fatalf("LimitString(%q, x, %s, %q) = %q, want %q", c.expr, c.point, c.dir, got, c.want)
			}
		})
	}
}

// ---------------------------------------------------------------------------------------------
// Finding 2: sqrt(s^2) at a complex limit point.
// ---------------------------------------------------------------------------------------------

// codex291Ring evaluates expr (variable x) at p + eps*exp(i*theta) for a ring of angles and
// returns every value. a is bound to aValue when the expression has the parameter.
func codex291Ring(t *testing.T, expr string, p complex128, aValue float64) []complex128 {
	t.Helper()
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		t.Fatal(err)
	}
	parsed = substituteSymbolAST(parsed, "a", ast.NewNumberLiteral(new(big.Rat).SetFloat64(aValue)))
	const eps = 1e-7
	var out []complex128
	for k := 0; k < 24; k++ {
		theta := 2 * math.Pi * (float64(k) + 0.37) / 24
		v, err := ve7d1Eval(parsed, p+complex(eps*math.Cos(theta), eps*math.Sin(theta)))
		if err != nil {
			t.Fatalf("oracle evaluation of %q: %v", expr, err)
		}
		out = append(out, v)
	}
	return out
}

func codex291Spread(vs []complex128) float64 {
	m := 0.0
	for _, a := range vs {
		for _, b := range vs {
			m = math.Max(m, cmplx.Abs(a-b))
		}
	}
	return m
}

func Test578c_codex291_SqrtOfSquaresAtComplexPoints(t *testing.T) {
	cases := []struct {
		expr, point string
		p           complex128
	}{
		// The reported rows: sigma = +1 for Re p > 0, -1 for Re p < 0.
		{"sqrt(x^2)", "1+i", complex(1, 1)},
		{"sqrt(x^2)", "-1-i", complex(-1, -1)},
		{"sqrt(x^2)", "2-3*i", complex(2, -3)},
		{"sqrt(x^2)", "-2+i", complex(-2, 1)},
		// Other spellings of the same points.
		{"sqrt(x^2)", "i+1", complex(1, 1)},
		{"sqrt(x^2)", "1+1*i", complex(1, 1)},
		{"sqrt(x^2)", "-(1+i)", complex(-1, -1)},
		{"sqrt(x^2)", "1+0*i", complex(1, 0)},
		{"sqrt(x^2)", "-3+0*i", complex(-3, 0)},
		{"sqrt(x^2)", "1/2+i/2", complex(0.5, 0.5)},
		{"sqrt(x^2)", "3+4*i", complex(3, 4)},
		// A quotient and a sum: the sign shows in the value.
		{"sqrt(x^2)/x", "1+i", complex(1, 1)},
		{"sqrt(x^2)/x", "-1-i", complex(-1, -1)},
		{"sqrt(x^2)+x", "1+i", complex(1, 1)},
		{"sqrt(x^2)+x", "-1-i", complex(-1, -1)},
		{"sqrt(x^2)*x", "-2+i", complex(-2, 1)},
		// The same through the other spellings of the rewrite: (s^2)^(1/2), a coefficient, a
		// real parameter factor.
		{"(x^2)^(1/2)", "-1+2*i", complex(-1, 2)},
		{"sqrt(4*x^2)", "-1+2*i", complex(-1, 2)},
		{"sqrt(a^2*x^2)", "1+i", complex(1, 1)},
		{"sqrt(a^2*x^2)", "-1+i", complex(-1, 1)},
		// sqrt(s^(2k)) = sigma_k s^k with sigma_k from Re p^k.
		{"sqrt(x^4)", "2+i", complex(2, 1)},       // p^2 = 3+4i
		{"sqrt(x^4)", "1+2*i", complex(1, 2)},     // p^2 = -3+4i
		{"sqrt(x^4)", "i", complex(0, 1)},         // p^2 = -1: x^4 = 1, off the cut
		{"sqrt(x^6)", "1+i", complex(1, 1)},       // p^3 = -2+2i
		{"sqrt(x^6)", "-1+i", complex(-1, 1)},     // p^3 = 2+2i
		{"sqrt(x^6)", "-1-i", complex(-1, -1)},    // p^3 = 2-2i
		{"sqrt(x^8)", "1+i", complex(1, 1)},       // p^4 = -4: s = x^4 has Re -4
		{"sqrt(x^(-2))", "1+i", complex(1, 1)},    // s = 1/x
		{"sqrt(1/x^2)", "1+i", complex(1, 1)},     // s = 1/x, Re(1/p) > 0
		{"sqrt(x^2/4)", "-2-i", complex(-2, -1)},  // coefficient 1/4
		{"sqrt(x^2*x^4)", "-1+i", complex(-1, 1)}, // two even factors: s = x^3
		// A shifted base and a perfect square written as a polynomial.
		{"sqrt((x-1)^2)", "2+i", complex(2, 1)},
		{"sqrt((x-1)^2)", "-1+i", complex(-1, 1)},
		{"sqrt(x^2+2*x+1)", "1+i", complex(1, 1)},
		{"sqrt(x^2+2*x+1)", "-2+i", complex(-2, 1)},
		{"sqrt((x+i)^2)", "1", complex(1, 0)},
		{"sqrt((x+i)^2)", "-1+0*i", complex(-1, 0)},
		// A radical of s(p) = 0 on its own: |s| -> 0.
		{"sqrt((x-i)^2)", "i", complex(0, 1)},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			ring := codex291Ring(t, c.expr, c.p, -3)
			if spread := codex291Spread(ring); spread > 1e-5 {
				t.Fatalf("oracle: %q has no limit at %s (spread %g); the row is mis-specified", c.expr, c.point, spread)
			}
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s): %v; the limit is %v", c.expr, c.point, err, ring[0])
			}
			if got == limitDoesNotExist || got == limitPositiveInfinity || got == limitNegativeInfinity {
				t.Fatalf("LimitString(%q, x, %s) = %q; the limit is %v", c.expr, c.point, got, ring[0])
			}
			if v := codex291Eval(t, got, map[string]float64{"a": -3}); cmplx.Abs(v-ring[0]) > 1e-5*math.Max(1, cmplx.Abs(ring[0])) {
				t.Fatalf("LimitString(%q, x, %s) = %q = %v, the limit is %v", c.expr, c.point, got, v, ring[0])
			}
		})
	}
}

// Where Re s(p) = 0 (and s(p) != 0), s(x)^2 reaches both sides of the cut and the two sides give
// +-i|s|: there is no limit, and the engine must say so or decline, never return a value.
func Test578c_codex291_SqrtOfSquaresOnTheCutNeverReturnsAValue(t *testing.T) {
	cases := []struct {
		expr, point string
		p           complex128
	}{
		{"sqrt(x^2)", "i", complex(0, 1)},
		{"sqrt(x^2)", "-i", complex(0, -1)},
		{"sqrt(x^2)", "2*i", complex(0, 2)},
		{"sqrt(x^2)", "-3*i", complex(0, -3)},
		{"sqrt(x^2)", "0+i", complex(0, 1)},
		{"sqrt(x^2)", "(1+i)^2", complex(0, 2)},
		{"sqrt((x-1)^2)", "1+2*i", complex(1, 2)},
		{"sqrt((x-1)^2)", "1-i", complex(1, -1)},
		{"sqrt(x^4)", "1+i", complex(1, 1)},  // p^2 = 2i
		{"sqrt(x^4)", "1-i", complex(1, -1)}, // p^2 = -2i
		{"sqrt(x^6)", "i", complex(0, 1)},    // p^3 = -i
		{"sqrt(x^2+2*x+1)", "-1+i", complex(-1, 1)},
		{"sqrt(1/x^2)", "i", complex(0, 1)},
		{"sqrt(4*x^2)", "-2*i", complex(0, -2)},
		{"sqrt(a^2*x^2)", "i", complex(0, 1)},
		{"sqrt(x^2)/x", "i", complex(0, 1)},
		{"sqrt(x^2)+1", "i", complex(0, 1)},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			ring := codex291Ring(t, c.expr, c.p, -3)
			if spread := codex291Spread(ring); spread < 0.5 {
				t.Fatalf("oracle: %q has a limit at %s (spread %g); the row is mis-specified", c.expr, c.point, spread)
			}
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err == nil && got != limitDoesNotExist {
				t.Fatalf("LimitString(%q, x, %s) = %q: the limit does not exist (the values on a ring around the point "+
					"spread by %g), so a value is wrong", c.expr, c.point, got, codex291Spread(ring))
			}
		})
	}
}

// A radical that is not a square, or has a factor that is not, is left alone at a complex point:
// sqrt(s^2*B) = sqrt(s^2)*sqrt(B) holds only where the arguments add without wrapping. Its value
// by substitution is the limit as long as the radicand is off the cut, which is not this change.
func Test578c_codex291_SqrtOfOtherRadicandsAtComplexPointsIsUnchanged(t *testing.T) {
	cases := []struct {
		expr, point string
		p           complex128
	}{
		{"sqrt(x^2*(x+1))", "1+i", complex(1, 1)},
		{"sqrt(x^2*(x+1))", "-1+i", complex(-1, 1)},
		{"sqrt(x^2*(x+2))", "1+i", complex(1, 1)},
		{"sqrt(x^2+1)", "1+i", complex(1, 1)},
		{"sqrt(x)", "1+i", complex(1, 1)},
		{"sqrt(x^3)", "1+i", complex(1, 1)},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err != nil {
				return // declining is always sound
			}
			ring := codex291Ring(t, c.expr, c.p, -3)
			if v := codex291Eval(t, got, nil); cmplx.Abs(v-ring[0]) > 1e-5 {
				t.Fatalf("LimitString(%q, x, %s) = %q = %v, the limit is %v", c.expr, c.point, got, v, ring[0])
			}
		})
	}
}

// Real points are untouched by the complex rule: every spelling keeps the abs rewrite.
func Test578c_codex291_RealPointsKeepTheAbsRewrite(t *testing.T) {
	cases := []struct {
		expr, point, dir string
		want             string
	}{
		{"sqrt(x^2)", "-3", "", "3"},
		{"sqrt(x^2)", "3", "", "3"},
		{"sqrt(x^2)", "0", "", "0"},
		{"sqrt(x^2)/x", "0", "-", "-1"},
		{"sqrt(x^2)/x", "0", "+", "1"},
		{"sqrt(x^2)/x", "0", "", limitDoesNotExist},
		{"sqrt(x^2)", "-inf", "", limitPositiveInfinity},
		{"sqrt(x^4)/x^2", "0", "", "1"},
		{"sqrt(x^2+2*x+1)", "-3", "", "2"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s%s", c.expr, c.point, c.dir), func(t *testing.T) {
			got, err := w8caqRun(t, c.expr, c.point, c.dir)
			if err != nil || got != c.want {
				t.Fatalf("LimitString(%q, x, %s, %q) = %q, %v; want %q", c.expr, c.point, c.dir, got, err, c.want)
			}
		})
	}
	// A real constant point keeps its value, or declines where |point| is undecided (pi, sqrt(2),
	// as before this change).
	for point, value := range map[string]float64{"1/2": 0.5, "-1/2": 0.5, "pi": math.Pi, "sqrt(2)": math.Sqrt2} {
		got, err := w8caqLimit(t, "sqrt(x^2)", "x", point)
		if err != nil {
			continue
		}
		if v := codex291Eval(t, got, nil); cmplx.Abs(v-complex(value, 0)) > 1e-9 {
			t.Fatalf("LimitString(sqrt(x^2), x, %s) = %q = %v, want %v", point, got, v, value)
		}
	}
	// A real symbolic point declines or answers |point|, never a non-real value.
	for _, point := range []string{"k", "k+1", "2*k"} {
		got, err := w8caqLimit(t, "sqrt(x^2)", "x", point)
		if err != nil {
			continue
		}
		bind := map[string]float64{"k": -2.5}
		pv := codex291Eval(t, point, bind)
		if v := codex291Eval(t, got, bind); cmplx.Abs(v-complex(cmplx.Abs(pv), 0)) > 1e-9 {
			t.Fatalf("LimitString(sqrt(x^2), x, %s) = %q = %v, want |%v|", point, got, v, pv)
		}
	}
}

// limitNonRealFinitePoint: which points select the complex rule.
func Test578c_codex291_NonRealPointClassification(t *testing.T) {
	real := []string{"0", "3", "-3", "1/2", "k", "k+1", "2*k", "a*b", "pi", "sqrt(2)", "log(2)", "k^2"}
	nonReal := []string{"1+i", "i", "-i", "2*i", "1+0*i", "i^2", "sqrt(-1)", "(1+i)^2", "sqrt(k)", "exp(i)"}
	for _, src := range real {
		if p := limitNonRealFinitePoint(w8caqParse(t, src)); p != nil {
			t.Errorf("%s is a real point, got non-real %s", src, formatExpr(p))
		}
	}
	for _, src := range nonReal {
		if p := limitNonRealFinitePoint(w8caqParse(t, src)); p == nil {
			t.Errorf("%s is not provably real, but selected the real rule", src)
		}
	}
	if limitNonRealFinitePoint(nil) != nil {
		t.Errorf("a nil point (infinity) must select the real rule")
	}
}

// limitSqrtSigmaAt: the exact sign of Re s(p), with the five outcomes.
func Test578c_codex291_SqrtSigmaIsExact(t *testing.T) {
	cases := []struct {
		s, point string
		want     limitSqrtSigma
	}{
		{"x", "1+i", limitSigmaPlus},
		{"x", "-1-i", limitSigmaMinus},
		{"x", "i", limitSigmaOnCut},
		{"x", "-2*i", limitSigmaOnCut},
		{"x^2", "1+i", limitSigmaOnCut},   // 2i
		{"x^2", "2+i", limitSigmaPlus},    // 3+4i
		{"x^2", "1+2*i", limitSigmaMinus}, // -3+4i
		{"x^3", "1+i", limitSigmaMinus},   // -2+2i
		{"1/x", "1+i", limitSigmaPlus},
		{"1/x", "-1+i", limitSigmaMinus},
		{"x-i", "i", limitSigmaZero},
		{"x-1", "1", limitSigmaZero},
		{"a*x", "1+i", limitSigmaUnknown},
		{"sin(x)", "1+i", limitSigmaUnknown},
		{"1/(x-i)", "i", limitSigmaUnknown},
		{"x", "1/2+i/3", limitSigmaPlus},
		{"x", "(1+i)^2", limitSigmaOnCut},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.s, c.point), func(t *testing.T) {
			got := limitSqrtSigmaAt(w8caqParse(t, c.s), "x", w8caqParse(t, c.point))
			if got != c.want {
				t.Fatalf("limitSqrtSigmaAt(%s, x, %s) = %d, want %d", c.s, c.point, got, c.want)
			}
		})
	}
}

// limitRewriteSqrtOfSquaresAt in isolation: the rewritten shape at a complex point.
func Test578c_codex291_RewriteShapesAtComplexPoints(t *testing.T) {
	cases := []struct{ in, point, want string }{
		{"sqrt(x^2)", "1+i", "x"},
		{"sqrt(x^2)", "-1-i", "-x"},
		{"sqrt(x^4)", "2+i", "x^2"},
		{"sqrt(x^4)", "1+2*i", "-x^2"},
		{"sqrt(x^6)", "-1+i", "x^3"},
		{"(x^2)^(1/2)", "-1+i", "-x"},
		{"sqrt(4*x^2)", "-1+i", "2*(-x)"},
		{"sqrt(a^2*x^2)", "1+i", "abs(a)*x"},
		{"sqrt(x^2+2*x+1)", "1+i", "x + 1"},
		{"sqrt(x^2+2*x+1)", "-2+i", "-(x + 1)"},
		{"sqrt(x^(-2))", "-1+i", "-x^(-1)"},
		// Unchanged: Re s(p) = 0, an undecided or unrelated factor, an odd power.
		{"sqrt(x^2)", "i", "sqrt(x^2)"},
		{"sqrt(x^4)", "1+i", "sqrt(x^4)"},
		{"sqrt(x^2*(x+1))", "1+i", "sqrt(x^2*(x + 1))"},
		{"sqrt((a*x)^2)", "1+i", "sqrt((a*x)^2)"},
		{"sqrt(x^3)", "1+i", "sqrt(x^3)"},
		{"sqrt(x^2+1)", "1+i", "sqrt(x^2 + 1)"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.in, c.point), func(t *testing.T) {
			got := formatExpr(limitRewriteSqrtOfSquaresAt(w8caqParse(t, c.in), "x", w8caqParse(t, c.point)))
			want := formatExpr(w8caqParse(t, c.want))
			if got != want && got != c.want {
				t.Fatalf("limitRewriteSqrtOfSquaresAt(%s, x, %s) = %s, want %s", c.in, c.point, got, c.want)
			}
		})
	}
}

// formatExprKey keyed EVERY complex literal as "*ast.ComplexLiteral", so
// rewriteSameBaseRationalPowerProducts merged (1+i)^2*(2+i) into (1+i)^3. At a complex limit point
// the substituted point is a complex literal, and x^2*(x+2) at 1+i came back as the value of x^3.
// The sqrt(s^2) rewrite of this change no longer shields such products behind a decline.
func Test578c_codex291_ComplexLiteralBasesAreNotMerged(t *testing.T) {
	a := ast.NewComplex(big.NewFloat(1), big.NewFloat(1))
	b := ast.NewComplex(big.NewFloat(2), big.NewFloat(1))
	if formatExprKey(a) == formatExprKey(b) {
		t.Fatalf("formatExprKey(1+i) == formatExprKey(2+i) = %q", formatExprKey(a))
	}
	if formatExprKey(a) != formatExprKey(ast.NewComplex(big.NewFloat(1), big.NewFloat(1))) {
		t.Fatalf("equal complex literals must share a key")
	}
	cases := []struct {
		expr, point string
		p           complex128
	}{
		{"x^2*(x+1)", "1+i", complex(1, 1)},
		{"x^2*(x+2)", "1+i", complex(1, 1)},
		{"x^2*(x+1)", "1-i", complex(1, -1)},
		{"x^3*(x+1)", "1+i", complex(1, 1)},
		{"x^2*(x-1)", "2+3*i", complex(2, 3)},
		{"x^2*(x+1)", "i", complex(0, 1)},
		{"(x+1)^2*(x+2)", "1+i", complex(1, 1)},
		{"sqrt(x^2*(x+1))", "1+i", complex(1, 1)},
		{"sqrt(x^2*(x+1))", "-1+i", complex(-1, 1)},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err != nil {
				if !strings.HasPrefix(c.expr, "sqrt") {
					t.Fatalf("LimitString(%q, x, %s): %v; a polynomial at a point is its value", c.expr, c.point, err)
				}
				return // declining a radical is sound
			}
			want := codex291Ring(t, c.expr, c.p, 0)[0]
			if v := codex291Eval(t, got, nil); cmplx.Abs(v-want) > 1e-5*math.Max(1, cmplx.Abs(want)) {
				t.Fatalf("LimitString(%q, x, %s) = %q = %v, the limit is %v", c.expr, c.point, got, v, want)
			}
		})
	}
}
