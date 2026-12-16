package polynomial

// Regression tests for Ferratica-kopsa: the exp <-> hyperbolic output post-processing
// (hyperbolic_postprocess.go) rewrote text with unguarded substring and regexp replacements, so
//
//   - a user symbol E was captured by the temporary exp(x) -> E normalization
//     (simplify(E*exp(x)) = exp(2*x));
//   - sqrt(exp(3*x)) lost the parentheses of the call (sqrtE^3), and likewise arctanE^2, arcsinE^3;
//   - 21/exp(2*x) became 2*exp(-2*x) (1/E^n with no left boundary);
//   - exp(x)^2.5 became exp(2*x).5 (E^n with no right boundary against a decimal point);
//   - 3*exp(x) + 1/exp(x) became 3*2*cosh(x) (a sum pattern glued to a coefficient);
//   - (E^4 + 2*E^2 + 1)/(8*E^2) became (1/4)*cosh(2*x), dropping an additive 1/4.
//
// The oracles here are independent of the production safety net (hyperbolicRewriteIsExact): the
// exact check builds both sides over the exp tower and certifies the difference zero; the numeric
// check evaluates both sides with the complex-AD evaluator at several real points.

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// kopsaAbsToSqrtSquare rewrites abs(u) as sqrt(u^2), which agrees with |u| on the real points the
// numeric oracle samples (the evaluator has no abs).
func kopsaAbsToSqrtSquare(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: kopsaAbsToSqrtSquare(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: kopsaAbsToSqrtSquare(n.Left), Right: kopsaAbsToSqrtSquare(n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = kopsaAbsToSqrtSquare(a)
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "abs") && len(args) == 1 {
			return ast.NewCall("sqrt", ast.NewPower(args[0], ast.NewNumberLiteral(big.NewRat(2, 1))))
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	default:
		return e
	}
}

// kopsaEval evaluates s and its derivative at x, with the user symbol E bound to the real number
// eVal (the evaluator lower-cases names, so it is the entry "e") and the parameters a and y bound.
func kopsaEval(t *testing.T, s string, x, eVal float64) (value, deriv complex128) {
	t.Helper()
	expr, errs := parser.Parse(s)
	if len(errs) > 0 || expr == nil {
		t.Fatalf("not parseable: %q (%v)", s, errs)
	}
	expr = kopsaAbsToSqrtSquare(expr)
	env := map[string]complex128{"x": complex(x, 0), "e": complex(eVal, 0), "a": complex(0.8, 0), "y": complex(1.9, 0)}
	r, err := cdEval(expr, "x", env)
	if err != nil {
		t.Fatalf("cannot evaluate %q at x=%v: %v", s, x, err)
	}
	return r.v, r.d
}

func kopsaClose(a, b complex128) bool {
	return cmplx.Abs(a-b) <= 1e-9*(1+cmplx.Abs(a))
}

// kopsaRequireSameValue requires input and output to agree numerically at every point.
func kopsaRequireSameValue(t *testing.T, input, output string, points []float64) {
	t.Helper()
	for _, x := range points {
		a, _ := kopsaEval(t, input, x, 1.37)
		b, _ := kopsaEval(t, output, x, 1.37)
		if !kopsaClose(a, b) {
			t.Fatalf("value differs at x=%v:\n  input  %q = %v\n  output %q = %v", x, input, a, output, b)
		}
	}
}

// kopsaExactlyEqual builds a-b over the exp tower (hyperbolic functions expanded to exponentials,
// and with eIsExp the symbol E read as exp(x)) and reports whether it certifies to zero. decided is
// false when the field builder or the certificate cannot decide.
func kopsaExactlyEqual(t *testing.T, a, b string, eIsExp bool) (equal bool, decided bool) {
	t.Helper()
	ea, errsA := parser.Parse(a)
	eb, errsB := parser.Parse(b)
	if len(errsA) > 0 || ea == nil || len(errsB) > 0 || eb == nil {
		t.Fatalf("not parseable: %q / %q", a, b)
	}
	if eIsExp {
		expX := ast.NewCall("exp", &ast.Symbol{Name: "x"})
		ea = substituteSymbolAST(ea, "E", expX)
		eb = substituteSymbolAST(eb, "E", expX)
	}
	ea = rewriteHyperbolicCallsToExponential(ea)
	eb = rewriteHyperbolicCallsToExponential(eb)
	fb := NewFieldBuilder("x")
	rf, err := fb.BuildNormalized(ast.NewSub(ea, eb))
	if err != nil || rf == nil {
		return false, false
	}
	cert := CertifyZeroInField(rf, fb.Field)
	switch cert.Status {
	case ZeroInFieldZero:
		return true, true
	case ZeroInFieldNonZero:
		return false, true
	default:
		return false, false
	}
}

// kopsaStandaloneE reports whether s contains the token E.
func kopsaStandaloneE(s string) bool { return containsStandaloneE(s) }

var kopsaPoints = []float64{-0.9, -0.35, 0.4, 0.85, 1.3}
var kopsaNegativePoints = []float64{-1.4, -0.9, -0.5, -0.2}

// ---------------------------------------------------------------------------------------------
// The REPL rows, through the entry points the REPL uses.
// ---------------------------------------------------------------------------------------------

func kopsaSimplify(t *testing.T, input string) string {
	t.Helper()
	// cmd/repl.go: polynomial.SimplifyStringWithRenderMode(expr, var, outputSyntax, tracer)
	out, err := SimplifyStringWithRenderMode(input, "x", OutputSyntaxText)
	if err != nil {
		t.Fatalf("simplify(%s): %v", input, err)
	}
	if _, errs := parser.Parse(out); len(errs) > 0 {
		t.Fatalf("simplify(%s) = %q is not parseable (a glued token?): %v", input, out, errs)
	}
	return out
}

func TestKopsa_REPLSimplifyRows_ArePreserved(t *testing.T) {
	rows := []struct {
		input  string
		points []float64
		keepE  bool
		// forbidden substrings, the exact corruptions the old code produced
		forbidden []string
	}{
		{"E*exp(x)", kopsaPoints, true, []string{"exp(2*x)"}},
		{"E^2*exp(x)", kopsaPoints, true, []string{"exp(x)*exp(2*x)"}},
		{"sqrt(exp(3*x))", kopsaPoints, false, []string{"sqrtE"}},
		{"arctan(exp(2*x))", kopsaPoints, false, []string{"arctanE"}},
		{"arcsin(exp(3*x))", kopsaNegativePoints, false, []string{"arcsinE"}},
		{"exp(3*x)^(1/2)", kopsaPoints, false, []string{"sqrtE"}},
		{"abs(x)+21/exp(2*x)", []float64{0.3, 0.9, 1.6}, false, []string{"abs(x) + 2*exp(-2*x)"}},
		{"abs(x)+31/exp(3*x)", []float64{0.3, 0.9, 1.6}, false, []string{"abs(x) + 3*exp(-3*x)"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.input, func(t *testing.T) {
			out := kopsaSimplify(t, row.input)
			for _, bad := range row.forbidden {
				if strings.Contains(out, bad) {
					t.Fatalf("simplify(%s) = %q still contains the corrupted form %q", row.input, out, bad)
				}
			}
			if row.keepE && !kopsaStandaloneE(out) {
				t.Fatalf("simplify(%s) = %q lost the user symbol E", row.input, out)
			}
			kopsaRequireSameValue(t, row.input, out, row.points)
		})
	}
}

func TestKopsa_REPLDiffRows_ArePreserved(t *testing.T) {
	rows := []struct {
		input  string
		keepE  bool
		points []float64
	}{
		{"E*exp(x)", true, kopsaPoints},
		{"sqrt(exp(3*x))*x", false, kopsaPoints},
	}
	for _, row := range rows {
		row := row
		t.Run(row.input, func(t *testing.T) {
			// cmd/repl.go: polynomial.DifferentiateString(args[0], varName, tracer)
			out, err := DifferentiateString(row.input, "x")
			if err != nil {
				t.Fatalf("diff(%s): %v", row.input, err)
			}
			if _, errs := parser.Parse(out); len(errs) > 0 {
				t.Fatalf("diff(%s) = %q is not parseable: %v", row.input, out, errs)
			}
			if strings.Contains(out, "sqrtE") {
				t.Fatalf("diff(%s) = %q contains the glued token sqrtE", row.input, out)
			}
			if row.keepE && !kopsaStandaloneE(out) {
				t.Fatalf("diff(%s) = %q lost the user symbol E", row.input, out)
			}
			for _, x := range row.points {
				_, want := kopsaEval(t, row.input, x, 1.37)
				got, _ := kopsaEval(t, out, x, 1.37)
				if !kopsaClose(want, got) {
					t.Fatalf("diff(%s) = %q at x=%v: got %v, want derivative %v", row.input, out, x, got, want)
				}
			}
		})
	}
}

// The integrand exp(x)^2/(1+exp(x)^4) has the elementary integral (1/2)*arctan(exp(2*x)). It was
// reported "Undecided" because the correct answer was rendered as arctanE^2 and then rejected.
func TestKopsa_ExpSquaredOverOnePlusExpFourth_Integrates(t *testing.T) {
	const integrand = "exp(x)^2/(1+exp(x)^4)"
	out, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%s): %v", integrand, err)
	}
	if out == UndecidedIntegralText || strings.Contains(out, "Undecided") || IsNoElementaryAnswerOutput(out) || strings.Contains(out, "arctanE") {
		t.Fatalf("IntegrateString(%s) = %q, want an antiderivative", integrand, out)
	}
	if _, errs := parser.Parse(out); len(errs) > 0 {
		t.Fatalf("IntegrateString(%s) = %q is not parseable: %v", integrand, out, errs)
	}
	ver := VerifyByDifferentiation(integrand, out, "x")
	if ver == nil || !ver.Valid || ver.Skipped {
		t.Fatalf("IntegrateString(%s) = %q: verification valid=%v skipped=%v (%v)", integrand, out,
			ver != nil && ver.Valid, ver != nil && ver.Skipped, ver)
	}

	outcome, err := IntegrateExpr(integrand, "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(%s): %v", integrand, err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("IntegrateExpr(%s) = %+v, want success", integrand, outcome)
	}
	// The expected shape (1/2)*arctan(exp(2*x)), compared by value so equivalent spellings pass.
	want := "(1/2)*arctan(exp(2*x))"
	for _, x := range kopsaPoints {
		a, _ := kopsaEval(t, want, x, 1.37)
		b, _ := kopsaEval(t, outcome.Formatted, x, 1.37)
		// An antiderivative is determined up to a constant; compare differences from x=0.
		a0, _ := kopsaEval(t, want, 0, 1.37)
		b0, _ := kopsaEval(t, outcome.Formatted, 0, 1.37)
		if !kopsaClose(a-a0, b-b0) {
			t.Fatalf("IntegrateExpr(%s) = %q differs from %s by more than a constant at x=%v", integrand, outcome.Formatted, want, x)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// Function-level rows.
// ---------------------------------------------------------------------------------------------

func TestKopsa_ConvertExpToHyperbolic_FunctionRows(t *testing.T) {
	rows := []struct {
		name string
		in   string
		// want, when non-empty, is the exact expected output; otherwise the output only has to be
		// equivalent to in.
		want string
		// forbid lists substrings the old code produced.
		forbid []string
	}{
		{"decimal power is untouched", "exp(x)^2.5", "exp(x)^2.5", []string{"exp(2*x).5"}},
		{"coefficient glued to a sum", "3*exp(x) + 1/exp(x)", "3*exp(x) + 1/exp(x)", []string{"3*2*cosh"}},
		{"coefficient glued to a difference", "x*exp(x) - 1/exp(x)", "x*exp(x) - 1/exp(x)", []string{"x*2*sinh"}},
		{"sum whose second term is a power", "exp(x) + 1/exp(x)^2", "", []string{"cosh(x)^2", "2*cosh"}},
		{"function call argument keeps its parentheses", "sqrt(exp(3*x))", "sqrt(exp(3*x))", []string{"sqrtE"}},
		{"arctan call", "arctan(exp(2*x))", "arctan(exp(2*x))", []string{"arctanE"}},
		{"arcsin call", "arcsin(exp(3*x))", "arcsin(exp(3*x))", []string{"arcsinE"}},
		{"integer before 1/E^n", "21/exp(2*x)", "21/exp(2*x)", []string{"2exp", "2*exp(-2*x)"}},
		{"integer before 1/E^n again", "31/exp(3*x)", "31/exp(3*x)", []string{"3exp", "3*exp(-3*x)"}},
		{"power of a scaled exponential", "exp(2*x)^3", "exp(2*x)^3", []string{"E^2^3"}},
		{"divisor 1/E^n is not a factor", "a/exp(-2*x)", "a/exp(-2*x)", []string{"a/1/E"}},
		// positive controls: the conversion this pass exists for still happens, and is exact.
		{"cosh from exp(x) + 1/exp(x)", "exp(x) + 1/exp(x)", "2*cosh(x)", nil},
		{"sinh from exp(x) - 1/exp(x)", "exp(x) - 1/exp(x)", "2*sinh(x)", nil},
		{"cosh(2x)", "exp(2*x) + 1/exp(2*x)", "2*cosh(2*x)", nil},
		{"sum inside a larger sum", "x + exp(x) + 1/exp(x) - 7", "x + 2*cosh(x) - 7", nil},
		{"ratio pattern", "((1/8)*exp(x)^4 + 1/8)/exp(x)^2", "(1/4)*cosh(2*x)", nil},
	}
	for _, row := range rows {
		row := row
		t.Run(row.name, func(t *testing.T) {
			out := convertExpToHyperbolic(row.in, "x")
			if row.want != "" && out != row.want {
				t.Fatalf("convertExpToHyperbolic(%q) = %q, want %q", row.in, out, row.want)
			}
			for _, bad := range row.forbid {
				if strings.Contains(out, bad) {
					t.Fatalf("convertExpToHyperbolic(%q) = %q contains the corrupted form %q", row.in, out, bad)
				}
			}
			if _, errs := parser.Parse(out); len(errs) > 0 {
				t.Fatalf("convertExpToHyperbolic(%q) = %q is not parseable: %v", row.in, out, errs)
			}
			if out != row.in {
				equal, decided := kopsaExactlyEqual(t, row.in, out, false)
				if !decided || !equal {
					t.Fatalf("convertExpToHyperbolic(%q) = %q is not exactly equivalent (equal=%v decided=%v)", row.in, out, equal, decided)
				}
			}
			kopsaRequireSameValue(t, row.in, out, kopsaPoints)
		})
	}
}

// A function whose name merely ends in "exp" is not exp.
func TestKopsa_IdentifierEndingInExpIsNotExp(t *testing.T) {
	for _, in := range []string{"myexp(x)^2", "myexp(x) + 1/myexp(x)", "xexp(x)", "exp2(x)^2"} {
		if out := convertExpToHyperbolic(in, "x"); out != in {
			t.Errorf("convertExpToHyperbolic(%q) = %q, want unchanged", in, out)
		}
	}
}

// A user's E is a symbol, not exp(x): no E pattern may read or rewrite it.
func TestKopsa_UserSymbolE_IsNeverCaptured(t *testing.T) {
	unchanged := []string{
		"E*exp(x)",
		"E^2*exp(x)",
		"E^2 + 1/E^2",
		"E + 1/E",
		"E - 1/E",
		"((1/8)*E^4 + 1/8)/E^2",
		"(E^4 + 2*E^2 + 1)/(8*E^2)",
		"sqrt(E^3)",
		"E(x) + exp(x)^2.5",
		"Ex + E1 + x*E",
	}
	for _, in := range unchanged {
		in := in
		t.Run(in, func(t *testing.T) {
			if out := convertExpToHyperbolic(in, "x"); out != in {
				t.Fatalf("convertExpToHyperbolic(%q) = %q, want the input unchanged (E is a user symbol)", in, out)
			}
		})
	}

	// A user E next to a genuine exp pair: the exp pair converts, E survives.
	in := "E + 1/E + exp(x) + 1/exp(x)"
	out := convertExpToHyperbolic(in, "x")
	if want := "E + 1/E + 2*cosh(x)"; out != want {
		t.Fatalf("convertExpToHyperbolic(%q) = %q, want %q", in, out, want)
	}
	if equal, decided := kopsaExactlyEqual(t, in, out, false); !decided || !equal {
		t.Fatalf("%q -> %q not exactly equivalent (equal=%v decided=%v)", in, out, equal, decided)
	}

	// FinalizeOutput without the generator substitution treats E as the user's symbol.
	got := FinalizeOutput("E^2 + 1/E^2", OutputFinalizeOptions{Variable: "x", PreserveAdditiveConstants: true})
	if !kopsaStandaloneE(got) || strings.Contains(got, "cosh") {
		t.Fatalf("FinalizeOutput(E^2 + 1/E^2) = %q, want E to survive and no cosh", got)
	}
	kopsaRequireSameValue(t, "E^2 + 1/E^2", got, kopsaPoints)
}

// With the generator named E (the hyperbolic tower), E is exp(variable) and the pass still
// produces hyperbolic output -- every row exactly equivalent under E = exp(x).
func TestKopsa_GeneratorE_StillConvertsAndIsExact(t *testing.T) {
	rows := []struct{ in, want string }{
		{"E + 1/E", "2*cosh(x)"},
		{"E - 1/E", "2*sinh(x)"},
		{"E^2 + 1/E^2", "2*cosh(2*x)"},
		{"E^3 - 1/E^3", "2*sinh(3*x)"},
		{"(1/2)*E + 1/(2*E)", "cosh(x)"},
		{"(1/8)*E^2 - 1/(8*E^2)", "(1/4)*sinh(2*x)"},
		{"((1/8)*E^4 + 1/8)/E^2", "(1/4)*cosh(2*x)"},
		{"((1/8)*E^4 + ((-1/2)*x)*E^2 - 1/8)/E^2", "(1/4)*sinh(2*x) - (1/2)*x"},
		{"((1/8)*E^4 + ((1/2)*x)*E^2 - 1/8)/E^2", "(1/4)*sinh(2*x) + (1/2)*x"},
		{"(E^4 - 4*x*E^2 - 1)/(8*E^2)", "(1/4)*sinh(2*x) - (1/2)*x"},
		{"(E^4 + 4*x*E^2 - 1)/(8*E^2)", "(1/4)*sinh(2*x) + (1/2)*x"},
		{"((1/24)*E^6 + (1/8)*E^4 + (1/8)*E^2 + 1/24)/E^3", "(1/3)*cosh(x)^3"},
		{"((1/24)*E^6 + (-1/8)*E^4 + (1/8)*E^2 - 1/24)/E^3", "(1/3)*sinh(x)^3"},
		// The additive 1/4 of (E^2 + 2 + E^-2)/8 is part of the value.
		{"(E^4 + 2*E^2 + 1)/(8*E^2)", "(1/4)*cosh(2*x) + 1/4"},
		// A sum-valued replacement is parenthesized where it is glued to a factor.
		{"y*(E^4 + 2*E^2 + 1)/(8*E^2)", "y*((1/4)*cosh(2*x) + 1/4)"},
		{"3 - (E^4 + 2*E^2 + 1)/(8*E^2)", "3 - ((1/4)*cosh(2*x) + 1/4)"},
		{"3 + (E^4 + 2*E^2 + 1)/(8*E^2)", "3 + (1/4)*cosh(2*x) + 1/4"},
		// Laurent form.
		{"(E^2 + 1)/E", "2*cosh(x)"},
		{"x + (E^3 - 1)/E^3 - 1", ""},
		// Whole terms inside parentheses may be replaced; what surrounds them is untouched.
		{"(E + 1/E)^2", "(2*cosh(x))^2"},
		{"(((1/8)*E^4 + 1/8)/E^2)^2", "((1/4)*cosh(2*x))^2"},
	}
	for _, row := range rows {
		row := row
		t.Run(row.in, func(t *testing.T) {
			out := convertExpToHyperbolicGenerator(row.in, "x")
			if row.want != "" && out != row.want {
				t.Fatalf("convertExpToHyperbolicGenerator(%q) = %q, want %q", row.in, out, row.want)
			}
			if equal, decided := kopsaExactlyEqual(t, row.in, out, true); !decided || !equal {
				t.Fatalf("%q -> %q not exactly equivalent under E=exp(x) (equal=%v decided=%v)", row.in, out, equal, decided)
			}
		})
	}
}

// Patterns whose old rewrites were wrong: with E = exp(x), none of these may change.
func TestKopsa_GeneratorE_RewritesNeedAWholeTerm(t *testing.T) {
	unchanged := []string{
		// sum patterns glued to a coefficient, a power, a divisor or a sign
		"3*E + 1/E",
		"x*E - 1/E",
		"E + 1/E^2",
		"E^2 + 1/E^2*y",
		"y/E + 1/E",
		"2^E + 1/E",
		"-E + 1/E",
		"a - E + 1/E",
		"E + 1/E.5",
		"E^2 + 1/E^23",
		"3*(1/2)*E + 1/(2*E)",
		// ratio patterns that are the divisor of something, or carry a decimal exponent
		"y/(E^4 + 2*E^2 + 1)/(8*E^2)",
		"a/((1/8)*E^4 + 1/8)/E^2",
		"((1/8)*E^4 + 1/8)/E^2.5",
		"f((E^2 + 1))/E",
		// Laurent quotient glued to a function name, a divisor or an exponent
		"sqrt(E^2 + 1)/E",
		"a/(E^2 + 1)/E",
		"a^(E^2 + 1)/E",
		"(E^2 + 1)/E1",
		"(E^2 + 1)/Ex",
		"(E^2 + 1)/E^2.5",
	}
	for _, in := range unchanged {
		in := in
		t.Run(in, func(t *testing.T) {
			if out := convertExpToHyperbolicGenerator(in, "x"); out != in {
				// A changed answer is acceptable only if it is exactly equivalent AND is not one
				// of the old glued shapes; record it either way.
				equal, decided := kopsaExactlyEqual(t, in, out, true)
				t.Fatalf("convertExpToHyperbolicGenerator(%q) = %q, want it unchanged (exact equal=%v decided=%v)", in, out, equal, decided)
			}
		})
	}
}

// A Laurent quotient inside a call argument may be replaced as a whole; the call name is not
// glued to it. Either the input is kept or the exactly equivalent form is returned.
func TestKopsa_GeneratorE_QuotientInsideCallArgument(t *testing.T) {
	in := "sqrt((E^2 + 1)/E)"
	out := convertExpToHyperbolicGenerator(in, "x")
	if out != in && out != "sqrt(2*cosh(x))" {
		t.Fatalf("convertExpToHyperbolicGenerator(%q) = %q", in, out)
	}
}

// ---------------------------------------------------------------------------------------------
// The helpers' own boundary behaviour.
// ---------------------------------------------------------------------------------------------

func TestKopsa_StripParenthesizedE(t *testing.T) {
	rows := []struct{ in, want string }{
		{"sqrt(E^3)", "sqrt(E^3)"},
		{"arctan(E^2)", "arctan(E^2)"},
		{"sqrt(E)", "sqrt(E)"},
		{"x/(E^2)", "x/E^2"},
		{"x/(E)", "x/E"},
		{"2*(E^3)+1", "2*E^3+1"},
		{"(E)^2", "E^2"},
		{"(E^3)^2", "(E^3)^2"},
		{"a^(E^2)", "a^(E^2)"},
		{"(a)(E^2)", "(a)(E^2)"},
		{"(E^2.5)", "(E^2.5)"},
		{"(Ex)", "(Ex)"},
		{"(E^2)", "E^2"},
	}
	for _, row := range rows {
		if got := stripParenthesizedE(row.in); got != row.want {
			t.Errorf("stripParenthesizedE(%q) = %q, want %q", row.in, got, row.want)
		}
	}
}

func TestKopsa_NormalizeAndRestoreExpCalls(t *testing.T) {
	norm := []struct{ in, want string }{
		{"21/exp(2*x)", "21/E^2"},
		{"exp(x)", "E"},
		{"exp(x*3)", "E^3"},
		{"a*exp(-2*x)", "a*1/E^2"},
		{"a/exp(-2*x)", "a/exp(-2*x)"},
		{"exp(2*x)^3", "exp(2*x)^3"},
		{"exp(x)^2.5", "exp(x)^2.5"},
		{"exp(x)^2", "E^2"},
		{"(exp(x))^2", "E^2"},
		{"a^exp(x)", "a^exp(x)"},
		{"sqrt(exp(3*x))", "sqrt(E^3)"},
		{"myexp(x)", "myexp(x)"},
		{"exp(exp(x))", "exp(E)"},
		{"exp(x) + exp(2*x)", "E + E^2"},
	}
	for _, row := range norm {
		got, _ := normalizeExpCallsToE(row.in, "x")
		if got != row.want {
			t.Errorf("normalizeExpCallsToE(%q) = %q, want %q", row.in, got, row.want)
		}
	}

	restore := []struct{ in, want string }{
		{"21/E^2", "21/exp(2*x)"},
		{"1/E^2", "exp(-2*x)"},
		{"a*1/E^2", "a*exp(-2*x)"},
		{"a/1/E^2", "a/1/exp(2*x)"},
		{"E^2.5", "exp(x)^2.5"},
		{"E^2^3", "exp(x)^2^3"},
		{"E^2", "exp(2*x)"},
		{"E", "exp(x)"},
		{"sqrt(E^3)", "sqrt(exp(3*x))"},
		{"Ex + E1 + E", "Ex + E1 + exp(x)"},
	}
	for _, row := range restore {
		if got := restoreEToExpCalls(row.in, "x"); got != row.want {
			t.Errorf("restoreEToExpCalls(%q) = %q, want %q", row.in, got, row.want)
		}
	}
}

func TestKopsa_ParseScaledEDenominator_RequiresTheToken(t *testing.T) {
	declined := []string{"E1", "Ex", "2*E1", "sqrt(E^3)", "E^2.5", "E^(1/2)", "E^2+1", "xE"}
	for _, den := range declined {
		if exp, scale, ok := parseScaledEDenominator(den); ok {
			t.Errorf("parseScaledEDenominator(%q) = (%d, %v, true), want declined", den, exp, scale)
		}
	}
	if exp, scale, ok := parseScaledEDenominator("2*E^2"); !ok || exp != 2 || scale.RatString() != "2" {
		t.Errorf("parseScaledEDenominator(2*E^2) = (%d, %v, %v)", exp, scale, ok)
	}
	if exp, scale, ok := parseScaledEDenominator("(E^3)*5"); !ok || exp != 3 || scale.RatString() != "5" {
		t.Errorf("parseScaledEDenominator((E^3)*5) = (%d, %v, %v)", exp, scale, ok)
	}
}

func TestKopsa_ReplaceContext(t *testing.T) {
	type row struct {
		s          string
		start, end int
		shape      hypMatchShape
		sum        bool
		wantOK     bool
		wantWrap   bool
	}
	// "X" is the matched region in each string.
	rows := []row{
		{"X", 0, 1, hypMatchTerm, false, true, false},
		{"a*X", 2, 3, hypMatchTerm, false, true, false},
		{"a/X", 2, 3, hypMatchTerm, false, false, false},
		{"a^X", 2, 3, hypMatchTerm, false, false, false},
		{"aX", 1, 2, hypMatchTerm, false, false, false},
		{"2X", 1, 2, hypMatchTerm, false, false, false},
		{"f(X)", 2, 3, hypMatchTerm, false, true, false},
		{"fX(y)", 1, 2, hypMatchTerm, false, false, false},
		{"X^2", 0, 1, hypMatchTerm, false, false, false},
		{"X.5", 0, 1, hypMatchTerm, false, false, false},
		{"X/y", 0, 1, hypMatchTerm, false, true, false},
		{"a - X", 4, 5, hypMatchTerm, true, true, true},
		{"a + X", 4, 5, hypMatchTerm, true, true, false},
		{"a*X", 2, 3, hypMatchTerm, true, true, true},
		{"X*b", 0, 1, hypMatchTerm, true, true, true},
		{"X + b", 0, 1, hypMatchTerm, true, true, false},
		// sums
		{"X", 0, 1, hypMatchSum, false, true, false},
		{"a + X - b", 4, 5, hypMatchSum, false, true, false},
		{"a - X", 4, 5, hypMatchSum, false, false, false},
		{"a*X", 2, 3, hypMatchSum, false, false, false},
		{"X*b", 0, 1, hypMatchSum, false, false, false},
		{"X/b", 0, 1, hypMatchSum, false, false, false},
		{"X^2", 0, 1, hypMatchSum, false, false, false},
	}
	for _, r := range rows {
		wrap, ok := hypReplaceContext(r.s, r.start, r.end, r.shape, r.sum)
		if ok != r.wantOK || (ok && wrap != r.wantWrap) {
			t.Errorf("hypReplaceContext(%q, %d, %d, shape=%d, sum=%v) = (wrap=%v, ok=%v), want (wrap=%v, ok=%v)",
				r.s, r.start, r.end, r.shape, r.sum, wrap, ok, r.wantWrap, r.wantOK)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// A generated family: whatever the post-processor returns is equivalent to its input.
// ---------------------------------------------------------------------------------------------

func TestKopsa_ConvertExpToHyperbolic_FamilyIsEquivalent(t *testing.T) {
	var inputs []string
	for k := 1; k <= 6; k++ {
		ek := fmt.Sprintf("exp(%d*x)", k)
		if k == 1 {
			ek = "exp(x)"
		}
		inputs = append(inputs,
			ek+" + 1/"+ek,
			ek+" - 1/"+ek,
			fmt.Sprintf("3*%s + 1/%s", ek, ek),
			fmt.Sprintf("%d*%s - 1/%s", k+1, ek, ek),
			fmt.Sprintf("%s + 1/%s^2", ek, ek),
			fmt.Sprintf("%s^2.5", ek),
			fmt.Sprintf("%d/%s", 10*k+1, ek),
			fmt.Sprintf("sqrt(%s)", ek),
			fmt.Sprintf("arctan(%s)", ek),
			fmt.Sprintf("(1/2)*%s + 1/(2*%s)", ek, ek),
			fmt.Sprintf("(1/%d)*%s + 1/(%d*%s)", 4, ek, 4, ek),
			fmt.Sprintf("y*(%s + 1/%s)", ek, ek),
			fmt.Sprintf("y/(%s + 1/%s)", ek, ek),
			fmt.Sprintf("E*%s + E/%s", ek, ek),
			fmt.Sprintf("E^%d*%s", k, ek),
			fmt.Sprintf("(%s^2 + 1)/%s", ek, ek),
			fmt.Sprintf("(%s + 1)/(2*%s)", ek, ek),
		)
	}
	inputs = append(inputs,
		"((1/8)*exp(x)^4 + 1/8)/exp(x)^2",
		"a/((1/8)*exp(x)^4 + 1/8)/exp(x)^2",
		"y/(exp(x)^4 + 2*exp(x)^2 + 1)/(8*exp(x)^2)",
		"(exp(x)^4 + 2*exp(x)^2 + 1)/(8*exp(x)^2)",
		"3 - (exp(x)^4 + 2*exp(x)^2 + 1)/(8*exp(x)^2)",
		"(exp(x)^4 - 4*x*exp(x)^2 - 1)/(8*exp(x)^2)",
	)
	points := []float64{0.3, 0.7, -0.4}
	for _, in := range inputs {
		in := in
		t.Run(in, func(t *testing.T) {
			out := convertExpToHyperbolic(in, "x")
			if _, errs := parser.Parse(out); len(errs) > 0 {
				t.Fatalf("convertExpToHyperbolic(%q) = %q is not parseable: %v", in, out, errs)
			}
			kopsaRequireSameValue(t, in, out, points)
			if out != in {
				if equal, decided := kopsaExactlyEqual(t, in, out, false); decided && !equal {
					t.Fatalf("convertExpToHyperbolic(%q) = %q is not equivalent", in, out)
				} else if !decided {
					t.Fatalf("convertExpToHyperbolic(%q) = %q changed the input but its exactness is undecided", in, out)
				}
			}
		})
	}
}
