package polynomial

// Regression tests for Ferratica-oxmgk: the trig output string rewrites
// (trig_postprocess.go, integrate_string_postprocess.go, string_support_trig.go) were pattern
// matches on text, and
//
//   - stripUnitMultipliers took ^ and / as safe left neighbours of a removed "(1)*", so
//     diff(abs(x)^(-1)*exp(x), x) printed abs(x)^-exp(x) and x/(1)*y printed x/y;
//   - the tan-half-angle quotient rewrite replaced the substring "2*tan(x/2)/(1+tan(x/2)^2)" inside
//     a longer term: 22*tan(x/2)/(1+tan(x/2)^2) printed 2sin(x) (the value is 11*sin(x)), and
//     2*tan(x/2)/(1+tan(x/2)^2)^2 printed sin(x)^2;
//   - simplifyTanHalfAngleAnyArg deleted every space of the whole output;
//   - the TrigPostProcessor log patterns were unanchored, so 3*log(tan(x/2)+1) - log(tan(x/2)-1)
//     printed 3*log|sec(x)+tan(x)|;
//   - substituteTanHalfAngle replaced every symbol named t, capturing a user parameter t.
//
// The oracles are independent of the production safety net (acceptStringRewrite): numeric
// evaluation with the complex-AD evaluator at several points, and the structural facts of the
// output text.

import (
	"math/cmplx"
	"regexp"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

var oxmgkPoints = []float64{-0.9, -0.35, 0.4, 0.85, 1.3}

// oxmgkGluedToken matches a number glued to a function name (2sin(x)) or a sign glued as an exponent
// (x^-sin(x)): corruptions the old rewrites printed.
var oxmgkGluedToken = regexp.MustCompile(`[0-9](sin|cos|tan|sec|csc|cot|log|exp|abs|sqrt)\(|\^-[A-Za-z]`)

// oxmgkEval evaluates s and its derivative at x, with the named parameters bound.
func oxmgkEval(t *testing.T, s string, x float64, params map[string]float64) (value, deriv complex128) {
	t.Helper()
	expr, errs := parser.Parse(s)
	if len(errs) > 0 || expr == nil {
		t.Fatalf("not parseable: %q (%v)", s, errs)
	}
	expr = kopsaAbsToSqrtSquare(expr)
	env := map[string]complex128{"x": complex(x, 0), "e": complex(1.37, 0), "a": complex(0.8, 0), "y": complex(1.9, 0)}
	for name, v := range params {
		env[name] = complex(v, 0)
	}
	r, err := cdEval(expr, "x", env)
	if err != nil {
		t.Fatalf("cannot evaluate %q at x=%v: %v", s, x, err)
	}
	return r.v, r.d
}

func oxmgkClose(a, b complex128) bool {
	return cmplx.Abs(a-b) <= 1e-9*(1+cmplx.Abs(a))
}

// oxmgkRequireSameValue requires input and output to agree numerically at every point.
func oxmgkRequireSameValue(t *testing.T, input, output string, points []float64, params map[string]float64) {
	t.Helper()
	for _, x := range points {
		a, _ := oxmgkEval(t, input, x, params)
		b, _ := oxmgkEval(t, output, x, params)
		if !oxmgkClose(a, b) {
			t.Fatalf("value differs at x=%v:\n  input  %q = %v\n  output %q = %v", x, input, a, output, b)
		}
	}
}

func oxmgkRequireClean(t *testing.T, what, out string) {
	t.Helper()
	if loc := oxmgkGluedToken.FindStringIndex(out); loc != nil {
		t.Fatalf("%s = %q contains a glued token near %q", what, out, out[loc[0]:loc[1]])
	}
	if _, errs := parser.Parse(out); len(errs) > 0 {
		t.Fatalf("%s = %q is not parseable: %v", what, out, errs)
	}
}

// ---------------------------------------------------------------------------------------------
// The REPL rows, through the entry points the REPL uses.
// ---------------------------------------------------------------------------------------------

// diff(abs(x)^(-1)*exp(x), x) = ((-(abs(x)^(-2)))*x)/abs(x)*exp(x) + abs(x)^(-1)*exp(x); the old
// output ended in abs(x)^(-exp(x)).
func TestOxmgk_REPLDiffRow_UnitExponentIsNotAFactor(t *testing.T) {
	const input = "abs(x)^(-1)*exp(x)"
	out, err := DifferentiateString(input, "x")
	if err != nil {
		t.Fatalf("diff(%s): %v", input, err)
	}
	oxmgkRequireClean(t, "diff("+input+")", out)
	if strings.Contains(out, "abs(x)^(-exp(x))") || strings.Contains(out, "abs(x)^-exp(x)") {
		t.Fatalf("diff(%s) = %q still carries the corrupted exponent", input, out)
	}
	for _, x := range oxmgkPoints {
		_, want := oxmgkEval(t, input, x, nil)
		got, _ := oxmgkEval(t, out, x, nil)
		if !oxmgkClose(want, got) {
			t.Fatalf("diff(%s) = %q at x=%v: got %v, want derivative %v", input, out, x, got, want)
		}
	}
}

func TestOxmgk_REPLSimplifyRows(t *testing.T) {
	rows := []struct {
		input string
		// forbidden substrings: the exact corruptions the old code printed
		forbidden []string
		// want, when non-empty, is the exact output expected
		want string
	}{
		// 22*t/(1+t^2) with t = tan(x/2) is 11*sin(x)
		{"22*tan(x/2)/(1+tan(x/2)^2)", []string{"2sin(x)"}, ""},
		// a quotient that is divided again is not sin(x)^2
		{"abs(x)+2*tan(x/2)/(1+tan(x/2)^2)^2", []string{"sin(x)^2", "sin(x)^(2)"}, ""},
		// 3*log(..) - log(..) is not 3*(log(..) - log(..)): never log|sec+tan| glued to a 3
		{"abs(x)+3*log(tan(x/2)+1)-log(tan(x/2)-1)", []string{"log|", "|sec"}, ""},
	}
	for _, row := range rows {
		row := row
		t.Run(row.input, func(t *testing.T) {
			out, err := SimplifyStringWithRenderMode(row.input, "x", OutputSyntaxText)
			if err != nil {
				t.Fatalf("simplify(%s): %v", row.input, err)
			}
			oxmgkRequireClean(t, "simplify("+row.input+")", out)
			for _, bad := range row.forbidden {
				if strings.Contains(out, bad) {
					t.Fatalf("simplify(%s) = %q still contains the corrupted form %q", row.input, out, bad)
				}
			}
			if row.want != "" && out != row.want {
				t.Fatalf("simplify(%s) = %q, want %q", row.input, out, row.want)
			}
			oxmgkRequireSameValue(t, row.input, out, oxmgkPoints, nil)
		})
	}
}

// The coefficient of a Weierstrass quotient is carried across, not swallowed.
func TestOxmgk_REPLSimplify_CoefficientIsCarried(t *testing.T) {
	const input = "22*tan(x/2)/(1+tan(x/2)^2)"
	out, err := SimplifyStringWithRenderMode(input, "x", OutputSyntaxText)
	if err != nil {
		t.Fatalf("simplify(%s): %v", input, err)
	}
	if out != "11*sin(x)" {
		t.Fatalf("simplify(%s) = %q, want 11*sin(x)", input, out)
	}
}

// ---------------------------------------------------------------------------------------------
// stripUnitMultipliers.
// ---------------------------------------------------------------------------------------------

func TestOxmgk_StripUnitMultipliers_FunctionRows(t *testing.T) {
	rows := []struct{ in, want string }{
		// the rows of the report
		{"x^(-1)*sin(x)", "x^(-1)*sin(x)"},
		{"x/(1)*y", "x/(1)*y"},
		// pinned by TestCleanNumericCoefficients
		{"(1)*sin(x)", "sin(x)"},
		{"(-1)*cos(x)", "-cos(x)"},
		// exponents and divisors are never factors, whatever their value
		{"x^(1)*y", "x^(1)*y"},
		{"x/(-1)*y", "x/(-1)*y"},
		{"x^(-1)*(-1)*y", "x^(-1)*-y"},
		{"x^-(1)*y", "x^-(1)*y"},
		{"x/-(1)*y", "x/-(1)*y"},
		{"a^b^(-1)*c", "a^b^(-1)*c"},
		// a call's own parentheses are not a factor
		{"exp(1)*x", "exp(1)*x"},
		{"foo(-1)*x", "foo(-1)*x"},
		{"x(1)*y", "x(1)*y"},
		// real unit factors
		{"a*(1)*b", "a*b"},
		{"a+(1)*b", "a+b"},
		{"a-(1)*b", "a-b"},
		{"a*(-1)*b", "a*-b"},
		{"a+(-1)*b", "a-b"},
		{"sin((1)*x)", "sin(x)"},
		{"((1)*x)^2", "(x)^2"},
		// a binary minus before "(-1)*" would print "--": left alone
		{"a-(-1)*b", "a-(-1)*b"},
	}
	// An unknown function cannot be evaluated: these rows are checked structurally only.
	if got := stripUnitMultipliers("f(a,(-1)*b)"); got != "f(a,-b)" {
		t.Errorf("stripUnitMultipliers(f(a,(-1)*b)) = %q, want f(a,-b)", got)
	}
	for _, row := range rows {
		row := row
		t.Run(row.in, func(t *testing.T) {
			got := stripUnitMultipliers(row.in)
			if got != row.want {
				t.Fatalf("stripUnitMultipliers(%q) = %q, want %q", row.in, got, row.want)
			}
			if _, errs := parser.Parse(got); len(errs) > 0 {
				t.Fatalf("stripUnitMultipliers(%q) = %q is not parseable: %v", row.in, got, errs)
			}
			if got != row.in {
				oxmgkRequireSameValue(t, row.in, got, []float64{0.4, 0.85, 1.3}, map[string]float64{"b": 1.7, "c": 0.6})
			}
		})
	}
}

// The family: for every operator that makes the unit an exponent or a divisor, no unit is stripped;
// for every operator that makes it a factor, it is.
func TestOxmgk_StripUnitMultipliers_Family(t *testing.T) {
	for _, unit := range []string{"(1)", "(-1)"} {
		for _, op := range []string{"^", "/", "^-", "/-", "^+", "/+"} {
			in := "x" + op + unit + "*y"
			if got := stripUnitMultipliers(in); got != in {
				t.Errorf("stripUnitMultipliers(%q) = %q, want unchanged (the unit is an exponent or a divisor)", in, got)
			}
		}
	}
	for _, prefix := range []string{"", "a*", "a+", "a-", "(", "f(a,"} {
		in := prefix + "(1)*y"
		got := stripUnitMultipliers(in)
		if want := prefix + "y"; got != want {
			t.Errorf("stripUnitMultipliers(%q) = %q, want %q", in, got, want)
		}
	}
}

func TestOxmgk_CleanNumericCoefficients_PinsKept(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"(1)*sin(x)", "sin(x)"},
		{"(-1)*cos(x)", "-cos(x)"},
		{"2*1)", "2)"},
		{"x^(-1)*sin(x)", "x^(-1)*sin(x)"},
	} {
		if got := cleanNumericCoefficients(tc.in); got != tc.want {
			t.Errorf("cleanNumericCoefficients(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOxmgk_SimplifyFractionPatterns_Boundaries(t *testing.T) {
	rows := []struct{ in, want string }{
		{"(1/1)", "1"},
		{"(1/1)*y", "1*y"},
		{"x*1/1*y", "x*y"},
		{"a+1/1*y", "a+y"},
		// a call's parenthesis, a number's last digit and a divisor are not boundaries
		{"sin(1/1)", "sin(1/1)"},
		{"21/1*y", "21/1*y"},
		{"x/1/1*y", "x/1/1*y"},
		{"x^1/1*y", "x^1/1*y"},
		{"x^-1/1*y", "x^-1/1*y"},
	}
	for _, row := range rows {
		got := simplifyFractionPatterns(row.in)
		if got != row.want {
			t.Errorf("simplifyFractionPatterns(%q) = %q, want %q", row.in, got, row.want)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// The tan-half-angle quotient rewrite.
// ---------------------------------------------------------------------------------------------

func TestOxmgk_TanHalfAnyArg_WholeQuotientsOnly(t *testing.T) {
	changes := []struct{ in, want string }{
		{"2*tan(x/2)/(1+tan(x/2)^2)", "sin(x)"},
		{"(2*tan(x/2))/(1+tan(x/2)^2)", "sin(x)"},
		{"(1-tan(x/2)^2)/(1+tan(x/2)^2)", "cos(x)"},
		{"(-tan(x/2)^2+1)/(tan(x/2)^2+1)", "cos(x)"},
		{"2*tan(x/2)/(1-tan(x/2)^2)", "tan(x)"},
		{"-2*tan(x/2)/(tan(x/2)^2-1)", "tan(x)"},
		{"2*tan(x/2)/(tan(x/2)^2-1)", "-tan(x)"},
		{"(1+tan(x/2)^2)/(1-tan(x/2)^2)", "sec(x)"},
		// a coefficient is carried across, not swallowed
		{"22*tan(x/2)/(1+tan(x/2)^2)", "11*sin(x)"},
		{"3*(1-tan(x/2)^2)/(1+tan(x/2)^2)", "3*cos(x)"},
		{"tan(x/2)/(1+tan(x/2)^2)", "(1/2)*sin(x)"},
		// a T-free factor is kept
		{"y*2*tan(x/2)/(1+tan(x/2)^2)", "y*sin(x)"},
		// another angle
		{"2*tan(x)/(1+tan(x)^2)", "sin(2*x)"},
		{"2*tan(3*x/2)/(1+tan(3*x/2)^2)", "sin(3*x)"},
	}
	for _, row := range changes {
		row := row
		t.Run(row.in, func(t *testing.T) {
			got := simplifyTanHalfAngleAnyArg(row.in, "x")
			if got != row.want {
				t.Fatalf("simplifyTanHalfAngleAnyArg(%q) = %q, want %q", row.in, got, row.want)
			}
			oxmgkRequireSameValue(t, row.in, got, oxmgkPoints, map[string]float64{"y": 1.9})
		})
	}

	// Not Weierstrass images: the quotient is divided again, the powers differ, an extra term.
	unchanged := []string{
		"2*tan(x/2)/(1+tan(x/2)^2)^2",
		"2*tan(x/2)/(1+tan(x/2)^2)^2 + y",
		"abs(x)+2*tan(x/2)/(1+tan(x/2)^2)^2",
		"2*tan(x/2)/(1+tan(x/2)^3)",
		"(2*tan(x/2)+1)/(1+tan(x/2)^2)",
		"2*tan(x/2)/(1+tan(x/2)^2+y)",
		"2*tan(x/2)/(1+tan(x)^2)",
		"1/(1+tan(x/2)^2)",
		"2/(1+tan(x/2)^2)",
		"arctan(2*tan(x/2)/(1+tan(x/2)^2)^2)",
	}
	for _, in := range unchanged {
		in := in
		t.Run("unchanged "+in, func(t *testing.T) {
			if got := simplifyTanHalfAngleAnyArg(in, "x"); got != in {
				t.Fatalf("simplifyTanHalfAngleAnyArg(%q) = %q, want it unchanged", in, got)
			}
		})
	}
}

// The former pass deleted every space of the output whenever a tan( occurred.
func TestOxmgk_TanHalfAnyArg_KeepsWhitespace(t *testing.T) {
	for _, in := range []string{
		"x + tan(x/2)",
		"x + 2*tan(x/2)/(1+tan(x/2)^2)^2 + y",
		"log(tan(x/2) + 1) - log(tan(x/2) - 1)",
	} {
		if got := simplifyTanHalfAngleAnyArg(in, "x"); got != in {
			t.Errorf("simplifyTanHalfAngleAnyArg(%q) = %q, want the input untouched, whitespace included", in, got)
		}
	}
	// A rewrite that does apply leaves the rest of the sum in place.
	got := simplifyTanHalfAngleAnyArg("x + 22*tan(x/2)/(1+tan(x/2)^2) + y", "x")
	if got != "x + 11*sin(x) + y" {
		t.Errorf("simplifyTanHalfAngleAnyArg = %q, want %q", got, "x + 11*sin(x) + y")
	}
}

func TestOxmgk_TrigPostProcessor_SinCosAreWholeQuotients(t *testing.T) {
	p := NewTrigPostProcessor("x", "")
	for _, tc := range []struct{ in, want string }{
		{"2*tan(x/2)/(1+tan(x/2)^2)", "sin(x)"},
		{"(1-tan(x/2)^2)/(1+tan(x/2)^2)", "cos(x)"},
		{"22*tan(x/2)/(1+tan(x/2)^2)", "11*sin(x)"},
		{"2*tan(x/2)/(1+tan(x/2)^2)^2", "2*tan(x/2)/(1+tan(x/2)^2)^2"},
		{"abs(x)+2*tan(x/2)/(1+tan(x/2)^2)^2", "abs(x)+2*tan(x/2)/(1+tan(x/2)^2)^2"},
		// only tan(x/2): another angle is not this pass's business
		{"2*tan(x)/(1+tan(x)^2)", "2*tan(x)/(1+tan(x)^2)"},
	} {
		if got := p.simplifyTanHalfToSinCos(tc.in); got != tc.want {
			t.Errorf("simplifyTanHalfToSinCos(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

// The half-angle spelling replaces whole tan(...) calls only, reads the argument off the parsed
// expression, and leaves every other character alone.
func TestOxmgk_HalfAngleTanCalls_TextSplice(t *testing.T) {
	rows := []struct{ in, want string }{
		{"tan(x^2/2)", "((sin(x^2))/(1+cos(x^2)))"},
		{"2*tan(x^2/2)^2 + 1", "2*((sin(x^2))/(1+cos(x^2)))^2 + 1"},
		{"a  +  tan((1/2)*x^3)", "a  +  ((sin(x^3))/(1+cos(x^3)))"},
		{"tan(3*x^2/2)", "((sin(3*x^2))/(1+cos(3*x^2)))"},
		// the base variable's own half angle stays tan(x/2)
		{"tan(x/2) + tan((1/2)*x)", "tan(x/2) + tan((1/2)*x)"},
		// the angle is 2*(x^2+y/2) = 2*x^2+y, read from the parsed argument, never by trimming "/2"
		{"tan(x^2+y/2)", "((sin(2*x^2 + y))/(1+cos(2*x^2 + y)))"},
		{"tan((1/2)*x^2-1/2)", "((sin(x^2 - 1))/(1+cos(x^2 - 1)))"},
		{"tan((1/2)*x^2+3)", "((sin(x^2 + 6))/(1+cos(x^2 + 6)))"},
		// not a half angle at all
		{"tan(x^2)", "tan(x^2)"},
		{"tan(x^2/4)", "tan(x^2/4)"},
		{"tan(x^2/3-1)", "tan(x^2/3-1)"},
		// names that merely end in tan
		{"arctan(x^2/2)", "arctan(x^2/2)"},
		{"atan(x^2/2)", "atan(x^2/2)"},
		{"my_tan(x^2/2)", "my_tan(x^2/2)"},
		{"x2tan(x^2/2)", "x2tan(x^2/2)"},
	}
	for _, row := range rows {
		if got := replaceHalfAngleTanCallsText(row.in, "x"); got != row.want {
			t.Errorf("replaceHalfAngleTanCallsText(%q) = %q, want %q", row.in, got, row.want)
		}
	}
	// The identity is exact for every such angle: the check certifies the rewrite.
	for _, in := range []string{"tan(x^2/2)", "2*tan(x^2/2)^2 + 1", "tan(3*x^2/2)"} {
		out := replaceHalfAngleTanCallsText(in, "x")
		if acceptStringRewrite(in, out, "x", false) != out {
			t.Errorf("tan half-angle spelling %q -> %q was not certified", in, out)
		}
	}
}

func TestOxmgk_TanFullAngle_ReadsTheParsedArgument(t *testing.T) {
	rows := []struct {
		in    string
		angle string
		half  bool
	}{
		{"x/2", "x", true},
		{"(1/2)*x", "x", true},
		{"x*(1/2)", "x", true},
		{"3*x/2", "3*x", true},
		{"(3/2)*x", "3*x", true},
		{"-x/2", "-x", true},
		{"x", "2*x", false},
		{"2*x", "4*x", false},
		{"x/4", "(1/2)*x", false},
		// the angle is 2*inner, whatever the text ends with: x-1 for (1/2)*x-1/2, and x+6 (not x+3)
		// for (1/2)*x+3; the old text trimming returned (1/2)*x-1 and x+3
		{"(1/2)*x - 1/2", "x - 1", true},
		{"(1/2)*x + 3", "x + 6", true},
		{"x/2 - 1/2", "x - 1", true},
		{"x/2 + 1/2", "x + 1", true},
		{"x/2 - 1", "x - 2", true},
		{"x/3 - 1", "(2/3)*x - 2", false},
		{"x - 1", "2*x - 2", false},
		{"x+y/2", "2*x + y", true},
		{"x/2 - x/2 + 1", "2", false},
		{"a*x/2", "a*x", true},
	}
	for _, row := range rows {
		inner, errs := parser.Parse(row.in)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", row.in, errs)
		}
		angle, half := tanFullAngle(inner)
		if got := formatExpr(angle); got != row.angle || half != row.half {
			t.Errorf("tanFullAngle(%q) = (%q, %v), want (%q, %v)", row.in, got, half, row.angle, row.half)
		}
		// the angle is exactly twice the argument, as a value
		params := map[string]float64{"a": 0.8, "y": 1.9}
		for _, x := range []float64{-0.7, 0.4, 1.3} {
			want, _ := oxmgkEval(t, "2*("+row.in+")", x, params)
			got, _ := oxmgkEval(t, formatExpr(angle), x, params)
			if !oxmgkClose(want, got) {
				t.Errorf("tanFullAngle(%q) = %q is not 2*(%s) at x=%v: %v vs %v", row.in, formatExpr(angle), row.in, x, got, want)
			}
		}
	}
}

// diff and limit of sin/cos/tan of an affine argument: the full angle recovered from the Weierstrass
// tan(inner) is 2*inner. The text trimming it replaced returned cos((1/2)*x - 1) for
// diff(sin(x-1), x), -sin(x-1) for diff(cos(x-2), x) and cos(-1/2) for the limit of
// sin(x-1)/(x-1) at 1.
func TestOxmgk_REPLDiffLimit_AffineArguments(t *testing.T) {
	exact := []struct{ in, want string }{
		{"sin(x-1)", "cos(x - 1)"},
		{"sin(x+1)", "cos(x + 1)"},
		{"cos(x-2)", "-sin(x - 2)"},
		{"cos(2*x+3)", "-2*sin(2*x + 3)"},
	}
	for _, row := range exact {
		out, err := DifferentiateString(row.in, "x")
		if err != nil {
			t.Fatalf("diff(%s): %v", row.in, err)
		}
		if out != row.want {
			t.Errorf("diff(%s) = %q, want %q", row.in, out, row.want)
		}
	}

	// Every affine argument a*x+b, by value.
	slopes := []string{"x", "2*x", "x/2", "x/3", "(2/3)*x", "(3/2)*x", "-x", "-x/2", "3*x/4"}
	offsets := []string{"-1", "+1", "-2", "+3", "-1/2", "+1/2", "+2/3"}
	for _, fn := range []string{"sin", "cos", "tan"} {
		for _, slope := range slopes {
			for _, off := range offsets {
				in := fn + "(" + slope + off + ")"
				out, err := DifferentiateString(in, "x")
				if err != nil {
					t.Fatalf("diff(%s): %v", in, err)
				}
				oxmgkRequireClean(t, "diff("+in+")", out)
				for _, x := range []float64{-0.45, 0.3, 0.9} {
					_, want := oxmgkEval(t, in, x, nil)
					got, _ := oxmgkEval(t, out, x, nil)
					if !oxmgkClose(want, got) {
						t.Fatalf("diff(%s) = %q at x=%v: got %v, want %v", in, out, x, got, want)
					}
				}
			}
		}
	}

	for _, row := range []struct{ expr, point string }{
		{"sin(x-1)/(x-1)", "1"},
		{"sin(x+2)/(x+2)", "-2"},
		{"sin(x/2-1/2)/(x/2-1/2)", "1"},
	} {
		out, err := LimitString(row.expr, "x", row.point)
		if err != nil {
			t.Fatalf("limit(%s): %v", row.expr, err)
		}
		oxmgkRequireClean(t, "limit("+row.expr+")", out)
		got, _ := oxmgkEval(t, out, 0.5, nil)
		if !oxmgkClose(got, complex(1, 0)) {
			t.Errorf("limit(%s, x, %s) = %q = %v, want 1", row.expr, row.point, out, got)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// The log patterns of the TrigPostProcessor: antiderivative displays, whole sums only.
// ---------------------------------------------------------------------------------------------

func TestOxmgk_LogTanHalf_WholeSumsAndAntiderivativesOnly(t *testing.T) {
	const secSum = "log(tan(x/2)+1) - log(tan(x/2)-1)"

	// simplify keeps values: log|u| and log(u) differ by a constant, so no rewrite.
	if got := applyTrigSimplificationMode(secSum, "x", false); got != secSum {
		t.Errorf("value mode: %q -> %q, want unchanged", secSum, got)
	}
	// An antiderivative display may use log|sec(x)+tan(x)| (the derivatives are certified equal).
	if got := applyTrigSimplificationMode(secSum, "x", true); got != "log|sec(x)+tan(x)|" {
		t.Errorf("antiderivative mode: %q -> %q, want log|sec(x)+tan(x)|", secSum, got)
	}
	if got := applyTrigSimplificationMode("x + "+secSum, "x", true); got != "x + log|sec(x)+tan(x)|" {
		t.Errorf("antiderivative mode inside a sum: got %q", got)
	}

	// Never glued to a coefficient, a divisor, a sign or an exponent. The context check refuses a
	// sum with a neighbour that is not a plain separator; when the context allows it (a sum alone in
	// a group), the exactness check still refuses a display that is not a constant shift.
	rows := []struct{ in, want string }{
		{"3*log(tan(x/2)+1) - log(tan(x/2)-1)", "3*log(tan(x/2)+1) - log(tan(x/2)-1)"},
		{"abs(x)+3*log(tan(x/2)+1)-log(tan(x/2)-1)", "abs(x)+3*log(tan(x/2)+1)-log(tan(x/2)-1)"},
		{"log(tan(x/2)+1) - log(tan(x/2)-1)*2", "log(tan(x/2)+1) - log(tan(x/2)-1)*2"},
		{"x - log(tan(x/2)+1) - log(tan(x/2)-1)", "x - log(tan(x/2)+1) - log(tan(x/2)-1)"},
		// context allows it, the shift is a constant times 3: kept for an antiderivative
		{"3*(log(tan(x/2)+1) - log(tan(x/2)-1))", "3*(log|sec(x)+tan(x)|)"},
		// context allows it, but the display is not a constant shift of the square, the quotient
		// or the root: refused by the exactness check
		{"(log(tan(x/2)+1) - log(tan(x/2)-1))^2", "(log(tan(x/2)+1) - log(tan(x/2)-1))^2"},
		{"y/(log(tan(x/2)+1) - log(tan(x/2)-1))", "y/(log(tan(x/2)+1) - log(tan(x/2)-1))"},
		{"sqrt(log(tan(x/2)+1) - log(tan(x/2)-1))", "sqrt(log(tan(x/2)+1) - log(tan(x/2)-1))"},
	}
	for _, row := range rows {
		if got := applyTrigSimplificationMode(row.in, "x", true); got != row.want {
			t.Errorf("antiderivative mode: %q -> %q, want %q", row.in, got, row.want)
		}
		if got := applyTrigSimplificationMode(row.in, "x", false); got != row.in {
			t.Errorf("value mode changed %q to %q", row.in, got)
		}
	}
}

// A caller that names TanHalfVar asserts t = tan(x/2); the rewrite is then checked under that
// assertion. Without it, t is a free parameter and 2*t/(1+t^2) is not sin(x).
func TestOxmgk_TrigPostProcessor_TanHalfVarIsTheCallersAssertion(t *testing.T) {
	with := NewTrigPostProcessor("x", "t")
	for _, tc := range []struct{ in, want string }{
		{"2*t/(1+t^2)", "sin(x)"},
		{"(1-t^2)/(1+t^2)", "cos(x)"},
		{"11*t/(1+t^2)", "(11/2)*sin(x)"},
		{"2*t/(1+t^2)^2", "2*t/(1+t^2)^2"},
	} {
		if got := with.simplifyTanHalfToSinCos(tc.in); got != tc.want {
			t.Errorf("TanHalfVar=t: simplifyTanHalfToSinCos(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
	without := NewTrigPostProcessor("x", "")
	for _, in := range []string{"2*t/(1+t^2)", "(1-t^2)/(1+t^2)"} {
		if got := without.simplifyTanHalfToSinCos(in); got != in {
			t.Errorf("no TanHalfVar: simplifyTanHalfToSinCos(%q) = %q, want it unchanged", in, got)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// The exactness check itself.
// ---------------------------------------------------------------------------------------------

func TestOxmgk_AcceptStringRewrite(t *testing.T) {
	rows := []struct {
		name          string
		before, after string
		valueOK       bool // accepted for a value
		antiderivOK   bool // accepted for an antiderivative display
	}{
		{"sin identity", "2*tan(x/2)/(1+tan(x/2)^2)", "sin(x)", true, true},
		{"cos identity", "(1-tan(x/2)^2)/(1+tan(x/2)^2)", "cos(x)", true, true},
		{"tan of the full angle, either order", "2*tan(x/2)/(1-tan(x/2)^2)", "tan(x)", true, true},
		{"tan of the full angle, reversed", "tan(x)", "2*tan(x/2)/(1-tan(x/2)^2)", true, true},
		{"sec", "(1+tan(x/2)^2)/(1-tan(x/2)^2)", "sec(x)", true, true},
		{"wrong coefficient", "22*tan(x/2)/(1+tan(x/2)^2)", "2*sin(x)", false, false},
		{"right coefficient", "22*tan(x/2)/(1+tan(x/2)^2)", "11*sin(x)", true, true},
		{"a squared quotient is not sin^2", "2*tan(x/2)/(1+tan(x/2)^2)^2", "sin(x)^2", false, false},
		{"abs is carried as an opaque term", "abs(x)+2*tan(x/2)/(1+tan(x/2)^2)", "abs(x)+sin(x)", true, true},
		{"abs term changed", "abs(x)+sin(x)", "abs(x)+2*sin(x)", false, false},
		// the branch correction pi*floor(..) of a Weierstrass antiderivative is locally constant
		{"floor is carried as a constant", "(1/3)*arctan((5/3)*tan((1/2)*2*x) + 4/3) + (1/3)*pi*floor((2*x + pi)/(2*pi))", "(1/3)*arctan((5/3)*(sin(2*x)/(1 + cos(2*x))) + 4/3) + (1/3)*pi*floor((2*x + pi)/(2*pi))", true, true},
		{"equal subterm inside arctan", "arctan(2*tan(x/2)/(1+tan(x/2)^2)) + abs(x)", "arctan(sin(x)) + abs(x)", true, true},
		{"unequal subterm inside arctan", "arctan(2*tan(x/2)/(1+tan(x/2)^2))", "arctan(2*sin(x))", false, false},
		// a constant shift inside arctan or a power is not a constant shift of the whole
		{"constant shift inside arctan", "arctan(2/(1+tan(x/2)^2))", "arctan(cos(x))", false, false},
		{"constant shift inside a square", "(2/(1+tan(x/2)^2))^2", "cos(x)^2", false, false},
		{"constant shift times a constant", "3*(2/(1+tan(x/2)^2))", "3*cos(x)", false, true},
		{"constant shift times x is not constant", "x*(2/(1+tan(x/2)^2))", "x*cos(x)", false, false},
		{"floor argument changed", "tan(x) + pi*floor((2*x + pi)/(2*pi))", "tan(x) + pi*floor((x + pi)/(2*pi))", false, false},
		{"tan half angle of 2x spelled by sin/cos", "tan((1/2)*2*x)", "sin(2*x)/(1+cos(2*x))", true, true},
		// differ by a constant: antiderivative displays only
		{"cos up to the constant 1", "2/(1+tan(x/2)^2)", "cos(x)", false, true},
		{"x plus a constant", "x", "x+1", false, true},
		{"not a constant", "x", "x^2", false, false},
		{"log up to log|.|", "log(tan(x/2)+1) - log(tan(x/2)-1)", "log|sec(x)+tan(x)|", false, true},
		// unreadable text is never exact
		{"unparseable", "sin(x", "sin(x)", false, false},
	}
	for _, row := range rows {
		row := row
		t.Run(row.name, func(t *testing.T) {
			if got := acceptStringRewrite(row.before, row.after, "x", false) == row.after; got != row.valueOK {
				t.Errorf("value mode: accepted(%q -> %q) = %v, want %v", row.before, row.after, got, row.valueOK)
			}
			if got := acceptStringRewrite(row.before, row.after, "x", true) == row.after; got != row.antiderivOK {
				t.Errorf("antiderivative mode: accepted(%q -> %q) = %v, want %v", row.before, row.after, got, row.antiderivOK)
			}
		})
	}
}

// FinalizeOutput: the constant-shifting collapse of 2/(1+tan(x/2)^2) to cos(x) is for an
// antiderivative display only.
func TestOxmgk_FinalizeOutput_ConstantShiftIsForAntiderivativesOnly(t *testing.T) {
	const in = "-2/(1+tan(x/2)^2)"
	anti := FinalizeOutput(in, OutputFinalizeOptions{Variable: "x"})
	if anti != "-cos(x)" {
		t.Errorf("antiderivative display: %q -> %q, want -cos(x)", in, anti)
	}
	value := FinalizeOutput(in, OutputFinalizeOptions{Variable: "x", PreserveAdditiveConstants: true})
	oxmgkRequireClean(t, "value display", value)
	oxmgkRequireSameValue(t, in, value, oxmgkPoints, nil)
}

// ---------------------------------------------------------------------------------------------
// A user parameter t is not the Weierstrass generator.
// ---------------------------------------------------------------------------------------------

func TestOxmgk_SubstituteTanHalfGenerator_OnlyTheGenerator(t *testing.T) {
	got := substituteTanHalfGenerator("2*t/(u1^2+1) + u1", "x", "x", "u1")
	if strings.Contains(got, "u1") || !strings.Contains(got, "tan(x/2)") {
		t.Fatalf("generator u1 not replaced: %q", got)
	}
	if !regexp.MustCompile(`\bt\b`).MatchString(got) {
		t.Fatalf("user parameter t was replaced: %q", got)
	}
	// With no generator named, nothing is replaced: FinalizeOutput never reads t as tan(x/2).
	if got := substituteTanHalfGenerator("t + t^2", "x", "x", ""); got != "t + t^2" {
		t.Fatalf("empty generator replaced something: %q", got)
	}
	out := FinalizeOutput("t*x", OutputFinalizeOptions{Variable: "x", TrigArg: "x"})
	if strings.Contains(out, "tan") {
		t.Fatalf("FinalizeOutput read the user parameter t as tan(x/2): %q", out)
	}
}

func TestOxmgk_UserParameterT_SurvivesWeierstrassIntegrals(t *testing.T) {
	rows := []string{
		"t/(2+cos(x))",
		"t*sin(x)/(1+cos(x)^2)",
		"t/(3+sin(x))",
		"t*cos(x)/(2+sin(x))",
	}
	params := map[string]float64{"t": 0.7}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			out, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%s): %v", integrand, err)
			}
			if out == UndecidedIntegralText || IsNoElementaryAnswerOutput(out) || strings.Contains(out, "Undecided") {
				t.Fatalf("IntegrateString(%s) = %q, want an antiderivative", integrand, out)
			}
			if strings.Contains(out, "Σ") {
				// A RootSum answer is not part of the expression grammar. The parameter must stay in
				// the root polynomial and in the log argument, never read as tan(x/2).
				if len(regexp.MustCompile(`\bt\b`).FindAllString(out, -1)) < 2 || strings.Contains(out, "tan((1/2)*x)^2") || strings.Contains(out, "tan(x/2)^2") {
					t.Fatalf("IntegrateString(%s) = %q: the parameter t was lost or read as tan(x/2)", integrand, out)
				}
				return
			}
			oxmgkRequireClean(t, "integral of "+integrand, out)
			expr, _ := parser.Parse(out)
			names := make(map[string]bool)
			collectSymbolNames(expr, names)
			if !names["t"] {
				t.Fatalf("IntegrateString(%s) = %q lost the parameter t", integrand, out)
			}
			for _, x := range oxmgkPoints {
				want, _ := oxmgkEval(t, integrand, x, params)
				_, got := oxmgkEval(t, out, x, params)
				if !oxmgkClose(want, got) {
					t.Fatalf("d/dx %q at x=%v = %v, want the integrand %v (%q)", out, x, got, want, integrand)
				}
			}
		})
	}
}

// ---------------------------------------------------------------------------------------------
// Whole outputs through FinalizeOutput never carry the old corruptions.
// ---------------------------------------------------------------------------------------------

func TestOxmgk_FinalizeOutput_ValueRowsKeepTheirValue(t *testing.T) {
	rows := []string{
		"22*tan(x/2)/(1+tan(x/2)^2)",
		"abs(x)+2*tan(x/2)/(1+tan(x/2)^2)^2",
		"abs(x)+3*log(tan(x/2)+1)-log(tan(x/2)-1)",
		"abs(x)^(-1)*exp(x)",
		"x/(1)*a",
		"3*(1-tan(x/2)^2)/(1+tan(x/2)^2) + a*x",
		"x + tan(x/2) + 2*tan(x/2)/(1+tan(x/2)^2)^2",
	}
	for _, in := range rows {
		in := in
		t.Run(in, func(t *testing.T) {
			out := FinalizeOutput(in, OutputFinalizeOptions{Variable: "x", ApplyLegacyTrigSimplification: true, PreserveAdditiveConstants: true})
			oxmgkRequireClean(t, "FinalizeOutput("+in+")", out)
			oxmgkRequireSameValue(t, in, out, oxmgkPoints, nil)
		})
	}
}

// keep the ast import honest: the quotient matcher is exercised on parsed input directly.
func TestOxmgk_WeierstrassMatcher_ReadsTheParsedGrouping(t *testing.T) {
	parsed, errs := parser.Parse("(22*tan(x/2))/(1+tan(x/2)^2)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	rewritten, changed := rewriteWeierstrassQuotients(parsed, func(num, den ast.Expr) []tanGenerator {
		return collectTanCallGenerators(num, den)
	})
	if !changed || formatExpr(rewritten) != "11*sin(x)" {
		t.Fatalf("got %q (changed=%v), want 11*sin(x)", formatExpr(rewritten), changed)
	}
}
