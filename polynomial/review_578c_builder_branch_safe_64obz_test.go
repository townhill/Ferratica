package polynomial

// Ferratica-64obz: the public simplifier sent every expression through
// FieldBuilder.BuildNormalized, whose radical semantics are ALGEBRAIC (an extension y with
// y^n = f; any root of y^n = f). Public output is read as an identity on principal branches, so
// every identification that holds only up to a root of unity was a wrong answer on some real x:
//
//	sqrt(x^2) -> x                         (x < 0: |x| = -x)
//	sqrt(x)*sqrt(x+1) - sqrt(x^2+x) -> 0   (x < -1: the difference is -2*sqrt(x^2+x))
//	sqrt(1/x)*sqrt(x) -> 1                 (x < 0: -1)
//	(-8)^(1/3) -> -2                       (the principal value is 1 + i*sqrt(3))
//
// Source: Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), pdf/Corless_Jeffrey_*.pdf
// (PDF page N = journal page 27+N). Section 5.2, p.32, Aslaksen test 2: sqrt(z^2) = z only for
// arg z in (-pi/2, pi/2]; for real x, sqrt(x^2) = |x|. Theorem 5, pp.30-31:
// (z1*z2)^w = z1^w * z2^w * exp(2*pi*i*w*K(ln z1 + ln z2)), and for a POSITIVE real c,
// arg(c*z) = arg z, so sqrt(c^2*z) = c*sqrt(z) and sqrt(c*z) = sqrt(c)*sqrt(z) hold exactly.
// x^a * x^b = x^(a+b) for the SAME base always holds (exp(a Log x) exp(b Log x)).
//
// Semantics (decided by the project): variables and parameters are REAL, functions take their
// PRINCIPAL complex values (sqrt cut (-inf,0], value from above, sqrt(-1) = i; z^(p/q) =
// exp((p/q) Log z)). A simplification may be returned only if output = input for every real value of
// every symbol where both are defined.

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// b64Samples are the real sample points: both signs of x, a point between the branch points of
// sqrt(x) and sqrt(x+1), and one beyond them (x < -1 is where sqrt(x)*sqrt(x+1) != sqrt(x^2+x)),
// and |x| > pi, where the unwinding number K(i*x) of exp(i*x) is not 0.
var b64Samples = []float64{-4.5, -2.5, -1, -0.3, 0.7, 3, 4.5}

// b64IdentityMismatches evaluates input and output with principal branches at every sample and
// returns the points where both are defined and they differ. It fails the test if the output does
// not parse or evaluate where the input does (an output the evaluator cannot read proves nothing).
func b64IdentityMismatches(t *testing.T, input, output string) []string {
	t.Helper()
	inAST, outAST := ve7d1Parse(t, input), ve7d1Parse(t, output)
	var bad []string
	defined := 0
	for _, x := range b64Samples {
		want, err := ve7d1Eval(inAST, complex(x, 0))
		if err != nil || cmplx.IsInf(want) || cmplx.IsNaN(want) {
			continue // the input is not defined here (pole, log(0)): nothing to compare
		}
		got, err := ve7d1Eval(outAST, complex(x, 0))
		if err != nil {
			bad = append(bad, fmt.Sprintf("x=%v: output %q does not evaluate (%v) where the input is %v", x, output, err, want))
			continue
		}
		defined++
		if cmplx.IsInf(got) || cmplx.IsNaN(got) || cmplx.Abs(got-want) > 1e-9*math.Max(1, cmplx.Abs(want)) {
			bad = append(bad, fmt.Sprintf("x=%v: output=%v, input=%v", x, got, want))
		}
	}
	if defined == 0 && len(bad) == 0 {
		t.Fatalf("input %q is undefined at every sample point: the row tests nothing", input)
	}
	return bad
}

func b64Simplify(t *testing.T, input string) string {
	t.Helper()
	out, err := SimplifyStringWithRenderMode(input, "x", OutputSyntaxText)
	if err != nil {
		t.Fatalf("simplify(%s): %v", input, err)
	}
	return out
}

// The evaluator is the oracle of the identity tests, so check what it reads first.
func TestBranchSafeEvaluatorSemantics_64obz(t *testing.T) {
	cases := []struct {
		in   string
		x    float64
		want complex128
	}{
		{"sqrt(-1)", 0, complex(0, 1)},
		{"sqrt(x^2)", -2.5, complex(2.5, 0)},
		{"(-8)^(1/3)", 0, complex(1, math.Sqrt(3))},
		{"cbrt(-8)", 0, complex(1, math.Sqrt(3))},
		{"x^(2/3)", -1, cmplx.Exp(complex(0, 2*math.Pi/3))},
		{"(x^2)^(1/3)", -1, complex(1, 0)},
		{"sqrt(x)*sqrt(x+1)", -2.5, complex(-math.Sqrt(2.5*1.5), 0)},
		{"sqrt(x^2+x)", -2.5, complex(math.Sqrt(3.75), 0)},
		{"nthroot(4, x)", -1, cmplx.Exp(complex(0, math.Pi/4))},
	}
	for _, c := range cases {
		got, err := ve7d1Eval(ve7d1Parse(t, c.in), complex(c.x, 0))
		if err != nil {
			t.Errorf("%s at %v: %v", c.in, c.x, err)
			continue
		}
		if cmplx.Abs(got-c.want) > 1e-9 {
			t.Errorf("%s at %v = %v, want %v", c.in, c.x, got, c.want)
		}
	}
}

// b64WrongAtHead are the expressions the algebraic builder identified up to a root of unity. The
// first six are the confirmed cases; the rest are the same family (perfect powers with a signed
// root, partial extraction, Kummer-dependent reuse, reciprocal reuse, base-free radicand reuse).
var b64WrongAtHead = []string{
	"sqrt(x^2)",
	"sqrt((x-2)^2)",
	"sqrt(4*x^2)",
	"(x^2)^(1/2)",
	"(x^3)^(1/3)",
	"sqrt(x)*sqrt(x+1)-sqrt(x^2+x)",
	// perfect powers
	"sqrt(9*x^2)",
	"(x^4)^(1/4)",
	"(x^6)^(1/3)",
	"(x^3)^(1/3)*2",
	"sqrt(x^4)",
	"sqrt(sqrt(x^4))",
	"sqrt((x+1)^2)",
	"sqrt(x^2+2*x+1)",
	"sqrt(x^2)/x",
	"sqrt(x^2)*x",
	"sqrt(x^2)*sqrt(x)",
	"(-8)^(1/3)",
	"(x^3)^(2/3)",
	"x^(2/3)-(x^2)^(1/3)",
	// partial extraction must stay exact or stay put
	"sqrt(x^3)",
	"sqrt(x^2*(x+1))",
	"sqrt(x^2)*sqrt(x+1)-sqrt(x^2*(x+1))",
	"sqrt((x^2+1)^2)",
	// reciprocal and quotient reuse
	"sqrt(1/x)*sqrt(x)",
	"sqrt(x)*sqrt(1/x)",
	"sqrt(1/x)-1/sqrt(x)",
	"sqrt(x+1)*sqrt(1/(x+1))",
	"sqrt(x)/sqrt(x+1)-sqrt(x/(x+1))",
	"sqrt(x^2+x)/sqrt(x)",
	"sqrt(x)*sqrt(x-1)-sqrt(x^2-x)",
	"sqrt(x+1)*sqrt(x-1)-sqrt(x^2-1)",
	// the same identifications through other spellings of the radicand
	"sqrt(x)*sqrt(x^3)",
	"sqrt(x^3)-x^(3/2)",
	"x^(3/2)-sqrt(x^3)",
	"(x^4)^(2/5)*5",
	"(-x)^(2/3)-x^(2/3)",
	"(1/x)^(1/2)*x^(1/2)",
	"exp(log(x^2)/2)",
	"atan(sqrt(x^2))",
	"log(sqrt(x^2))",
	"sqrt(x^(2*x))",
	"sqrt(-1)*sqrt(x^2)",
	"sqrt(1+sqrt(x))*sqrt(1-sqrt(x))-sqrt(1-x)",
	// trig and hyperbolic perfect squares are absolute values on the real line
	"sqrt(1-sin(x)^2)",
	"sqrt(1-cos(x)^2)",
	"sqrt(1+sin(x))",
	"sqrt(1-cos(x))",
	"sqrt(sin(x)^2)",
	"sqrt(cos(x)^2)",
	"sqrt(sec(x)^2)",
	"sqrt(4*sin(x)^2)",
	"sqrt(cot(x))*sqrt(tan(x))",
	"sin(x)*sqrt(1-sin(x)^2)",
	"sqrt(sinh(x)^2)",
	// exp(a)^n = exp(n*a) for a non-integer n needs the unwinding number K(a) = 0
	"exp(i*x)^(3/5)",
	"exp(2*i*x)^(3/7)",
	"sqrt(exp(2*i*x))",
	"sqrt(exp(i*x)^2)",
}

// b64ExactControls are exact on every branch (a positive constant, the same base, an exponential,
// a positive constant factor) and must still hold as identities.
var b64ExactControls = []string{
	"sqrt(4)",
	"sqrt(8)",
	"sqrt(2)*sqrt(3)",
	"sqrt(1/4)",
	"sqrt(exp(2*x))",
	"sqrt(4*x)",
	"sqrt(x/9)",
	"sqrt(x)*sqrt(4)",
	"sqrt(2*x)/sqrt(2)",
	"sqrt(2)*sqrt(x)",
	"sqrt(x)*sqrt(x)",
	"x^(1/3)*x^(1/3)",
	"x^(3/2)/x",
	"x^(2/3)*x^(1/3)",
	"x^(1/6)*x^(1/3)",
	"x^(5/2)",
	"sqrt(sqrt(x))",
	"sqrt(x)^3",
	"sqrt(x^2)^2",
	"sqrt(x)^2",
	"x^2-x^2",
	"(x^2-1)/(x-1)",
	"sqrt(4*exp(x)^2)",
	"sqrt(exp(x)^2)",
	"sqrt(exp(-x))*sqrt(exp(x))",
	"sqrt(exp(x))*sqrt(exp(x))",
	"exp(x/2)-sqrt(exp(x))",
	"(exp(x)^2)^(1/2)",
	"exp(x)^(3/2)",
	"sqrt(-1)*sqrt(-1)",
	"sqrt(-4)/sqrt(-1)",
	"sqrt(-x)*sqrt(x)",
	"sqrt(1-tanh(x)^2)",
	"sqrt(x^2+1)*sqrt(x^2+1)",
	"sqrt(2*x)*sqrt(x)",
	"sqrt(x^4)",
	"sqrt(x^2+1)*sqrt(x^2+2)-sqrt((x^2+1)*(x^2+2))",
	"sqrt(1/(x^2+1))-1/sqrt(x^2+1)",
	"sqrt((x^2+1)^2)",
	"sqrt(1-x)*sqrt(1+x)-sqrt(1-x^2)",
	"asin(x)*sqrt(1-x)*sqrt(1+x)",
	"sqrt(3)*sqrt(2*x)-sqrt(6*x)",
	"sqrt(2)*sqrt(exp(x))-sqrt(2*exp(x))",
	"(exp(3*x))^(1/3)",
	"sqrt(exp(2*x)+2*exp(x)+1)",
	"(x^(1/2))^(1/2)",
	"(x^(2/3))^(1/2)",
	"sqrt(sqrt(x+1))",
	"exp(x)^(1/2)*exp(x)^(1/2)",
	"exp(i*x)^2",
	"exp(x)^(3/5)",
	"exp(x^2+1)^(2/7)",
	"exp(i*x)*exp(i*x)",
}

func TestSimplifyRadicalsPreserveThePrincipalValue_64obz(t *testing.T) {
	for _, group := range []struct {
		name string
		rows []string
	}{{"wrong at HEAD", b64WrongAtHead}, {"exact controls", b64ExactControls}} {
		for _, in := range group.rows {
			t.Run(group.name+"/"+in, func(t *testing.T) {
				out := b64Simplify(t, in)
				if bad := b64IdentityMismatches(t, in, out); len(bad) != 0 {
					t.Errorf("simplify(%s) = %q is not the same function on the real line:\n  %s", in, out, strings.Join(bad, "\n  "))
				}
			})
		}
	}
}

// The family behind the confirmed cases: s^n under an n-th root for every shape of s whose sign
// is not decided (x, shifted x, a scaled x), for several n, and the same radicals multiplied by
// positive constants. Every row must stay the same function.
func TestSimplifyRadicalFamiliesPreserveThePrincipalValue_64obz(t *testing.T) {
	var rows []string
	for _, s := range []string{"x", "(x+1)", "(x-2)", "(3*x)", "(1-x)", "(2*x+3)"} {
		for _, n := range []int{2, 3, 4, 5, 6} {
			rows = append(rows, fmt.Sprintf("(%s^%d)^(1/%d)", s, n, n))
			rows = append(rows, fmt.Sprintf("(%s^%d)^(2/%d)*5", s, n, n+1))
		}
		rows = append(rows,
			fmt.Sprintf("sqrt(%s^2)", s),
			fmt.Sprintf("sqrt(4*%s^2)", s),
			fmt.Sprintf("sqrt(%s^2)+sqrt(%s)*sqrt(%s)", s, s, s),
			fmt.Sprintf("sqrt(%s)*sqrt(1/%s)", s, s),
			fmt.Sprintf("sqrt(1/%s)-%s^(-1/2)", s, s),
			fmt.Sprintf("sqrt(%s)*sqrt(x^2+5)-sqrt(%s*(x^2+5))", s, s),
		)
	}
	for _, c := range []int{2, 3, 5, 7} {
		rows = append(rows,
			fmt.Sprintf("sqrt(%d*x)", c),
			fmt.Sprintf("sqrt(x/%d)", c),
			fmt.Sprintf("sqrt(%d*x)*sqrt(%d)", c, c+1),
			fmt.Sprintf("sqrt(%d*exp(x)^2)", c*c),
			fmt.Sprintf("sqrt(%d*x^2)", c*c),
		)
	}
	for _, in := range rows {
		t.Run(in, func(t *testing.T) {
			out, err := SimplifyStringWithRenderMode(in, "x", OutputSyntaxText)
			if err != nil {
				t.Fatalf("simplify(%s): %v", in, err)
			}
			if bad := b64IdentityMismatches(t, in, out); len(bad) != 0 {
				t.Errorf("simplify(%s) = %q is not the same function on the real line:\n  %s", in, out, strings.Join(bad, "\n  "))
			}
		})
	}
}

// The exact controls must still simplify: the fix may not pass by bypassing every radical. The
// expected strings are what HEAD (ea86283c5) printed for these inputs.
func TestSimplifyExactRadicalControlsStillSimplify_64obz(t *testing.T) {
	for _, c := range []struct{ in, want string }{
		{"sqrt(4)", "2"},
		{"sqrt(8)", "sqrt(8)"},
		{"sqrt(2)*sqrt(3)", "sqrt(6)"},
		{"sqrt(1/4)", "1/2"},
		{"sqrt(exp(2*x))", "exp(x)"},
		{"sqrt(4*x)", "sqrt(4*x)"},
		{"sqrt(x)*sqrt(x)", "x"},
		{"x^(1/3)*x^(1/3)", "cbrt(x)^2"},
		{"x^(3/2)/x", "sqrt(x)"},
		{"sqrt(sqrt(x))", "x^(1/4)"},
		{"x^2-x^2", "0"},
		{"(x^2-1)/(x-1)", "x + 1"},
		{"sqrt(4*exp(x)^2)", "2*exp(x)"},
		{"sqrt(exp(x)^2)", "exp(x)"},
		{"sqrt(exp(x))*sqrt(exp(x))", "exp(x)"},
		{"x^(2/3)*x^(1/3)", "x"},
		{"x^(1/6)*x^(1/3)", "sqrt(x)"},
		{"sqrt(x)^2", "x"},
		{"sqrt(1-x)*sqrt(1+x)", "sqrt(1 - x^2)"},
		{"sqrt(1-x)*sqrt(1+x)-sqrt(1-x^2)", "0"},
		{"sqrt(x^2+1)*sqrt(x^2+1)", "x^2 + 1"},
	} {
		if got := b64Simplify(t, c.in); ve7d1Compact(got) != ve7d1Compact(c.want) {
			t.Errorf("simplify(%s) = %q, want %q", c.in, got, c.want)
		}
	}
}

// Where the radicand's sign IS decided the perfect-power extraction stays: exp(u) is positive for
// real u, a positive rational constant is positive, an even power is non-negative, and under an
// EVEN root a negative constant gives its absolute value.
func TestSimplifyExtractsRootsOfProvablyPositiveRadicands_64obz(t *testing.T) {
	for _, c := range []struct{ in, want string }{
		{"sqrt(exp(2*x))", "exp(x)"},
		{"sqrt(9*exp(2*x))", "3*exp(x)"},
		{"sqrt((-3*exp(x))^2)", "3*exp(x)"},
		{"(exp(3*x))^(2/3)", "exp(2*x)"},
		{"(exp(4*x))^(1/4)", "exp(x)"},
		{"sqrt((-3)^2)", "3"},
		{"sqrt(16)", "4"},
		{"(8)^(1/3)", "2"},
		{"(1/8)^(1/3)", "1/2"},
		{"4^(3/2)", "8"},
		{"sqrt(x^4)", "x^2"},
		{"sqrt(x^8)", "x^4"},
		{"(x^6)^(1/3)", "x^2"},
		{"sqrt((x^2+1)^2)", "x^2 + 1"},
		{"sqrt(4*(x^2+1)^2)", "2*x^2 + 2"},
	} {
		got := b64Simplify(t, c.in)
		if ve7d1Compact(got) != ve7d1Compact(c.want) {
			t.Errorf("simplify(%s) = %q, want %q", c.in, got, c.want)
		}
		if bad := b64IdentityMismatches(t, c.in, got); len(bad) != 0 {
			t.Errorf("simplify(%s) = %q is not the same function:\n  %s", c.in, got, strings.Join(bad, "\n  "))
		}
	}
}

// b64Build builds expr in a FieldBuilder with or without the branch-safe option, the way the
// public simplifier does (BuildNormalized), without any AST rewriting in front. The result is
// reduced modulo the tower's minimal polynomials (sqrt(x)^2 is x), as the CAS pipeline does next.
func b64Build(t *testing.T, expr string, branchSafe bool) (*RationalFunc, error) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	fb := NewFieldBuilder("x")
	fb.SetBranchSafeRadicals(branchSafe)
	rf, err := fb.BuildNormalized(parsed)
	if err != nil {
		return nil, err
	}
	if fieldHasAlgebraicExtension(fb.Field) {
		if reduced, rerr := ReduceRationalFuncModuloField(rf, fb.Field); rerr == nil && reduced != nil {
			rf = reduced
		}
	}
	return rf, nil
}

// Every radical identification that holds only up to a root of unity is refused by the branch-safe
// builder with errBranchUnsafeRadical, and still made by the default builder (the integration
// pipeline, the verifiers and the internal SimplifyString need the algebraic identifications).
func TestBuilderBranchSafeRefusesAlgebraicRadicalIdentifications_64obz(t *testing.T) {
	for _, c := range []struct {
		expr      string
		algebraic string // what the default builder returns, when it is a plain polynomial
	}{
		// perfect-power extraction: sqrt(s^2) is |s|
		{"sqrt(x^2)", "x"},
		{"sqrt((x-2)^2)", "x - 2"},
		{"sqrt(4*x^2)", "2*x"},
		{"(x^2)^(1/2)", "x"},
		{"(x^3)^(1/3)", "x"},
		{"(x^4)^(1/4)", "x"},
		{"sqrt(sqrt(x^4))", "x"},
		{"sqrt(x^6)", "x^3"},
		{"(x^3)^(2/3)", "x^2"},
		// a negative real has no real odd root: (-8)^(1/3) = 1 + i*sqrt(3), not -2
		{"(-8)^(1/3)", "-2"},
		{"(-1/8)^(1/3)", "-1/2"},
		{"(-8)^(2/3)", "4"},
		// Kummer-dependent reuse as a product, a quotient, a power
		{"sqrt(x)*sqrt(x+1)*sqrt(x^2+x)", "x^2 + x"},
		{"sqrt(x)*sqrt(x^2+x)*sqrt(x+1)", "x^2 + x"},
		{"sqrt(x)*sqrt(x^3)", "x^2"},
		{"sqrt(x^3)*sqrt(x)", "x^2"},
		// reciprocal reuse
		{"sqrt(x)*sqrt(1/x)", "1"},
		{"sqrt(1/x)*sqrt(x)", "1"},
		{"sqrt(x+1)*sqrt(1/(x+1))", "1"},
		// base^(p/q) and (base^p)^(1/q) share a radicand and differ for a negative base
		{"x^(2/3)*(x^2)^(1/3)", ""},
		// sqrt(1-tanh(u)^2) = sech(u) needs a real u
		{"sqrt(1-tanh(sqrt(-x))^2)", ""},
		// exp(x*log(x)) = x^x is not positive for x < 0
		{"sqrt(x^(2*x))", ""},
	} {
		t.Run(c.expr, func(t *testing.T) {
			if _, err := b64Build(t, c.expr, true); !errors.Is(err, errBranchUnsafeRadical) {
				t.Errorf("branch-safe build of %s: err = %v, want errBranchUnsafeRadical", c.expr, err)
			}
			rf, err := b64Build(t, c.expr, false)
			if err != nil {
				t.Fatalf("default build of %s: %v", c.expr, err)
			}
			if got := rf.Simplify(); c.algebraic != "" && ve7d1Compact(got.String()) != ve7d1Compact(c.algebraic) {
				t.Errorf("default build of %s = %s, want the algebraic identification %s", c.expr, got.String(), c.algebraic)
			}
		})
	}
}

// What is exact on every branch is built without refusal: positive constants, exponentials, the
// same base, a positive factor, a merge sqrtMergeIsBranchSafe decides, a non-negative root.
func TestBuilderBranchSafeAcceptsExactRadicalRewrites_64obz(t *testing.T) {
	for _, c := range []struct{ expr, want string }{
		{"sqrt(4)", "2"},
		{"sqrt(9*exp(2*x))", "3*t1"},
		{"sqrt((-3*exp(x))^2)", "3*t1"},
		{"sqrt(x^4)", "x^2"},
		{"sqrt(x^8)", "x^4"},
		{"sqrt((x^2+1)^2)", "x^2 + 1"},
		{"(x^6)^(1/3)", "x^2"},
		{"(8)^(1/3)", "2"},
		{"(27/8)^(2/3)", "9/4"},
		{"4^(3/2)", "8"},
		{"sqrt(x)*sqrt(x)", "x"},
		{"x^(3/2)/x", ""},
		{"sqrt(sqrt(x))", ""},
		{"x^(1/3)*x^(1/3)*x^(1/3)", "x"},
		{"x^(1/6)*x^(1/3)", ""},
		{"sqrt(2)*sqrt(3)*sqrt(6)", "6"},
		{"sqrt(2*x)*sqrt(3)*sqrt(6*x)", ""},
		{"sqrt(1-x)*sqrt(1+x)*sqrt(1-x^2)", "-x^2 + 1"},
		{"sqrt(1/(x^2+1))*sqrt(x^2+1)", "1"},
		{"sqrt(exp(x))*sqrt(exp(x))", "t1"},
		{"sqrt(exp(-x))*sqrt(exp(x))", "1"},
		{"sqrt(x)*sqrt(4)", ""},
		{"sqrt(1-tanh(x)^2)", ""},
	} {
		t.Run(c.expr, func(t *testing.T) {
			rf, err := b64Build(t, c.expr, true)
			if err != nil {
				t.Fatalf("branch-safe build of %s: %v", c.expr, err)
			}
			if c.want != "" && ve7d1Compact(rf.Simplify().String()) != ve7d1Compact(c.want) {
				t.Errorf("branch-safe build of %s = %s, want %s", c.expr, rf.Simplify().String(), c.want)
			}
		})
	}
}

// The option is OFF by default and a builder that did not ask for it keeps its algebraic radicals:
// integration, verification and the internal SimplifyString are unchanged.
func TestBuilderBranchSafeRadicalsAreOffByDefault_64obz(t *testing.T) {
	if NewFieldBuilder("x").branchSafeRadicals {
		t.Fatal("branchSafeRadicals must default to false")
	}
	out, err := SimplifyString("sqrt(x^2)", "x")
	if err != nil || ve7d1Compact(out) != "x" {
		t.Errorf("SimplifyString(sqrt(x^2)) = %q (%v); the internal simplifier keeps the algebraic identification", out, err)
	}
	out, err = SimplifyString("sqrt(x)*sqrt(x+1)-sqrt(x^2+x)", "x")
	if err != nil || ve7d1Compact(out) != "0" {
		t.Errorf("SimplifyString(sqrt(x)*sqrt(x+1)-sqrt(x^2+x)) = %q (%v); the internal simplifier keeps the algebraic identification", out, err)
	}
	out, err = SimplifyString("sqrt(1-sin(x)^2)", "x")
	if err != nil || ve7d1Compact(out) != "cos(x)" {
		t.Errorf("SimplifyString(sqrt(1-sin(x)^2)) = %q (%v); the internal simplifier keeps the Pythagorean rewrite", out, err)
	}
}

// A refused radical nested inside other calls and operators must stay a bypass, never surface as a
// conversion error: every wrapper keeps errBranchUnsafeRadical visible to errors.Is.
func TestSimplifyRefusedRadicalNestedInOtherExpressionsStaysAnIdentity_64obz(t *testing.T) {
	wrappers := []string{
		"sin(%s)", "cos(%s)", "tan(%s)", "exp(%s)", "log(%s)", "atan(%s)", "sinh(%s)", "tanh(%s)",
		"sqrt(%s)", "(%s)^3", "(%s)^(1/3)", "1/(%s)", "x*(%s)", "(%s)+x", "(%s)/(x+7)", "exp(x)*(%s)",
		"(%s)*(%s)", "log(1+(%s)^2)", "atan(1+(%s)^2)",
	}
	for _, core := range []string{"sqrt(x^2)", "(x^3)^(1/3)", "sqrt(x)*sqrt(x+1)-sqrt(x^2+x)", "sqrt(1/x)*sqrt(x)", "(-8)^(1/3)"} {
		for _, w := range wrappers {
			in := strings.ReplaceAll(w, "%s", "("+core+")")
			t.Run(in, func(t *testing.T) {
				out, err := SimplifyStringWithRenderMode(in, "x", OutputSyntaxText)
				if err != nil {
					t.Fatalf("simplify(%s): %v", in, err)
				}
				if bad := b64IdentityMismatches(t, in, out); len(bad) != 0 {
					t.Errorf("simplify(%s) = %q is not the same function on the real line:\n  %s", in, out, strings.Join(bad, "\n  "))
				}
			})
		}
	}
}

// The sign proofs behind the perfect-power extraction.
func TestBuilderProvableSignOfRadicands_64obz(t *testing.T) {
	const (
		pos    = signPos
		neg    = signNeg
		nonNeg = signZero | signPos
		any3   = signAny
		none   = signSet(0)
	)
	for _, c := range []struct {
		expr string
		want signSet
	}{
		{"3", pos},
		{"-3", neg},
		{"exp(x)", pos},
		{"-exp(x)", neg},
		{"2*exp(x)^2+1", pos},
		{"exp(x)-1", any3},
		{"exp(2*x)/exp(x)", pos},
		{"x", any3},
		{"x^2", nonNeg},
		{"x^2+1", pos},
		{"x^4+3*x^2+2", pos},
		{"x^2-1", any3},
		{"x^3", any3},
		{"x*exp(x)", any3},
		{"x^2*exp(x)", nonNeg},
		{"-(x^2+1)", neg},
		{"pi", pos},
		{"pi*x^2", nonNeg},
		{"sqrt(exp(x))", pos},
		{"sqrt(x)", none},
		{"exp(x*log(x))", none},
		{"exp(sqrt(x))", none},
	} {
		t.Run(c.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(c.expr)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			// The radical generators are recorded only under the option.
			fb := NewFieldBuilder("x")
			fb.SetBranchSafeRadicals(true)
			rf, err := fb.BuildNormalized(parsed)
			if err != nil {
				t.Fatalf("build: %v", err)
			}
			if got := fb.signOfRationalFunc(rf); got != c.want {
				t.Errorf("sign set of %s = %03b, want %03b", c.expr, got, c.want)
			}
		})
	}
}

// (a^m)^n = a^(m*n) on principal branches only for an integer n, for |m| <= 1 (m in (-1, 1]), or a
// positive base (Corless-Jeffrey Theorem 5(c)).
func TestNestedPowerMergeIsExact_64obz(t *testing.T) {
	x := ast.NewVariable("x")
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	for _, c := range []struct {
		name string
		base ast.Expr
		m, n [2]int64
		want bool
	}{
		{"integer outer exponent", x, [2]int64{2, 1}, [2]int64{3, 1}, true},
		{"fractional inner, integer outer", x, [2]int64{1, 2}, [2]int64{4, 1}, true},
		{"inner |m| <= 1", x, [2]int64{1, 2}, [2]int64{1, 3}, true},
		{"inner m = 1", x, [2]int64{1, 1}, [2]int64{1, 3}, true},
		{"inner m = 2/3", x, [2]int64{2, 3}, [2]int64{1, 2}, true},
		{"inner m = -1/2", x, [2]int64{-1, 2}, [2]int64{1, 3}, true},
		{"inner m = -1 is not", x, [2]int64{-1, 1}, [2]int64{1, 2}, false},
		{"(x^2)^(1/2)", x, [2]int64{2, 1}, [2]int64{1, 2}, false},
		{"(x^4)^(2/5)", x, [2]int64{4, 1}, [2]int64{2, 5}, false},
		{"(x^3)^(1/2)", x, [2]int64{3, 1}, [2]int64{1, 2}, false},
		{"positive base", two, [2]int64{2, 1}, [2]int64{1, 2}, true},
		{"exp base", ast.NewCall("exp", x), [2]int64{4, 1}, [2]int64{1, 3}, true},
	} {
		got := nestedPowerMergeIsExact(c.base, big.NewRat(c.m[0], c.m[1]), big.NewRat(c.n[0], c.n[1]))
		if got != c.want {
			t.Errorf("%s: nestedPowerMergeIsExact = %v, want %v", c.name, got, c.want)
		}
	}
}

// The output rewrites that take sqrt(1-sin(u)^2) to cos(u) are skipped in branch-safe mode only.
func TestOutputSimplifierKeepsAbsoluteValueSquareRootsInBranchSafeMode_64obz(t *testing.T) {
	for _, in := range []string{"sqrt(1-sin(x)^2)", "sqrt(1-cos(x)^2)", "sqrt(1-cos(2*x)^2)"} {
		parsed := ve7d1Parse(t, in)
		if got := ast.Format(simplifyOutputASTMode(parsed, "x", true)); got != ast.Format(parsed) {
			t.Errorf("branch-safe output simplification rewrote %s to %s", in, got)
		}
		if got := ast.Format(simplifyOutputAST(parsed, "x")); got == ast.Format(parsed) {
			t.Errorf("the default output simplification should still rewrite %s (integration relies on it)", in)
		}
	}
}
