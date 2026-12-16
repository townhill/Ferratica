package polynomial

import (
	"math/cmplx"
	"math/rand"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-cavur: computeDerivative's product and quotient rules glued the text of
// their operands with astToString, which ignores operator precedence ((a+b)*c printed as
// "a + b*c"), so
//
//	D (a+b)*sin(x)  came out as  a + b*(cos(x))      (correct: (a+b)*cos(x))
//	D sin(x)*(a+b)  came out as  (cos(x))*a + b      (correct: cos(x)*(a+b))
//
// The tests below pin the mathematics, not the text: the derivative must EVALUATE to the
// independent complex-dual-number derivative (cdEval) of the original expression at random
// parameter values, whatever shape the operands take.

func cavurParse(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q failed: %v", s, errs)
	}
	return e
}

// cavurAD returns (value, d/dx) of the expression at the environment, by forward-mode AD.
func cavurAD(t *testing.T, e ast.Expr, env map[string]complex128) (complex128, complex128, error) {
	t.Helper()
	d, err := cdEval(e, "x", env)
	return d.v, d.d, err
}

func cavurEnv(rng *rand.Rand, params []string, x float64) map[string]complex128 {
	env := map[string]complex128{"x": complex(x, 0)}
	for _, p := range params {
		// Away from 0 and 1, and distinct, so that a+b, a-b, c-d, ... are all nonzero.
		env[p] = complex(0.35+rng.Float64()*1.9, 0)
	}
	return env
}

func TestComputeDerivativeProductQuotientGroupOperands_cavur(t *testing.T) {
	params := []string{"a", "b", "c", "d"}
	exprs := []string{
		// the two reported cases
		"(a+b)*sin(x)",
		"sin(x)*(a+b)",
		// differences, negations
		"(a-b)*x^2",
		"x^2*(a-b)",
		"-(a+b)*exp(x)",
		"exp(x)*(-(a+b))",
		"(-(a+b))*exp(x)",
		"-(a-b)*sin(x)",
		// quotients, constant on either side
		"(a+b)/sin(x)",
		"sin(x)/(a-b)",
		"sin(x)/((a+b)*(c-d))",
		"x/((a+b)*c)",
		"sin(x)/((a-b)/(c+d))",
		"(a+b)/((c-d)*sin(x))",
		"((a+b)*sin(x))/(c-d)",
		// both sides depend on x
		"(x+1)*(x-1)",
		"(x+1)/(x-1)",
		"(x-1)/(x+1)",
		"(x+a)*(x-b)",
		"(x+a)/(x-b)",
		"(x^2+a)*(x-b)/(x+c)",
		// powers whose base or exponent is a sum
		"x^(a+b)",
		"(a+b)^x",
		"(a-b)^(2*x)",
		"x^(a-b)*(c+d)",
		"(c+d)*x^(a-b)",
		// nested products and quotients of sums
		"(a+b)*((c-d)*sin(x))",
		"((a+b)*x)*((c+d)*cos(x))",
		"(a+b)*(c+d)*sin(x)",
		"sin(x)*(a+b)*(c-d)",
		"(a+b)*sin(x)*(c-d)",
		"(a+b)*(c-d)*(x+1)",
		"(a-b)*(x+1)*(x-1)",
		"(a+b)*((c-d)*(x+1)/(x-1))",
		"((a+b)*(x+1))/((c-d)*(x-1))",
		"(a+b)*(c+d)*x",
		"x*(a+b)*(c+d)",
		"(a+b)*(c-d)/(x+1)",
		"(x+1)/((a+b)*(c-d))",
		"((a+b)/(c-d))*sin(x)",
		"sin(x)*((a+b)/(c-d))",
		"((a+b)/(c-d))/sin(x)",
		"sin(x)/((a+b)/(c-d))",
		// rational literals as operands
		"(1/2)*(a+b)*sin(x)",
		"sin(x)*(1/2)",
		"sin(x)/(1/2)",
		"(a+b)*sin(x)/2",
		"x^(1/2)*(a+b)",
		// special-function operand
		"(a+b)*erf(x)",
		"erf(x)*(a-b)",
		"(a+b)/erf(x)",
		"erf(x)/(a-b)",
	}
	points := []float64{0.45, 1.7, 2.65, 0.9}
	for _, src := range exprs {
		src := src
		t.Run(src, func(t *testing.T) {
			e := cavurParse(t, src)
			d := computeDerivative(e, "x")
			if strings.TrimSpace(d) == "" {
				t.Fatalf("computeDerivative(%s) returned no text", src)
			}
			de, errs := parser.Parse(d)
			if len(errs) > 0 || de == nil {
				t.Fatalf("computeDerivative(%s) = %q does not parse: %v", src, d, errs)
			}
			rng := rand.New(rand.NewSource(20261007))
			checked := 0
			for _, x := range points {
				env := cavurEnv(rng, params, x)
				_, want, err := cavurAD(t, e, env)
				if err != nil {
					continue // the independent evaluator cannot evaluate this point
				}
				got, _, err := cavurAD(t, de, env)
				if err != nil {
					t.Fatalf("D %s = %q: evaluator failed at %v: %v", src, d, env, err)
				}
				checked++
				if cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
					t.Errorf("D %s = %q evaluates to %v at x=%v (params %v), want %v", src, d, got, x, env, want)
				}
			}
			if checked == 0 {
				t.Fatalf("no sample point could be evaluated for %s", src)
			}
		})
	}
}

// The reported strings themselves: the text for the two named cases must no longer be the
// precedence-blind concatenation.
func TestComputeDerivativeReportedCases_cavur(t *testing.T) {
	for _, src := range []string{"(a+b)*sin(x)", "sin(x)*(a+b)"} {
		d := computeDerivative(cavurParse(t, src), "x")
		if strings.Contains(strings.ReplaceAll(d, " ", ""), "a+b*") || strings.Contains(strings.ReplaceAll(d, " ", ""), "*a+b") {
			t.Errorf("D %s = %q still glues the sum a+b into a product", src, d)
		}
	}
}

// Atomic operands must not gain parentheses: the text of the everyday cases is unchanged.
func TestComputeDerivativeAtomicOperandsStayBare_cavur(t *testing.T) {
	cases := []struct{ src, want string }{
		// The shortcut forms for a constant factor: <factor>*(<derivative>), (<derivative>)*<factor>
		// and (<derivative>)/(<denominator>). The factor is a bare symbol or integer here.
		{"a*sin(x)", "a*(cos(x))"},
		{"2*sin(x)", "2*(cos(x))"},
		{"sin(x)*a", "(cos(x))*a"},
		{"sin(x)*2", "(cos(x))*2"},
		{"sin(x)/a", "(cos(x))/(a)"},
		{"sin(x)/2", "(cos(x))/(2)"},
		{"1/a", "0"},
	}
	for _, tt := range cases {
		got := strings.ReplaceAll(computeDerivative(cavurParse(t, tt.src), "x"), " ", "")
		if got != tt.want {
			t.Errorf("D %s = %q, want %q", tt.src, got, tt.want)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// astToString is faithful: its text parses back to the tree it was printed from.
// ---------------------------------------------------------------------------------------------

func TestAstToStringRoundTrips_cavur(t *testing.T) {
	exprs := []string{
		"a", "3", "-3", "1/2", "-1/2", "-a", "a+b", "a-b", "a-(b-c)", "a/(b*c)", "a/b/c", "(a+b)*c", "a*(b+c)",
		"a^b", "(a+b)^c", "a^(b+c)", "(-a)^2", "-(a+b)", "-a-b", "(1+sqrt(2))/2", "x^(1/2)", "x^(-1)", "(1/2)^x",
		"2^(-x)", "x/(1/2)", "x*(1/2)", "(a+b)*sin(x)", "sin(x)*(a+b)", "sin((a+b)*x)", "-(a+b)*exp(x)",
		"(a*b)/(c*d)", "(a/b)/c", "a/(b/c)", "a*b/c", "a/b*c", "(a-b)*(c-d)", "((a+b)*c)^d",
		"Hypergeometric2F1(a, b, c, x)", "f(a, b)", "PolyGamma(1, x+1)", "1+2*i", "(1+2*i)*a", "a/(1+2*i)",
	}
	for _, s := range exprs {
		e := cavurParse(t, s)
		text := astToString(e)
		if text == "" {
			t.Errorf("%q: astToString returned the empty string", s)
			continue
		}
		back, errs := parser.Parse(text)
		if len(errs) > 0 || back == nil {
			t.Errorf("%q: astToString %q does not parse: %v", s, text, errs)
			continue
		}
		if ast.Format(back) != ast.Format(e) {
			t.Errorf("%q: astToString %q reparses as %s, want %s", s, text, ast.Format(back), ast.Format(e))
		}
	}
	// A nil tree and a nil callee stay the empty string, which callers read as "cannot print".
	if got := astToString(nil); got != "" {
		t.Errorf("astToString(nil) = %q, want empty", got)
	}
	if got := astToString(&ast.CallExpr{}); got != "" {
		t.Errorf("astToString(call with nil callee) = %q, want empty", got)
	}
}

// ---------------------------------------------------------------------------------------------
// A string-level false match: the chain-rule integrators compare the text of the multiplier
// with the text of D(g). Under the precedence-blind printer (1+2)*x and 1 + 2*x were the same
// string, so the integrator accepted f(g)*(1+2)*x as f(g)*g' for g = x + x^2 (g' = 1 + 2*x).
// ---------------------------------------------------------------------------------------------

// cavurLegacyAstToString is the printer astToString used to be: the bare operator between the
// operand texts, whatever their precedence, and "" for a call of other than one argument.
func cavurLegacyAstToString(e ast.Expr) string {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name
	case *ast.NumberLiteral:
		return n.Value.RatString()
	case *ast.CallExpr:
		if len(n.Args) != 1 {
			return ""
		}
		return n.Callee.Name + "(" + cavurLegacyAstToString(n.Args[0]) + ")"
	case *ast.UnaryExpr:
		return "-" + cavurLegacyAstToString(n.Expr)
	case *ast.BinaryExpr:
		return cavurLegacyAstToString(n.Left) + " " + n.Op.String() + " " + cavurLegacyAstToString(n.Right)
	}
	return ""
}

func TestChainRuleMulDoesNotMatchSumAgainstProduct_cavur(t *testing.T) {
	g := cavurParse(t, "x+x^2")
	gp := computeDerivative(g, "x")
	multiplier := cavurParse(t, "(1+2)*x") // NOT 1 + 2*x

	// The failure mode, pinned: the legacy text of the product is the text of g'.
	legacy := cavurLegacyAstToString(multiplier)
	if strings.ReplaceAll(legacy, " ", "") != strings.ReplaceAll(gp, " ", "") {
		t.Fatalf("test premise broken: legacy text %q of (1+2)*x no longer equals D(x+x^2) = %q", legacy, gp)
	}
	if got := matchDerivativeWithCoeff(legacy, gp, "x"); got != "1" {
		t.Fatalf("test premise broken: the legacy text matched with coefficient %q, want the false \"1\"", got)
	}

	// Now astToString prints (1 + 2)*x, which is not the text of g'.
	if got := astToString(multiplier); got != "(1 + 2)*x" {
		t.Errorf("astToString((1+2)*x) = %q, want %q", got, "(1 + 2)*x")
	}
	if got := matchDerivativeWithCoeff(astToString(multiplier), gp, "x"); got == "1" {
		t.Errorf("matchDerivativeWithCoeff matched (1+2)*x against D(x+x^2) = %q with coefficient 1", gp)
	}

	outer := cavurParse(t, "sin(x+x^2)")
	if res, ok := tryChainRuleMulHelper(outer, multiplier, "x"); ok {
		t.Errorf("tryChainRuleMulHelper accepted sin(g)*(1+2)*x as sin(g)*g' with antiderivative %q", res)
	}
	// The control: the true derivative as multiplier is still accepted.
	res, ok := tryChainRuleMulHelper(outer, cavurParse(t, "1+2*x"), "x")
	if !ok {
		t.Fatalf("tryChainRuleMulHelper declined sin(g)*g' (control)")
	}
	if got := strings.ReplaceAll(res, " ", ""); got != "-cos(x+x^2)" {
		t.Errorf("control antiderivative %q, want -cos(x + x^2)", res)
	}
}
