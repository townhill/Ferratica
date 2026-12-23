package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

type limitRow struct{ expr, variable, point, dir, want string }

func checkLimitRows(t *testing.T, rows []limitRow) {
	t.Helper()
	for _, r := range rows {
		got, err := LimitString(r.expr, r.variable, r.point, r.dir)
		if err != nil || got != r.want {
			t.Errorf("limit of %s for %s -> %s %s = %q, %v; want %q", r.expr, r.variable, r.point, r.dir, got, err, r.want)
		}
	}
}

// The first three were read off a false power series until the series command refused it.
func TestLimitAtInfinityOfQuotientsOfRoots(t *testing.T) {
	checkLimitRows(t, []limitRow{
		{"sqrt(k)/(sqrt(k)+1)", "k", "oo", "", "1"},
		{"(2*sqrt(k)+1)/(sqrt(k)+1)", "k", "oo", "", "2"},
		{"((2*sqrt(k)+1)/((sqrt(k)+1)*(2*k+1)))/(1/k)", "k", "oo", "", "1"},

		{"sqrt(x^2+1)/x", "x", "oo", "", "1"},
		{"sqrt(x^2+1)/x", "x", "-oo", "", "-1"},
		{"x/sqrt(x^2+1)", "x", "oo", "", "1"},
		{"x/sqrt(x^2+1)", "x", "-oo", "", "-1"},
		{"sqrt(4*x^2+1)/(x+1)", "x", "oo", "", "2"},
		{"sqrt(4*x^2+1)/(x+1)", "x", "-oo", "", "-2"},
		{"sqrt(x^2+x)-x", "x", "oo", "", "1/2"},
		{"sqrt(x^2+x)-x", "x", "-oo", "", limitPositiveInfinity},
		{"cbrt(x)/(cbrt(x)+1)", "x", "oo", "", "1"},
		{"cbrt(x)/(cbrt(x)+1)", "x", "-oo", "", "1"},
		{"x^(1/3)/(x^(1/3)+1)", "x", "oo", "", "1"},
		{"x^(1/3)/(x^(1/3)+1)", "x", "-oo", "", "1"},
	})
}

func TestLimitAtInfinityWithRootsOnPrincipalBranches(t *testing.T) {
	checkLimitRows(t, []limitRow{
		{"sqrt(x^2+x)+x", "x", "-oo", "", "-1/2"},
		{"sqrt(x^2+3*x+1)-sqrt(x^2-x)", "x", "oo", "", "2"},
		{"sqrt(x^2+3*x+1)-sqrt(x^2-x)", "x", "-oo", "", "-2"},
		{"(x^3+x^2)^(1/3)-x", "x", "oo", "", "1/3"},
		{"(x^2+1)^(3/2)/x^3", "x", "-oo", "", "-1"},
		{"sqrt(x+sqrt(x+sqrt(x)))-sqrt(x)", "x", "oo", "", "1/2"},
		{"x*(sqrt(x^2+1)-x)", "x", "oo", "", "1/2"},
		{"sqrt(x)*(sqrt(x+1)-sqrt(x))", "x", "-oo", "", "1/2"}, // i*i = -1 times -1/2
		{"sqrt(1-x)/sqrt(x)", "x", "oo", "", "i"},
		{"sqrt(1-x)/sqrt(x)", "x", "-oo", "", "-i"},
		{"a*x/sqrt(x^2+1)", "x", "-oo", "", "-a"},
		{"E*x/sqrt(x^2+1)", "x", "oo", "", "E"},
		{"sqrt(x)", "x", "oo", "", limitPositiveInfinity},
	})
}

// Found before the expansion, and in this form.
func TestLimitWithRootsKeepsItsForm(t *testing.T) {
	checkLimitRows(t, []limitRow{
		{"4*x/(sqrt(5*x^2)+5)", "x", "oo", "", "4 / sqrt(5)"},
		{"sqrt(-2*x^2)/x", "x", "oo", "", "sqrt(-2)"},
		{"sqrt(1+1/x)", "x", "-oo", "", "1"},
		{"sqrt(1+1/x)*x-x", "x", "-oo", "", "1/2"},
		{"sqrt(x+1)-sqrt(x)", "x", "oo", "", "0"},
	})
}

func TestLimitAtAPointWithoutAPowerSeries(t *testing.T) {
	checkLimitRows(t, []limitRow{
		{"sqrt(1/x)/(sqrt(1/x)+1)", "x", "0", "", "1"},
		{"sqrt(1/x)/(sqrt(1/x)+1)", "x", "0", "+", "1"},
		{"sqrt(1/x)/(sqrt(1/x)+1)", "x", "0", "-", "1"},
		{"(2*sqrt(1/x)+1)/(sqrt(1/x)+1)", "x", "0", "", "2"},
		{"sqrt(1/(x-1))/(sqrt(1/(x-1))+1)", "x", "1", "", "1"},
		{"sqrt(1/x^2+1/x)-1/x", "x", "0", "+", "1/2"},
		{"sqrt(2*x^2+x^3)/x", "x", "0", "-", "-sqrt(2)"},
		{"sqrt(2*x^2+x^3)/x", "x", "0", "", limitDoesNotExist},
	})
}

func TestLimitAtInfinityOfAbsoluteValues(t *testing.T) {
	checkLimitRows(t, []limitRow{
		{"abs((2+k)*(-1+x)/(1+k))", "k", "oo", "", "abs(x - 1)"},
		{"abs((2+k)*(-1+x)/(1+k))", "k", "-oo", "", "abs(x - 1)"},
		{"abs((1+2*k)*(1+6*k)*(5+6*k)*(558731543+545140134*k)/(10939058860032000*(1+k)^3*(13591409+545140134*k)))", "k", "oo", "", "1/151931373056000"},
		{"abs((1-2*x)/(3+4*x))", "x", "oo", "", "1/2"},
		{"abs(x^2/(1-x))", "x", "-oo", "", limitPositiveInfinity},
		{"abs(a/x)", "x", "oo", "", "0"},
		{"abs(abs(-3*x/(x+1)))", "x", "oo", "", "3"},
		{"abs(Pi*x/(x+1))", "x", "oo", "", "abs(Pi)"}, // Pi is a symbol, pi the constant
		{"abs((1-pi)*x/(x+1))", "x", "oo", "", "pi - 1"},
		{"abs((3-4*i)*x/(x+1))", "x", "oo", "", "5"},
	})
}

func TestLimitDeclinesWhatTheExpansionCannotDecide(t *testing.T) {
	for _, r := range []struct{ expr, point, reason string }{
		{"sqrt(a*x^2+1)/x", "oo", "a != 0"},            // sqrt(a), and 0 for a = 0
		{"Pi*abs(x)/x", "0", "unable to determine"},    // Pi is a symbol: 0 for Pi = 0
		{"sqrt(x)", "-oo", "was not shown to tend to"}, // i*oo
		{"sqrt(x)/x", "0", "was not shown to tend to"}, // -i*oo from the left
		{"abs(sin(x))", "oo", "unable to determine"},   // oscillates
		{"abs(a*x)", "oo", "condition on the symbols"}, // 0 for a = 0
		{"sqrt(x^a+1)/x", "oo", "unable to determine"}, // no fixed exponent
		{"sqrt(x)+1/sqrt(x)", "-oo", "not shown to tend"},
	} {
		got, err := LimitString(r.expr, "x", r.point)
		if !errors.Is(err, errLimitUndetermined) || !strings.Contains(err.Error(), r.reason) {
			t.Errorf("limit of %s at %s = %q, %v; want a decline with %q", r.expr, r.point, got, err, r.reason)
		}
	}
}

// The value at x = 10^30 is the limit up to about 10^-15 for these.
func TestLimitAtInfinityAgreesWithTheFunction(t *testing.T) {
	const prec = 600
	for _, expr := range []string{
		"sqrt(9*x^2+x)-3*x", "sqrt(x^2+x)/(2*x-5)", "(3*x+1)/sqrt(4*x^2-x)", "sqrt(x^4+x)-x^2",
		"(sqrt(x)+2)/(3*sqrt(x)-1)", "sqrt(x+7*sqrt(x))-sqrt(x)", "x/(x^2+1)^(1/2)", "sqrt((4*x+1)/(x-1))",
	} {
		text, err := LimitString(expr, "x", "oo")
		if err != nil {
			t.Errorf("limit of %s: %v", expr, err)
			continue
		}
		f, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatal(err)
		}
		limit, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatal(err)
		}
		far := ast.NewNumberLiteral(new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(30), nil)))
		difference := ast.NewSub(substituteSymbolAST(f, "x", far), limit)
		got, err := evalNumericExpr(difference, prec, new(big.Float).SetMantExp(big.NewFloat(1), -500))
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if got.Abs(got).Cmp(big.NewFloat(1e-10)) > 0 {
			t.Errorf("limit of %s = %s, off by %s at 10^30", expr, text, got.Text('g', 5))
		}
	}
}

// Each pass replaced abs(a/c) by abs(a*c/(c^2 + 0^2)), which grew without end.
func TestSplitOfARealAbsArgumentStopsGrowing(t *testing.T) {
	for _, s := range []string{"(2+k)*(-1+x)/(1+k)", "a*b*c/(d*e*f)", "sin(x)/(1+cos(x))^2"} {
		arg, err := parseStandaloneExpr(s)
		if err != nil {
			t.Fatal(err)
		}
		e := ast.NewCall("abs", arg)
		var sizes []int
		var out ast.Expr = e
		for range 8 {
			out = rewriteAbsCallsAST(out)
			sizes = append(sizes, astNodeCount(out))
		}
		if last := sizes[len(sizes)-1]; last > absRealSplitMaxNodes+1 || last != sizes[len(sizes)-2] {
			t.Errorf("abs(%s) has sizes %v after each pass", s, sizes)
		}
	}
	// The first pass is unchanged: other commands print it.
	arg, _ := parseStandaloneExpr("x/3")
	if got := formatExpr(simplifyAbsLikeASTArg(arg)); got != "abs((x*3)/(3^2 + 0^2))" {
		t.Errorf("abs(x/3) splits to %s", got)
	}
}

func TestSequenceLimitWithRoots(t *testing.T) {
	for expr, want := range map[string]string{"sqrt(n)/(sqrt(n)+1)": "1", "sqrt(n^2+n)-n": "1/2"} {
		if got, err := LimitString(expr, "n", "oo"); err != nil || got != want {
			t.Errorf("limit of %s = %q, %v; want %q", expr, got, err, want)
		}
	}
}
