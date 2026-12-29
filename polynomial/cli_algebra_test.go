package polynomial

import (
	"ferratica/ast"
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"math/rand"
	"sort"
	"strings"
	"testing"
)

// Tests of the engines behind the scriptable command-line operations: flat expansion, multivariate
// factorization and gcd, the equation solver, the Gröbner engine and the power-series engine.

func cliValue(t *testing.T, expr string, point map[string]complex128) complex128 {
	t.Helper()
	ev, err := NewAnswerEvaluator(expr, "")
	if err != nil {
		t.Fatalf("%q is not evaluable: %v", expr, err)
	}
	v := ev.Eval(point)
	if v.Err != "" {
		t.Fatalf("%q has no value at %v: %s", expr, point, v.Err)
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im)
}

var cliPoints = []map[string]complex128{
	{"x": 0.37, "y": -1.21, "z": 0.83, "w": 1.9, "a": 0.61, "b": -0.47, "c": 1.3, "n": 2, "k": 3, "s": 1.7, "t": 0.9},
	{"x": complex(1.13, 0.4), "y": 0.52, "z": complex(-0.3, 0.2), "w": -0.7, "a": 1.9, "b": 0.33, "c": -0.8, "n": 5, "k": 2, "s": 0.6, "t": 1.4},
}

func cliSameValue(t *testing.T, got, want string) {
	t.Helper()
	for _, p := range cliPoints {
		g, w := cliValue(t, got, p), cliValue(t, want, p)
		if cmplx.Abs(g-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("%q = %v but %q = %v at %v", got, g, want, w, p)
		}
	}
}

func TestExpandFlat(t *testing.T) {
	cases := []struct {
		expr  string
		terms int
	}{
		{"(x+y)^5", 6},
		{"(x+y+z)^6", 28},
		{"(x^2+3*x+1)^8*(x-1)^3", 20},
		{"(x+1)*(x-1)", 2},
		{"(x+y)^2-(x-y)^2", 1},
		{"(x+1)^2/2", 3},
		{"(x+y)^3/y", 4},
		{"(sin(x)+1)^2", 3},
		{"(a+b*i)*(a-b*i)", 2},
		{"x*(y+z)-y*(x+z)-z*(x-y)", 0},
		{"(x+1)^2/(y+1)", 3},
		{"(2*x+3)^0", 1},
		{"sin((x+1)^2)", 1},
		{"(x^(1/2)+1)^2", 3},
	}
	for _, tc := range cases {
		got, n, err := ExpandFlatString(tc.expr)
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		if n != tc.terms {
			t.Errorf("%s: %d terms, want %d: %s", tc.expr, n, tc.terms, got)
		}
		if _, err := parseStandaloneExpr(got); err != nil {
			t.Errorf("%s: the result %q does not parse: %v", tc.expr, got, err)
		}
		cliSameValue(t, got, tc.expr)
	}
	if got, _, _ := ExpandFlatString("(x+y)^2"); got != "x^2 + 2*x*y + y^2" {
		t.Errorf("(x+y)^2 expands to %q", got)
	}
	if got, _, _ := ExpandFlatString("sin((x+1)^2)"); got != "sin(x^2 + 2*x + 1)" {
		t.Errorf("function arguments are expanded too, got %q", got)
	}
}

// TestExpandFlatLarge: (x+y+z+w)^n has C(n+3, 3) terms; the benchmark counts them, and the whole
// run has to stay near-linear in the output.
func TestExpandFlatLarge(t *testing.T) {
	for _, n := range []int{10, 30} {
		got, terms, err := ExpandFlatString("(x+y+z+w)^" + big.NewInt(int64(n)).String())
		if err != nil {
			t.Fatal(err)
		}
		want := (n + 3) * (n + 2) * (n + 1) / 6
		if terms != want || strings.Count(got, " + ")+1 != want {
			t.Errorf("n = %d: %d terms, want %d", n, terms, want)
		}
	}
	got, _, _ := ExpandFlatString("(x+y+z+w)^4")
	cliSameValue(t, got, "(x+y+z+w)^4")
}

func TestFactorExpr(t *testing.T) {
	cases := []struct {
		expr    string
		unit    string
		factors int // distinct irreducible factors
		total   int // with multiplicity, denominators counted negatively
	}{
		{"x^4-1", "1", 3, 3},
		{"x^16-1", "1", 5, 5},
		{"x^10+x^5+1", "1", 2, 2},
		{"x^6-y^6", "1", 4, 4},
		{"x^2-y^2", "1", 2, 2},
		{"x^2+y^2", "1", 1, 1},
		{"(x+y)^3*(x-y)^2", "1", 2, 5},
		{"-6*x^2*y+6*y^3", "-6", 3, 3},
		{"x^3+y^3+z^3-3*x*y*z", "1", 2, 2},
		{"(x*y+z)*(x+y*z+1)*(z-2)", "1", 3, 3},
		{"x^2*y^3", "1", 2, 5},
		{"(x^2-1)/(2*x+4)^2", "1/4", 3, 0},
		{"(x^2-1)/(x-1)", "1", 1, 1},
		{"3/4", "3/4", 0, 0},
		{"x^2+2*x*y+y^2-z^2", "1", 2, 2},
		{"a*x^2+a*b*x", "1", 3, 3},
		{"x^4+4*y^4", "1", 2, 2},
		{"2*x^2+x*y-y^2", "1", 2, 2},
	}
	for _, tc := range cases {
		res, err := FactorExprString(tc.expr)
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		total := 0
		for _, f := range res.Factors {
			total += f.Multiplicity
			if _, err := parseStandaloneExpr(f.Factor); err != nil {
				t.Errorf("%s: factor %q does not parse", tc.expr, f.Factor)
			}
			// Every factor is itself irreducible: factoring it again returns it.
			again, err := FactorExprString(f.Factor)
			if err != nil || len(again.Factors) != 1 || again.Factors[0].Multiplicity != 1 || again.Unit != "1" {
				t.Errorf("%s: factor %q is not irreducible and normalised: %+v %v", tc.expr, f.Factor, again, err)
			}
		}
		if res.Unit != tc.unit || len(res.Factors) != tc.factors || total != tc.total {
			t.Errorf("%s: unit %s, %d factors, total multiplicity %d; want %s, %d, %d: %s",
				tc.expr, res.Unit, len(res.Factors), total, tc.unit, tc.factors, tc.total, res.Text)
		}
		cliSameValue(t, res.Text, tc.expr)
	}
	if res, err := FactorExprString("x^2 - x*x"); err != nil || res.Text != "0" {
		t.Errorf("the zero polynomial: %+v %v", res, err)
	}
	// Not polynomials: declined with an error, never returned as "irreducible".
	for _, expr := range []string{"sin(x)^2-1", "x^y-1", "i*x^2+1"} {
		if res, err := FactorExprString(expr); err == nil {
			t.Errorf("%s: expected an error, got %s", expr, res.Text)
		}
	}
}

// TestFactorKroneckerGuardrail: past the documented cap the factorizer declines; it does not
// report the input as irreducible.
func TestFactorKroneckerGuardrail(t *testing.T) {
	_, err := FactorExprString("x1^9*x2^9*x3^9*x4^9*x5^9 + x1 + x2 + x3 + x4 + x5 + 1")
	if !errors.Is(err, ErrFactorDeclined) {
		t.Fatalf("expected ErrFactorDeclined, got %v", err)
	}
}

func TestFactorGaussian(t *testing.T) {
	res, err := FactorGaussianString("x^4+4")
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Factors) != 4 {
		t.Fatalf("x^4+4 over Q(i): %s", res.Text)
	}
	cliSameValue(t, res.Text, "x^4+4")
	res, err = FactorGaussianString("x^2+1")
	if err != nil || len(res.Factors) != 2 {
		t.Fatalf("x^2+1 over Q(i): %+v %v", res, err)
	}
	cliSameValue(t, res.Text, "x^2+1")
}

func TestFactorGaussianUnit(t *testing.T) {
	cases := []struct{ expr, unit, text string }{
		{"4*k^2+1", "4", "4*(k + (-1/2)*i)*(k + (1/2)*i)"},
		{"-x^2-1", "-1", "-(x + i)*(x - i)"},
		{"2*k-4", "2", "2*(k - 2)"},
		{"6*x^2+5*x+1", "6", "6*(x + 1/2)*(x + 1/3)"},
		{"x^2/4+1", "1/4", "1/4*(x + 2*i)*(x - 2*i)"},
		{"16*k^2+8*k+145", "16", "16*(k + 3*i + 1/4)*(k - 3*i + 1/4)"},
		{"-2/3*x^2", "-2/3", "-2/3*x^2"},
		{"x^2+1", "1", "(x + i)*(x - i)"},
		{"x-x+3", "3", "3"},
	}
	for _, tc := range cases {
		res, err := FactorGaussianString(tc.expr)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if res.Unit != tc.unit || res.Text != tc.text {
			t.Errorf("%s: unit %s, %s; want %s, %s", tc.expr, res.Unit, res.Text, tc.unit, tc.text)
		}
	}
}

// TestFactorGaussianProduct expands the unit times the factors, and the printed text, with
// arithmetic over Q(i) written here, and compares both with the coefficients of the input.
func TestFactorGaussianProduct(t *testing.T) {
	type gauss = [2]*big.Rat
	mul := func(p, q []gauss) []gauss {
		out := make([]gauss, len(p)+len(q)-1)
		for i := range out {
			out[i] = gauss{new(big.Rat), new(big.Rat)}
		}
		add := func(to, a, b *big.Rat, sign int64) {
			term := new(big.Rat).Mul(a, b)
			to.Add(to, term.Mul(term, big.NewRat(sign, 1)))
		}
		for i, a := range p {
			for j, b := range q {
				add(out[i+j][0], a[0], b[0], 1)
				add(out[i+j][0], a[1], b[1], -1)
				add(out[i+j][1], a[0], b[1], 1)
				add(out[i+j][1], a[1], b[0], 1)
			}
		}
		return out
	}
	var expand func(e ast.Expr) []gauss
	expand = func(e ast.Expr) []gauss {
		minus := []gauss{{big.NewRat(-1, 1), new(big.Rat)}}
		switch n := e.(type) {
		case *ast.NumberLiteral:
			return []gauss{{new(big.Rat).Set(n.Value), new(big.Rat)}}
		case *ast.Symbol:
			if n.Name == "x" {
				return []gauss{{new(big.Rat), new(big.Rat)}, {big.NewRat(1, 1), new(big.Rat)}}
			}
			return []gauss{{new(big.Rat), big.NewRat(1, 1)}}
		case *ast.ComplexLiteral:
			re, _ := n.Real.Rat(nil)
			im, _ := n.Imag.Rat(nil)
			return []gauss{{re, im}}
		case *ast.UnaryExpr:
			return mul(minus, expand(n.Expr))
		case *ast.BinaryExpr:
			left, right := expand(n.Left), expand(n.Right)
			switch n.Op {
			case ast.BinaryMul:
				return mul(left, right)
			case ast.BinaryDiv:
				return mul(left, []gauss{{new(big.Rat).Inv(right[0][0]), new(big.Rat)}})
			case ast.BinaryPow:
				out := []gauss{{big.NewRat(1, 1), new(big.Rat)}}
				for k := right[0][0].Num().Int64(); k > 0; k-- {
					out = mul(out, left)
				}
				return out
			case ast.BinarySub:
				right = mul(minus, right)
			}
			if len(left) < len(right) {
				left, right = right, left
			}
			for i := range right {
				left[i][0].Add(left[i][0], right[i][0])
				left[i][1].Add(left[i][1], right[i][1])
			}
			return left
		}
		t.Fatalf("cannot expand %s", ast.Format(e))
		return nil
	}
	parse := func(text string) []gauss {
		e, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatalf("%s: %v", text, err)
		}
		return expand(e)
	}
	check := func(input, output string) {
		want, got := parse(input), parse(output)
		same := len(want) == len(got)
		for i := 0; same && i < len(want); i++ {
			same = want[i][0].Cmp(got[i][0]) == 0 && want[i][1].Cmp(got[i][1]) == 0
		}
		if !same {
			t.Errorf("%s is not %s", output, input)
		}
	}
	rng := rand.New(rand.NewSource(21))
	for trial := 0; trial < 120; trial++ {
		// A rational content of either sign times linear and quadratic pieces, some repeated.
		input := fmt.Sprintf("(%d/%d)", (1+rng.Intn(12))*(1-2*rng.Intn(2)), 1+rng.Intn(6))
		for pieces := 1 + rng.Intn(2); pieces > 0; pieces-- {
			piece := fmt.Sprintf("(%d*x + %d)", 1+rng.Intn(4), rng.Intn(11)-5)
			if rng.Intn(3) > 0 {
				piece = fmt.Sprintf("(%d*x^2 + %d*x + %d)", (1+rng.Intn(4))*(1-2*rng.Intn(2)), rng.Intn(9)-4, rng.Intn(11)-5)
			}
			input += "*" + piece
			if rng.Intn(4) == 0 {
				input += "*" + piece
			}
		}
		res, err := FactorGaussianString(input)
		if err != nil {
			t.Fatalf("%s: %v", input, err)
		}
		product := "(" + res.Unit + ")"
		for _, f := range res.Factors {
			product += fmt.Sprintf("*(%s)^%d", f.Factor, f.Multiplicity)
		}
		check(input, product)
		check(input, res.Text)
	}
}

func TestGCDExpr(t *testing.T) {
	cases := []struct{ p, q, variable, want string }{
		{"(x^2-1)*(x+2)", "(x+1)*(x+2)^2", "", "x^2 + 3*x + 2"},
		{"x^2-y^2", "x^3-y^3", "", "x - y"},
		{"6*x^2*y", "4*x*y^2", "", "x*y"},
		{"x^2+1", "x+1", "", "1"},
		{"0", "2*x-2", "", "x - 1"},
		{"(x+y)*(x+z)*z", "(x+y)*(y+z)*z", "", "x*z + y*z"},
		{"(x+y)*(x+z)*z", "(x+y)*(y+z)*z", "x", "x + y"},
		{"(a*x+b)^2", "(a*x+b)*(x-1)", "x", "a*x + b"},
	}
	for _, tc := range cases {
		got, err := GCDExprString(tc.p, tc.q, tc.variable)
		if err != nil || got != tc.want {
			t.Errorf("gcd(%s, %s; %q) = %q, %v; want %q", tc.p, tc.q, tc.variable, got, err, tc.want)
		}
	}
	if _, err := GCDExprString("sin(x)", "x", ""); err == nil {
		t.Error("gcd of a non-polynomial should be an error")
	}
}

func TestSolveEquation(t *testing.T) {
	cases := []struct {
		equation, variable string
		solutions          int
		parameter          bool
	}{
		{"cos(x) = 1/2", "x", 2, true},
		{"x^2 = 2", "x", 2, false},
		{"x^2+a*x+b", "x", 2, false},
		{"3*x - 5 = a", "x", 1, false},
		{"exp(x) = 2", "x", 1, true},
		{"exp(2*x) - 3*exp(x) + 2 = 0", "x", 2, true},
		{"log(x) = 2", "x", 1, false},
		{"sin(x) = cos(x)", "x", 2, true},
		{"sin(x)^2 = 1/4", "x", 4, true},
		{"tan(x) = 1", "x", 1, true},
		{"sqrt(x+1) = x - 1", "x", 1, false}, // x = 0 is extraneous
		{"sqrt(x) = -1", "x", 0, false},
		{"2^x = 8", "x", 1, true},
		{"(x^2-1)/(x-1) = 0", "x", 1, false}, // x = 1 is a pole
		{"sin(2*x+1) = 1/3", "x", 2, true},
		{"sin(x) = cos(2*x+1)", "x", 2, true},
		{"cosh(x) = 2", "x", 2, true},
		{"x^3 - 6*x^2 + 11*x - 6", "x", 3, false},
		{"1/x = 0", "x", 0, false},
		{"sin(x) + cos(x) = 1", "x", 2, true},
		{"y^2 + 1 = 0", "y", 2, false},
		{"a*x + b = c*x", "x", 1, false},
		{"(x-a)*(x^2-b) = 0", "x", 3, false},
		{"1 + cos(x) = 0", "x", 1, true},
		{"3 - x", "x", 1, false},
		{"x - x^2", "x", 2, false},
		{"-2*x^3 + 2*x", "x", 3, false},
		{"2 - x^2", "x", 2, false},
		{"-3*x^2 + 5*x + 2", "x", 2, false},
		{"(x-1)^2*(x+2)", "x", 2, false},
		{"sin(x) - cos(x) = 1", "x", 2, true},
		{"tan(x) + sin(x) = 0", "x", 2, true},
		{"sin(x) = 1", "x", 1, true},
		{"x^4 - 5*x^2 + 4", "x", 4, false},
		// The denominator cancels completely, and its zero is still excluded.
		{"(x^2-1)/(x-1) = 2", "x", 0, false},
		{"(x^2-4)/(x-2) = 3", "x", 1, false},
		{"(x^3-x)/(x^2-x) = 1", "x", 0, false},
		{"(x^2-1)/(x-1) = x^2 - 1", "x", 2, false},
		{"sin(x)^2/sin(x) = 0", "x", 0, false},
		{"sin(2*x)/sin(x) = 0", "x", 1, true}, // x = pi/2 + n*pi, not the zeros of sin
		{"(1-cos(x))/sin(x) = 0", "x", 0, false},
		{"tan(x)*cos(x) = 0", "x", 2, true},
		{"(x^2-x)^(-1)*(x-1) = 0", "x", 0, false},
	}
	for _, tc := range cases {
		res, err := SolveEquationString(tc.equation, tc.variable)
		if err != nil {
			t.Errorf("%s: %v", tc.equation, err)
			continue
		}
		if len(res.Solutions) != tc.solutions || (len(res.Parameters) == 1) != tc.parameter {
			t.Errorf("%s: solutions %v, parameters %v; want %d solutions", tc.equation, res.Solutions, res.Parameters, tc.solutions)
		}
		lhs, rhs, _ := splitEquation(tc.equation)
		for _, sol := range res.Solutions {
			substituted, err := SubsExprString("("+lhs+") - ("+rhs+")", map[string]string{tc.variable: sol})
			if err != nil {
				t.Fatal(err)
			}
			for _, n := range []float64{0, 1, -3} {
				point := map[string]complex128{"a": 0.61, "b": 1.7, "c": -0.4, "n": complex(n, 0)}
				if v := cliValue(t, substituted, point); cmplx.Abs(v) > 1e-9 {
					t.Errorf("%s: %s is not a solution (n = %v): residual %v", tc.equation, sol, n, v)
				}
			}
		}
	}
	res, err := SolveEquationString("cos(x) = 1/2", "x")
	if err != nil || strings.Join(res.Solutions, "; ") != "2*n*pi + 1/3*pi; 2*n*pi - 1/3*pi" {
		t.Errorf("cos(x) = 1/2: %+v %v", res, err)
	}
	// The parameter avoids a symbol of the equation.
	if res, err := SolveEquationString("sin(x) = n", "x"); err != nil || len(res.Parameters) != 1 || res.Parameters[0] != "k" {
		t.Errorf("sin(x) = n: %+v %v", res, err)
	}
	// By Lambert's function (solve_lambert.go).
	if res, err := SolveEquationString("x^x = 2", "x"); err != nil || strings.Join(res.Solutions, "; ") != "exp(lambertw(2*i*n*pi + log(2)))" {
		t.Errorf("x^x = 2: %+v %v", res, err)
	}
	// Declined, not answered with an empty list.
	for _, eq := range []string{"x + sin(x) = 1", "x = x", "x^5 - a*x - 1", "sin(x) = 2*cos(2*x+1)", "a = b",
		// Nested periodic functions need two independent integers (and k != 0 in the first case).
		"exp(exp(x)) = 1", "sin(exp(x)) = 0", "cos(sin(x)) = 1/2", "tan(exp(2*x)) = 1", "exp(sin(x)) = 2",
		"sin(sin(x)) + cos(sin(x)) = 1", "exp(2*exp(x)) - 3*exp(exp(x)) + 2 = 0", "x*log(x) = 0"} {
		if res, err := SolveEquationString(eq, "x"); !errors.Is(err, ErrSolveDeclined) {
			t.Errorf("%s: expected ErrSolveDeclined, got %+v %v", eq, res, err)
		}
	}
	// With free symbols a derivation that needs checking is declined.
	if res, err := SolveEquationString("sqrt(x+a) = x", "x"); !errors.Is(err, ErrSolveDeclined) {
		t.Errorf("sqrt(x+a) = x: expected ErrSolveDeclined, got %+v %v", res, err)
	}
}

// groebnerUpToScalar canonicalises one basis element so that the two engines can be compared.
func groebnerUpToScalar(t *testing.T, expr string) string {
	t.Helper()
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		t.Fatalf("%q: %v", expr, err)
	}
	g := newSpGens()
	p, err := spFromAST(parsed, g, false)
	if err != nil {
		t.Fatalf("%q: %v", expr, err)
	}
	p.scaleBy(new(big.Rat).Inv(spPrimitiveScale(p, g)))
	text, _ := p.format(g)
	return text
}

func TestGroebnerFastMatchesReference(t *testing.T) {
	systems := []struct {
		polys []string
		vars  []string
	}{
		{[]string{"x^2+y^2-2", "x-y"}, []string{"x", "y"}},
		{[]string{"x^2+y^2+z^2-1", "x*y-z", "x-y+z^2"}, []string{"x", "y", "z"}},
		{[]string{"x*y-1", "x^2-y", "y^3-2*x"}, []string{"x", "y"}},
		{[]string{"x+y+z", "x*y+y*z+z*x", "x*y*z-1"}, []string{"x", "y", "z"}},
		{[]string{"x^3-2*x*y", "x^2*y-2*y^2+x"}, []string{"x", "y"}},
		{[]string{"2*x^2-3*y/5+1/7", "x*y-z/2", "z^2-x"}, []string{"x", "y", "z"}},
		{[]string{"x^2-1", "(x-1)*(y+2)", "0"}, []string{"y", "x"}},
	}
	for _, sys := range systems {
		for _, order := range []string{"grevlex", "grlex", "lex"} {
			got, err := GroebnerBasisStrings(sys.polys, sys.vars, order, nil)
			if err != nil {
				t.Errorf("%v %s: %v", sys.polys, order, err)
				continue
			}
			ref, err := GroebnerString("["+strings.Join(sys.polys, ", ")+"]", "["+strings.Join(sys.vars, ", ")+"]", order)
			if err != nil {
				t.Fatalf("reference engine: %v", err)
			}
			refList, err := parseBracketCSVList(ref)
			if err != nil {
				t.Fatal(err)
			}
			var a, b []string
			for _, p := range got {
				a = append(a, groebnerUpToScalar(t, p))
			}
			for _, p := range refList {
				b = append(b, groebnerUpToScalar(t, p))
			}
			sort.Strings(a)
			sort.Strings(b)
			if strings.Join(a, "; ") != strings.Join(b, "; ") {
				t.Errorf("%v %s:\n fast      %v\n reference %v", sys.polys, order, a, b)
			}
		}
	}
}

func TestGroebnerFastKnownBases(t *testing.T) {
	got, err := GroebnerBasisStrings([]string{"x^2+y^2-2", "x-y"}, []string{"x", "y"}, "degrevlex", nil)
	if err != nil || strings.Join(got, "; ") != "x - y; y^2 - 1" {
		t.Errorf("degrevlex: %v %v", got, err)
	}
	got, err = GroebnerBasisStrings([]string{"x^2+y^2-2", "x-y"}, []string{"x", "y"}, "lex", nil)
	if err != nil || strings.Join(got, "; ") != "y^2 - 1; x - y" {
		t.Errorf("lex: %v %v", got, err)
	}
	// Over GF(7): x^2 + y^2 - 2 and x - y give 2*y^2 = 2.
	got, err = GroebnerBasisStrings([]string{"x^2+y^2-2", "x-y"}, []string{"x", "y"}, "", big.NewInt(7))
	if err != nil || strings.Join(got, "; ") != "x - y; y^2 - 1" {
		t.Errorf("GF(7): %v %v", got, err)
	}
	// Over GF(2) the same ideal collapses: x^2 + y^2 = (x + y)^2.
	got, err = GroebnerBasisStrings([]string{"x^2+y^2-2", "x-y"}, []string{"x", "y"}, "", big.NewInt(2))
	if err != nil || strings.Join(got, "; ") != "x + y" {
		t.Errorf("GF(2): %v %v", got, err)
	}
	// The unit ideal.
	got, err = GroebnerBasisStrings([]string{"x*y-1", "x", "y^2+3"}, []string{"x", "y"}, "", nil)
	if err != nil || strings.Join(got, "; ") != "1" {
		t.Errorf("unit ideal: %v %v", got, err)
	}
	// Standard systems: the sizes of the reduced degrevlex bases are known (cyclic-5: 20,
	// katsura-4: 13), over Q and modulo a prime of good reduction.
	cyclic5 := []string{"a+b+c+d+f", "a*b+b*c+c*d+d*f+f*a", "a*b*c+b*c*d+c*d*f+d*f*a+f*a*b",
		"a*b*c*d+b*c*d*f+c*d*f*a+d*f*a*b+f*a*b*c", "a*b*c*d*f-1"}
	katsura4 := []string{"u0+2*u1+2*u2+2*u3+2*u4-1", "u0^2+2*u1^2+2*u2^2+2*u3^2+2*u4^2-u0",
		"2*u0*u1+2*u1*u2+2*u2*u3+2*u3*u4-u1", "u1^2+2*u0*u2+2*u1*u3+2*u2*u4-u2", "2*u1*u2+2*u0*u3+2*u1*u4-u3"}
	for _, tc := range []struct {
		polys []string
		vars  string
		size  int
	}{{cyclic5, "a,b,c,d,f", 20}, {katsura4, "u0,u1,u2,u3,u4", 13}} {
		for _, modulus := range []*big.Int{nil, big.NewInt(32003)} {
			got, err := GroebnerBasisStrings(tc.polys, strings.Split(tc.vars, ","), "degrevlex", modulus)
			if err != nil || len(got) != tc.size {
				t.Errorf("%s modulo %v: %d elements, %v; want %d", tc.vars, modulus, len(got), err, tc.size)
			}
			for _, p := range got {
				if _, err := parseStandaloneExpr(p); err != nil {
					t.Errorf("basis element %q does not parse", p)
				}
			}
		}
	}
	for _, bad := range [][]string{{"x+a"}, {"sin(x)"}} {
		if _, err := GroebnerBasisStrings(bad, []string{"x", "y"}, "", nil); err == nil {
			t.Errorf("%v: expected an error", bad)
		}
	}
	if _, err := GroebnerBasisStrings([]string{"x"}, []string{"x"}, "", big.NewInt(15)); err == nil {
		t.Error("a composite modulus should be an error")
	}
}

func TestSeriesPowerEngine(t *testing.T) {
	cases := []struct {
		expr, point, order string
		f                  func(x complex128) complex128
	}{
		{"exp(x)", "0", "6", cmplx.Exp},
		{"sin(cos(1+x))", "0", "15", func(x complex128) complex128 { return cmplx.Sin(cmplx.Cos(1 + x)) }},
		{"sin(x)/x", "0", "8", func(x complex128) complex128 { return cmplx.Sin(x) / x }},
		{"log(1+x)", "0", "10", func(x complex128) complex128 { return cmplx.Log(1 + x) }},
		{"sqrt(1+x)", "0", "10", func(x complex128) complex128 { return cmplx.Sqrt(1 + x) }},
		{"tan(x)", "0", "11", cmplx.Tan},
		{"arctan(x)", "0", "11", cmplx.Atan},
		{"exp(x)", "1", "8", cmplx.Exp},
		{"x^x", "1", "9", func(x complex128) complex128 { return cmplx.Pow(x, x) }},
		{"(1-cos(x))/x^2", "0", "8", func(x complex128) complex128 { return (1 - cmplx.Cos(x)) / (x * x) }},
		{"log(x)", "2", "9", cmplx.Log},
		{"cosh(x)*sinh(2*x)", "0", "9", func(x complex128) complex128 { return cmplx.Cosh(x) * cmplx.Sinh(2*x) }},
		{"1/(2+x)^3", "-1", "9", func(x complex128) complex128 { return 1 / cmplx.Pow(2+x, 3) }},
		{"exp(sin(x))/(1+x^2)", "1/2", "9", func(x complex128) complex128 { return cmplx.Exp(cmplx.Sin(x)) / (1 + x*x) }},
		// A divisor whose leading terms cancel: the truncation of exp, sin, cos must be tracked,
		// or the quotient silently loses its higher terms.
		{"(exp(x)-1-x)/x^2", "0", "6", func(x complex128) complex128 { return (cmplx.Exp(x) - 1 - x) / (x * x) }},
		{"(sin(x)-x)/x^3", "0", "8", func(x complex128) complex128 { return (cmplx.Sin(x) - x) / (x * x * x) }},
		// No float64 reference: cos(x) - 1 + x^2/2 cancels to 1e-8 there. The 256-bit evaluator
		// of the expression itself is the reference (f == nil).
		{"(cos(x)-1+x^2/2)/(exp(x)-1-x)^2", "0", "9", nil},
		{"x/(exp(x)-1)", "0", "8", func(x complex128) complex128 { return x / (cmplx.Exp(x) - 1) }},
		{"(x^9*x^3 + x^2)/x^2", "0", "10", func(x complex128) complex128 { return cmplx.Pow(x, 10) + 1 }},
		{"log(1+x)/sin(x)", "0", "7", func(x complex128) complex128 { return cmplx.Log(1+x) / cmplx.Sin(x) }},
	}
	for _, tc := range cases {
		got, err := seriesPowerEngineString(tc.expr, "x", tc.point, tc.order)
		if err != nil {
			t.Errorf("%s at %s: %v", tc.expr, tc.point, err)
			continue
		}
		center, _ := new(big.Rat).SetString(tc.point)
		c, _ := center.Float64()
		// 0.02^(order+1) is far below the tolerance for every order used here.
		x := complex(c+0.02, 0)
		var want complex128
		if tc.f != nil {
			want = tc.f(x)
		} else {
			want = cliValue(t, tc.expr, map[string]complex128{"x": x})
		}
		if v := cliValue(t, got, map[string]complex128{"x": x}); cmplx.Abs(v-want) > 1e-12 {
			t.Errorf("%s at %s: %v, want %v (difference %.3g)", tc.expr, tc.point, v, want, cmplx.Abs(v-want))
		}
	}
	for expr, want := range map[string]string{
		"exp(x)":            "1 + x + 1/2*x^2 + 1/6*x^3",
		"cos(x)^2+sin(x)^2": "1",
		"exp(a*x)":          "1 + a*x + 1/2*a^2*x^2 + 1/6*a^3*x^3",
		"sin(x)":            "x - 1/6*x^3",
		"x^5":               "0",
		"(exp(x)-1-x)/x^2":  "1/2 + 1/6*x + 1/24*x^2 + 1/120*x^3",
		// log(e) is 1, and e^u is exp(u).
		"e^x":            "1 + x + 1/2*x^2 + 1/6*x^3",
		"e^(1+x)":        "exp(1) + exp(1)*x + 1/2*exp(1)*x^2 + 1/6*exp(1)*x^3",
		"e^(log(1+x)/x)": "exp(1) - 1/2*exp(1)*x + 11/24*exp(1)*x^2 - 7/16*exp(1)*x^3",
		"(1+x)^(1/x)":    "exp(1) - 1/2*exp(1)*x + 11/24*exp(1)*x^2 - 7/16*exp(1)*x^3",
		"log(e+x)":       "1 + 1/e*x - 1/2/e^2*x^2 + 1/3/e^3*x^3",
		"2^x":            "1 + log(2)*x + 1/2*log(2)^2*x^2 + 1/6*log(2)^3*x^3",
	} {
		if got, err := seriesPowerEngineString(expr, "x", "0", "3"); err != nil || got != want {
			t.Errorf("series(%s) = %q, %v; want %q", expr, got, err, want)
		}
	}
	// Outside the engine: declined, and SeriesExprString falls back to the Laurent code.
	for _, expr := range []string{"1/x", "log(x)", "sqrt(x)", "1/(sin(1)^2+cos(1)^2-1+x)"} {
		if got, err := seriesPowerEngineString(expr, "x", "0", "3"); !errors.Is(err, errSeriesDeclined) {
			t.Errorf("%s: expected a decline, got %q %v", expr, got, err)
		}
	}
	if got, err := SeriesExprString("1/x", "x", "0", "3"); err != nil || got != "1/x" {
		t.Errorf("fallback for 1/x: %q %v", got, err)
	}
	if got := cliValue(t, mustSeries(t, "1/sin(x)", "0", "3"), map[string]complex128{"x": 0.02}); math.Abs(real(got)-1/math.Sin(0.02)) > 1e-8 {
		t.Errorf("fallback for 1/sin(x): %v", got)
	}
}

func mustSeries(t *testing.T, expr, point, order string) string {
	t.Helper()
	got, err := SeriesExprString(expr, "x", point, order)
	if err != nil {
		t.Fatal(err)
	}
	return got
}

func TestCLISupportHelpers(t *testing.T) {
	for expr, want := range map[string]string{
		"cosh(x)^2-sinh(x)^2":     "1",
		"(x^2-1)/(x-1)":           "x + 1",
		"sin(x)^2+cos(x)^2":       "1",
		"tan(x)-sin(x)/cos(x)":    "0",
		"exp(log(x))":             "x",
		"sin(t)^2+cos(t)^2":       "1",
		"tanh(y)*cosh(y)-sinh(y)": "0",
	} {
		if got, err := SimplifyAutoString(expr); err != nil || got != want {
			t.Errorf("simplify(%s) = %q, %v; want %q", expr, got, err, want)
		}
	}
	// Branch-dependent rewrites are not made without an assumption: each of these is returned
	// as a function equal to the input for negative and for complex values too.
	for _, expr := range []string{"sqrt(x^2)", "sqrt(y^2) + x", "(x^4)^(1/4)", "sqrt(x^2) - x", "sqrt((x+10)^2)",
		"sqrt(x^2+2*x*y+y^2)", "sqrt(x)*sqrt(y)", "1/sqrt(1/x)", "sqrt(1/x) - 1/sqrt(x)", "log(exp(x))", "sqrt(x^4)",
		"log(x*y) - log(x) - log(y)", "(x^3)^(1/3)", "log(x^2) - 2*log(x)"} {
		got, err := SimplifyAutoString(expr)
		if err != nil {
			t.Errorf("simplify(%s): %v", expr, err)
			continue
		}
		for _, v := range []complex128{-1.3, 0.8, -11, complex(-0.4, 7.5), complex(2, -9)} {
			p := map[string]complex128{"x": v, "y": -v * 1.7}
			if a, b := cliValue(t, got, p), cliValue(t, expr, p); cmplx.Abs(a-b) > 1e-12*(1+cmplx.Abs(b)) {
				t.Errorf("simplify(%s) = %s is wrong at %v: %v, want %v", expr, got, p, a, b)
			}
		}
	}
	// Identities that hold on every branch are still found.
	for expr, want := range map[string]string{
		"sqrt(x)^2":                "x",
		"sqrt(x)*sqrt(x)":          "x",
		"x^(3/2)/sqrt(x)":          "x",
		"exp(2*log(x))":            "x^2",
		"sin(2*x)-2*sin(x)*cos(x)": "0",
		"sec(x)^2-tan(x)^2":        "1",
		"exp(x)*exp(-x)":           "1",
		"1/(1+tan(x)^2)-cos(x)^2":  "0",
	} {
		if got, err := SimplifyAutoString(expr); err != nil || got != want {
			t.Errorf("simplify(%s) = %q, %v; want %q", expr, got, err, want)
		}
	}
	if _, err := AssumeString("x > 0"); err != nil {
		t.Fatal(err)
	}
	if got, err := SimplifyAutoString("sqrt(x^2)"); err != nil || got != "x" {
		t.Errorf("sqrt(x^2) with x > 0: %q %v", got, err)
	}
	ClearAssumptions()
	if got, err := SimplifyAutoString("cosh(x)"); err != nil || got != "cosh(x)" {
		t.Errorf("cosh(x) should stay as it is, got %q %v", got, err)
	}
	for _, tc := range []struct{ expr, variable, want string }{
		{"x*sin(x)", "x", "sin(x) + x*cos(x)"},
		{"exp(a*x^2)", "x", "exp(a*x^2)*2*a*x"},
		{"log(x)/x", "x", "(1 - log(x))/x^2"},
		{"y^3", "x", "0"},
	} {
		got, err := DiffExprString(tc.expr, tc.variable)
		if err != nil {
			t.Errorf("diff(%s): %v", tc.expr, err)
			continue
		}
		cliSameValue(t, got, tc.want)
	}
	got, err := SubsExprString("x^2+a", map[string]string{"a": "2*sin(b)", "x": "a"})
	if err != nil {
		t.Fatal(err)
	}
	cliSameValue(t, got, "a^2+2*sin(b)") // simultaneous: the new a is not substituted again
	all, inside, err := ExprSymbolsString("a*sin(t) + e^x + pi*y")
	if err != nil || strings.Join(all, ",") != "a,t,x,y" || strings.Join(inside, ",") != "t,x" {
		t.Errorf("symbols: %v %v %v", all, inside, err)
	}
}

// TestSimplifyCertificate: the certificate accepts identities that hold on every branch and
// refuses the ones that depend on the unwinding number, whichever side is "simpler".
func TestSimplifyCertificate(t *testing.T) {
	certified := func(a, b string) bool {
		pa, err := parseStandaloneExpr(a)
		if err != nil {
			t.Fatal(err)
		}
		pb, err := parseStandaloneExpr(b)
		if err != nil {
			t.Fatal(err)
		}
		return simplifyCertified(pa, pb)
	}
	for _, pair := range [][2]string{
		{"(x^2-1)/(x-1)", "x+1"},
		{"sin(x)^2+cos(x)^2", "1"},
		{"tan(x)", "sin(x)/cos(x)"},
		{"cosh(x)^2-sinh(x)^2", "1"},
		{"exp(log(x))", "x"},
		{"exp(a+b)", "exp(a)*exp(b)"},
		{"exp(x/2)^2", "exp(x)"},
		{"cos(2*x)", "1-2*sin(x)^2"},
		{"sinh(2*x)", "2*sinh(x)*cosh(x)"},
		{"sqrt(x+1)^4", "x^2+2*x+1"},
		{"(x+y)^(2/3)", "((x+y)^(1/3))^2"},
		{"e^x*e^y", "exp(x+y)"},
		{"cot(x)*tan(x)", "1"},
		{"sqrt((x+10)^2)", "sqrt(x^2+20*x+100)"},
	} {
		if !certified(pair[0], pair[1]) || !certified(pair[1], pair[0]) {
			t.Errorf("%s = %s is an identity on every branch and should be certified", pair[0], pair[1])
		}
	}
	for _, pair := range [][2]string{
		{"sqrt(x^2)", "x"},
		{"sqrt((x+10)^2)", "x+10"},
		{"sqrt(x)*sqrt(y)", "sqrt(x*y)"},
		{"log(exp(x))", "x"},
		{"log(x*y)", "log(x)+log(y)"},
		{"sqrt(1/x)", "1/sqrt(x)"},
		{"(x^2)^(3/2)", "x^3"},
		{"arctan(tan(x))", "x"},
		{"x+1", "x+2"},
		{"sin(x)", "cos(x)"},
	} {
		if certified(pair[0], pair[1]) || certified(pair[1], pair[0]) {
			t.Errorf("%s = %s must not be certified", pair[0], pair[1])
		}
	}
}
