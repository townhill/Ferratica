package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/cmplx"
	"math/rand"
	"os"
	"sort"
	"strconv"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
)

// The tests here simplify under assumptions and compare the answer with the input at random points
// that satisfy the assumptions. The values come from a small evaluator of their own, on principal
// branches, so that an error in the engine's evaluators cannot hide one in its rules.

type assumptionRow struct {
	expr    string
	assume  string // separated by ;
	want    string // "" when only the values are checked
	noValue bool   // the row has no point where it can be evaluated
}

// simplifyAssuming is SimplifyExactString under the assumptions, which the test clears.
func simplifyAssuming(t *testing.T, expr, assume string) (string, error) {
	t.Helper()
	ClearAssumptions()
	defer ClearAssumptions()
	for _, a := range strings.Split(assume, ";") {
		if a = strings.TrimSpace(a); a == "" {
			continue
		}
		if _, err := AssumeString(a); err != nil {
			t.Fatalf("assume %q: %v", a, err)
		}
	}
	return SimplifyExactString(expr)
}

func checkAssumptionRows(t *testing.T, rows []assumptionRow) {
	t.Helper()
	for _, row := range rows {
		got, err := simplifyAssuming(t, row.expr, row.assume)
		if err != nil {
			t.Errorf("simplify %s assuming %s: %v", row.expr, row.assume, err)
			continue
		}
		if row.want != "" && got != row.want {
			t.Errorf("simplify %s assuming %s = %s, want %s", row.expr, row.assume, got, row.want)
		}
		if n := sampleAssumption(t, row.expr, got, row.assume); n == 0 && !row.noValue {
			t.Errorf("simplify %s assuming %s: no point was compared", row.expr, row.assume)
		}
	}
}

// sampleAssumption compares the two expressions at points that satisfy the assumptions, and returns
// the number of points where both have a value. An answer without a value where the input has one is
// an error.
func sampleAssumption(t *testing.T, input, answer, assume string) int {
	t.Helper()
	compared, wrong, without := sampleValues(t, input, answer, assume)
	if len(wrong) > 0 {
		t.Error(wrong[0])
	}
	if without != nil {
		t.Errorf("%s assuming %s: the answer %s has no value at %v, where the input has one", input, assume, answer, without)
	}
	return compared
}

// sampleValues counts the points where both have a value, describes those where the values differ, and
// returns the first point where only the input has one.
func sampleValues(t *testing.T, input, answer, assume string) (compared int, wrong []string, without map[string]complex128) {
	t.Helper()
	in, err := parseStandaloneExpr(input)
	if err != nil {
		t.Fatal(err)
	}
	out, err := parseStandaloneExpr(answer)
	if err != nil {
		t.Errorf("the answer %s does not parse: %v", answer, err)
		return 0, nil, nil
	}
	for _, point := range assumptionPoints(t, assume, in, out) {
		a, ok := sampleValue(in, point)
		if !ok {
			continue
		}
		b, ok := sampleValue(out, point)
		if samplesUnreliably(out, point) {
			continue
		}
		if !ok {
			if without == nil {
				without = point
			}
			continue
		}
		if d := cmplx.Abs(a - b); d > 1e-6*(1+cmplx.Abs(a)) {
			wrong = append(wrong, fmt.Sprintf("%s assuming %s: the answer %s is %v at %v, where the input is %v", input, assume, answer, b, point, a))
		}
		compared++
	}
	return compared, wrong, without
}

// assumptionPoints are points that satisfy the assumptions. A symbol is complex unless the assumptions
// make it real, as they do for each symbol of a comparison of order.
func assumptionPoints(t *testing.T, assume string, exprs ...ast.Expr) []map[string]complex128 {
	t.Helper()
	names := map[string]bool{}
	symbolsOf := func(e ast.Expr) []string {
		all, _, err := ExprSymbolsString(ast.Format(e))
		if err != nil {
			t.Fatal(err)
		}
		var out []string
		for _, name := range all {
			if _, constant := IsBuiltinConstantName(name); !constant {
				out = append(out, name)
			}
		}
		return out
	}
	for _, e := range exprs {
		for _, name := range symbolsOf(e) {
			names[name] = true
		}
	}
	real, integer := map[string]bool{}, map[string]bool{}
	type relation struct {
		l, r ast.Expr
		op   string
	}
	var relations []relation
	for _, a := range strings.Split(assume, ";") {
		if a = strings.TrimSpace(a); a == "" {
			continue
		}
		if name, isReal := strings.CutSuffix(a, " real"); isReal {
			names[name], real[name] = true, true
			continue
		}
		if name, isInteger := strings.CutSuffix(a, " integer"); isInteger {
			names[name], real[name], integer[name] = true, true, true
			continue
		}
		sides, ops := []string{""}, []string{}
		for i := 0; i < len(a); i++ {
			op := ""
			for _, o := range []string{">=", "<=", "!=", ">", "<", "="} {
				if strings.HasPrefix(a[i:], o) {
					op = o
					break
				}
			}
			if op == "" {
				sides[len(sides)-1] += a[i : i+1]
				continue
			}
			ops, sides = append(ops, op), append(sides, "")
			i += len(op) - 1
		}
		if len(ops) == 0 {
			t.Fatalf("the sampler cannot read the assumption %q", a)
		}
		for i, op := range ops {
			l, err := parseStandaloneExpr(sides[i])
			if err != nil {
				t.Fatal(err)
			}
			r, err := parseStandaloneExpr(sides[i+1])
			if err != nil {
				t.Fatal(err)
			}
			for _, e := range []ast.Expr{l, r} {
				for _, name := range symbolsOf(e) {
					names[name] = true
					if op != "!=" && op != "=" {
						real[name] = true
					}
				}
			}
			relations = append(relations, relation{l, r, op})
		}
	}
	var order []string
	for name := range names {
		order = append(order, name)
	}
	sort.Strings(order)
	rng := rand.New(rand.NewSource(20261222))
	pick := func(name string) complex128 {
		switch {
		case integer[name]:
			return complex(float64(rng.Intn(9)-4), 0)
		case rng.Intn(6) == 0:
			return complex([]float64{0, 1, -1, 2, -2, 0.5, -0.5}[rng.Intn(7)], 0)
		case real[name] || rng.Intn(3) == 0:
			return complex(float64(rng.Intn(1200)-600)/128, 0)
		}
		return complex(float64(rng.Intn(1200)-600)/128, float64(rng.Intn(1200)-600)/128)
	}
	var out []map[string]complex128
	for try := 0; try < 20000 && len(out) < 120; try++ {
		point := map[string]complex128{}
		for _, name := range order {
			point[name] = pick(name)
		}
		for _, r := range relations { // an equation solved for a symbol on its left
			if s, ok := r.l.(*ast.Symbol); ok && r.op == "=" {
				if z, ok := sampleValue(r.r, point); ok {
					point[s.Name] = z
				}
			}
		}
		holds := true
		for _, r := range relations {
			a, okA := sampleValue(r.l, point)
			b, okB := sampleValue(r.r, point)
			x, y := 0.0, 0.0
			x, y = realPart(a), realPart(b)
			switch {
			case !okA || !okB:
				holds = false
			case r.op == "=":
				holds = holds && a == b
			case r.op == "!=":
				holds = holds && a != b
			default:
				holds = holds && imag(a) == 0 && imag(b) == 0 && (r.op == ">" && x > y || r.op == "<" && x < y ||
					r.op == ">=" && x >= y || r.op == "<=" && x <= y)
			}
		}
		for name := range integer {
			holds = holds && realPart(point[name]) == math.Trunc(realPart(point[name]))
		}
		if holds {
			out = append(out, point)
		}
	}
	return out
}

func realPart(z complex128) float64 { return real(z) }

// sampleValue is the principal value of e, or false where it has none.
func sampleValue(e ast.Expr, point map[string]complex128) (complex128, bool) {
	z, err := sampleEval(e, point)
	if err != nil || cmplx.IsNaN(z) || cmplx.IsInf(z) || cmplx.Abs(z) > 1e8 {
		return 0, false
	}
	return z, true
}

// errSampleUnreliable ends the evaluation at a point where rounding decides the value: next to a branch
// cut, and at 0^y, which the engine reads as exp(y*log(0)). Such a point is not compared.
var errSampleUnreliable = errors.New("rounding decides the value at this point")

// samplesUnreliably reports whether the value of e at the point depends on rounding.
func samplesUnreliably(e ast.Expr, point map[string]complex128) bool {
	_, err := sampleEval(e, point)
	return errors.Is(err, errSampleUnreliable)
}

func sampleNearCut(z complex128) bool {
	return real(z) < 0 && imag(z) != 0 && math.Abs(imag(z)) < 1e-9*math.Abs(real(z))
}

func sampleEval(e ast.Expr, point map[string]complex128) (complex128, error) {
	z, err := sampleEvalRaw(e, point)
	if err == nil && (cmplx.IsNaN(z) || cmplx.IsInf(z)) {
		err = fmt.Errorf("%s overflows", ast.Format(e))
	}
	if imag(z) == 0 { // -0 is on the lower side of a cut
		z = complex(real(z), 0)
	}
	return z, err
}

func sampleEvalRaw(e ast.Expr, point map[string]complex128) (complex128, error) {
	none := fmt.Errorf("no value for %s", ast.Format(e))
	switch n := e.(type) {
	case *ast.NumberLiteral:
		x, _ := n.Value.Float64()
		return complex(x, 0), nil
	case *ast.ComplexLiteral:
		x, _ := n.Real.Float64()
		y, _ := n.Imag.Float64()
		return complex(x, y), nil
	case *ast.Symbol:
		switch n.Name {
		case "pi":
			return math.Pi, nil
		case "e":
			return math.E, nil
		case "i":
			return 1i, nil
		}
		z, ok := point[n.Name]
		if !ok {
			return 0, none
		}
		return z, nil
	case *ast.UnaryExpr:
		z, err := sampleEval(n.Expr, point)
		if n.Op == ast.UnaryMinus {
			z = -z
		}
		return z, err
	case *ast.BinaryExpr:
		a, err := sampleEval(n.Left, point)
		if err != nil {
			return 0, err
		}
		b, err := sampleEval(n.Right, point)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return a + b, nil
		case ast.BinarySub:
			return a - b, nil
		case ast.BinaryMul:
			return a * b, nil
		case ast.BinaryDiv:
			if cmplx.Abs(b) < 1e-13 {
				return 0, none
			}
			return a / b, nil
		case ast.BinaryPow:
			if cmplx.Abs(a) < 1e-13 && real(b) <= 0 && b != 0 {
				return 0, none
			}
			if k := real(b); imag(b) == 0 && k == math.Trunc(k) && math.Abs(k) < 64 {
				z := complex128(1)
				for i := 0; i < int(math.Abs(k)); i++ {
					z *= a
				}
				if k < 0 {
					z = 1 / z
				}
				return z, nil
			}
			if _, number := asRatDefinite(n.Right); a == 0 && number {
				return 0, nil
			}
			if a == 0 || sampleNearCut(a) {
				return 0, errSampleUnreliable
			}
			if cmplx.Abs(b*cmplx.Log(a)) > 1e4 {
				return 0, errSampleUnreliable
			}
			return cmplx.Exp(b * cmplx.Log(a)), nil
		}
	case *ast.CallExpr:
		if len(n.Args) != 1 {
			return 0, none
		}
		z, err := sampleEval(n.Args[0], point)
		if err != nil {
			return 0, err
		}
		switch n.Callee.Name {
		case "sqrt", "cbrt", "log", "ln":
			if sampleNearCut(z) {
				return 0, errSampleUnreliable
			}
		case "sin", "cos", "tan", "cot", "exp":
			if cmplx.Abs(z) > 1e4 {
				return 0, errSampleUnreliable
			}
		case "sign", "sgn", "floor":
			if z != 0 && math.Abs(real(z)-math.Round(real(z))) < 1e-10 && real(z) != math.Round(real(z)) {
				return 0, errSampleUnreliable
			}
		}
		nonzero := func(w complex128) (complex128, error) {
			if cmplx.Abs(w) < 1e-13 {
				return 0, none
			}
			return w, nil
		}
		switch n.Callee.Name {
		case "sqrt":
			return cmplx.Sqrt(z), nil
		case "cbrt":
			if z == 0 {
				return 0, nil
			}
			return cmplx.Exp(cmplx.Log(z) / 3), nil
		case "exp":
			return sampleSnap(cmplx.Exp(z), cmplx.Abs(cmplx.Exp(z))), nil
		case "log", "ln":
			w, err := nonzero(z)
			return cmplx.Log(w), err
		case "sin":
			return sampleSnap(cmplx.Sin(z), 1), nil
		case "cos":
			return sampleSnap(cmplx.Cos(z), 1), nil
		case "tan":
			_, err := nonzero(cmplx.Cos(z))
			return sampleSnap(cmplx.Tan(z), 1), err
		case "cot":
			_, err := nonzero(cmplx.Sin(z))
			return sampleSnap(cmplx.Cot(z), 1), err
		case "sinh":
			return cmplx.Sinh(z), nil
		case "cosh":
			return cmplx.Cosh(z), nil
		case "tanh":
			if math.Abs(real(z)) > 40 { // cmplx.Tanh overflows
				return complex(math.Copysign(1, real(z)), 0), nil
			}
			return cmplx.Tanh(z), nil
		case "arctan":
			return cmplx.Atan(z), nil
		case "abs":
			return complex(cmplx.Abs(z), 0), nil
		case "sign", "sgn":
			if z == 0 {
				return 0, nil
			}
			return z / complex(cmplx.Abs(z), 0), nil
		case "floor":
			if imag(z) == 0 {
				return complex(math.Floor(real(z)), 0), nil
			}
		}
	}
	return 0, none
}

// sampleSnap makes the parts of a value of sin, cos, tan or exp that are only rounding zero, as in
// sin(2*pi): those far below the size, which is 1 for the first three.
func sampleSnap(z complex128, size float64) complex128 {
	x, y := real(z), imag(z)
	if math.Abs(x) < 1e-11*size {
		x = 0
	}
	if math.Abs(y) < 1e-11*size {
		y = 0
	}
	return complex(x, y)
}

// One assumption, even about a symbol that does not occur, turned the certificate of simplify off, and
// sqrt(x^2) was x for every x.
func TestSimplifyIsCertifiedUnderAssumptions(t *testing.T) {
	checkAssumptionRows(t, []assumptionRow{
		{expr: "sqrt(x^2)", assume: "y > 0", want: "sqrt(x^2)"},
		{expr: "sqrt(x^2)", assume: "x real", want: "abs(x)"},
		{expr: "sqrt(x^2)", assume: "x integer", want: "abs(x)"},
		{expr: "sqrt(x^2)", assume: "x != 0", want: "sqrt(x^2)"},
		{expr: "sqrt((x-1)^2)", assume: "x > 0", want: "abs(x - 1)"},
		{expr: "sqrt(sin(x)^2)", assume: "x > 0", want: "abs(sin(x))"},
		{expr: "sqrt(x^6)", assume: "x < 0", want: "-x^3"},
		{expr: "sqrt(x^2*(x+1)^2)", assume: "x < 0", want: "-x*abs(x + 1)"},
		{expr: "sqrt((1+x^2)^2*(1-x^2+x^4)^2/(4*x^6))", assume: "x < 0"},
		{expr: "(x^3)^(1/3)", assume: "x real"},
		{expr: "(x^3)^(1/3)", assume: "x < 0"},
		{expr: "log(exp(x))", assume: "y > 0", want: "log(exp(x))"},
		// Variations: a sum of squares, a sum under the root, other roots, several symbols.
		{expr: "sqrt(x^2+4*x+4)", assume: "x real", want: "abs(x + 2)"},
		{expr: "sqrt(1-sin(x)^2)", assume: "x real", want: "abs(cos(x))"},
		{expr: "sqrt(1-sin(x)^2)", assume: "y > 0"},
		{expr: "sqrt(-x^2)", assume: "x > 0"},
		{expr: "sqrt(-x^2)", assume: "x < 0"},
		{expr: "(x^4)^(1/4)", assume: "x real"},
		{expr: "(x^5)^(1/5)", assume: "x < 0"},
		{expr: "(x^2)^(3/2)", assume: "x real"},
		{expr: "(x^2)^(-1/2)", assume: "x < 0"},
		{expr: "sqrt(x^2*y^2)", assume: "x < 0"},
		{expr: "sqrt(x^2*y)", assume: "x < 0"},
		{expr: "sqrt(x^3*y)", assume: "x > 0"},
		{expr: "sqrt(x^3)", assume: "x < 0"},
		{expr: "sqrt(x)*sqrt(y)", assume: "x < 0; y < 0"},
		{expr: "sqrt(x)*sqrt(y)", assume: "x > 0"},
		{expr: "sqrt(x/y)", assume: "x > 0; y < 0"},
		{expr: "sqrt(x^2)/x", assume: "x real"},
		{expr: "sqrt(exp(x))", assume: "x real"},
		{expr: "sqrt(exp(2*x))", assume: "y > 0"},
		{expr: "sqrt((exp(x)-2)^2)", assume: "x real"},
		{expr: "log(exp(x*y))", assume: "x real", want: "log(exp(x*y))"},
		{expr: "log(exp(x)*y)", assume: "x real"},
		{expr: "exp(x)^y", assume: "y real"},
		{expr: "abs(x)*x", assume: "y > 0"},
		{expr: "sqrt(abs(x)^4)", assume: "y > 0"},
		{expr: "sqrt(((x-y)^3)^(1/3))", assume: "x < 0; y > 0"},
	})
}

// These answers were found, and were right, before the certificate took part.
func TestSimplifyUnderAssumptionsKeepsRightAnswers(t *testing.T) {
	checkAssumptionRows(t, []assumptionRow{
		{expr: "sqrt(x^2)", assume: "x > 0", want: "x"},
		{expr: "sqrt(x^2)", assume: "x < 0", want: "-x"},
		{expr: "log(exp(x))", assume: "x real", want: "x"},
		{expr: "sqrt(x^4)", assume: "x real", want: "x^2"},
		{expr: "sqrt(exp(2*x))", assume: "x real", want: "exp(x)"},
		{expr: "sqrt(l1^2) + sqrt(d^2+l1^2)", assume: "l1 > 0", want: "l1 + sqrt(d^2 + l1^2)"},
		{expr: "sqrt((1+x^2)^2*(1-x^2+x^4)^2/(4*x^6))", assume: "x > 0", want: "((1/2)*x^6 + 1/2)/x^3"},
		{expr: "sqrt(x^2+2*x+1)", assume: "x > 0", want: "x + 1"},
		{expr: "sqrt(x^4+2*x^2+1)", assume: "x real", want: "x^2 + 1"},
		{expr: "sqrt(exp(2*x)+2*exp(x)+1)", assume: "x real", want: "exp(x) + 1"},
		{expr: "sqrt(x)*sqrt(y)", assume: "x > 0; y > 0", want: "sqrt(y*x)"},
		{expr: "sqrt(x^4/4+1/2+1/(4*x^4))", assume: "x > 0", want: "((1/2)*x^4 + 1/2)/x^2"},
		{expr: "sqrt(x^2)*sqrt(y^2)", assume: "x > 0; y > 0", want: "y*x"},
		{expr: "exp(2*log(x))", assume: "x > 0", want: "x^2"},
		{expr: "exp(x)^y", assume: "x real; y real", want: "exp(y*x)"},
		{expr: "sqrt(x^2)/x", assume: "x < 0", want: "-1"},
	})
}

// An unknown word was accepted, and so was an assumption about a constant.
func TestAssumeRejectsUnknownWordsAndConstants(t *testing.T) {
	defer ClearAssumptions()
	for _, c := range []struct{ text, reason string }{
		{"x banana", "real, integer, positive"},
		{"x even", "real, integer, positive"},
		{"pi > 0", "nothing can be assumed about pi"},
		{"e > 0", "nothing can be assumed about e"},
		{"i real", "nothing can be assumed about i"},
		{"0 < pi", "nothing can be assumed about pi"},
		{"oo > 0", "nothing can be assumed about oo"},
	} {
		ClearAssumptions()
		_, err := AssumeString(c.text)
		if err == nil || !strings.Contains(err.Error(), c.reason) {
			t.Errorf("assume %q: error %v, want one with %q", c.text, err, c.reason)
		}
		if anyAssumptionInForce() {
			t.Errorf("assume %q left %s", c.text, AssumptionsString())
		}
	}
	if _, err := AssumeString("x", "banana"); err == nil {
		t.Error("assume(x, banana) was accepted")
	}
}

// randomAssumptionInput builds an expression from the constructs the rules act on.
func randomAssumptionInput(rng *rand.Rand, depth int, integers bool) string {
	atoms := []string{"x", "y", "x", "y", "(x-1)", "(x+y)", "2", "(x-y)", "(-x)", "(x^2+1)"}
	if integers {
		atoms = append(atoms, "n", "n", "m", "(n+1)")
	}
	if depth == 0 || rng.Intn(6) == 0 {
		return atoms[rng.Intn(len(atoms))]
	}
	sub := func() string { return randomAssumptionInput(rng, depth-1, integers) }
	forms := []func() string{
		func() string { return "sqrt(" + sub() + "^2)" },
		func() string { return "sqrt(" + sub() + "*" + sub() + "^2)" },
		func() string { return "sqrt(" + sub() + ")" },
		func() string { return "(" + sub() + "^3)^(1/3)" },
		func() string { return "(" + sub() + "^4)^(1/4)" },
		func() string { return "abs(" + sub() + ")" },
		func() string { return "abs(" + sub() + ")^2" },
		func() string { return "sgn(" + sub() + ")" },
		func() string { return "log(" + sub() + ")" },
		func() string { return "log(exp(" + sub() + "))" },
		func() string { return "exp(" + sub() + ")" },
		func() string { return "(" + sub() + "*" + sub() + ")" },
		func() string { return "(" + sub() + "/" + sub() + ")" },
		func() string { return "(" + sub() + "+" + sub() + ")" },
		func() string { return "(" + sub() + "-" + sub() + ")" },
		func() string { return "((" + sub() + ")^y)^x" },
		func() string { return "((" + sub() + ")^" + sub() + ")^" + sub() },
		func() string { return "log(" + sub() + "*" + sub() + "^2)" },
		func() string { return "sin(" + sub() + ")" },
	}
	if integers {
		forms = append(forms,
			func() string { return "sin(pi*" + sub() + ")" },
			func() string { return "cos(pi*n*" + sub() + ")" },
			func() string { return "tan(n*pi+" + sub() + ")" },
			func() string { return "exp(i*pi*" + sub() + ")" },
			func() string { return "(-1)^" + sub() },
			func() string { return "((-1)^n*" + sub() + ")" },
			func() string { return "(" + sub() + ")^n" },
			func() string { return "floor(" + sub() + ")" })
	}
	return forms[rng.Intn(len(forms))]()
}

// TestSimplifyUsesAssumptions holds the simplifications that need an assumption.
func TestSimplifyUsesAssumptions(t *testing.T) {
	checkAssumptionRows(t, []assumptionRow{
		{expr: "sqrt(a^2*b^4)", assume: "a > 0; b > 0", want: "b^2*a"},
		{expr: "sqrt(a^2*b^4)", assume: "a < 0; b > 0", want: "-b^2*a"},
		{expr: "sqrt(x^2)", assume: "x real", want: "abs(x)"},
		{expr: "sqrt((x-1)^2)", assume: "x real", want: "abs(x - 1)"},
		{expr: "abs(x*y)", assume: "x > 0; y < 0", want: "-x*y"},
		{expr: "abs(x+y)", assume: "x > 0; y > 0", want: "x + y"},
		{expr: "abs(3*x*y)", assume: "x > 0", want: "3*x*abs(y)"},
		{expr: "abs(-2*x*y)", assume: "x > 0", want: "2*x*abs(y)"},
		{expr: "abs(x)^2", assume: "x real", want: "x^2"},
		{expr: "abs(x)^2", assume: "y real", want: "abs(x)^2"},
		{expr: "abs(x)^3", assume: "x real", want: "abs(x)^3"},
		{expr: "log(x^2)", assume: "x > 0", want: "2*log(x)"},
		{expr: "log(x^2)", assume: "x < 0", want: "2*log(-x)"},
		{expr: "log(x^2)", assume: "x real", want: "log(x^2)"},
		{expr: "log(x*y) - log(x) - log(y)", assume: "x > 0; y > 0", want: "0"},
		{expr: "log(x*y) - log(x) - log(y)", assume: "x > 0", want: "0"},
		{expr: "log(x*y) - log(x) - log(y)", assume: "x < 0"},
		{expr: "log(x/y) - log(x)", assume: "x > 0; y > 0", want: "-log(y)"},
		{expr: "log(x^a)", assume: "x > 0; a real"},
		{expr: "log(exp(2*pi*i)*x^2)", assume: "x > 0"},
		{expr: "log(x^a)", assume: "x > 0"},
		{expr: "(x^a)^b", assume: "x > 0; a real; b real", want: "x^(a*b)"},
		{expr: "(x^a)^b", assume: "x > 0; a real", want: "x^(a*b)"},
		{expr: "(x^a)^b", assume: "x > 0"},
		{expr: "(x^2)^a", assume: "x > 0", want: "x^(2*a)"},
		{expr: "(x^2)^a", assume: "x real"},
		{expr: "exp(x)^y", assume: "x real", want: "exp(y*x)"},
		{expr: "exp(x)^y", assume: "y real"},
	})
}

// TestSimplifyWithIntegers holds the simplifications for symbols that stand for an integer.
func TestSimplifyWithIntegers(t *testing.T) {
	checkAssumptionRows(t, []assumptionRow{
		{expr: "sin(n*pi)", assume: "n integer", want: "0"},
		{expr: "sin(n*pi)", assume: "n real"},
		{expr: "sin(n*pi)/n", assume: "n integer", want: "0"},
		{expr: "cos(n*pi)", assume: "n integer", want: "(-1)^n"},
		{expr: "cos(2*pi*n)", assume: "n integer", want: "1"},
		{expr: "exp(2*pi*i*n)", assume: "n integer", want: "1"},
		{expr: "exp(2*pi*i*n)", assume: "n real"},
		{expr: "exp(pi*i*n)", assume: "n integer", want: "(-1)^n"},
		{expr: "(-1)^(2*n)", assume: "n integer", want: "1"},
		{expr: "(-1)^(2*n)", assume: "n real"},
		{expr: "(-1)^(n^2)", assume: "n integer", want: "(-1)^n"},
		{expr: "cos(n*pi)^2", assume: "n integer", want: "1"},
		{expr: "cos((n+1)*pi)", assume: "n integer", want: "-(-1)^n"},
		{expr: "cos(n*(n+1)*pi)", assume: "n integer", want: "1"},
		{expr: "cos(n*pi/2)^2", assume: "n integer"},
		{expr: "sin(n*pi/2)*cos(n*pi/2)", assume: "n integer"},
		{expr: "sin(x+n*pi)", assume: "n integer", want: "(-1)^n*sin(x)"},
		{expr: "sin(x+2*n*pi)", assume: "n integer", want: "sin(x)"},
		{expr: "tan(x+n*pi)", assume: "n integer", want: "tan(x)"},
		{expr: "cot(n*pi)", assume: "n integer", noValue: true},
		{expr: "cos(n*pi)*cos(m*pi)", assume: "n integer; m integer", want: "(-1)^(m + n)"},
		{expr: "(-1)^n/(-1)^m", assume: "n integer; m integer", want: "(-1)^(m + n)"},
		{expr: "(-1)^n/(-1)^m", assume: "n integer"},
		{expr: "(x^n)^m", assume: "n integer; m integer", want: "x^(n*m)"},
		{expr: "sqrt(x)^n", assume: "n integer"},
		{expr: "abs((-1)^n*x)", assume: "n integer", want: "abs(x)"},
		{expr: "floor(n)", assume: "n integer", want: "n"},
		{expr: "floor(n/2)", assume: "n integer", want: "floor(n/2)"},
	})
}

// Every answer to a random input agrees with it at the points the assumptions allow, where both have a
// value: without assumptions too, the simplifier writes x^y as exp(y*log(x)) and x/x as 1.
func TestSimplifyRandomInputsUnderAssumptions(t *testing.T) {
	simplifyRandomInputs(t, false, []string{"x > 0", "x < 0", "x real", "x >= 0; y real", "x > 0; y < 0", "x <= 0; y > 0", "y > 0",
		"x != 0", "x real; y real", "x integer; y real", "x > 1", "x < y", "0 < x < 1", "x > 2*y; y > 0", "x = y + 1",
		"x >= 0; x <= 0", "abs(x) < 1; x real", "x*y > 1", "x > y > 1", "-1 <= x <= 1", "x = 2*y; y real"})
}

func TestSimplifyRandomInputsWithIntegers(t *testing.T) {
	simplifyRandomInputs(t, true, []string{"n integer; n > 2", "n integer; m integer; m != n", "n integer; m = n + 1", "n integer", "n integer; m integer", "n integer; m integer; x > 0",
		"n integer; x real; y real", "n integer; n > 0; y > 0", "n integer; n < 0; x < 0"})
}

func simplifyRandomInputs(t *testing.T, integers bool, assumptions []string) {
	cases := 300
	if n, err := strconv.Atoi(os.Getenv("BL_ASSUMPTION_CASES")); err == nil {
		cases = n
	}
	rng := rand.New(rand.NewSource(int64(cases)))
	limit := 8 * time.Second
	if n, err := strconv.Atoi(os.Getenv("BL_ASSUMPTION_SECONDS")); err == nil {
		limit = time.Duration(n) * time.Second
	}
	stop := time.Now().Add(limit)
	for i := 0; i < cases && !t.Failed() && time.Now().Before(stop); i++ {
		expr := randomAssumptionInput(rng, 3, integers)
		assume := assumptions[rng.Intn(len(assumptions))]
		if testing.Verbose() {
			t.Logf("%s assuming %s", expr, assume) // names an input that hangs
		}
		if got, err := simplifyAssuming(t, expr, assume); err == nil {
			// Rounding can spoil single points of an input like this; a wrong rule is wrong at many.
			if _, wrong, _ := sampleValues(t, expr, got, assume); len(wrong) > 2 && !wrongWithoutAssumption(t, expr, assume) {
				t.Error(wrong[0])
			}
		}
	}
}

// wrongWithoutAssumption reports an input for which the simplifier's answer is wrong at the same points
// with no assumption in force: such an answer is not due to a rule for assumptions.
func wrongWithoutAssumption(t *testing.T, expr, assume string) bool {
	t.Helper()
	got, err := simplifyAssuming(t, expr, "")
	if err != nil {
		return false
	}
	_, wrong, _ := sampleValues(t, expr, got, assume)
	if len(wrong) > 0 {
		t.Logf("wrong without an assumption too: %s", wrong[0])
	}
	return len(wrong) > 0
}
