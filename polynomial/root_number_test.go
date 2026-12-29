package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

func ratsOf(coefficients ...int64) []*big.Rat {
	out := make([]*big.Rat, len(coefficients))
	for i, c := range coefficients {
		out[i] = big.NewRat(c, 1)
	}
	return out
}

func answerValue(t *testing.T, text string) complex128 {
	t.Helper()
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		t.Fatalf("%s: %v", text, err)
	}
	v := ev.Eval(map[string]complex128{})
	if v.Err != "" {
		t.Fatalf("%s has no value: %s", text, v.Err)
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im)
}

// The order of the roots: the real ones first in increasing order, then the others by the real part and then the imaginary part.
func TestRootNumberOrder(t *testing.T) {
	for name, c := range map[string]struct {
		p    []*big.Rat // ascending
		want []complex128
	}{
		"all real":                 {ratsOf(-6, 11, -6, 1), []complex128{1, 2, 3}},
		"all real, irrational":     {ratsOf(1, -3, 0, 1), []complex128{complex(-2*math.Cos(math.Pi/9), 0), complex(2*math.Cos(4*math.Pi/9), 0), complex(2*math.Cos(2*math.Pi/9), 0)}},
		"none real":                {ratsOf(1, 0, 0, 0, 1), []complex128{cmplx.Exp(-0.75i * math.Pi), cmplx.Exp(0.75i * math.Pi), cmplx.Exp(-0.25i * math.Pi), cmplx.Exp(0.25i * math.Pi)}},
		"mixed":                    {ratsOf(-1, -1, 0, 0, 0, 1), []complex128{1.1673039782614187, -0.7648844336005847 - 0.3524715460317263i, -0.7648844336005847 + 0.3524715460317263i, 0.18123244446987538 - 1.0839541013177107i, 0.18123244446987538 + 1.0839541013177107i}},
		"equal real parts":         {ratsOf(4, 0, 5, 0, 1), []complex128{-2i, -1i, 1i, 2i}},
		"equal parts, two factors": {ratsOf(10, -14, 9, -4, 1), nil}, // two pairs, checked by the rules of the order below
		"a double root":            {ratsOf(-2, 5, -4, 1), []complex128{1, 1, 2}},
		"negative leading":         {ratsOf(2, 0, -1), []complex128{complex(-math.Sqrt2, 0), complex(math.Sqrt2, 0)}},
	} {
		roots, err := rootsInOrder(c.p)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if len(roots) != len(c.p)-1 {
			t.Errorf("%s: %d roots of a polynomial of degree %d", name, len(roots), len(c.p)-1)
			continue
		}
		var values []complex128
		for _, r := range roots {
			values = append(values, answerValue(t, ast.Format(r.expr("x"))))
		}
		for i, z := range values {
			var p complex128
			for k := len(c.p) - 1; k >= 0; k-- {
				q, _ := c.p[k].Float64()
				p = p*z + complex(q, 0)
			}
			if cmplx.Abs(p) > 1e-9 {
				t.Errorf("%s: root %d = %v leaves %v", name, i, z, p)
			}
			if c.want != nil && cmplx.Abs(z-c.want[i]) > 1e-12 {
				t.Errorf("%s: root %d is %v, want %v", name, i, z, c.want[i])
			}
			if i == 0 {
				continue
			}
			before := values[i-1]
			realBefore, realHere := roots[i-1].isReal(), roots[i].isReal()
			switch {
			case realHere && !realBefore:
				t.Errorf("%s: the real root %d comes after one that is not real", name, i)
			case realBefore == realHere && real(before) > real(z)+1e-9:
				t.Errorf("%s: roots %d and %d are out of order: %v, %v", name, i-1, i, before, z)
			case !realHere && !realBefore && math.Abs(real(before)-real(z)) < 1e-12 && imag(before) > imag(z):
				t.Errorf("%s: roots %d and %d with one real part are out of order: %v, %v", name, i-1, i, before, z)
			}
		}
	}
}

// (10^25*x - 1)*(10^25*x - 2)-like roots: sqrt(2) and a rational number that agrees with it to 25 digits. A comparison of floats sees
// one number.
func TestRootNumberOrderOfCloseRoots(t *testing.T) {
	near := "14142135623730950488016887/10^25"
	for _, c := range []struct {
		p    string
		k    int
		want string
	}{
		{"(x^2-2)*(x-" + near + ")", 1, near}, // below sqrt(2)
		{"(x^2-2)*(x-" + near + ")", 2, "sqrt(2)"},
		{"(x^2-2)*(x-14142135623730950488016888/10^25)", 1, "sqrt(2)"},
	} {
		e, err := parseStandaloneExpr("RootOf(" + c.p + ", " + string(rune('0'+c.k)) + ")")
		if err != nil {
			t.Fatal(err)
		}
		want, err := parseStandaloneExpr(c.want)
		if err != nil {
			t.Fatal(err)
		}
		if !simplifyCertified(e, want) {
			t.Errorf("RootOf(%s, %d) is not %s", c.p, c.k, c.want)
		}
	}
	// Two irrational roots that agree to more than 20 digits: x^2 = 2 and x^2 = 2 + 10^(-24).
	const both = "RootOf((x^2-2)*(10^24*x^2-2*10^24-1), "
	if v, err := SimplifyExactString(both + "2)"); err != nil || strings.ReplaceAll(v, " ", "") != "sqrt(2)" {
		t.Errorf("the smaller positive root is %q (%v), want sqrt(2)", v, err)
	}
	sign, real, ok := algebraicConstantSign(mustParseExpr(t, both+"3)-"+both+"2)"))
	if sign != 1 || !real || !ok {
		t.Errorf("the difference of two close roots has sign %d (real %v, decided %v), want 1", sign, real, ok)
	}
}

func TestRootNumberReadsBackAsPrinted(t *testing.T) {
	for in, want := range map[string]string{
		"RootOf(x^5-x-1, 0)":                        "RootOf(x^5-x-1, 0)",
		"RootOf(t^5-t-1, 3)":                        "RootOf(x^5-x-1, 3)",
		"RootOf(-2*x^5+2*x+2, 0)":                   "RootOf(x^5-x-1, 0)",
		"RootOf(x^5/3-x/3-1/3, 2)":                  "RootOf(x^5-x-1, 2)",
		"RootOf((x-1)*(x^5-x-1), 0)":                "1",
		"RootOf((x-1)*(x^5-x-1), 1)":                "RootOf(x^5-x-1, 0)",
		"RootOf((x-7)*(x^5-x-1), 0)":                "RootOf(x^5-x-1, 0)",
		"RootOf((x^5-x-1)^2, 1)":                    "RootOf(x^5-x-1, 0)", // a double root takes two indices
		"RootOf((x^5-x-1)^2, 2)":                    "RootOf(x^5-x-1, 1)",
		"RootOf(x^2-2, 1)":                          "sqrt(2)",
		"RootOf(x^2-2, 0)":                          "-sqrt(2)",
		"RootOf(3*x-2, 0)":                          "2/3",
		"RootOf(x^2-x-1, 1)":                        "(1+sqrt(5))/2",
		"RootOf(x^5-x-1, 0)^5-RootOf(x^5-x-1, 0)":   "1",
		"1/RootOf(x^5-x-1, 0)-RootOf(x^5-x-1, 0)^4": "-1",
	} {
		got, err := SimplifyExactString(in)
		if err != nil {
			t.Errorf("%s: %v", in, err)
			continue
		}
		a, b := mustParseExpr(t, got), mustParseExpr(t, want)
		if !simplifyCertified(a, b) || len(strings.ReplaceAll(got, " ", "")) > len(strings.ReplaceAll(want, " ", ""))+2 {
			t.Errorf("simplify %s is %s, want %s", in, got, want)
		}
		again, err := SimplifyExactString(got)
		if err != nil || strings.Contains(got, "RootOf") && again != got || !simplifyCertified(a, mustParseExpr(t, again)) {
			t.Errorf("%s reads back as %s (%v)", got, again, err)
		}
	}
}

// What is not an algebraic number is not read as one.
func TestRootNumberRejects(t *testing.T) {
	for _, in := range []string{
		"RootOf(x^5-x-1, 5)", "RootOf(x^5-x-1, -1)", "RootOf(x^5+a*x+1, 0)", "RootOf(x^5-x-1, 1/2)", "RootOf(sin(x), 0)", "RootOf(3, 0)",
		"RootOf(y^2-x, y)",
	} {
		if e, err := parseStandaloneExpr(in); err == nil && holdsRootNumber(e) {
			t.Errorf("%s was read as an algebraic number", in)
		}
	}
}

// The symbol of the polynomial is bound: it is not the variable of the expression around it.
func TestRootNumberVariableIsBound(t *testing.T) {
	for _, name := range []string{"t", "x"} {
		root := "RootOf(" + name + "^5-" + name + "-1, 0)"
		d, err := DifferentiateString("x*"+root, "x")
		if err != nil {
			t.Fatal(err)
		}
		if v := answerValue(t, d); cmplx.Abs(v-1.1673039782614187) > 1e-12 {
			t.Errorf("the derivative of x*%s is %s = %v", root, d, v)
		}
		if d, err := DifferentiateString(root, "x"); err != nil || d != "0" {
			t.Errorf("the derivative of the constant %s is %q (%v)", root, d, err)
		}
		if standaloneExprHasFreeSymbols(mustParseExpr(t, root)) {
			t.Errorf("%s has a free symbol", root)
		}
		s, err := SubstituteString("x+"+root, "x", "2", "x")
		if err != nil || cmplx.Abs(answerValue(t, s)-3.1673039782614187) > 1e-12 {
			t.Errorf("x -> 2 in x+%s gives %q (%v)", root, s, err)
		}
	}
}

func TestRootNumberLaTeX(t *testing.T) {
	if text := ast.FormatLaTeX(mustParseExpr(t, "RootOf(x^5-x-1, 0)")); !strings.Contains(text, "RootOf") || !strings.Contains(text, "x^{5}") || strings.Contains(text, "RootOf:") {
		t.Errorf("LaTeX of an algebraic number: %s", text)
	}
}
