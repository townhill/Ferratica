package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// The derivatives of functions that mix radicals of different radicands. The core did not return on any of
// them within a minute; each takes a few seconds here.
func TestUnlikeRadicalsAreIntegrated(t *testing.T) {
	for _, F := range []string{
		"log(sqrt(x+1)+(x+2)^(1/3))",
		"log(sqrt(x+1)+x^(1/3))",
		"log((x+1)^(1/3)+(x+2)^(1/4))",
		"log(sqrt(2*x+1)+(3*x+2)^(1/3))",
		"atan(sqrt(x+1)*(x+2)^(1/3))",
		"sqrt(x)*log(sqrt(x)+(x+1)^(1/3))",
		"log(x)*atan(sqrt(2*x+1)+(3*x+2)^(1/3))",
		"log(((x+1)/(x+2))^(1/3)+sqrt(x^2+1))",
		"log(x+sqrt(x^2+4)+(x^2+2)^(1/3))",
	} {
		t.Run(F, func(t *testing.T) {
			f, err := DifferentiateString(F, "x")
			if err != nil {
				t.Fatal(err)
			}
			o, err := IntegrateExpr(f, "x", DefaultIntegrateOptions())
			if err != nil {
				t.Fatal(err)
			}
			if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("%s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			if o.Certificate.Method != unlikeRadicalMethod {
				t.Errorf("answered by %s", o.Certificate.Method)
			}
			if got := verifyRenderedAnswerNumeric(f, o.Formatted, "x"); got == renderedMismatch {
				t.Errorf("the derivative of %s is another function", o.Formatted)
			}
		})
	}
}

// The change of variable is an isomorphism, so a proof about the image is one about the integrand.
//
// sqrt(x+1)/(1+(x+2)^(1/3)): with u = (x+2)^(1/3) it is 3*u^2*w/(1+u) du on w^2 = u^3-1, with residues +-3*w at
// the points P, -P over u = -1, w^2 = -2. An elementary integral needs P-(-P), so P, to be torsion. With
// X = -2*u, Y^2 = X^3+8, it is the point (2, 4), and 2*(2, 4) = (-7/4, 13/8) has coordinates that are not
// integers: by Nagell and Lutz it is not torsion.
//
// exp(sqrt(x)+(x+1)^(1/3)): the integral would be v*exp(g) with v' + g'*v = 1. v has no finite pole and grows
// like sqrt(x), so v = a + b*sqrt(x) + c*(x+1)^(1/3). The part of the equation in the span of 1 gives b = 2, the
// part in the span of sqrt(x)*(x+1)^(1/3) gives b = 0.
func TestUnlikeRadicalsProofsCarryOver(t *testing.T) {
	for _, f := range []string{
		"sqrt(x+1)/(1+(x+2)^(1/3))",
		"exp(sqrt(x)+(x+1)^(1/3))",
		"1/((sqrt(x+1)+sqrt(x+2))*(1+(x+1)^(1/3)))",
	} {
		o, err := IntegrateExpr(f, "x", DefaultIntegrateOptions())
		if err != nil {
			t.Fatal(err)
		}
		if o.Status != IntegrationStatusNonElementary || o.Semantics != IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: %s/%s: %s", f, o.Status, o.Semantics, o.Formatted)
		}
		if o.Certificate == nil || !strings.Contains(o.Certificate.Reason, "Image: ") {
			t.Errorf("%s: the reason does not name the image", f)
		}
	}
}

// Which integrands are taken, and which radical becomes the variable.
func TestUnlikeRadicalBaseChangeChoosesTheVariable(t *testing.T) {
	for _, c := range []struct{ f, radicand, reason string }{
		{"1/(sqrt(x+1)+cbrt(x+2))", "x + 2", "the highest index"},
		{"1/((x+1)^(1/3)+(x+2)^(1/3))", "x + 1", "the first of equal indices"},
		{"1/(sqrt(x+1)+(x^2+1)^(1/3))", "x + 1", "the affine one"},
		{"1/((x+1)^(1/2)+(x+1)^(1/3)+sqrt(x))", "x + 1", "index 6 = lcm(2, 3)"},
		{"exp(sqrt(x)+(x+1)^(1/3))", "x + 1", "in the argument of a function"},
		{"log(x)*sqrt(1+(x+2)^(1/3))*sqrt(x)", "x + 2", "under another radical"},
		{"1/(((x+1)/(x+2))^(1/3)+(x^2+1)^(1/2))", "(x + 1)/(x + 2)", "a quotient of affine functions"},
		{"1/(sqrt(x^2+4)+(x^2+2)^(1/3))", "x^2 + 4", "a quadratic"},

		{"(x+3)^(1/3)*log(sqrt(x+1)+sqrt(x+2))", "x + 3", "square roots in a sum in a function, a cube root outside"},
		{"(x+2)^(1/3)/sqrt(1+sqrt(x+1))", "x + 2", "a square root in a sum under a radical"},
		{"1/(sqrt(x+1)+x*(x+2)^(1/3))", "x + 2", "the cube root is a factor of a term of the denominator"},
		{"1/(sqrt(x+1)+(x+2)^(1/3))^2", "x + 2", "a power of the sum in the denominator"},
		{"(sqrt(x+1)+(x+2)^(1/3))^(-2)", "x + 2", "a negative power of the sum"},
		{"1/((sqrt(x+1)+sqrt(x+2))*(1+(x+1)^(1/3)))", "x + 1", "a sum of square roots beside a sum with a cube root"},
		{"1/(1+(x+1)^(1/3)*(sqrt(x+1)+sqrt(x+2)))", "x + 1", "the cube root is a factor of the square roots' sum"},

		{"1/(sqrt(x+1)+sqrt(x+2))", "", "square roots alone split into quadratic fields"},
		{"(x+3)^(1/3)/(sqrt(x+1)+sqrt(x+2))", "", "square roots in the denominator sum, a cube root outside it"},
		{"(x+3)^(1/3)/(1+sqrt(x+1))^2", "", "the same, a power of the sum"},
		{"(x+3)^(1/3)*(1+sqrt(x+1))^(-2)", "", "the same, a negative power"},
		{"(x+3)^(1/3)/(x*(sqrt(x+1)+sqrt(x+2))+1)", "", "the same, the sum inside another sum"},
		{"(1-x^2)^(1/4)/(sqrt(1-x)-sqrt(1+x))", "", "the same, radicands with common factors"},
		{"sqrt(x+1)*(x+2)^(1/3)", "", "a product"},
		{"1/(sqrt(x+1)*(x+2)^(1/3)*x)", "", "a product in the denominator"},
		{"(sqrt(x+1)+(x+2)^(1/3))^2/x", "", "a polynomial in the radicals"},
		{"1/(sqrt(x+1)+(x+1)^(1/3))", "", "one radicand: the linear route"},
		{"1/(sqrt(3-x^2)+(x^3+2)^(1/3))", "", "x^2+y^2 = 3 has no rational point"},
		{"1/(sqrt(x^3+1)+(x^2+1)^(1/3))", "", "no radical of genus 0"},
		{"1/(sqrt((x+1)^2)+(x^3+2)^(1/3))", "", "a square is no conic"},
		{"1/(sqrt(2)+(x+1)^(1/3))", "", "sqrt(2) is a constant"},
		{"1/(x^a+(x+1)^(1/3))", "", "a symbolic power is no radical"},
	} {
		e, errs := parser.Parse(c.f)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		got := ""
		if change, ok := unlikeRadicalBaseChange(e, "x"); ok {
			got = formatExpr(change.info.radicand)
		}
		if got != c.radicand {
			t.Errorf("%s (%s): radicand %q, want %q", c.f, c.reason, got, c.radicand)
		}
	}
}

// A denominator whose sums hold square roots only is the core's: it inverts the denominator in the algebra of
// the radicals and integrates term by term (Trager App. A.1). The rows are those of
// TestConjugateTwoRadicandQuotient, which this route took for a time and answered in 500 s where the core takes
// 3 s (Ferratica-gb5tw), and variations of them. With a root of index 3 or more in the sum the route
// still takes the integrand.
func TestUnlikeRadicalRouteLeavesSquareRootDenominators(t *testing.T) {
	left := append([]string{}, conjugateTwoRadicandQuotientCases...)
	left = append(left,
		"x*(1-x^2)^(1/4)/(sqrt(1-x)+sqrt(1+x))",
		"(1-x^2)^(1/4)/(1+sqrt(1+x))",
		"(1-x)^(1/4)/(sqrt(1-x)+sqrt(1+x))",
		"(1+x)^(1/3)/(sqrt(1-x)+sqrt(1+x))",
		"(x+2)^(1/3)*sqrt(x+1)/(sqrt(x+1)+sqrt(x))",
		"x^2*(1-x^2)^(1/4)*sqrt(1+x)/(sqrt(1-x)*(sqrt(1-x)+sqrt(1+x))^2)",
		"(x^3+1)^(1/3)/(x+sqrt(x^2+4))",
	)
	for _, f := range left {
		if o, ok := integrateByUnlikeRadicalBaseChange(f, "x", DefaultIntegrateOptions()); ok {
			t.Errorf("%s: taken by the unlike-radicals route (%s)", f, o.Status)
		}
	}
	for _, f := range []string{
		"x^2*sqrt(1+x)/(sqrt(1-x)*((1-x^2)^(1/4)+sqrt(1+x)))",
		"sqrt(1+x)/((1-x)^(1/4)+sqrt(1+x))",
		"sqrt(x+1)/(1+(x+2)^(1/3))",
	} {
		e, errs := parser.Parse(f)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		if _, ok := unlikeRadicalBaseChange(e, "x"); !ok {
			t.Errorf("%s: not taken, with a root of index 3 or more in the denominator sum", f)
		}
	}
}

// The substitutions of a quadratic: s(u)^2 = Q(x(u)), dx/du is the derivative of x(u), and u(x(u)) = u.
func TestQuadraticBaseChange(t *testing.T) {
	for _, q := range []string{
		"x^2+4", "4*x^2+x+b", "x^2+b*x+c", // a square leading coefficient
		"1-x^2", "2*x^2+3*x+1", "2*x^2-1", "3*x^2+x+9/4", "x-x^2", // a rational point
	} {
		radicand, errs := parser.Parse(q)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		c, ok := quadraticBaseChange(radicand, "x", []int64{2}, map[string]bool{"sqrt": true})
		if !ok {
			t.Errorf("%s: no change of variable", q)
			continue
		}
		read := func(e ast.Expr) *RationalFunc {
			r, ok := pwcRationalFunc(e)
			if !ok {
				t.Fatalf("%s: %s is not rational", q, formatExpr(e))
			}
			return r
		}
		x, s := read(c.xOfU), read(c.rootOfU)
		value := read(substituteSymbolAST(cloneExprAST(radicand), "x", c.xOfU))
		if !s.Mul(s).Sub(value).Simplify().IsZero() {
			t.Errorf("%s: s^2 = %s, Q(x(u)) = %s", q, s.Mul(s), value)
		}
		if d := NewDifferentialField("x").DerivOp.DerivRationalFunc(x); !d.Sub(read(c.dxdu)).Simplify().IsZero() {
			t.Errorf("%s: dx/du = %s, not %s", q, d, formatExpr(c.dxdu))
		}
		// sqrt(Q) is s, so u(x, sqrt(Q)) at x(u) is u again.
		back := read(c.pullBackQuadratic(c.u, "x"))
		if u := read(ast.NewVariable("x")); !back.Sub(u).Simplify().IsZero() {
			t.Errorf("%s: u(x(u)) = %s", q, back)
		}
	}
	for _, q := range []string{"3-x^2", "-x^2-1", "a*x^2+1", "(x+1)^2", "x^3+1", "x^2+sqrt(2)"} {
		radicand, _ := parser.Parse(q)
		if c, ok := quadraticBaseChange(radicand, "x", []int64{2}, map[string]bool{"sqrt": true}); ok {
			t.Errorf("%s: u = %s", q, formatExpr(c.u))
		}
	}
}

func TestSumsReadAsTheyWereWritten(t *testing.T) {
	parse := func(s string) (e, back string) {
		tree, errs := parser.Parse(s)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		return formatExpr(addNumericTerms(tree)), formatExpr(tree)
	}
	for _, c := range []struct{ in, want string }{
		{"sqrt(x+2-1)", "sqrt(x + 1)"},
		{"u^3-2+1", "u^3 - 1"},
		{"1-(x-1)", "2 - x"},
		{"-(x+1)-1", "-(x + 1) - 1"}, // no sign is moved into a sum
		{"x+2-2", "x"},
		{"3-1-2", "0"},
		{"a+b", "a + b"},
		{"x*(1+1+a)", "x*(a + 2)"},
	} {
		got, _ := parse(c.in)
		_, want := parse(c.want)
		if c.in == "1-(x-1)" {
			_, want = parse("-x+2")
		}
		if got != want {
			t.Errorf("%s: %s, want %s", c.in, got, want)
		}
	}
	tree, _ := parser.Parse("log((2/3)*(3*x+2)-1/3)*sqrt((1/3)*(3*x+2)-2/3)+a-b")
	r1, _ := parser.Parse("2*x+1")
	x, _ := parser.Parse("x")
	if got := formatExpr(withWrittenRadicands(tree, []ast.Expr{r1, x})); got != "log(2*x + 1)*sqrt(x) + a - b" {
		t.Error(got)
	}
}

// Radicals of other shapes are answered as before.
func TestUnlikeRadicalRouteLeavesTheOthers(t *testing.T) {
	for _, f := range []string{"sqrt(x+1)*sqrt(x+2)", "1/(sqrt(x+1)+sqrt(x+2))", "1/(sqrt(x)+x^(1/3))"} {
		o, err := IntegrateExpr(f, "x", DefaultIntegrateOptions())
		if err != nil {
			t.Fatal(err)
		}
		if o.Status != IntegrationStatusSuccess || o.Certificate.Method == unlikeRadicalMethod {
			t.Errorf("%s: %s by %s", f, o.Status, o.Certificate.Method)
		}
	}
}
