package polynomial

import (
	"errors"
	"slices"
	"testing"
	"time"
)

// Ferratica-qxosg: the squarefree denominator of a base case with three or more poles whose parameters are their
// own is split by parameter contents, after the residue elimination for the whole has exceeded its budget.

func qxosgPoly(t *testing.T, text string) *PolyOverField {
	t.Helper()
	p, err := BuildPolyOverField(mustParseExpr(t, text), "x")
	if err != nil {
		t.Fatalf("%s: %v", text, err)
	}
	return normalizePolyOverFieldInput(p)
}

func TestSplitByParameterContent(t *testing.T) {
	for _, tc := range []struct {
		poly  string
		parts int // 0: no split
	}{
		{"(a+b*x)*(c+d*x)*(e1+f*x)", 3},
		{"(a+b*x+c*x^2)*(d+e1*x+f*x^2)*(x^2+1)", 3},
		{"(a+b*x)*(b+c*x)*(a+c*x)", 3},                 // pairwise common parameters, three different sets
		{"(a+b*x)*(c+d*x)^2", 2},                       // a power stays with its factor
		{"x*(1+x)*(a+b*x)", 2},                         // the factors free of parameters stay together
		{"(a+b*x)*(a+2*b*x)", 0},                       // the same set of parameters
		{"a*c*(a+b*x)", 0},                             // a factor free of x is a unit of K[x]
		{"(a/c+b*x/d)*(e1/f+x)", 2},                    // rational coefficients
		{"(a+b*x)*(c+d*x)*(a*c+b*x^2)*(a*d+c*x+1)", 4}, // {a,b}, {c,d}, {a,b,c}, {a,c,d}
		{"x^2+a", 0},
	} {
		t.Run(tc.poly, func(t *testing.T) {
			whole := qxosgPoly(t, tc.poly)
			parts, ok := splitByParameterContent(whole, "x")
			if !ok {
				if tc.parts != 0 {
					t.Fatalf("no split, want %d parts", tc.parts)
				}
				return
			}
			if len(parts) != tc.parts {
				t.Fatalf("%d parts %v, want %d", len(parts), parts, tc.parts)
			}
			product := NewPolyOverFieldConst(rationalOne)
			for i, part := range parts {
				product = product.Mul(part)
				for _, other := range parts[:i] {
					if g, err := PolyGCD(part, other); err != nil || normalizePolyOverFieldInput(g).Degree() != 0 {
						t.Fatalf("%s and %s are not coprime (%v, %v)", part, other, g, err)
					}
				}
			}
			unit, rem, err := PolyDivide(whole, product)
			if err != nil || !rem.IsZero() || unit.Degree() != 0 || unit.Const.IsZero() {
				t.Fatalf("the parts multiply to %s", product)
			}
		})
	}
}

// The log part of the split is declined unless every symbol is a declared free parameter: coprimality as polynomials in a
// generator or in a constant of the builder proves nothing.
func TestLogPartByParameterContentSplitDeclines(t *testing.T) {
	one := NewPolyOverFieldConst(rationalOne)
	den := qxosgPoly(t, "(a+b*x)*(c+d*x)")
	fieldOf := func(params ...string) *DifferentialField { return NewFieldBuilderWithParams("x", params).Field }
	field := fieldOf("a", "b", "c", "d")
	if logs, err := logPartByParameterContentSplit(one, den, field, NoOpTracer{}); err != nil || len(logs) != 2 {
		t.Fatalf("control: %d logs, %v", len(logs), err)
	}
	// log(4) = 2*log(2): x-log(2) and 2*x-log(4) are one pole, and the builder names two constants for them.
	builder := NewFieldBuilderWithParams("x", []string{"a"})
	_, logDen, err := builder.BuildFraction(mustParseExpr(t, "1/((a+x)*(x-log(2))*(2*x-log(4)))"))
	if err != nil {
		t.Fatal(err)
	}
	if parts, ok := splitByParameterContent(logDen, "x"); !ok || len(parts) < 2 {
		t.Fatalf("the denominator %s no longer splits, so this test shows nothing", logDen)
	}
	budgeted := qxosgPoly(t, "(a+b*x+c*x^2)*(d+e1*x+f*x^2)*(g+h*x+k*x^2)")
	for name, tc := range map[string]struct {
		num, den *PolyOverField
		field    *DifferentialField
	}{
		"an undeclared symbol":      {one, den, fieldOf("a", "b", "c")},
		"no registry":               {one, den, NewDifferentialField("x")},
		"no field":                  {one, den, nil},
		"a constant of the builder": {one, logDen, builder.Field},
		"one set of parameters":     {one, qxosgPoly(t, "(a+b*x)*(a-b*x)"), field},
		"improper":                  {qxosgPoly(t, "x^3"), den, field},
	} {
		if _, err := logPartByParameterContentSplit(tc.num, tc.den, tc.field, NoOpTracer{}); err == nil {
			t.Errorf("%s: no decline", name)
		}
	}
	parts, ok := splitByParameterContent(budgeted, "x")
	if !ok {
		t.Fatal("no split")
	}
	if _, err := coprimePartialFractionBudgeted(one, parts, 5); !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Errorf("past the weight limit the error must be the budget error, got %v", err)
	}
}

// sum a_i/d_i = num/(d_1*...*d_n) with deg(a_i) < deg(d_i), for linear and for quadratic parts.
func TestCoprimePartialFraction(t *testing.T) {
	for _, tc := range []struct{ num, den string }{
		{"1", "(a+b*x)*(c+d*x)"},
		{"p+q*x+x^2", "(a+b*x)*(c+d*x)*(x^2+1)"},
		{"x^3+a", "(a+b*x+c*x^2)*(d+e1*x+x^2)"},
		{"x^5", "(a+b*x+c*x^2)*(d+e1*x+x^2)*(x^2+x+f)"},
	} {
		num := qxosgPoly(t, tc.num)
		parts, ok := splitByParameterContent(qxosgPoly(t, tc.den), "x")
		if !ok {
			t.Fatalf("%s does not split", tc.den)
		}
		numerators, err := coprimePartialFractionBudgeted(num, parts, maxPoleRootInverseCoefficientTerms)
		if err != nil {
			t.Fatalf("%s/(%s): %v", tc.num, tc.den, err)
		}
		sum := NewPolyOverFieldZero()
		for i, a := range numerators {
			if a.Degree() >= parts[i].Degree() {
				t.Errorf("%s over %s is not proper", a, parts[i])
			}
			term := a
			for j, other := range parts {
				if j != i {
					term = term.Mul(other)
				}
			}
			sum = sum.Add(term)
		}
		if !sum.Sub(num).IsZero() {
			t.Errorf("%s/(%s): the summands add to %s", tc.num, tc.den, sum)
		}
	}
}

// The symbols of an integrand whose field was built without parameters; i, e, pi and the builder's names stay undeclared.
func TestParameterRegistryDeclaring(t *testing.T) {
	registry := NewFieldBuilderWithParams("x", []string{"p"}).Field.FreeParameters
	registry.noteBuilderConstant("c1")
	got := registry.declaring(mustParseExpr(t, "(a+b*sin(x)+pi+e+i)/(c1+x)"), "x")
	if want := []string{"a", "b", "p"}; !slices.Equal(got.Declared(), want) {
		t.Errorf("declared %v, want %v", got.Declared(), want)
	}
	if registry.IsDeclared("a") {
		t.Error("the registry itself has changed")
	}
	if (*ParameterRegistry)(nil).declaring(mustParseExpr(t, "a*x"), "x") != nil {
		t.Error("a nil registry knows no constants of the builder, so it must stay nil")
	}
}

// Integrands whose image reaches the base case with three or more such poles; none finished before. The printed answer
// is differentiated in 256-bit arithmetic with its root sums evaluated.
func TestSymbolicPolesFinish(t *testing.T) {
	const limit = 3 * time.Minute // seconds alone; the gate runs eight shards at once
	xs := []complex128{complex(0.37, 0.21), complex(0.83, -0.16), complex(1.4, 0.3)}
	for _, tc := range []qxosgCase{
		{"1/((c+d*x)*(e1+f*x)*(g+h*x)*sqrt(a+b*x)*sqrt(p+q*x))", []string{"a", "b", "c", "d", "e1", "f", "g", "h", "p", "q"}},
		{"1/((a+b*sin(x))*(c+d*sin(x))*(e1+f*sin(x)))", []string{"a", "b", "c", "d", "e1", "f"}},
		{"1/((a+b*tan(x))*(c+d*tan(x))*(e1+f*tan(x)))", []string{"a", "b", "c", "d", "e1", "f"}},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			done := make(chan *IntegrationOutcome, 1)
			go func() {
				out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true, Params: tc.params})
				if err != nil {
					t.Error(err)
				}
				done <- out
			}()
			var out *IntegrationOutcome
			select {
			case out = <-done:
			case <-time.After(limit):
				t.Fatal("not finished")
			}
			if out == nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("no answer: %+v", out)
			}
			worst, checked := rootSumBigAgreement(t, tc.integrand, out.Formatted, xs)
			if checked < 3 || worst > 1e-12 {
				t.Fatalf("relative error %g over %d samples: %s", worst, checked, out.Formatted)
			}
			t.Logf("worst relative error %g over %d samples", worst, checked)
		})
	}
}

type qxosgCase struct {
	integrand string
	params    []string
}
