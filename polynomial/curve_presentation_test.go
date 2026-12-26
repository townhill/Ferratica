package polynomial

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"
	"testing"
	"time"
)

// Ferratica-kxyhr: the second presentation of a curve over exponentials
// (curve_presentation_plan.go). The fields are built from parsed expressions with the service's own
// builder; the integrator is a stub, because the real one lives in the algebraic package and is
// exercised end to end there (algebraic/curve_presentation_e2e_test.go).

func TestIntegerLatticeBasis(t *testing.T) {
	for _, tc := range []struct {
		name  string
		gens  [][]int
		width int
		want  [][]int
	}{
		{"empty", nil, 3, [][]int{}},
		{"zero rows only", [][]int{{0, 0}, {0, 0}}, 2, [][]int{}},
		{"the quotient of two exponentials", [][]int{{-2, 0, 0}, {-2, 1, -1}, {-1, 0, 0}}, 3, [][]int{{1, 0, 0}, {0, 1, -1}}},
		{"not primitive", [][]int{{0, 2, -2}, {1, 0, 0}}, 3, [][]int{{1, 0, 0}, {0, 2, -2}}},
		{"a gcd across rows", [][]int{{0, 4, -4}, {0, 6, -6}}, 3, [][]int{{0, 2, -2}}},
		{"full rank of index two", [][]int{{2, 0}, {0, 1}, {4, 3}}, 2, [][]int{{2, 0}, {0, 1}}},
		{"reduced above the pivot", [][]int{{1, 5}, {0, 3}}, 2, [][]int{{1, 2}, {0, 3}}},
		{"negative pivots", [][]int{{-3, 1}, {0, -2}}, 2, [][]int{{3, 1}, {0, 2}}},
		{"three exponentials, one relation", [][]int{{-2, 0, 0, 0}, {-2, 1, 1, -1}, {-1, 0, 0, 0}}, 4, [][]int{{1, 0, 0, 0}, {0, 1, 1, -1}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := integerLatticeBasis(tc.gens, tc.width)
			if !ok || !reflect.DeepEqual(append([][]int{}, got...), tc.want) {
				t.Fatalf("integerLatticeBasis(%v) = %v, %v; want %v", tc.gens, got, ok, tc.want)
			}
			for _, g := range tc.gens {
				if _, in := latticeCoordinates(got, g); !in {
					t.Fatalf("generator %v has no integer coordinates in %v", g, got)
				}
			}
			// The form depends on the lattice, not on the order of the generators.
			reversed := make([][]int, len(tc.gens))
			for i, g := range tc.gens {
				reversed[len(tc.gens)-1-i] = g
			}
			if again, _ := integerLatticeBasis(reversed, tc.width); !reflect.DeepEqual(append([][]int{}, again...), tc.want) {
				t.Fatalf("the basis depends on the order of the generators: %v", again)
			}
		})
	}
	if _, ok := integerLatticeBasis([][]int{{1, 2, 3}}, 2); ok {
		t.Fatal("a row of the wrong width was accepted")
	}
	if _, ok := integerLatticeBasis([][]int{{curvePresentationMaxEntry + 1, 0}}, 2); ok {
		t.Fatal("an entry beyond the exact range was accepted")
	}
}

func TestLatticeCoordinates(t *testing.T) {
	basis := [][]int{{1, 0, 0}, {0, 2, -2}}
	if c, ok := latticeCoordinates(basis, []int{3, -4, 4}); !ok || !reflect.DeepEqual(c, []int{3, -2}) {
		t.Fatalf("coordinates of a member: %v, %v", c, ok)
	}
	for _, v := range [][]int{{0, 1, -1}, {0, 2, 0}, {0, 0, 1}} {
		if _, ok := latticeCoordinates(basis, v); ok {
			t.Fatalf("%v is not in the lattice but got coordinates", v)
		}
	}
	// A row negated, as the orientation step leaves it.
	if c, ok := latticeCoordinates([][]int{{0, -1, 1}}, []int{0, 3, -3}); !ok || !reflect.DeepEqual(c, []int{-3}) {
		t.Fatalf("coordinates over a negated row: %v, %v", c, ok)
	}
	if latticeFloorDiv(-1, 2) != -1 || latticeFloorDiv(1, 2) != 0 || latticeCeilDiv(-1, 2) != 0 || latticeCeilDiv(1, 2) != 1 || latticeCeilDiv(4, 2) != 2 {
		t.Fatal("integer floor or ceiling division is wrong")
	}
}

// splitBySymbols regroups by the chosen symbols whatever the nesting of the polynomial is.
func TestSplitBySymbols(t *testing.T) {
	p := nestedTowerTestPoly(t, "3*a^2*y*b - x*a^2*y*b + 5*y^2 + x*z + 7 + a*b^3*z").Num
	syms := []string{"y", "a", "b"}
	terms := splitBySymbols(p, syms)
	seen := map[string]bool{}
	sum := polyZero
	for _, term := range terms {
		key := fmt.Sprint(term.exps)
		if seen[key] {
			t.Fatalf("exponent vector %s occurs twice", key)
		}
		seen[key] = true
		monomial := term.coeff
		for i, e := range term.exps {
			monomial = monomial.Mul(newPolyVarExp(syms[i], e))
		}
		for _, s := range syms {
			if polyMVDependsOnVar(term.coeff, s) {
				t.Fatalf("coefficient %s still has %s", term.coeff.String(), s)
			}
		}
		sum = sum.Add(monomial)
	}
	if !sum.Sub(p).IsZero() {
		t.Fatalf("the terms do not add up to the polynomial: %s", sum.String())
	}
	for _, want := range []string{"[1 2 1]", "[2 0 0]", "[0 0 0]", "[0 1 3]"} {
		if !seen[want] {
			t.Fatalf("exponent vector %s is missing from %v", want, seen)
		}
	}
	if len(terms) != 4 {
		t.Fatalf("want 4 terms, got %d", len(terms))
	}
	if lo, hi := symbolDegrees(p, "b"); lo != 0 || hi != 3 {
		t.Fatalf("degrees in b: %d..%d", lo, hi)
	}
}

// curvePresentationCase is one call of the wrapper: the field of expr, with expr as the integrand
// over the field's top (algebraic) generator.
type curvePresentationCase struct {
	field      *DifferentialField
	top        *Extension
	f          *RationalFunc
	fNum, fDen *PolyOverField
}

func newCurvePresentationCase(t *testing.T, expr string, params ...string) *curvePresentationCase {
	t.Helper()
	field, f := nestedTowerTestField(t, expr, params...)
	top := field.GetTopExtension()
	if top == nil || top.Type != ExtensionAlgebraic {
		t.Fatalf("%s: the top of %s is not an algebraic generator", expr, field.displayTower())
	}
	num, err := PolyMVToPolyOverFieldSafe(f.Num, top.Var)
	if err != nil {
		t.Fatalf("numerator over %s: %v", top.Var, err)
	}
	den, err := PolyMVToPolyOverFieldSafe(f.Den, top.Var)
	if err != nil {
		t.Fatalf("denominator over %s: %v", top.Var, err)
	}
	return &curvePresentationCase{field: field, top: top, f: f, fNum: num, fDen: den}
}

func (c *curvePresentationCase) mustPlan(t *testing.T) *curvePresentation {
	t.Helper()
	cp, why := planCurvePresentation(c.fNum, c.fDen, c.top, c.field)
	if cp == nil {
		t.Fatalf("no second presentation for the tower %s: %q", c.field.displayTower(), why)
	}
	return cp
}

// inItsSymbols parses expr, written with Y for the new generator and T for the monomial under it.
func (cp *curvePresentation) inItsSymbols(t *testing.T, expr string) *RationalFunc {
	t.Helper()
	return nestedTowerTestPoly(t, strings.NewReplacer("Y", cp.curveVar, "T", cp.monomial).Replace(expr))
}

// relationIs reports whether the relation of the new generator is want (inItsSymbols).
func (cp *curvePresentation) relationIs(t *testing.T, want string) bool {
	t.Helper()
	got, err := polyOverFieldToRationalFuncMultivariate(cp.minimalPoly)
	if err != nil {
		t.Fatalf("relation as a fraction: %v", err)
	}
	return got.Sub(cp.inItsSymbols(t, want)).Simplify().IsZero()
}

// The reported integrand, as the builder gets it after exp(a - b) is written exp(a)/exp(b): two
// exponentials in the tower, one in the subfield, and the curve y^2 = x^2 + theta.
func TestCurvePresentationOfExponentialQuotient(t *testing.T) {
	for _, expr := range []string{
		"(x*log(x)-2)/sqrt(x^2+exp(x*log(x))/exp(x))",
		"(2*x^2-x-2)/sqrt(x^2+exp(x^2)/exp(x))",
		"1/((exp(x^2)/exp(x)-1)*sqrt(x^2+exp(x^2)/exp(x)))",
		"sqrt(x^2+exp(x^2)/exp(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			c := newCurvePresentationCase(t, expr)
			cp := c.mustPlan(t)
			if len(cp.exps) != 2 || len(cp.rows) != 1 || !cp.fresh[0] || cp.flipped || !cp.scale.IsOne() {
				t.Fatalf("want two exponentials regrouped into one new one, got exps=%d rows=%v fresh=%v flipped=%v scale=%s",
					len(cp.exps), cp.rows, cp.fresh, cp.flipped, cp.scale.String())
			}
			if !cp.relationIs(t, "Y^2 - x^2 - T") {
				t.Fatalf("relation of the new generator: %s", cp.minimalPoly.String())
			}
			theta := cp.thetas[0]
			if theta.Type != ExtensionExp || cp.field.GetExtension(theta.Var) != theta || cp.field.GetTopExtension().Var != cp.curveVar {
				t.Fatalf("the new field is %s", cp.field.displayTower())
			}
			// D(theta)/theta is the derivative of theta's operand, the difference of the two operands.
			logDer := cp.field.DerivOp.VarDeriv[theta.Var].Div(symbolPower(theta.Var, 1))
			if !logDer.Sub(c.field.DerivOp.DerivRationalFunc(theta.Operand)).Simplify().IsZero() {
				t.Fatalf("D(%s)/%s = %s is not the derivative of its operand %s", theta.Var, theta.Var, logDer.String(), theta.Operand.String())
			}
			for _, e := range cp.exps {
				if cp.field.GetExtension(e.Var) != nil || rationalFuncDependsOnVar(cp.integrand, e.Var) {
					t.Fatalf("the exponential %s of the tower is still in the second presentation", e.Var)
				}
			}
			if !cp.field.secondPresentation || c.field.secondPresentation {
				t.Fatal("the guard flag belongs on the new field only")
			}
			if !IsZeroInField(cp.toSource(cp.integrand).Sub(c.f), c.field) {
				t.Fatal("the mapped integrand does not map back to the integrand")
			}
			if !cp.droppedAreElementary() {
				t.Fatal("the tower is an elementary extension of the subfield")
			}
		})
	}
}

// What the stage changes in each kind of case, and the relation it ends with. Y is the new
// generator and T the monomial under it.
func TestCurvePresentationIntegralModels(t *testing.T) {
	for _, tc := range []struct {
		name, expr, relation string
		exps, rows           int
		flipped              bool
		scale                string
	}{
		{"a pole at theta = 0 goes to the other orientation",
			"(-x-2)/sqrt(x^2+1/exp(x))", "Y^2 - x^2 - T", 1, 1, true, "1"},
		{"a pole at a normal place is cleared by a common denominator",
			"(-x*exp(x)/(1+exp(x))-2)/sqrt(x^2+1/(1+exp(x)))", "Y^2 - (x^2*(1+T)+1)*(1+T)", 1, 1, false, "1+T"},
		// The common denominator of the coefficients, as Bronstein 1990, p.130 has it, not the least
		// multiplier that would do (1+T here).
		{"a double pole is cleared by the whole denominator",
			"(-2*x*exp(x)/(1+exp(x))-2)/sqrt(x^2+1/(1+exp(x))^2)", "Y^2 - x^2*(1+T)^4 - (1+T)^2", 1, 1, false, "(1+T)^2"},
		{"over a logarithm only the denominator is cleared",
			"(-1/log(x)-2)/sqrt(x^2+1/log(x))", "Y^2 - x^2*T^2 - T", 0, 0, false, "T"},
		{"a shifted logarithm",
			"(-1/(1+log(x))-2)/sqrt(x^2+1/(1+log(x)))", "Y^2 - x^2*(1+T)^2 - (1+T)", 0, 0, false, "1+T"},
		// The same with the exponentials regrouped, or in the other orientation.
		{"a regrouped exponential and a common denominator",
			"1/sqrt(x^2+1/(1+exp(x^2)/exp(x)))", "Y^2 - (x^2*(1+T)+1)*(1+T)", 2, 1, false, "1+T"},
		{"a regrouped exponential and a double pole",
			"1/sqrt(x^2+1/(1+exp(x^2)/exp(x))^2)", "Y^2 - x^2*(1+T)^4 - (1+T)^2", 2, 1, false, "(1+T)^2"},
		{"the other orientation and a common denominator",
			"1/sqrt(x^2+1/exp(x)+exp(x)/(exp(x)+1))", "Y^2 - T^3 - (x^2+2)*T^2 - (2*x^2+2)*T - x^2 - 1", 1, 1, true, "1+T"},
		// Every exponential cancels (y = exp(x)*Y), and the curve is left over a logarithm.
		{"every exponential cancels over a logarithm",
			"exp(x)/sqrt(x^2*exp(2*x)+exp(2*x)/log(x))", "Y^2 - x^2*T^2 - T", 1, 0, false, "T"},
		{"every exponential cancels over a shifted logarithm",
			"exp(x^2)/sqrt(x^2*exp(2*x^2)+exp(2*x^2)/(1+log(x)))", "Y^2 - x^2*(1+T)^2 - (1+T)", 1, 0, false, "1+T"},
		{"a cube root over a quotient",
			"(2*x^2-x-3)/(x^3+exp(x^2)/exp(x))^(1/3)", "Y^3 - x^3 - T", 2, 1, false, "1"},
		{"three exponentials whose product is one",
			"(3*x^3+2*x^2-x-2)/sqrt(x^2+exp(x^3)*exp(x^2)/exp(x))", "Y^2 - x^2 - T", 3, 1, false, "1"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := newCurvePresentationCase(t, tc.expr)
			cp := c.mustPlan(t)
			if len(cp.exps) != tc.exps || len(cp.rows) != tc.rows || cp.flipped != tc.flipped {
				t.Fatalf("exps=%d rows=%v flipped=%v in the tower %s", len(cp.exps), cp.rows, cp.flipped, c.field.displayTower())
			}
			if !cp.scale.Sub(cp.inItsSymbols(t, tc.scale)).Simplify().IsZero() {
				t.Fatalf("scale %s, want %s with T = %s", cp.scale.String(), tc.scale, cp.monomial)
			}
			if !cp.relationIs(t, tc.relation) {
				t.Fatalf("relation %s", cp.minimalPoly.String())
			}
			if cp.barePower {
				t.Fatal("a plan that changes the generators or clears a normal place is marked as a bare power")
			}
			c.requireIntegralFixedPoint(t, cp)
		})
	}
}

// requireIntegralFixedPoint checks what every plan promises: the new generator is integral over
// k[theta], the mapped integrand maps back to the integrand, and the second presentation is a fixed
// point (planned again on its own field, without the guard that stops the hook there, nothing is left
// to change).
func (c *curvePresentationCase) requireIntegralFixedPoint(t *testing.T, cp *curvePresentation) {
	t.Helper()
	for j := 0; j < cp.degree; j++ {
		if polyMVDependsOnVar(coeffAtPolyOverField(cp.minimalPoly, j).Den, cp.monomial) {
			t.Fatalf("the generator is not integral over k[%s]: %s", cp.monomial, cp.minimalPoly.String())
		}
	}
	if !IsZeroInField(cp.toSource(cp.integrand).Sub(c.f), c.field) {
		t.Fatal("the mapped integrand does not map back to the integrand")
	}
	num, den, err := cp.integrandOnCurve()
	if err != nil {
		t.Fatal(err)
	}
	cp.field.secondPresentation = false
	defer func() { cp.field.secondPresentation = true }()
	if again, why := planCurvePresentation(num, den, cp.field.GetTopExtension(), cp.field); again != nil || why != "" {
		t.Fatalf("the second presentation was presented again (%q)", why)
	}
}

// A bare power of the exponential under the curve (Ferratica-kxyhr.1): the generators are
// the tower's own, and the generator is multiplied by the least power of the exponential that
// removes its pole at theta = 0 (Bronstein 1990, p.130). Y is the new generator and T the
// exponential.
func TestCurvePresentationBarePowerOfAnExponential(t *testing.T) {
	for _, tc := range []struct {
		name, expr, relation, scale string
	}{
		{"a simple pole, as in a radical of cosh",
			"1/sqrt(x^2+exp(x)+1/exp(x))", "Y^2 - T^3 - x^2*T^2 - T", "T"},
		{"a radical of sinh squared",
			"1/sqrt(2+(exp(x)-1/exp(x))^2/4)", "Y^2 - (T^4 + 6*T^2 + 1)/4", "T"},
		{"a double pole needs the same power",
			"1/sqrt(x^2+exp(x)+1/exp(x)^2)", "Y^2 - T^3 - x^2*T^2 - 1", "T"},
		{"a triple pole needs the square",
			"1/sqrt(x^2+1/exp(x)^3+exp(x))", "Y^2 - T^5 - x^2*T^4 - T", "T^2"},
		{"a cube root",
			"1/(x^3+exp(x)+1/exp(x))^(1/3)", "Y^3 - T^4 - x^3*T^3 - T^2", "T"},
		{"another exponent",
			"1/sqrt(x^2+exp(x^2)+1/exp(x^2))", "Y^2 - T^3 - x^2*T^2 - T", "T"},
		{"an exponential over a logarithm",
			"1/sqrt(x^2+exp(x*log(x))+1/exp(x*log(x)))", "Y^2 - T^3 - x^2*T^2 - T", "T"},
		{"parameters in the radicand",
			"1/sqrt(a*x^2+b*exp(x)+c/exp(x))", "Y^2 - b*T^3 - a*x^2*T^2 - c*T", "T"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := newCurvePresentationCase(t, tc.expr, "a", "b", "c")
			cp := c.mustPlan(t)
			if !cp.barePower || cp.flipped || len(cp.rows) != len(cp.exps) {
				t.Fatalf("bare=%v flipped=%v exps=%d rows=%v in the tower %s", cp.barePower, cp.flipped, len(cp.exps), cp.rows, c.field.displayTower())
			}
			// The exponentials are the tower's own: every generator but the top one is kept by name.
			for _, ext := range c.field.Extensions {
				if ext.Var != c.top.Var && cp.field.GetExtension(ext.Var) == nil {
					t.Fatalf("the generator %s of the tower is missing from %s", ext.Var, cp.field.displayTower())
				}
			}
			if len(cp.field.Extensions) != len(c.field.Extensions) || cp.monomial != algebraicWrapperBaseVar(c.top, c.field) {
				t.Fatalf("the tower %s became %s over %s", c.field.displayTower(), cp.field.displayTower(), cp.monomial)
			}
			if !cp.scale.Sub(cp.inItsSymbols(t, tc.scale)).Simplify().IsZero() {
				t.Fatalf("scale %s, want %s with T = %s", cp.scale.String(), tc.scale, cp.monomial)
			}
			if !cp.relationIs(t, tc.relation) {
				t.Fatalf("relation %s", cp.minimalPoly.String())
			}
			if !strings.Contains(cp.integratorNote(), "Only the mixed case runs") {
				t.Fatalf("the trace does not say which integrator runs: %q", cp.integratorNote())
			}
			c.requireIntegralFixedPoint(t, cp)
		})
	}
}

// Presentations with nothing to act on get no plan and no reason: one exponential, already integral;
// no monomial under the curve; and a radicand with a common power of its exponential, whose
// generator is integral as built.
func TestCurvePresentationLeavesGoodCurvesAlone(t *testing.T) {
	for _, expr := range []string{
		"(x*log(x)-2)/sqrt(x^2+exp(x*(log(x)-1)))",
		"(2*x^2-x-2)/sqrt(x^2+exp(x^2-x))",
		"(-x-2)/sqrt(x^2+exp(-x))",
		"1/sqrt(exp(x))",
		"1/sqrt(x^3+1)",
		"x/sqrt(x^4+a*x^2+1)",
		"1/sqrt(x^2+log(x))",
		"1/(x*sqrt(1+log(x)^3))",
		"exp(x)/sqrt(1+exp(x)^3)",
		// A common power of the exponential in the radicand (c < 0 in s = theta^c): no pole at
		// theta = 0, so the mixed case has run on the curve as built.
		"1/sqrt(exp(2*x)+x^2*exp(4*x))",
		"1/sqrt(x^2*exp(x)^2+exp(x)^3)",
	} {
		t.Run(expr, func(t *testing.T) {
			c := newCurvePresentationCase(t, expr, "a")
			if cp, why := planCurvePresentation(c.fNum, c.fDen, c.top, c.field); cp != nil || why != "" {
				t.Fatalf("the tower %s got a second presentation (%q)", c.field.displayTower(), why)
			}
		})
	}
}

// transportResult writes every part of a result in the tower's generators, and refuses what it

// The certificate of an inner result is an identity D(G) + D(v)/v = f in the subfield, and the stage
// returns its image in the tower without differentiating again. That is sound when the inclusion
// commutes with the derivation, which is checked here on elements that are no generators, for plans
// with a shift (y = exp(x)*Y), the other orientation and a multiplier: for G and v in the subfield,
// the derivative of the transported G plus the logarithmic derivative of the transported v is the
// image of D(G) + D(v)/v, exactly, in the tower.
func TestCurvePresentationInclusionCommutesWithTheDerivation(t *testing.T) {
	for _, expr := range []string{
		"(x*log(x)-2)/sqrt(x^2+exp(x*log(x))/exp(x))",
		"(x*log(x)-2)*exp(x)/sqrt(x^2*exp(2*x)+exp(x*log(x)+x))",
		"(-x-2)/sqrt(x^2+1/exp(x))",
		"1/sqrt(x^2+1/(1+exp(x^2)/exp(x))^2)",
		"1/sqrt(x^2+1/exp(x)+exp(x)/(exp(x)+1))",
		"exp(x^2)/sqrt(x^2*exp(2*x^2)+exp(2*x^2)/(1+log(x)))",
		"(2*x^2-x-3)/(x^3+exp(x^2)/exp(x))^(1/3)",
	} {
		t.Run(expr, func(t *testing.T) {
			c := newCurvePresentationCase(t, expr)
			cp := c.mustPlan(t)
			Y, x := NewPolyVar(cp.curveVar), NewPolyVar("x")
			m := polyOne
			if cp.monomial != "" {
				m = NewPolyVar(cp.monomial)
			}
			over := func(p *PolyMV) *PolyOverField {
				out, err := PolyMVToPolyOverFieldSafe(p, cp.curveVar)
				if err != nil {
					t.Fatal(err)
				}
				return out
			}
			G := NewRationalFunc(Y.Mul(m).Add(x), Y.Add(x.Mul(m)).Add(polyOne))
			v := NewRationalFunc(Y.Sub(x.Mul(m)), polyOne)
			inner := cp.field.DerivOp.DerivRationalFunc(G).Add(cp.field.DerivOp.DerivRationalFunc(v).Div(v))
			out, err := cp.transportResult(&IntegrationResult{
				IsElementary:    true,
				RationalPartNum: over(G.Num), RationalPartDen: over(G.Den),
				RealLogParts: []*RealLogTerm{{Coeff: rationalOne, Arg: v}},
			})
			if err != nil {
				t.Fatal(err)
			}
			g, err := polyOverFieldFracToRationalFuncMultivariate(out.RationalPartNum, out.RationalPartDen)
			if err != nil {
				t.Fatal(err)
			}
			w := out.RealLogParts[0].Arg
			if cp.mentionsNewSymbol(g) || cp.mentionsNewSymbol(w) {
				t.Fatalf("the transported result mentions a generator of the subfield: %s, %s", g.String(), w.String())
			}
			D := c.field.DerivOp
			defect := D.DerivRationalFunc(g).Add(D.DerivRationalFunc(w).Div(w)).Sub(cp.toSource(inner))
			if !IsZeroInField(defect, c.field) {
				t.Fatalf("the derivative of the image is not the image of the derivative in %s", c.field.displayTower())
			}
			// Tamper control: the check is not vacuous.
			if IsZeroInField(defect.Add(rationalOne), c.field) {
				t.Fatal("the zero test accepted a nonzero defect")
			}
		})
	}
}

// cannot map.
func TestCurvePresentationTransport(t *testing.T) {
	c := newCurvePresentationCase(t, "(x*log(x)-2)/sqrt(x^2+exp(x*log(x))/exp(x))")
	cp := c.mustPlan(t)
	Y, theta := NewPolyVar(cp.curveVar), NewPolyVar(cp.thetas[0].Var)
	x := NewPolyVar("x")
	over := func(p *PolyMV) *PolyOverField {
		out, err := PolyMVToPolyOverFieldSafe(p, cp.curveVar)
		if err != nil {
			t.Fatal(err)
		}
		return out
	}
	res := &IntegrationResult{
		IsElementary: true, CertifiedInFunctionField: true,
		RationalPartNum: over(Y.Mul(theta)), RationalPartDen: over(Y.Add(x)),
		LogParts:     []LogPart{{CoeffPoly: over(NewPolyVar("z").Sub(polyOne)), ArgPoly: over(Y.Sub(x.Mul(theta)))}},
		RealLogParts: []*RealLogTerm{{Coeff: NewRationalConst(big.NewRat(1, 2)), Arg: NewRationalFunc(Y.Sub(x), Y.Add(x))}},
		ArctanParts:  []*RealLogTerm{{Coeff: rationalOne, Arg: NewRationalFunc(theta, x), IsArctan: true}},
	}
	out, err := cp.transportResult(res)
	if err != nil {
		t.Fatal(err)
	}
	if !out.IsElementary || !out.CertifiedInFunctionField {
		t.Fatal("the certificate did not travel with the result")
	}
	y := NewPolyVar(c.top.Var)
	thetaImage := cp.thetaImages[0]
	same := func(what string, got, want *RationalFunc) {
		t.Helper()
		if cp.mentionsNewSymbol(got) || !got.Sub(want).Simplify().IsZero() {
			t.Fatalf("%s: got %s, want %s", what, got.String(), want.String())
		}
	}
	rational, err := polyOverFieldFracToRationalFuncMultivariate(out.RationalPartNum, out.RationalPartDen)
	if err != nil {
		t.Fatal(err)
	}
	if out.RationalPartNum.Var != c.top.Var {
		t.Fatalf("the rational part is over %s, not over %s", out.RationalPartNum.Var, c.top.Var)
	}
	same("rational part", rational, NewRationalFunc(y, polyOne).Mul(thetaImage).Div(NewRationalFunc(y.Add(x), polyOne)))
	arg, err := polyOverFieldToRationalFuncMultivariate(out.LogParts[0].ArgPoly)
	if err != nil {
		t.Fatal(err)
	}
	same("log argument", arg, NewRationalFunc(y, polyOne).Sub(NewRationalFunc(x, polyOne).Mul(thetaImage)))
	if out.LogParts[0].ArgPoly.Var != c.top.Var || out.LogParts[0].CoeffPoly != res.LogParts[0].CoeffPoly {
		t.Fatal("the log part is not over the tower's generator, or its coefficient changed")
	}
	same("real log argument", out.RealLogParts[0].Arg, NewRationalFunc(y.Sub(x), y.Add(x)))
	same("arctangent argument", out.ArctanParts[0].Arg, thetaImage.Div(NewRationalFunc(x, polyOne)))
	if res.LogParts[0].ArgPoly.Var != cp.curveVar || rationalFuncDependsOnVar(res.RealLogParts[0].Arg, c.top.Var) {
		t.Fatal("the transport changed its input")
	}

	for name, bad := range map[string]*IntegrationResult{
		"a coefficient with the new exponential": {IsElementary: true,
			RealLogParts: []*RealLogTerm{{Coeff: NewRationalFunc(theta, polyOne), Arg: NewRationalFunc(Y, polyOne)}}},
		"a log coefficient with the new generator": {IsElementary: true,
			LogParts: []LogPart{{CoeffPoly: over(Y.Sub(polyOne)), ArgPoly: over(Y)}}},
		"an arcsine":                {IsElementary: true, RealLogParts: []*RealLogTerm{{Coeff: rationalOne, Arg: NewRationalFunc(Y, polyOne), IsArcsin: true}}},
		"a log without an argument": {IsElementary: true, LogParts: []LogPart{{CoeffPoly: over(NewPolyVar("z"))}}},
		"exponential-weighted logs": {IsElementary: true, ExpLogParts: make([]ExpLogPart, 1)},
		"a working field":           {IsElementary: true, WorkingField: cp.field},
	} {
		if moved, err := cp.transportResult(bad); err == nil {
			t.Fatalf("%s was transported: %+v", name, moved)
		}
	}
	if _, err := cp.transportResult(nil); err == nil {
		t.Fatal("a missing result was transported")
	}
}

// curvePresentationStub stands in for the registered algebraic integrator: undecided on the tower
// as built, and answer on the second presentation.
type curvePresentationStub struct {
	first, second int
	onFirst       *IntegrationResult
	firstErr      error
	answer        func(curveVar string) *IntegrationResult
}

func (s *curvePresentationStub) integrate(_, _, _ *PolyOverField, _, extVar string, _ *DiffOperator, field *DifferentialField, _ Tracer) (*IntegrationResult, error) {
	if !field.secondPresentation {
		s.first++
		return s.onFirst, s.firstErr
	}
	s.second++
	if s.answer == nil {
		return &IntegrationResult{IsElementary: false}, nil
	}
	return s.answer(extVar), nil
}

func (s *curvePresentationStub) register(t *testing.T) {
	t.Helper()
	previous := getAlgebraicIntegrator()
	RegisterAlgebraicIntegrator(s.integrate)
	t.Cleanup(func() { RegisterAlgebraicIntegrator(previous) })
}

// curvePresentationTrace keeps the steps of a call, each as "title: description".
type curvePresentationTrace struct {
	NoOpTracer
	steps []string
}

func (c *curvePresentationTrace) AddStep(title, description, _ string) {
	c.steps = append(c.steps, title+": "+description)
}

func (c *curvePresentationTrace) says(fragment string) bool {
	for _, s := range c.steps {
		if strings.Contains(s, fragment) {
			return true
		}
	}
	return false
}

const curvePresentationTestIntegrand = "(x*log(x)-2)/sqrt(x^2+exp(x*log(x))/exp(x))"

// The wrapper returns a result of the second presentation only when it is decided: an antiderivative
// certified in the function field, or a proved verdict. It runs the second presentation once.
func TestCurvePresentationHookAcceptsOnlyDecidedResults(t *testing.T) {
	undecided := &IntegrationResult{IsElementary: false}
	for _, tc := range []struct {
		name   string
		answer func(curveVar string) *IntegrationResult
		taken  bool
		says   string
	}{
		{"a certified antiderivative is written in the tower's generators", nestedTowerCurveGenerator, true, "its exact certificate carries over"},
		{"an antiderivative without the certificate is not used", func(v string) *IntegrationResult {
			res := nestedTowerCurveGenerator(v)
			res.CertifiedInFunctionField = false
			return res
		}, false, "left undecided as well"},
		{"an undecided second presentation changes nothing", nil, false, "left undecided as well"},
		{"a proof is passed on, with where it was made", func(string) *IntegrationResult {
			return &IntegrationResult{IsElementary: false, NonElementaryReason: "the residues are not constants"}
		}, true, "the proof holds in the tower"},
		{"a result the transport cannot map is not used", func(v string) *IntegrationResult {
			res := nestedTowerCurveGenerator(v)
			res.ExpLogParts = make([]ExpLogPart, 1)
			return res
		}, false, "was not written in the tower's generators"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := newCurvePresentationCase(t, curvePresentationTestIntegrand)
			stub := &curvePresentationStub{onFirst: undecided, answer: tc.answer}
			stub.register(t)
			trace := &curvePresentationTrace{}
			res, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, trace)
			if err != nil {
				t.Fatal(err)
			}
			if stub.first != 1 || stub.second != 1 {
				t.Fatalf("the tower was integrated %d time(s) and the second presentation %d time(s)", stub.first, stub.second)
			}
			if !trace.says(curvePresentationTraceTitle+": ") || !trace.says(tc.says) || !trace.says("need 1 exponential(s) where the tower has 2") {
				t.Fatalf("trace: %q", trace.steps)
			}
			if !tc.taken {
				if res == nil || res.IsElementary || res.NonElementaryReason != "" {
					t.Fatalf("the wrapper did not return what the first call returned: %+v", res)
				}
				return
			}
			if res.IsElementary {
				g, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
				if err != nil {
					t.Fatal(err)
				}
				// The stub returned the new generator, which is the tower's own y here.
				if !res.CertifiedInFunctionField || !g.Sub(NewRationalFunc(NewPolyVar(c.top.Var), polyOne)).Simplify().IsZero() {
					t.Fatalf("the transported antiderivative is %s, certified=%v", g.String(), res.CertifiedInFunctionField)
				}
				return
			}
			if !strings.HasPrefix(res.NonElementaryReason, "the residues are not constants; proved in the subfield") {
				t.Fatalf("reason %q", res.NonElementaryReason)
			}
		})
	}
}

// The stage follows a call that left the integrand undecided, and nothing else.
func TestCurvePresentationHookRunsOnlyAfterAnUndecidedCall(t *testing.T) {
	for name, first := range map[string]*IntegrationResult{
		"an antiderivative": {IsElementary: true, RationalPartNum: NewPolyOverFieldZero(), RationalPartDen: NewPolyOverFieldConst(rationalOne)},
		"a proof":           {IsElementary: false, NonElementaryReason: "the residues are not constants"},
		"a certificate":     {IsElementary: false, NonElementaryCertificate: &NoSolutionCertificate{}},
		"a recorded proof":  {IsElementary: false, residueCriterionProof: "the residue criterion fails"},
	} {
		t.Run(name, func(t *testing.T) {
			c := newCurvePresentationCase(t, curvePresentationTestIntegrand)
			stub := &curvePresentationStub{onFirst: first, answer: nestedTowerCurveGenerator}
			stub.register(t)
			if algebraicCallUndecided(first, nil) {
				t.Fatal("a decided result counts as undecided")
			}
			if _, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, NoOpTracer{}); err != nil {
				t.Fatal(err)
			}
			if stub.first != 1 || stub.second != 0 {
				t.Fatalf("the second presentation ran %d time(s) after a decided call", stub.second)
			}
		})
	}
	if !algebraicCallUndecided(nil, nil) || !algebraicCallUndecided(&IntegrationResult{}, nil) ||
		!algebraicCallUndecided(&IntegrationResult{IsElementary: true}, fmt.Errorf("declined")) {
		t.Fatal("no result, a result without a reason, or an error is undecided")
	}

	t.Run("an error of the first call is answered or returned", func(t *testing.T) {
		c := newCurvePresentationCase(t, curvePresentationTestIntegrand)
		failing := fmt.Errorf("the integral basis was not computed")
		stub := &curvePresentationStub{firstErr: failing, answer: nestedTowerCurveGenerator}
		stub.register(t)
		res, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, NoOpTracer{})
		if err != nil || res == nil || !res.IsElementary {
			t.Fatalf("a decided second presentation did not replace the error: %+v, %v", res, err)
		}
		stub.answer = nil
		c = newCurvePresentationCase(t, curvePresentationTestIntegrand)
		if res, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, NoOpTracer{}); err != failing || res != nil {
			t.Fatalf("the error of the first call was not returned: %+v, %v", res, err)
		}
	})

	t.Run("not after the request's deadline", func(t *testing.T) {
		c := newCurvePresentationCase(t, curvePresentationTestIntegrand)
		c.field.routeWork = newIntegrationRouteWork()
		c.field.routeWork.keepDeadline(time.Now().Add(-time.Second).UnixNano())
		stub := &curvePresentationStub{onFirst: &IntegrationResult{}, answer: nestedTowerCurveGenerator}
		stub.register(t)
		if _, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, NoOpTracer{}); err != nil {
			t.Fatal(err)
		}
		if stub.second != 0 {
			t.Fatal("the second presentation ran after the deadline")
		}
	})
}

// A proof over the subfield holds over the tower only when the tower is an elementary extension of
// it (Bronstein, Definitions 5.1.3-5.1.4), and only at the constants it was made with.
func TestCurvePresentationHookWithholdsUnprovedVerdicts(t *testing.T) {
	proof := func(string) *IntegrationResult {
		return &IntegrationResult{IsElementary: false, NonElementaryReason: "the residues are not constants"}
	}
	run := func(t *testing.T, change func(c *curvePresentationCase)) (*IntegrationResult, *curvePresentationTrace, *curvePresentationStub) {
		t.Helper()
		c := newCurvePresentationCase(t, curvePresentationTestIntegrand)
		change(c)
		stub := &curvePresentationStub{onFirst: &IntegrationResult{}, answer: proof}
		stub.register(t)
		trace := &curvePresentationTrace{}
		res, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, trace)
		if err != nil {
			t.Fatal(err)
		}
		return res, trace, stub
	}
	// insertBelowCurve adjoins a generator the integrand does not involve, just under the curve.
	insertBelowCurve := func(c *curvePresentationCase, g *Extension) {
		n := len(c.field.Extensions)
		c.field.Extensions = append(c.field.Extensions[:n-1:n-1], g, c.top)
		c.field.DerivOp.VarDeriv[g.Var] = g.Deriv
	}
	x := NewPolyVar("x")

	t.Run("a generator left out that is not elementary", func(t *testing.T) {
		res, trace, stub := run(t, func(c *curvePresentationCase) {
			insertBelowCurve(c, &Extension{Var: "w9", Type: ExtensionEi, Operand: NewRationalFunc(x, polyOne),
				Deriv: NewRationalFunc(polyOne, x)})
		})
		if stub.second != 1 || res.NonElementaryReason != "" || !trace.says("not known to be an elementary extension") {
			t.Fatalf("reason %q, trace %q", res.NonElementaryReason, trace.steps)
		}
	})

	// The wrapper makes this check on the field it is called with, so the inner call withholds the
	// proof before the stage's own check of the caller's field is reached.
	t.Run("a symbol whose value the proof does not know", func(t *testing.T) {
		res, trace, stub := run(t, func(c *curvePresentationCase) {
			// The integrand times a symbol that is neither a generator nor a declared constant.
			scaled := c.f.Mul(NewRationalFunc(NewPolyVar("q"), polyOne))
			var err error
			if c.fNum, err = PolyMVToPolyOverFieldSafe(scaled.Num, c.top.Var); err != nil {
				t.Fatal(err)
			}
		})
		if stub.second != 1 || res.NonElementaryReason != "" || !trace.says("Withholding the non-elementarity proof") {
			t.Fatalf("reason %q, trace %q", res.NonElementaryReason, trace.steps)
		}
	})

	t.Run("an elementary generator left out does not block it", func(t *testing.T) {
		res, _, _ := run(t, func(c *curvePresentationCase) {
			insertBelowCurve(c, &Extension{Var: "w9", Type: ExtensionLog, Operand: NewRationalFunc(x.Add(polyOne), polyOne),
				Deriv: NewRationalFunc(polyOne, x.Add(polyOne))})
		})
		if res.NonElementaryReason == "" {
			t.Fatal("the proof was withheld although the tower is an elementary extension of the subfield")
		}
	})
}

// barePowerMixedStub stands in for the mixed-case entry (MixedTowerIntegrator) and keeps what it was
// called with.
type barePowerMixedStub struct {
	calls           int
	theta, curveVar string
	relation        *PolyOverField
	onSecondField   bool
	answer          func(curveVar string) *IntegrationResult
}

func (s *barePowerMixedStub) integrate(_, _, minimalPoly *PolyOverField, theta, curveVar string, _ *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool) {
	s.calls++
	s.theta, s.curveVar, s.relation, s.onSecondField = theta, curveVar, minimalPoly, field.secondPresentation
	tracer.AddStep("Mixed case stub", "ran", "")
	if s.answer == nil {
		return nil, false
	}
	res := s.answer(curveVar)
	return res, res != nil
}

func (s *barePowerMixedStub) register(t *testing.T) {
	t.Helper()
	previous := getMixedTowerIntegrator()
	RegisterMixedTowerIntegrator(s.integrate)
	t.Cleanup(func() { RegisterMixedTowerIntegrator(previous) })
}

const barePowerTestIntegrand = "(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(x^2+exp(x)+1/exp(x))"

// On a bare power the stage runs the mixed case alone, on the integral model, and never the whole
// integrator a second time (Ferratica-kxyhr.1). It accepts what the stage accepts from any
// second presentation: a certified antiderivative, or a proof that holds at the tower's constants.
func TestCurvePresentationBarePowerRunsOnlyTheMixedCase(t *testing.T) {
	proof := func(string) *IntegrationResult {
		return &IntegrationResult{IsElementary: false, NonElementaryReason: "the residues are not constants"}
	}
	for _, tc := range []struct {
		name   string
		answer func(curveVar string) *IntegrationResult
		taken  bool
		says   string
	}{
		{"a certified antiderivative is written in the tower's generators", nestedTowerCurveGenerator, true, "its exact certificate carries over"},
		{"an antiderivative without the certificate is not used", func(v string) *IntegrationResult {
			res := nestedTowerCurveGenerator(v)
			res.CertifiedInFunctionField = false
			return res
		}, false, "left undecided as well"},
		{"a decline changes nothing", nil, false, "left undecided as well"},
		{"a result that is neither an answer nor a proof changes nothing", func(string) *IntegrationResult {
			return &IntegrationResult{IsElementary: false}
		}, false, "left undecided as well"},
		{"a proof is passed on, with where it was made", proof, true, "the proof holds in the tower"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := newCurvePresentationCase(t, barePowerTestIntegrand)
			whole := &curvePresentationStub{onFirst: &IntegrationResult{}, answer: nestedTowerCurveGenerator}
			whole.register(t)
			mixed := &barePowerMixedStub{answer: tc.answer}
			mixed.register(t)
			trace := &curvePresentationTrace{}
			res, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, trace)
			if err != nil {
				t.Fatal(err)
			}
			if whole.first != 1 || whole.second != 0 || mixed.calls != 1 {
				t.Fatalf("the tower was integrated %d time(s), the whole integrator ran %d time(s) on the second presentation and the mixed case %d time(s)", whole.first, whole.second, mixed.calls)
			}
			theta := algebraicWrapperBaseVar(c.top, c.field)
			if mixed.theta != theta || mixed.curveVar == c.top.Var || !mixed.onSecondField {
				t.Fatalf("the mixed case was called over %s with the generator %s (second field: %v)", mixed.theta, mixed.curveVar, mixed.onSecondField)
			}
			want := nestedTowerTestPoly(t, strings.NewReplacer("Y", mixed.curveVar, "T", theta).Replace("Y^2 - T^3 - x^2*T^2 - T"))
			if got, err := polyOverFieldToRationalFuncMultivariate(mixed.relation); err != nil || !got.Sub(want).Simplify().IsZero() {
				t.Fatalf("the mixed case was given the relation %s (%v)", mixed.relation.String(), err)
			}
			if !trace.says("Only the mixed case runs there") || !trace.says("the generator is multiplied by "+theta) || !trace.says(tc.says) {
				t.Fatalf("trace: %q", trace.steps)
			}
			if !tc.taken {
				if res == nil || res.IsElementary || res.NonElementaryReason != "" {
					t.Fatalf("the wrapper did not return what the first call returned: %+v", res)
				}
				return
			}
			if !res.IsElementary {
				if !strings.HasPrefix(res.NonElementaryReason, "the residues are not constants; proved in the subfield") {
					t.Fatalf("reason %q", res.NonElementaryReason)
				}
				return
			}
			g, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
			if err != nil {
				t.Fatal(err)
			}
			// The stub returned the new generator Y, which is theta*y in the tower.
			image := NewRationalFunc(NewPolyVar(c.top.Var).Mul(NewPolyVar(theta)), polyOne)
			if !res.CertifiedInFunctionField || !g.Sub(image).Simplify().IsZero() {
				t.Fatalf("the transported antiderivative is %s, certified=%v", g.String(), res.CertifiedInFunctionField)
			}
		})
	}

	t.Run("a proof is withheld at a symbol whose value it does not know", func(t *testing.T) {
		c := newCurvePresentationCase(t, barePowerTestIntegrand)
		scaled := c.f.Mul(NewRationalFunc(NewPolyVar("q"), polyOne))
		var err error
		if c.fNum, err = PolyMVToPolyOverFieldSafe(scaled.Num, c.top.Var); err != nil {
			t.Fatal(err)
		}
		(&curvePresentationStub{onFirst: &IntegrationResult{}}).register(t)
		mixed := &barePowerMixedStub{answer: proof}
		mixed.register(t)
		trace := &curvePresentationTrace{}
		res, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, trace)
		if err != nil {
			t.Fatal(err)
		}
		if mixed.calls != 1 || res.NonElementaryReason != "" || !trace.says("Withholding the non-elementarity proof of the second presentation") {
			t.Fatalf("calls %d, reason %q, trace %q", mixed.calls, res.NonElementaryReason, trace.steps)
		}
	})

	t.Run("no mixed-case entry registered", func(t *testing.T) {
		c := newCurvePresentationCase(t, barePowerTestIntegrand)
		whole := &curvePresentationStub{onFirst: &IntegrationResult{}, answer: nestedTowerCurveGenerator}
		whole.register(t)
		previous := getMixedTowerIntegrator()
		RegisterMixedTowerIntegrator(nil)
		t.Cleanup(func() { RegisterMixedTowerIntegrator(previous) })
		res, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, NoOpTracer{})
		if err != nil || res == nil || res.IsElementary || whole.second != 0 {
			t.Fatalf("result %+v, error %v, whole integrator on the second presentation %d time(s)", res, err, whole.second)
		}
	})
}

// The exact core and the string pipeline both reach the stage on one integrand. Within a request the
// mixed case runs once per input, a decline included, and a traced call gets the steps of the run
// again.
func TestCurvePresentationBarePowerMixedCaseRunsOncePerRequest(t *testing.T) {
	for name, answer := range map[string]func(string) *IntegrationResult{
		"an answer": nestedTowerCurveGenerator,
		"a decline": nil,
		"a verdict": func(string) *IntegrationResult {
			return &IntegrationResult{IsElementary: false, NonElementaryReason: "the residues are not constants"}
		},
		"no verdict": func(string) *IntegrationResult { return &IntegrationResult{IsElementary: false} },
	} {
		t.Run(name, func(t *testing.T) {
			(&curvePresentationStub{onFirst: &IntegrationResult{}}).register(t)
			mixed := &barePowerMixedStub{answer: answer}
			mixed.register(t)
			work := newIntegrationRouteWork()
			var first *IntegrationResult
			for call := 1; call <= 3; call++ {
				// A fresh field each time, as the string pipeline builds one, in the same request.
				c := newCurvePresentationCase(t, barePowerTestIntegrand)
				c.field.routeWork = work
				trace := &curvePresentationTrace{}
				res, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, trace)
				if err != nil {
					t.Fatal(err)
				}
				if mixed.calls != 1 {
					t.Fatalf("after %d call(s) of the wrapper the mixed case ran %d time(s)", call, mixed.calls)
				}
				if !trace.says("Mixed case stub: ran") {
					t.Fatalf("call %d: the steps of the mixed case are missing from the trace: %q", call, trace.steps)
				}
				if call == 1 {
					first = res
					continue
				}
				if res.IsElementary != first.IsElementary || res.NonElementaryReason != first.NonElementaryReason {
					t.Fatalf("call %d returned %+v after %+v", call, res, first)
				}
			}
			// Without a request there is nothing to remember.
			c := newCurvePresentationCase(t, barePowerTestIntegrand)
			if _, err := integrateAlgebraicWrapper(c.fNum, c.fDen, c.top, c.field, NoOpTracer{}); err != nil {
				t.Fatal(err)
			}
			if mixed.calls != 2 {
				t.Fatalf("a call outside the request did not run the mixed case (%d runs)", mixed.calls)
			}
		})
	}
}

// The stage does not act on the field it built, so the inner call cannot start it again.
func TestCurvePresentationHookDoesNotActOnItsOwnField(t *testing.T) {
	c := newCurvePresentationCase(t, curvePresentationTestIntegrand)
	cp := c.mustPlan(t)
	num, den, err := cp.integrandOnCurve()
	if err != nil {
		t.Fatal(err)
	}
	stub := &curvePresentationStub{answer: nestedTowerCurveGenerator}
	stub.register(t)
	if res, ok := decideOnSecondPresentation(num, den, cp.field.GetTopExtension(), cp.field, NoOpTracer{}); ok || res != nil {
		t.Fatalf("the stage acted on its own field: %+v", res)
	}
	if stub.first != 0 || stub.second != 0 {
		t.Fatal("the integrator was called")
	}
}
