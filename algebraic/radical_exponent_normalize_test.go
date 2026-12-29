package algebraic

// Unit tests for the radical exponent normalization (Ferratica-0y53q.8, review finding
// A5; Trager App. A.2, printed p.290): y^n = c*prod A_j^(e_j) -> w^n = c^a*prod A_j^(a e_j mod n)
// with w = y^a/G. The plan, both substitutions and the transported antiderivative are checked
// EXACTLY in the original function field (the guard keeps the original model's integral basis out
// of reach, so the check differentiates with AlgebraicFunction.Deriv, which needs no basis).

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// reTestPoly builds a polynomial in x from integer coefficients (lowest degree first).
func reTestPoly(coeffs ...int64) *polynomial.PolyOverField {
	p := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == 0 {
			continue
		}
		rc := polynomial.NewRationalConst(big.NewRat(c, 1))
		if i == 0 {
			p = p.Add(polynomial.NewPolyOverFieldConst(rc))
		} else {
			p = p.Add(polynomial.NewPolyOverFieldMonomial("x", rc, i))
		}
	}
	return p
}

func reTestRF(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	mv, ok := p.ToPolyMVOK()
	if !ok {
		panic("reTestRF: not a polynomial")
	}
	return polynomial.NewRationalFunc(mv, polynomial.NewPolyConst(big.NewRat(1, 1)))
}

func reTestPow(p *polynomial.PolyOverField, k int) *polynomial.PolyOverField {
	out := reTestPoly(1)
	for i := 0; i < k; i++ {
		out = out.Mul(p)
	}
	return out
}

// reTestExt returns the extension y^n = F.
func reTestExt(n int, F *polynomial.RationalFunc) *AlgebraicExtension {
	min := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
		Add(polynomial.NewPolyOverFieldConst(F.Neg()))
	return NewAlgebraicExtension(min, "x", "y")
}

func reTestElem(ext *AlgebraicExtension, c *polynomial.RationalFunc, exp int) *AlgebraicFunction {
	if exp == 0 {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(c), ext)
	}
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", c, exp), ext)
}

func reTestIsZero(a *AlgebraicFunction) bool {
	return a == nil || a.Rep == nil || a.Rep.IsZero() || algebraicRepEqualsConst(a.Rep, polynomial.NewRationalZero())
}

func TestRadicalExponentNormalizationPlanA5(t *testing.T) {
	P := reTestPoly(0, 1, 0, 1) // x^3 + x
	ext := reTestExt(4, reTestRF(reTestPow(P, 3)))
	if integralBasisModelTooLargeError(ext) == nil {
		t.Fatalf("precondition: y^4 = (x^3+x)^3 must exceed the integral-basis guard")
	}
	plan, ok := planRadicalExponentNormalization(ext, polynomial.CreateBaseDiffOperator("x"))
	if !ok {
		t.Fatalf("y^4 = (x^3+x)^3 must normalize")
	}
	if plan.a != 3 || plan.b != 3 {
		t.Fatalf("want a = b = 3 (3*3 = 1 + 2*4), got a=%d b=%d", plan.a, plan.b)
	}
	if !plan.newRad.Sub(reTestRF(P)).Simplify().IsZero() {
		t.Fatalf("want w^4 = x^3+x, got %v", plan.newRad)
	}
	if !plan.g.Sub(reTestRF(reTestPow(P, 2))).Simplify().IsZero() {
		t.Fatalf("want w = y^3/(x^3+x)^2, got g = %v", plan.g)
	}
	if plan.oldSize != 36 || plan.newSize != 12 {
		t.Fatalf("model sizes: want 36 -> 12, got %d -> %d", plan.oldSize, plan.newSize)
	}
}

// TestRadicalExponentNormalizationPlanFamily checks the general reduction: several factors,
// denominators (negative exponents) and every coprime power, each by the exact selfCheck and by
// the defining identity y^(a n) = G^n * F_new recomputed here independently.
func TestRadicalExponentNormalizationPlanFamily(t *testing.T) {
	x2p1 := reTestPoly(1, 0, 1)
	xm1 := reTestPoly(-1, 1)
	cases := []struct {
		name  string
		n     int
		F     *polynomial.RationalFunc
		wantA int
		want  *polynomial.RationalFunc
	}{
		{"(4,3) x^3+2", 4, reTestRF(reTestPow(reTestPoly(2, 0, 0, 1), 3)), 3, reTestRF(reTestPoly(2, 0, 0, 1))},
		{"(5,3) x^3-x+1", 5, reTestRF(reTestPow(reTestPoly(1, -1, 0, 1), 3)), 2, reTestRF(reTestPoly(1, -1, 0, 1))},
		{"(6,5) x^2+1", 6, reTestRF(reTestPow(x2p1, 5)), 5, reTestRF(x2p1)},
		{"(5,4) 3*(x^2+x+1)", 5, reTestRF(reTestPow(reTestPoly(1, 1, 1), 4).Mul(reTestPoly(3))), 4,
			reTestRF(reTestPoly(1, 1, 1).Mul(reTestPoly(81)))},
		// y^5 = (x^2+1)^3/(x-1)^2: a = 2 gives w = y^2 (x-1)/(x^2+1), w^5 = (x^2+1)(x-1).
		{"(5; 3,-2) rational radicand", 5, reTestRF(reTestPow(x2p1, 3)).Div(reTestRF(reTestPow(xm1, 2))), 2,
			reTestRF(x2p1.Mul(xm1))},
		// y^3 = x^11: pull out x^3 (a = 1) and then a = 2 gives w^3 = x (22 mod 3 = 1).
		{"(3,11) x^11", 3, reTestRF(reTestPoly(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1)), 2, reTestRF(reTestPoly(0, 1))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := reTestExt(tc.n, tc.F)
			plan, ok := planRadicalExponentNormalization(ext, nil)
			if !ok {
				t.Fatalf("expected a normalization of y^%d = %v", tc.n, tc.F)
			}
			if plan.a != tc.wantA {
				t.Fatalf("a = %d, want %d", plan.a, tc.wantA)
			}
			if !plan.newRad.Sub(tc.want).Simplify().IsZero() {
				t.Fatalf("new radicand %v, want %v", plan.newRad, tc.want)
			}
			// F^a = G^n * F_new, independently of the plan's own self-check.
			lhs := powRationalFunc(tc.F, plan.a)
			rhs := powRationalFunc(plan.g, tc.n).Mul(plan.newRad)
			if !lhs.Sub(rhs).Simplify().IsZero() {
				t.Fatalf("F^a != G^n F_new: F^a = %v, G = %v, F_new = %v", lhs, plan.g, plan.newRad)
			}
			if !plan.selfCheck() {
				t.Fatalf("self check failed")
			}
			if plan.newSize >= plan.oldSize || integralBasisModelTooLargeError(plan.newExt) != nil {
				t.Fatalf("normalized model not smaller / still too large: %d -> %d", plan.oldSize, plan.newSize)
			}
		})
	}
}

// TestRadicalExponentNormalizationDeclines covers the cases the plan must leave alone.
func TestRadicalExponentNormalizationDeclines(t *testing.T) {
	cases := []struct {
		name string
		n    int
		F    *polynomial.RationalFunc
	}{
		// Under the guard: unchanged route and presentation.
		{"(4,3) x^2+1 is under the guard", 4, reTestRF(reTestPow(reTestPoly(1, 0, 1), 3))},
		{"(3,2) x^3+x+1 is under the guard", 3, reTestRF(reTestPow(reTestPoly(1, 1, 0, 1), 2))},
		// Normalized model still too large: w^5 = x^7+x+1 has size 35 > 32.
		{"(5,3) degree 7 stays too large", 5, reTestRF(reTestPow(reTestPoly(1, 1, 0, 0, 0, 0, 0, 1), 3))},
		// Every x-dependence in n-th powers: y/x^4 is a constant (a constant-field extension).
		{"y^3 = 2*x^12 is a constant extension", 3, reTestRF(reTestPoly(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2))},
		// Already reduced (exponents < n, one factor with exponent 1): nothing to gain.
		{"y^3 = x^11+1 is already reduced", 3, reTestRF(reTestPoly(1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if plan, ok := planRadicalExponentNormalization(reTestExt(tc.n, tc.F), nil); ok {
				t.Fatalf("unexpected normalization: a=%d, new radicand %v", plan.a, plan.newRad)
			}
		})
	}
	// A radicand with a non-constant tower generator is out of scope.
	tVar := polynomial.NewRationalFunc(polynomial.NewPolyVar("t"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	F := reTestRF(reTestPow(reTestPoly(1, 0, 0, 1), 3)).Mul(tVar)
	D := polynomial.CreateBaseDiffOperator("x")
	D.VarDeriv["t"] = tVar
	if _, ok := planRadicalExponentNormalization(reTestExt(4, F), D); ok {
		t.Fatalf("a radicand carrying the generator t (Dt = t) must not be normalized here")
	}
}

// TestRadicalExponentNormalizationTransportExact integrates on y^4 = (x^3+x)^3 through the
// public Integrate API (no basis supplied) and checks the transported answer EXACTLY in the
// original field: D(rational part) + sum c*D(v)/v == f, with D(y) forced by the minimal polynomial.
func TestRadicalExponentNormalizationTransportExact(t *testing.T) {
	P := reTestPoly(0, 1, 0, 1)
	ext := reTestExt(4, reTestRF(reTestPow(P, 3)))
	D := polynomial.CreateBaseDiffOperator("x")
	// (x^2+3)/(x*y) and the same plus x/(x^2+1), 1/x and 3x^2 (Ferratica-0y53q.8 inputs).
	base := reTestRF(reTestPoly(3, 0, 1)).Div(reTestRF(reTestPoly(0, 1)))
	extras := []*polynomial.RationalFunc{
		polynomial.NewRationalZero(),
		reTestRF(reTestPoly(0, 1)).Div(reTestRF(reTestPoly(1, 0, 1))),
		polynomial.NewRationalOne().Div(reTestRF(reTestPoly(0, 1))),
		reTestRF(reTestPoly(0, 0, 3)),
	}
	// 1/y = y^3 / (x^3+x)^3.
	yInv := reTestElem(ext, polynomial.NewRationalOne().Div(reTestRF(reTestPow(P, 3))), 3)
	for i, extra := range extras {
		f := yInv.Scale(base).Add(reTestElem(ext, extra, 0))
		res, err := Integrate(f, nil, D)
		if err != nil {
			t.Fatalf("case %d: Integrate: %v", i, err)
		}
		reTestRequireAntiderivative(t, fmt.Sprintf("case %d", i), res, f, D)
	}
}

// reTestRequireAntiderivative checks in f's own field that D(rational part) + sum c*D(v)/v = f.
func reTestRequireAntiderivative(t *testing.T, name string, res *IntegrationResult, f *AlgebraicFunction, D *polynomial.DiffOperator) {
	t.Helper()
	if res == nil || !res.IsElementary {
		t.Fatalf("%s: expected an elementary result, got %+v", name, res)
	}
	if res.RationalPart != nil && res.RationalPart.Extension != f.Extension {
		t.Fatalf("%s: the rational part is not expressed over the ORIGINAL model", name)
	}
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	if res.RationalPart != nil && res.RationalPart.Rep != nil && !res.RationalPart.Rep.IsZero() {
		dg, err := res.RationalPart.Deriv(D)
		if err != nil {
			t.Fatalf("%s: D(rational part): %v", name, err)
		}
		sum = sum.Add(dg)
	}
	for _, lt := range res.LogTerms {
		if lt.CoeffPoly != nil || lt.IsArctan || lt.IsArcsin || lt.Coeff == nil || lt.Argument == nil {
			t.Fatalf("%s: unexpected log term shape %s", name, lt.String())
		}
		dv, err := lt.Argument.Deriv(D)
		if err != nil {
			t.Fatalf("%s: D(log argument): %v", name, err)
		}
		inv, err := lt.Argument.Inv()
		if err != nil {
			t.Fatalf("%s: 1/(log argument): %v", name, err)
		}
		sum = sum.Add(dv.Mul(inv).Scale(lt.Coeff))
	}
	diff := sum.Add(f.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !reTestIsZero(diff) {
		t.Fatalf("%s: transported antiderivative does not differentiate to f; residual %v", name, diff.Rep)
	}
}

// A quotient as radicand: y is not integral over K[x], and the derivative of log(x + y) was declined on the
// model y^3 = (x^2+1)/(x^2+2) although it is below the guard (Ferratica-zm7jq).
func TestQuotientRadicandGetsAnIntegralGenerator(t *testing.T) {
	quotient := func(num, den *polynomial.PolyOverField) *polynomial.RationalFunc {
		return reTestRF(num).Div(reTestRF(den)).Simplify()
	}
	x, one := reTestRF(reTestPoly(0, 1)), polynomial.NewRationalOne()
	D := polynomial.CreateBaseDiffOperator("x")
	for _, tc := range []struct {
		name string
		n    int
		F    *polynomial.RationalFunc
		// the antiderivative is log(c + y)
		c *polynomial.RationalFunc
	}{
		{"((x^2+1)/(x^2+2))^(1/3)", 3, quotient(reTestPoly(1, 0, 1), reTestPoly(2, 0, 1)), x},
		{"((x^4+16)/(4x^2))^(1/3)", 3, quotient(reTestPoly(16, 0, 0, 0, 1), reTestPoly(0, 0, 4)), x},
		{"((x+1)/x^3)^(1/4)", 4, quotient(reTestPoly(1, 1), reTestPoly(0, 0, 0, 1)), one},
		{"(1/(x^2+2))^(1/3)", 3, quotient(reTestPoly(1), reTestPoly(2, 0, 1)), x},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ext := reTestExt(tc.n, tc.F)
			if integralBasisModelTooLargeError(ext) != nil {
				t.Fatal("the model is meant to be below the guard")
			}
			plan, ok := planRadicalExponentNormalization(ext, D)
			if !ok {
				t.Fatal("no change of generator")
			}
			if polyMVContainsVar(plan.newRad.Den, "x") {
				t.Fatalf("the new radicand %s is no polynomial", plan.newRad)
			}
			v := reTestElem(ext, tc.c, 0).Add(reTestElem(ext, one, 1))
			dv, err := v.Deriv(D)
			if err != nil {
				t.Fatal(err)
			}
			inv, err := v.Inv()
			if err != nil {
				t.Fatal(err)
			}
			f := dv.Mul(inv)
			res, err := Integrate(f, nil, D)
			if err != nil {
				t.Fatal(err)
			}
			reTestRequireAntiderivative(t, tc.name, res, f, D)
		})
	}
}

// TestRadicalExponentNormalizationTraced checks the trace names the source of the model change.
func TestRadicalExponentNormalizationTraced(t *testing.T) {
	P := reTestPoly(0, 1, 0, 1)
	ext := reTestExt(4, reTestRF(reTestPow(P, 3)))
	tr := &reTestTracer{}
	yInv := reTestElem(ext, reTestRF(reTestPoly(3, 0, 1)).Div(reTestRF(reTestPoly(0, 1)).Mul(reTestRF(reTestPow(P, 3)))), 3)
	if _, err := IntegrateWithFieldTraced(yInv, nil, polynomial.CreateBaseDiffOperator("x"), nil, tr); err != nil {
		t.Fatalf("IntegrateWithFieldTraced: %v", err)
	}
	log := tr.b.String()
	if !strings.Contains(log, "Radical model normalization") || !strings.Contains(log, "App. A.2") {
		t.Fatalf("trace does not record the model change:\n%s", log)
	}
}

type reTestTracer struct {
	polynomial.NoOpTracer
	b strings.Builder
}

func (r *reTestTracer) AddStep(title, description, formula string) {
	r.b.WriteString(title + ": " + description + "\n")
}
