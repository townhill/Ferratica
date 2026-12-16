package polynomial

import (
	"fmt"
	"math/big"
	"math/rand"
	"strings"
	"testing"
)

// review 2026-10-29: the Chapter 6 non-cancellation, normal-denominator and weak-normalizer
// steps did arithmetic with an algebraic constant c (c^2 = n) as a free symbol and never reduced
// modulo c^2 - n. A residual that is zero only modulo the relation was read as a nonzero
// constant and the steps returned a PROVED "no solution". These tests plant solutions of
// equations whose coefficients are written in REDUCED form (so the relation is needed to see the
// cancellation) and require a solution.

// rdeAlgConstField returns Q(c)(x)(t), c^2 = n, t = exp(x).
func rdeAlgConstField(t *testing.T, n int64) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	c := NewPolyVar("c")
	if err := field.AddAlgebraicConstant(c.Mul(c).Sub(NewPolyConst(big.NewRat(n, 1))), "c", 0); err != nil {
		t.Fatal(err)
	}
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(x, "t"); err != nil {
		t.Fatal(err)
	}
	return field
}

func rdeACPoly(v string) *PolyMV { return NewPolyVar(v) }

func rdeACInt(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }

func rdeACRF(num, den *PolyMV) *RationalFunc { return NewRationalFunc(num, den) }

// rdeACReduce reduces r modulo the relations of field.
func rdeACReduce(t *testing.T, r *RationalFunc, field *DifferentialField) *RationalFunc {
	t.Helper()
	red, err := ReduceRationalFuncModuloField(r, field)
	if err != nil {
		t.Fatal(err)
	}
	return red.Simplify()
}

// rdeACResidual is D y + f y - g reduced modulo the field.
func rdeACResidual(t *testing.T, field *DifferentialField, f, g, y *RationalFunc) *RationalFunc {
	t.Helper()
	return field.DerivOp.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify()
}

func rdeACRequireSolution(t *testing.T, label string, field *DifferentialField, f, g *RationalFunc) *RationalFunc {
	t.Helper()
	res, err := RischDEGeneral(f, g, field.DerivOp, field, "t")
	if err != nil {
		t.Fatalf("%s: Dy + (%v)y = %v: %v", label, f, g, err)
	}
	if !res.HasSolution || res.Y == nil {
		t.Fatalf("%s: Dy + (%v)y = %v reported no solution (false negative)", label, f, g)
	}
	if r := rdeACResidual(t, field, f, g, res.Y); !r.IsZero() && !IsZeroInField(r, field) {
		t.Fatalf("%s: returned y = %v, residual %v is not zero in the field", label, res.Y, r)
	}
	return res.Y
}

func rdeACVerifyPoly(t *testing.T, label string, field *DifferentialField, y, f, g *RationalFunc) {
	t.Helper()
	yP := rischDERationalFuncToPolyOverField(y, "t")
	fP := rischDERationalFuncToPolyOverField(f, "t")
	gP := rischDERationalFuncToPolyOverField(g, "t")
	if yP == nil || fP == nil || gP == nil {
		t.Fatalf("%s: y, f, g are not polynomial in t", label)
	}
	ok, err := VerifyRischDESolutionWithField(yP, fP, gP, field.DerivOp, field)
	if err != nil {
		t.Fatalf("%s: VerifyRischDESolutionWithField: %v", label, err)
	}
	if !ok {
		t.Fatalf("%s: VerifyRischDESolutionWithField rejected y = %v", label, y)
	}
}

// (i) Dy + t y = t/(x-c) - 1/(x-c)^2 has the solution y = 1/(x-c). The reduced spelling has
// denominator x^2 - 2cx + 2 = (x-c)^2 mod c^2 - 2.
func TestRDEAlgebraicConstantNoCancel1ReducedDenominator(t *testing.T) {
	field := rdeAlgConstField(t, 2)
	x, c, tt := rdeACPoly("x"), rdeACPoly("c"), rdeACPoly("t")
	f := rdeACRF(tt, polyOne)
	witness := rdeACRF(polyOne, x.Sub(c))

	reducedDen := x.Mul(x).Sub(rdeACInt(2).Mul(c).Mul(x)).Add(rdeACInt(2))
	gReduced := rdeACRF(tt.Mul(x.Sub(c)).Sub(polyOne), reducedDen)
	if r := rdeACResidual(t, field, f, gReduced, witness); !r.IsZero() && !IsZeroInField(r, field) {
		t.Fatalf("bad test data: witness residual %v", r)
	}
	y := rdeACRequireSolution(t, "reduced spelling", field, f, gReduced)
	rdeACVerifyPoly(t, "reduced spelling", field, y, f, gReduced)

	unreducedDen := x.Mul(x).Sub(rdeACInt(2).Mul(c).Mul(x)).Add(c.Mul(c))
	gUnreduced := rdeACRF(tt.Mul(x.Sub(c)).Sub(polyOne), unreducedDen)
	rdeACRequireSolution(t, "unreduced spelling", field, f, gUnreduced)

	// The factored spelling, built by arithmetic rather than written out.
	xc := rdeACRF(x.Sub(c), polyOne)
	gFactored := f.Mul(rdeACRF(polyOne, x.Sub(c))).Sub(rdeACRF(polyOne, polyOne).Div(xc.Mul(xc))).Simplify()
	rdeACRequireSolution(t, "factored spelling", field, f, gFactored)
}

// (ii) Dy + c t y = c + 2 x t has the solution y = c x (c^2 = 2).
func TestRDEAlgebraicConstantNoCancel1ConstantResidual(t *testing.T) {
	field := rdeAlgConstField(t, 2)
	x, c, tt := rdeACPoly("x"), rdeACPoly("c"), rdeACPoly("t")
	f := rdeACRF(c.Mul(tt), polyOne)
	g := rdeACRF(c.Add(rdeACInt(2).Mul(x).Mul(tt)), polyOne)
	witness := rdeACRF(c.Mul(x), polyOne)
	if r := rdeACResidual(t, field, f, g, witness); !r.IsZero() && !IsZeroInField(r, field) {
		t.Fatalf("bad test data: witness residual %v", r)
	}
	y := rdeACRequireSolution(t, "(ii)", field, f, g)
	rdeACVerifyPoly(t, "(ii)", field, y, f, g)
}

// PolyRischDENoCancelWithField on (ii) directly, for n = 0 and n = 1.
func TestRDEAlgebraicConstantNoCancelWithFieldDirect(t *testing.T) {
	field := rdeAlgConstField(t, 2)
	cRF := rdeACRF(rdeACPoly("c"), polyOne)
	twoX := rdeACRF(rdeACInt(2).Mul(rdeACPoly("x")), polyOne)
	b := NewPolyOverFieldMonomial("t", cRF, 1)
	cPoly := NewPolyOverFieldMonomial("t", twoX, 1).Add(NewPolyOverFieldConst(cRF))
	want := rdeACRF(rdeACPoly("c").Mul(rdeACPoly("x")), polyOne)
	for _, n := range []int{0, 1} {
		res, err := PolyRischDENoCancelWithField(b, cPoly, field.DerivOp, "t", n, field)
		if err != nil {
			t.Fatalf("n=%d: %v", n, err)
		}
		if !res.HasSolution || res.Q == nil {
			t.Fatalf("n=%d: false negative, no solution reported", n)
		}
		q := normalizePolyOverFieldInput(res.Q)
		if q.Degree() > 0 {
			t.Fatalf("n=%d: q = %v has positive degree", n, q)
		}
		diff := q.LeadingCoeff().Sub(want).Simplify()
		if !diff.IsZero() && !IsZeroInField(diff, field) {
			t.Fatalf("n=%d: q = %v, want c*x", n, q)
		}
		ok, verr := VerifyRischDESolutionWithField(q, b, cPoly, field.DerivOp, field)
		if verr != nil || !ok {
			t.Fatalf("n=%d: q = %v fails verification (%v)", n, q, verr)
		}
	}
}

// NoCancel1 as a direct (nil-field) call keeps its exported behaviour.
func TestRDEAlgebraicConstantNoCancel1NilFieldUnchanged(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(x, "t"); err != nil {
		t.Fatal(err)
	}
	b := NewPolyOverFieldMonomial("t", rationalOne, 1)
	// y = x: Dy + t y = 1 + x t.
	c := NewPolyOverFieldMonomial("t", x, 1).Add(NewPolyOverFieldConst(rationalOne))
	res, err := PolyRischDENoCancel1(b, c, field.DerivOp, "t", 1)
	if err != nil || !res.HasSolution {
		t.Fatalf("expected a solution, got %v, %v", res, err)
	}
}

// Direct RdeNormalDenominatorWithField on f = 1, g = (x-1-c)/(x^2-2cx+2) over Q(c)(x).
func TestRDEAlgebraicConstantNormalDenominator(t *testing.T) {
	field := NewDifferentialField("x")
	c := rdeACPoly("c")
	if err := field.AddAlgebraicConstant(c.Mul(c).Sub(rdeACInt(2)), "c", 0); err != nil {
		t.Fatal(err)
	}
	x := rdeACPoly("x")
	f := rationalOne
	g := rdeACRF(x.Sub(polyOne).Sub(c), x.Mul(x).Sub(rdeACInt(2).Mul(c).Mul(x)).Add(rdeACInt(2)))

	res, err := RdeNormalDenominatorWithField(f, g, field.DerivOp, "x", field)
	if err != nil {
		t.Fatal(err)
	}
	if res.NoSolution {
		t.Fatal("RdeNormalDenominatorWithField proved no solution, but y = 1/(x-c) is one")
	}
	xMinusC := NewPolyOverFieldVar("x").Sub(NewPolyOverFieldConst(rdeACRF(c, polyOne)))
	diff, err := ReducePolyOverFieldModuloField(normalizePolyOverFieldInput(res.H.Sub(xMinusC)), field)
	if err != nil {
		t.Fatal(err)
	}
	if !normalizePolyOverFieldInput(diff).IsZero() {
		t.Fatalf("h = %v, want x - c modulo c^2 = 2", res.H)
	}

	// The plain entry point has no field and keeps its (blind) historical behaviour.
	plain, err := RdeNormalDenominator(f, g, field.DerivOp, "x")
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("field-blind RdeNormalDenominator NoSolution = %v", plain.NoSolution)

	// And the whole base-case equation Dy + y = g is solved.
	solved, err := RischDEGeneral(f, g, field.DerivOp, field, "x")
	if err != nil {
		t.Fatalf("RischDEGeneral: %v", err)
	}
	if !solved.HasSolution {
		t.Fatal("RischDEGeneral reported no solution for Dy + y = (x-1-c)/(x^2-2cx+2)")
	}
}

// The weak normalizer's simple-pole factor sees (x-c) inside x^2 - 2cx + 2.
func TestRDEAlgebraicConstantSimplePoleFactor(t *testing.T) {
	field := rdeAlgConstField(t, 2)
	c := rdeACPoly("c")
	// d = (x^2 - 2cx + 2)(x + 1): simple pole x+1 only; (x-c)^2 is a double pole mod the relation.
	reduced := NewPolyOverFieldVar("x").Mul(NewPolyOverFieldVar("x")).
		Sub(NewPolyOverFieldMonomial("x", rdeACRF(rdeACInt(2).Mul(c), polyOne), 1)).
		Add(NewPolyOverFieldConst(rdeACRF(rdeACInt(2), polyOne)))
	d := reduced.Mul(NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(rationalOne)))
	d1, err := rdeSimplePoleFactor(d, field)
	if err != nil {
		t.Fatal(err)
	}
	if d1.Degree() != 1 {
		t.Fatalf("simple-pole factor %v, want degree 1 (x+1)", d1)
	}
	// Without the field the double pole is invisible and the whole cubic is reported simple.
	blind, err := rdeSimplePoleFactor(d, nil)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("field-blind simple-pole factor has degree %d", blind.Degree())
}

// Planted solutions y = (a x + b)/(x-c)^k, k = 1..3, for Dy + t y = g with the denominators of
// g written in reduced form, over Q(sqrt(2))(x)(exp(x)).
func TestRDEAlgebraicConstantPlantedNoCancel1Family(t *testing.T) {
	field := rdeAlgConstField(t, 2)
	x, c, tt := rdeACPoly("x"), rdeACPoly("c"), rdeACPoly("t")
	f := rdeACRF(tt, polyOne)
	rng := rand.New(rand.NewSource(20261029))
	for i := 0; i < 30; i++ {
		k := 1 + rng.Intn(3)
		a := int64(rng.Intn(7) - 3)
		b := int64(rng.Intn(7) - 3)
		if a == 0 && b == 0 {
			b = 1
		}
		// Occasionally an algebraic coefficient c in the numerator.
		num := rdeACInt(a).Mul(x).Add(rdeACInt(b))
		if rng.Intn(2) == 0 {
			num = num.Add(c.Mul(rdeACInt(int64(1 + rng.Intn(3)))))
		}
		den := polyOne
		for j := 0; j < k; j++ {
			den = den.Mul(x.Sub(c))
		}
		y := rdeACReduce(t, rdeACRF(num, den), field)
		g := rdeACReduce(t, field.DerivOp.DerivRationalFunc(y).Add(f.Mul(y)), field)
		rdeACRequireSolution(t, fmt.Sprintf("case %d (k=%d)", i, k), field, f, g)
	}
}

// End to end: the reduced spelling of exp(x)/(x - sqrt(n)) differentiated is integrated, and the
// answer is certified by differentiation.
func TestRDEAlgebraicConstantEndToEndReducedDenominator(t *testing.T) {
	cases := []string{
		"exp(x)*(x-1-sqrt(2))/(x^2-2*sqrt(2)*x+2)",
		"exp(x)*(x-1-sqrt(3))/(x^2-2*sqrt(3)*x+3)",
	}
	for _, integrand := range cases {
		got, err := IntegrateString(integrand, "x")
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if strings.Contains(got, "Undecided") || strings.Contains(got, "no elementary") {
			t.Fatalf("%s: got %q", integrand, got)
		}
		if ver := VerifyByDifferentiation(integrand, got, "x"); ver == nil || !ver.Valid {
			t.Fatalf("%s: answer %q is not certified by differentiation (%v)", integrand, got, ver)
		}
		t.Logf("%s -> %s", integrand, got)
	}
}
