package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-0y53q.5 (review finding R3). HorowitzReduce built the B-columns of the linear
// system as D*(B'D⁻ − BD⁻') — D⁻ times the coefficient of Bronstein eq. (2.6), p.45 — skipped
// pivotless columns and never checked consistency, so it returned
//
//	1/(x²+1)²  -> g = x/(x²+1), h = 0     (correct g = x/(2(x²+1)), h = 1/(2(x²+1)))
//	1/x³       -> g = 0,        h = 0     (correct g = −1/(2x²))
//
// and wrong answers for 1/((x−1)²(x+1)) and the p.44 example. Each case below asserts the exact
// identity A/D = (B/D⁻)' + C/D*, the degree bounds of §2.3, and, where known, the exact g and h.

func horowitzTestRF(t *testing.T, p *PolyOverField) *RationalFunc {
	t.Helper()
	rf, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		t.Fatalf("cannot convert %s to a rational function: %v", p, err)
	}
	return rf
}

func horowitzTestQuotient(t *testing.T, num, den string) *RationalFunc {
	t.Helper()
	n := horowitzTestRF(t, mustBuildPolyOverFieldForTest(t, num, "x"))
	d := horowitzTestRF(t, mustBuildPolyOverFieldForTest(t, den, "x"))
	return n.Div(d).Simplify()
}

func TestHorowitzReduce_SolvesEquation26Exactly_0y53q5(t *testing.T) {
	cases := []struct {
		name, num, den string
		// wantG, wantH as num/den strings; "" means only the identity is checked.
		wantG, wantH [2]string
	}{
		{"review 1/(x^2+1)^2", "1", "(x^2+1)^2", [2]string{"x", "2*x^2+2"}, [2]string{"1", "2*x^2+2"}},
		{"review 1/x^3", "1", "x^3", [2]string{"-1", "2*x^2"}, [2]string{"0", "1"}},
		{"review x/(x^2+1)^2", "x", "(x^2+1)^2", [2]string{"-1", "2*x^2+2"}, [2]string{"0", "1"}},
		{"review 1/((x-1)^2(x+1))", "1", "(x-1)^2*(x+1)", [2]string{"-1", "2*x-2"}, [2]string{"-1", "2*x^2-2"}},
		// Example 2.2.1 / 2.2.3 (pp.43-45): g = (8x²+4)/(x⁵+4x³+4x) + 3/(x²+2), h = 1/x.
		{"Bronstein p.44 example", "x^7-24*x^4-4*x^2+8*x-8", "x^8+6*x^6+12*x^4+8*x^2",
			[2]string{"3*x^3+8*x^2+6*x+4", "x^5+4*x^3+4*x"}, [2]string{"1", "x"}},
		{"higher multiplicity 1/x^6", "1", "x^6", [2]string{"-1", "5*x^5"}, [2]string{"0", "1"}},
		{"higher multiplicity (x^2+1)^3", "x^4+2", "(x^2+1)^3", [2]string{"", ""}, [2]string{"", ""}},
		{"two repeated factors 1/(x^2-1)^2", "1", "(x^2-1)^2", [2]string{"", ""}, [2]string{"", ""}},
		{"three factors, mixed multiplicities", "x^5-3*x+7", "(x-1)^3*(x+2)^2*(x^2+3)", [2]string{"", ""}, [2]string{"", ""}},
		{"numerator of degree deg D - 1", "x^6+x^5-2*x+1", "x^3*(x^2+x+1)^2", [2]string{"", ""}, [2]string{"", ""}},
		{"non-monic denominator", "2*x+5", "3*x^2*(2*x-1)^2", [2]string{"", ""}, [2]string{"", ""}},
		{"numerator degree >= deg D", "x^5+1", "x^2*(x+1)", [2]string{"", ""}, [2]string{"", ""}},
		{"squarefree denominator", "x+3", "x^2+1", [2]string{"0", "1"}, [2]string{"x+3", "x^2+1"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			A := mustBuildPolyOverFieldForTest(t, tc.num, "x")
			D := mustBuildPolyOverFieldForTest(t, tc.den, "x")
			deriv := CreateBaseDiffOperator("x")
			checkHorowitz(t, A, D, deriv, tc.wantG, tc.wantH)
		})
	}
}

func TestHorowitzReduce_ParametricCoefficients_0y53q5(t *testing.T) {
	// K = Q(a): the old solver silently dropped every non-rational coefficient.
	for _, tc := range []struct{ num, den string }{
		{"1", "(x^2+a)^2"},
		{"x+a", "x^2*(x-a)^2"},
		{"a*x^3+1", "(x^2+a*x+1)^3"},
	} {
		A := mustBuildPolyOverFieldForTest(t, tc.num, "x")
		D := mustBuildPolyOverFieldForTest(t, tc.den, "x")
		deriv := CreateBaseDiffOperator("x")
		deriv.ConstantVars = map[string]bool{"a": true}
		checkHorowitz(t, A, D, deriv, [2]string{"", ""}, [2]string{"", ""})
	}
	// 1/(x^2+a)^2 = (x/(2a(x^2+a)))' + 1/(2a(x^2+a)).
	A := mustBuildPolyOverFieldForTest(t, "1", "x")
	D := mustBuildPolyOverFieldForTest(t, "(x^2+a)^2", "x")
	deriv := CreateBaseDiffOperator("x")
	deriv.ConstantVars = map[string]bool{"a": true}
	checkHorowitz(t, A, D, deriv, [2]string{"x", "2*a*x^2+2*a^2"}, [2]string{"1", "2*a*x^2+2*a^2"})
}

func checkHorowitz(t *testing.T, A, D *PolyOverField, deriv *DiffOperator, wantG, wantH [2]string) {
	t.Helper()
	B, dMinus, C, dStar, err := HorowitzReduce(A, D, deriv)
	if err != nil {
		t.Fatalf("HorowitzReduce(%s / %s): %v", A, D, err)
	}
	g := horowitzTestRF(t, B).Div(horowitzTestRF(t, dMinus)).Simplify()
	h := horowitzTestRF(t, C).Div(horowitzTestRF(t, dStar)).Simplify()
	f := horowitzTestRF(t, A).Div(horowitzTestRF(t, D)).Simplify()

	// Exact identity f = g' + h.
	if residual := f.Sub(deriv.DerivRationalFunc(g)).Sub(h).Simplify(); !residual.IsZero() {
		t.Fatalf("f − g' − h = %s ≠ 0 for f = %s (g = %s, h = %s)", residual, f, g, h)
	}
	// D⁻ = gcd(D, D'), D* = D/D⁻ squarefree, deg B < deg D⁻.
	if B.Degree() >= dMinus.Degree() && !(B.IsZero() && dMinus.Degree() == 0) {
		t.Fatalf("deg B = %d not below deg D⁻ = %d", B.Degree(), dMinus.Degree())
	}
	if !dStar.Mul(dMinus).Sub(normalizePolyOverFieldInput(D)).IsZero() {
		t.Fatalf("D*·D⁻ = %s ≠ D = %s", dStar.Mul(dMinus), D)
	}
	if dStar.Degree() > 0 {
		dd, _ := dStar.Differentiate()
		if gcd, err := PolyGCD(dStar, dd); err != nil || gcd.Degree() != 0 {
			t.Fatalf("D* = %s is not squarefree", dStar)
		}
	}
	if A.Degree() < D.Degree() && C.Degree() >= dStar.Degree() && !C.IsZero() {
		t.Fatalf("deg C = %d not below deg D* = %d for a proper integrand", C.Degree(), dStar.Degree())
	}
	if wantG[0] != "" {
		want := horowitzTestQuotient(t, wantG[0], wantG[1])
		if !g.Sub(want).Simplify().IsZero() {
			t.Fatalf("g = %s, want %s", g, want)
		}
	}
	if wantH[0] != "" {
		want := horowitzTestQuotient(t, wantH[0], wantH[1])
		if !h.Sub(want).Simplify().IsZero() {
			t.Fatalf("h = %s, want %s", h, want)
		}
	}
}

func TestSolveHorowitzSystem_InconsistentAndUnderdetermined_0y53q5(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	// u·x = 1 has no solution: the constant equation reads 0 = 1.
	if _, err := solveHorowitzSystem([]*PolyOverField{x}, one); err == nil || !strings.Contains(err.Error(), "inconsistent") {
		t.Fatalf("u·x = 1: err = %v, want inconsistency", err)
	}
	// u·x + v·(2x) = x does not determine u, v.
	twoX := x.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if _, err := solveHorowitzSystem([]*PolyOverField{x, twoX}, x); err == nil || !strings.Contains(err.Error(), "does not determine") {
		t.Fatalf("u·x + 2v·x = x: err = %v, want rank deficiency", err)
	}
	// u·x + v = 3x + 2 has the unique solution (3, 2).
	sol, err := solveHorowitzSystem([]*PolyOverField{x, one}, mustBuildPolyOverFieldForTest(t, "3*x+2", "x"))
	if err != nil {
		t.Fatal(err)
	}
	if r, ok := rationalFuncAsRat(sol[0]); !ok || r.Cmp(big.NewRat(3, 1)) != 0 {
		t.Fatalf("u = %s, want 3", sol[0])
	}
	if r, ok := rationalFuncAsRat(sol[1]); !ok || r.Cmp(big.NewRat(2, 1)) != 0 {
		t.Fatalf("v = %s, want 2", sol[1])
	}
}
