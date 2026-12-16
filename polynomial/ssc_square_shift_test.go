package polynomial

import (
	"errors"
	"testing"
)

// Tests for Singer-Saunders-Caviness Proposition 6.2 and the exact square roots it rests on.
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_16.png and _Page_17.png = journal
// pp. 981-982 for Lemma 6.1 and Proposition 6.2, _Page_18.png = p. 983 for the call site.

func sscOneShift(t *testing.T, P *RationalFunc, vars []string) SquareShift {
	t.Helper()
	shifts, err := SquareShifts(P, vars)
	if err != nil {
		t.Fatalf("SquareShifts(%s): %v", P.String(), err)
	}
	if len(shifts) != 1 {
		t.Fatalf("SquareShifts(%s) returned %d shifts, want 1", P.String(), len(shifts))
	}
	return shifts[0]
}

// The section 7 call site, worked on Example 7.1 (p. 983).
//
// E = C(x, exp x, exp(-exp(2x)+x)) with u_11 = x and u_21 = -exp(2x) + x. Taking the top-rank
// exponent n_2 = -1 gives
//
//	P = -u_21 = exp(2x) - x = t1^2 - x,
//
// an element of E_1 but not of E_0. Proposition 6.2 with K = E_0 = C(x) must return alpha = x,
// whereupon u = Q = exp(x) -- exactly the witness the paper exhibits, and the u of
//
//	int exp(-exp(2x)+x) dx = (sqrt(pi)/2) erf(exp(x)).
func TestSquareShiftsExample71(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	t1 := tower.Levels[0][0].Var

	P := sscBuildOver(t, builder, "exp(2*x) - x")
	shift := sscOneShift(t, P, []string{t1})

	// alpha must be x, an element of E_0 = C(x).
	x := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
	if !shift.Alpha.Sub(x).Simplify().IsZero() {
		t.Fatalf("alpha = %s, want x", shift.Alpha.String())
	}
	// Q must be exp(x) = t1, up to sign.
	expX := NewRationalFunc(NewPolyVar(t1), polyOne).Simplify()
	negExpX := rationalZero.Sub(expX).Simplify()
	if !shift.Root.Sub(expX).Simplify().IsZero() && !shift.Root.Sub(negExpX).Simplify().IsZero() {
		t.Fatalf("Q = %s, want +/- %s", shift.Root.String(), t1)
	}
	// And the defining identity holds.
	if !shift.Root.Mul(shift.Root).Sub(P).Sub(shift.Alpha).Simplify().IsZero() {
		t.Fatalf("Q^2 - P - alpha != 0 for Q = %s, alpha = %s", shift.Root.String(), shift.Alpha.String())
	}
}

// Polynomial shifts over a level-1 generator, covering the general family: shifts by field
// elements of every shape, non-unit leading coefficients, and higher degrees.
func TestSquareShiftsPolynomialFamily(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	t1 := tower.Levels[0][0].Var

	cases := []struct {
		src       string
		wantAlpha string
		wantRoot  string
	}{
		{"exp(2*x)", "0", "t1"},
		{"exp(2*x) - x", "x", "t1"},
		{"exp(2*x) + x^3 + 1", "-x^3 - 1", "t1"},
		{"exp(2*x) + exp(x)", "1/4", "t1 + 1/2"},
		{"4*exp(2*x)", "0", "2*t1"},
		{"exp(4*x)", "0", "t1^2"},
		{"exp(4*x) + 2*exp(2*x)*x + x^2", "0", "t1^2 + x"},
		{"9*exp(2*x) + 6*exp(x)*x + x^2", "0", "3*t1 + x"},
	}
	for _, tc := range cases {
		t.Run(tc.src, func(t *testing.T) {
			P := sscBuildOver(t, builder, tc.src)
			shift := sscOneShift(t, P, []string{t1})

			// The identity is the real assertion; the printed forms are a readability check.
			if !shift.Root.Mul(shift.Root).Sub(P).Sub(shift.Alpha).Simplify().IsZero() {
				t.Fatalf("Q^2 - P - alpha != 0: Q = %s, alpha = %s",
					shift.Root.String(), shift.Alpha.String())
			}
			if got := shift.Alpha.String(); got != tc.wantAlpha {
				t.Fatalf("alpha = %s, want %s", got, tc.wantAlpha)
			}
			if got := shift.Root.String(); got != tc.wantRoot {
				t.Fatalf("Q = %s, want %s", got, tc.wantRoot)
			}
		})
	}
}

// Elements that admit no shift at all. A square has even degree in the search variables, and a
// leading monomial with an odd exponent rules it out immediately.
func TestSquareShiftsNoSolution(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	t1 := tower.Levels[0][0].Var

	for _, src := range []string{
		"exp(x)",                    // t1: odd degree
		"exp(3*x)",                  // t1^3: odd degree
		"exp(2*x) + exp(x)*x^2 + 1", // t1^2 + x^2 t1 + 1: would need alpha = x^4/4 - 1, see below
	} {
		t.Run(src, func(t *testing.T) {
			P := sscBuildOver(t, builder, src)
			shifts, err := SquareShifts(P, []string{t1})
			if err != nil {
				t.Fatalf("SquareShifts: %v", err)
			}
			if src == "exp(2*x) + exp(x)*x^2 + 1" {
				// This one DOES have a shift: (t1 + x^2/2)^2 = t1^2 + x^2 t1 + x^4/4, so
				// alpha = x^4/4 - 1. Assert that rather than "no solution", because a shift by a
				// non-constant element of K is exactly what section 7 needs.
				if len(shifts) != 1 {
					t.Fatalf("expected one shift, got %d", len(shifts))
				}
				if !shifts[0].Root.Mul(shifts[0].Root).Sub(P).Sub(shifts[0].Alpha).Simplify().IsZero() {
					t.Fatal("Q^2 - P - alpha != 0")
				}
				return
			}
			if len(shifts) != 0 {
				t.Fatalf("expected no shift, got alpha = %s", shifts[0].Alpha.String())
			}
		})
	}
}

// Proposition 6.2 requires P not in K. An element of K must be refused, not silently answered.
func TestSquareShiftsRejectsElementOfK(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	t1 := tower.Levels[0][0].Var

	for _, src := range []string{"x^2 + 1", "1/x", "0"} {
		t.Run(src, func(t *testing.T) {
			P := sscBuildOver(t, builder, src)
			if _, err := SquareShifts(P, []string{t1}); err == nil {
				t.Fatalf("expected a refusal for %q, which lies in K", src)
			}
		})
	}
}

// The rational case must be refused with the typed error, NOT answered with the single shift the
// polynomial argument would give. The counterexample in the file header is the reason:
//
//	P = (x^2+1)^2/x^2 - a  has  P + a = ((x^2+1)/x)^2  AND  P + (a-4) = ((x^2-1)/x)^2,
//
// because (x^2+1)^2 - 4x^2 = (x^2-1)^2. This test verifies BOTH identities so the refusal is
// justified by an exhibited second solution rather than by caution alone.
func TestSquareShiftsRefusesRationalCaseWhereAlphaIsNotUnique(t *testing.T) {
	builder, _ := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")

	// Both shifts are genuine, checked symbolically.
	P := sscBuildOver(t, builder, "(x^2+1)^2/x^2")
	q1 := sscBuildOver(t, builder, "(x^2+1)/x")
	q2 := sscBuildOver(t, builder, "(x^2-1)/x")
	four := sscBuildOver(t, builder, "4")

	if !q1.Mul(q1).Sub(P).Simplify().IsZero() {
		t.Fatalf("((x^2+1)/x)^2 != P; the counterexample is wrong")
	}
	if !q2.Mul(q2).Sub(P.Sub(four)).Simplify().IsZero() {
		t.Fatalf("((x^2-1)/x)^2 != P - 4; the counterexample is wrong")
	}

	// Therefore P admits at least two shifts, and the search must refuse rather than return one.
	_, err := SquareShifts(P, []string{"x"})
	if err == nil {
		t.Fatal("expected a refusal for the rational case")
	}
	var typed *ErrSquareShiftRationalCase
	if !errors.As(err, &typed) {
		t.Fatalf("expected *ErrSquareShiftRationalCase, got %T: %v", err, err)
	}
	if len(typed.Vars) != 1 || typed.Vars[0] != "x" {
		t.Fatalf("error should name the offending variable x, got %v", typed.Vars)
	}
}

// A missing square root of a coefficient is an INCOMPLETENESS, not a negative answer. Reporting
// it as "no shift" would let the decision procedure claim erf-non-elementary on a case it never
// decided, so it must surface as a typed error.
func TestSquareShiftsSurfacesMissingAlgebraicConstant(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	t1 := tower.Levels[0][0].Var

	for _, src := range []string{"2*exp(2*x)", "3*exp(2*x)", "-exp(2*x)"} {
		t.Run(src, func(t *testing.T) {
			P := sscBuildOver(t, builder, src)
			_, err := SquareShifts(P, []string{t1})
			if err == nil {
				t.Fatalf("expected an incompleteness error for %q", src)
			}
			var typed *ErrNeedsAlgebraicConstant
			if !errors.As(err, &typed) {
				t.Fatalf("expected *ErrNeedsAlgebraicConstant, got %T: %v", err, err)
			}
		})
	}
}

func TestSquareShiftsArgumentErrors(t *testing.T) {
	if _, err := SquareShifts(nil, []string{"t"}); err == nil {
		t.Fatal("expected an error for a nil element")
	}
	if _, err := SquareShifts(NewRationalOne(), nil); err == nil {
		t.Fatal("expected an error when no search variables are given")
	}
}

// The exact square root underneath, pinned on its own. The graded-lex order matters: an order
// whose tiebreak is not multiplicative reports (exp(x) + x)^2 as "not a square".
func TestSqrtRationalFuncExact(t *testing.T) {
	builder, _ := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")

	squares := []struct{ src, root string }{
		{"x^2", "x"},
		{"x^2+2*x+1", "x + 1"},
		{"(x^2+1)^2", "x^2 + 1"},
		{"4*x^4", "2*x^2"},
		{"exp(x)^2", "t1"},
		{"exp(x)^4", "t1^2"},
		{"(exp(x)+x)^2", "t1 + x"},
		{"exp(x)^2*x^2", "x*t1"},
		{"1/x^2", "1 / x"},
	}
	for _, tc := range squares {
		t.Run("square/"+tc.src, func(t *testing.T) {
			c := sscBuildOver(t, builder, tc.src)
			root, outcome := sqrtRationalFuncExact(c)
			if outcome != sscSqrtOK {
				t.Fatalf("sqrt(%s) reported %v, want ok", tc.src, outcome)
			}
			if !root.Mul(root).Sub(c).Simplify().IsZero() {
				t.Fatalf("sqrt(%s) = %s does not square back", tc.src, root.String())
			}
			if got := root.String(); got != tc.root {
				t.Fatalf("sqrt(%s) = %s, want %s", tc.src, got, tc.root)
			}
		})
	}

	nonSquares := []string{"x", "x^2+1", "exp(x)^3", "exp(x)+1"}
	for _, src := range nonSquares {
		t.Run("nonsquare/"+src, func(t *testing.T) {
			c := sscBuildOver(t, builder, src)
			if _, outcome := sqrtRationalFuncExact(c); outcome != sscSqrtNotASquare {
				t.Fatalf("sqrt(%s) reported %v, want not-a-square", src, outcome)
			}
		})
	}

	needsAlgebraic := []string{"2*x^2", "-x^2", "3*exp(x)^2"}
	for _, src := range needsAlgebraic {
		t.Run("algebraic/"+src, func(t *testing.T) {
			c := sscBuildOver(t, builder, src)
			if _, outcome := sqrtRationalFuncExact(c); outcome != sscSqrtNeedsAlgebraicConstant {
				t.Fatalf("sqrt(%s) reported %v, want needs-algebraic-constant", src, outcome)
			}
		})
	}
}

// The graded-lex order must be multiplicative, or LT(Q^2) = LT(Q)^2 fails and the square-root
// iteration misjudges. This pins the exact regression that comparing packed key strings caused.
func TestSortedMonomialKeysIsMultiplicative(t *testing.T) {
	// x^2 versus t1*x: whichever is larger must stay larger after multiplying both by t1.
	xSq := encodeMonomial(map[string]int{"x": 2})
	t1x := encodeMonomial(map[string]int{"t1": 1, "x": 1})
	order := sortedMonomialKeysByDegree([]string{xSq, t1x}, nil)
	larger := order[0]

	xSqT1 := multiplyMonomialKeys(xSq, encodeMonomial(map[string]int{"t1": 1}))
	t1xT1 := multiplyMonomialKeys(t1x, encodeMonomial(map[string]int{"t1": 1}))
	order2 := sortedMonomialKeysByDegree([]string{xSqT1, t1xT1}, nil)

	wantLargerAfter := xSqT1
	if larger == t1x {
		wantLargerAfter = t1xT1
	}
	if order2[0] != wantLargerAfter {
		t.Fatalf("order is not multiplicative: %q was larger, but after multiplying by t1 the "+
			"larger became %q instead of %q", larger, order2[0], wantLargerAfter)
	}
}

func TestSqrtPolyMVExact(t *testing.T) {
	x := NewPolyVar("x")
	xSq := x.Mul(x)
	root, ok, err := SqrtPolyMVExact(xSq)
	if err != nil || !ok {
		t.Fatalf("SqrtPolyMVExact(x^2) = (_, %v, %v), want ok", ok, err)
	}
	if !root.Sub(x).IsZero() {
		t.Fatalf("SqrtPolyMVExact(x^2) = %s, want x", root.String())
	}
	if r, ok, err := SqrtPolyMVExact(polyZero); err != nil || !ok || !r.IsZero() {
		t.Fatalf("SqrtPolyMVExact(0) = (%v, %v, %v), want (0, true, nil)", r, ok, err)
	}
	if _, ok, err := SqrtPolyMVExact(x); err != nil || ok {
		t.Fatalf("SqrtPolyMVExact(x) = (_, %v, %v), want not-a-square", ok, err)
	}
}

func TestMonomialKeyHelpers(t *testing.T) {
	a := encodeMonomial(map[string]int{"t": 4, "x": 2})
	half, even := halveMonomialKey(a)
	if !even {
		t.Fatal("t^4 x^2 has all-even exponents")
	}
	if got := decodeMonomialKey(half); got["t"] != 2 || got["x"] != 1 {
		t.Fatalf("half of t^4 x^2 = %v, want t^2 x", got)
	}
	if _, even := halveMonomialKey(encodeMonomial(map[string]int{"t": 3})); even {
		t.Fatal("t^3 must not be reported as a square monomial")
	}

	// Divisibility must be checked, not assumed: t^2 does not divide x^2.
	if _, ok := divideMonomialKeys(encodeMonomial(map[string]int{"x": 2}),
		encodeMonomial(map[string]int{"t": 2})); ok {
		t.Fatal("t^2 must not divide x^2")
	}
	q, ok := divideMonomialKeys(a, encodeMonomial(map[string]int{"t": 2}))
	if !ok {
		t.Fatal("t^2 divides t^4 x^2")
	}
	if got := decodeMonomialKey(q); got["t"] != 2 || got["x"] != 2 {
		t.Fatalf("t^4 x^2 / t^2 = %v, want t^2 x^2", got)
	}

	if got := monomialKeyTotalDegree(a); got != 6 {
		t.Fatalf("total degree of t^4 x^2 = %d, want 6", got)
	}
	if got := monomialKeyDegreeIn(a, map[string]bool{"t": true}); got != 4 {
		t.Fatalf("t-degree of t^4 x^2 = %d, want 4", got)
	}
	in, out := splitMonomialKey(a, map[string]bool{"t": true})
	if got := decodeMonomialKey(in); got["t"] != 4 || len(got) != 1 {
		t.Fatalf("t-part of t^4 x^2 = %v, want t^4", got)
	}
	if got := decodeMonomialKey(out); got["x"] != 2 || len(got) != 1 {
		t.Fatalf("non-t part of t^4 x^2 = %v, want x^2", got)
	}
}
