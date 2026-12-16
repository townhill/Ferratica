package polynomial

import (
	"errors"
	"math/big"
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-6kmsn: phase 4's linear solve over a constant field with algebraic constants
// reduces every updated entry modulo the minimal polynomials and is metered
// (solveLinearSystemAugmentedWithFieldReduced). Neither changes an answer: under the meter's limit
// the solution is the plain elimination's (SolveLinearSystemAugmentedWithField), and over it the
// solve declines with errPolynomialCoefficientWorkBudget, never with "inconsistent", because a
// stopped heuristic decides nothing (Bronstein Ch.10, p.298).

// fieldSolveTestSystems are small augmented systems over Q(params)(alpha): a consistent one over
// Q(a)(i), a consistent one over Q(sqrt(2)) and the inconsistent zero-pivot system of
// TestSolveLinearSystemAugmentedWithField_AlgebraicConstantZeroPivot.
func fieldSolveTestSystems(t *testing.T) []struct {
	name  string
	aug   *RFMatrix
	field *DifferentialField
} {
	t.Helper()
	addConst := func(field *DifferentialField, v string, c int64) {
		minPoly := NewPolyOverFieldMonomial(v, rationalOne, 2).
			Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(c, 1))))
		if err := field.AddAlgebraicExtension(minPoly, v); err != nil {
			t.Fatalf("AddAlgebraicExtension(%s): %v", v, err)
		}
	}
	rf := func(num, den *PolyMV) *RationalFunc { return NewRationalFunc(num, den) }
	k := func(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }
	i, a, s := NewPolyVar("i"), NewPolyVar("a"), NewPolyVar("s")

	// Over Q(a)(i), i^2 = -1:  (1+i)*u + a*v = 1,  i*u - v = a.  Unique solution.
	fi := NewDifferentialField("x")
	addConst(fi, "i", 1)
	augI := NewRFMatrix(2, 3)
	augI.Set(0, 0, rf(k(1).Add(i), polyOne))
	augI.Set(0, 1, rf(a, polyOne))
	augI.Set(0, 2, rf(k(1), polyOne))
	augI.Set(1, 0, rf(i, polyOne))
	augI.Set(1, 1, rf(k(-1), polyOne))
	augI.Set(1, 2, rf(a, polyOne))

	// Over Q(s), s^2 = 2:  s*u + v = 3,  u - s*v = 0, with an unreduced s^2 entry in the first row.
	fs := NewDifferentialField("x")
	addConst(fs, "s", -2)
	augS := NewRFMatrix(2, 3)
	augS.Set(0, 0, rf(s, polyOne))
	augS.Set(0, 1, rf(s.Mul(s).Sub(k(1)), polyOne))
	augS.Set(0, 2, rf(k(3), polyOne))
	augS.Set(1, 0, rf(k(1), polyOne))
	augS.Set(1, 1, rf(s.Neg(), k(1)))
	augS.Set(1, 2, rationalZero)

	// Over Q(s): (s^2 - 2)*u = 1, a zero pivot in K, inconsistent.
	fz := NewDifferentialField("x")
	addConst(fz, "s", -2)
	augZ := NewRFMatrix(1, 2)
	augZ.Set(0, 0, rf(s.Mul(s).Sub(k(2)), polyOne))
	augZ.Set(0, 1, rf(k(1), polyOne))

	return []struct {
		name  string
		aug   *RFMatrix
		field *DifferentialField
	}{
		{"Q(a)(i) unique", augI, fi},
		{"Q(sqrt2) unreduced entry", augS, fs},
		{"Q(sqrt2) zero pivot inconsistent", augZ, fz},
	}
}

func TestFieldSolveReducedMatchesPlain(t *testing.T) {
	for _, tc := range fieldSolveTestSystems(t) {
		want, wantErr := SolveLinearSystemAugmentedWithField(tc.aug, tc.field)
		meter := newFieldWorkMeter(parallelRischFieldSolveWorkBudget)
		got, gotErr := solveLinearSystemAugmentedWithFieldReduced(tc.aug, tc.field, meter)
		if (wantErr == nil) != (gotErr == nil) {
			t.Fatalf("%s: plain err=%v, reduced err=%v", tc.name, wantErr, gotErr)
		}
		if wantErr != nil {
			if errors.Is(gotErr, errPolynomialCoefficientWorkBudget) || !strings.Contains(gotErr.Error(), "inconsistent") {
				t.Fatalf("%s: reduced solve reported %v, want the same inconsistency as the plain one (%v)", tc.name, gotErr, wantErr)
			}
			continue
		}
		if meter.tripped || meter.spentWork() <= 0 {
			t.Fatalf("%s: meter tripped=%v spent=%d, want an untripped meter that accounted the work", tc.name, meter.tripped, meter.spentWork())
		}
		if len(got) != len(want) {
			t.Fatalf("%s: %d unknowns reduced, %d plain", tc.name, len(got), len(want))
		}
		for j := range want {
			if !IsZeroInField(got[j].Sub(want[j]), tc.field) {
				t.Fatalf("%s: unknown %d is %v reduced, %v plain", tc.name, j, got[j], want[j])
			}
		}
		// The solution solves the system in K.
		n := tc.aug.Cols - 1
		for r := 0; r < tc.aug.Rows; r++ {
			sum := NewRationalZero()
			for j := 0; j < n; j++ {
				sum = sum.Add(tc.aug.Get(r, j).Mul(got[j]))
			}
			if !IsZeroInField(sum.Sub(tc.aug.Get(r, n)), tc.field) {
				t.Fatalf("%s: row %d is not satisfied", tc.name, r)
			}
		}
	}
}

// TestFieldSolveMeterOverrunIsDecline: an overrun is the budget error for every system, the
// inconsistent one included. A stopped elimination has not proved that a system has no solution.
func TestFieldSolveMeterOverrunIsDecline(t *testing.T) {
	for _, tc := range fieldSolveTestSystems(t) {
		meter := newFieldWorkMeter(1)
		sol, err := solveLinearSystemAugmentedWithFieldReduced(tc.aug, tc.field, meter)
		if sol != nil || !errors.Is(err, errPolynomialCoefficientWorkBudget) {
			t.Fatalf("%s: got sol=%v err=%v, want the coefficient-work budget error", tc.name, sol, err)
		}
		if strings.Contains(err.Error(), "inconsistent") {
			t.Fatalf("%s: an overrun was reported as inconsistency: %v", tc.name, err)
		}
	}
}

// phase4FieldForTest builds expr the way the parallel Risch pipeline receives it.
func phase4FieldForTest(t *testing.T, expr string, params []string) (*RationalFunc, *DifferentialField) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("Parse(%q): %v", expr, errs[0])
	}
	b := NewFieldBuilderWithParams("x", params)
	rf, err := b.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized(%q): %v", expr, err)
	}
	if !b.Field.HasAlgebraicConstants() {
		t.Fatalf("%q: expected the imaginary unit as an algebraic constant", expr)
	}
	return rf, b.Field
}

// TestParallelRischPhase4FieldSolveBounded is the RUBI 6.1 row x^3*(a+i*a*sinh(c+d*x))^(5/2) and its
// family. Built over Q(a, d)(i)(x)(t)(y), y^2 = a*(1 + i*(t^2 - 1)/(2t)), phase 4's 221 x 198 system
// for the row ran for minutes in the plain elimination, whose entries kept every power of i; it is
// not solvable in this presentation, so phase 4 must decline, and its work stays within the budget
// (plus at most the one step that overran it).
func TestParallelRischPhase4FieldSolveBounded(t *testing.T) {
	exprs := []string{
		"x^3*(a+i*a*sinh(c+d*x))^(5/2)",
		"x^2*(a+i*a*sinh(c+d*x))^(5/2)",
		"x*(a+i*a*sinh(c+d*x))^(5/2)",
		"x^3*(a+i*a*sinh(c+d*x))^(3/2)",
		"x^2*(a-i*a*sinh(c+d*x))^(3/2)",
		"x^3*sqrt(a+i*a*sinh(c+d*x))",
	}
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		exprs = exprs[:1]
	}
	for _, expr := range exprs {
		rf, field := phase4FieldForTest(t, expr, []string{"a", "c", "d"})
		meter := newFieldWorkMeter(parallelRischFieldSolveWorkBudget)
		if _, _, ok := tryParallelIntegratePhase4Metered(rf, field, meter); ok {
			t.Fatalf("%q: phase 4 solved the radical presentation; this test pins its decline", expr)
		}
		if meter.spentWork() <= 0 {
			t.Fatalf("%q: the field-path solve was not reached (spent 0)", expr)
		}
		if limit := 2 * parallelRischFieldSolveWorkBudget; meter.spentWork() > limit {
			t.Fatalf("%q: spent %d, beyond twice the budget %d", expr, meter.spentWork(), parallelRischFieldSolveWorkBudget)
		}
	}
}

// TestParallelRischPhase4FieldSolveStillSolves: the radical-free presentation of the same family,
// x^m*T^n with T = cosh(u/2) + i*sinh(u/2) (the image of the hyperbolic radical collapse), is solved
// by phase 4 well inside the budget, and phase 4's own exact check accepted the answer.
func TestParallelRischPhase4FieldSolveStillSolves(t *testing.T) {
	for _, expr := range []string{
		"x^3*(cosh((c+d*x)/2)+i*sinh((c+d*x)/2))^5",
		"x^2*(cosh((c+d*x)/2)+i*sinh((c+d*x)/2))^5",
		"x^3*(cosh((c+d*x)/2)-i*sinh((c+d*x)/2))^3",
	} {
		rf, field := phase4FieldForTest(t, expr, []string{"c", "d"})
		meter := newFieldWorkMeter(parallelRischFieldSolveWorkBudget)
		v, _, ok := tryParallelIntegratePhase4Metered(rf, field, meter)
		if !ok || v == nil {
			t.Fatalf("%q: phase 4 declined (meter tripped=%v spent=%d)", expr, meter.tripped, meter.spentWork())
		}
		if meter.tripped || meter.spentWork() <= 0 || meter.spentWork() > parallelRischFieldSolveWorkBudget/10 {
			t.Fatalf("%q: spent %d (tripped=%v), want well inside the budget %d", expr, meter.spentWork(), meter.tripped, parallelRischFieldSolveWorkBudget)
		}
	}
}
