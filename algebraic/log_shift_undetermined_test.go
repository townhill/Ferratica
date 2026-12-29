package algebraic

import (
	"errors"
	"fmt"
	"testing"

	"ferratica/polynomial"
)

// The poles do not determine m when eta passes the pole conditions of a logarithmic derivative; the
// shift search then answered "none" for solvable equations.
func TestLogShiftNeverDeniesAShift(t *testing.T) {
	for _, tc := range []struct {
		tower    coefficientTower
		exponent string
	}{
		{coefficientTower{"half-integral pole", [][3]string{{"u", "log", "x"}, {"s", "root", "2:u"}}}, "s"},
		{coefficientTower{"cube root", [][3]string{{"u", "log", "x"}, {"s", "root", "3:u"}}}, "s"},
		{coefficientTower{"irrational residue", [][3]string{{"s", "root", "2:2*x^2"}, {"u", "log", "x"}}}, "s*u/x"},
	} {
		for _, m := range []int{0, 1, 2, -3, 7} {
			t.Run(fmt.Sprintf("%s m=%d", tc.tower.name, m), func(t *testing.T) {
				fb := tc.tower.build(t)
				D := fb.Field.DerivOp
				e := coefficientElement(t, fb, tc.exponent)
				eta := D.DerivRationalFunc(e)
				alpha := eta.Mul(polynomial.NewRationalFuncFromInt(m)).Add(coefficientElement(t, fb, "1/x")).Simplify()
				got, _, found, ok := coefficientFamilySolver{}.LogShift(alpha, e, D, fb.Field)
				if ok && (!found || got != m) {
					t.Errorf("m = %d, found = %v; want %d", got, found, m)
				}
				if !ok && m != 7 {
					t.Error("declined")
				}
			})
		}
	}
}

// y = x*t^2*w solves Dy + f*y = g, two monomials above the undetermined shift.
func TestRischDEGeneralAboveUndeterminedShift(t *testing.T) {
	for _, n := range []int{1, 2, 6} {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			tower := coefficientTower{"tower", [][3]string{{"u", "log", "x"}, {"s", "root", "2:u"}, {"t", "exp", "s"}, {"w", "log", "t+1"}}}
			fb := tower.build(t)
			D := fb.Field.DerivOp
			f := D.DerivRationalFunc(coefficientElement(t, fb, "s")).Mul(polynomial.NewRationalFuncFromInt(n)).
				Add(coefficientElement(t, fb, "1/x")).Neg().Simplify()
			y := coefficientElement(t, fb, fmt.Sprintf("x*t^%d*w", n))
			g, err := polynomial.ReduceRationalFuncModuloField(D.DerivRationalFunc(y).Add(f.Mul(y)), fb.Field)
			if err != nil {
				t.Fatal(err)
			}
			res, err := polynomial.RischDEGeneral(f, g, D, fb.Field, fb.Field.GetTopVariable())
			if res != nil && res.Certificate != nil {
				t.Errorf("a solvable equation is refuted: %v", res.Certificate)
			}
			if n <= 2 && (err != nil || res == nil || !res.HasSolution) {
				t.Errorf("not solved: %v", err)
			}
		})
	}
}

// Every caller of SolveMixedRischEquation gets a decline, not a panic, when the coefficient arithmetic gives up.
func TestMixedRischGuardTurnsFieldFailureIntoDecline(t *testing.T) {
	out := guardMixedRisch(func() *MixedRischOutcome { panic(mxFieldFailure{errors.New("undetermined")}) })
	if out == nil || out.Declined == "" || out.Proof != nil || out.Solution != nil {
		t.Fatalf("got %+v, want a decline", out)
	}
}
