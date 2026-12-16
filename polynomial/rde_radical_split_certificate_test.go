package polynomial

import (
	"errors"
	"testing"
)

// radicalSplitField builds Q(x)(theta = exp(x))(y), y^n = radicand.
func radicalSplitField(t *testing.T, n int, radicand *RationalFunc) (*DifferentialField, *PolyOverField) {
	t.Helper()
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(x, "theta"); err != nil {
		t.Fatalf("adding theta: %v", err)
	}
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, n).Sub(NewPolyOverFieldConst(radicand))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("adding y: %v", err)
	}
	return field, minPoly
}

func radicalSplitElem(t *testing.T, r *RationalFunc, minPoly *PolyOverField) *PolyOverField {
	t.Helper()
	p, err := rationalFuncToAlgebraicElementPOF(r, "y", minPoly)
	if err != nil {
		t.Fatalf("reducing %v: %v", r, err)
	}
	return p
}

// TestRischDERadicalSplitSolvesConstructedEquations: for y^n = Z over Q(x)(exp x) and f free of y,
// every row is g = Dv + f*v for a chosen v in k0(y), so the equation has a solution; the split must
// return one, and it must satisfy the equation exactly in the field.
func TestRischDERadicalSplitSolvesConstructedEquations(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	th := NewRationalFunc(NewPolyVar("theta"), polyOne)
	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	two := NewRationalFuncFromInt(2)
	cases := []struct {
		name string
		n    int
		Z    *RationalFunc
		f    *RationalFunc
		v    *RationalFunc
	}{
		{"cube root, v = y", 3, x.Add(th), two.Mul(x), y},
		{"cube root, v = x + y^2", 3, x.Add(th), two.Mul(x), x.Add(y.Mul(y))},
		{"cube root, v = theta*y + y^2/x", 3, x.Add(th), rationalOne, th.Mul(y).Add(y.Mul(y).Div(x))},
		{"cube root, f = 0, v = 1 + x*y", 3, x.Mul(x).Add(th), NewRationalFuncFromInt(0), rationalOne.Add(x.Mul(y))},
		{"fourth root, v = y^3 + x", 4, x.Add(th), two.Mul(x), y.Mul(y).Mul(y).Add(x)},
		{"fifth root, v = y^2/(theta+1)", 5, th.Mul(th).Add(x), x, y.Mul(y).Div(th.Add(rationalOne))},
		// (x+theta)^3 is a cube: the basis is NOT certified, but componentwise solutions are still solutions.
		{"uncertified radicand, v = x*y", 3, x.Add(th).Mul(x.Add(th)).Mul(x.Add(th)), two.Mul(x), x.Mul(y)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			field, minPoly := radicalSplitField(t, tc.n, tc.Z)
			D := field.DerivOp
			g := D.DerivRationalFunc(tc.v).Add(tc.f.Mul(tc.v))
			res, handled, err := rischDERadicalSplit(NewPolyOverFieldConst(tc.f), radicalSplitElem(t, g, minPoly), minPoly, "y", D, field)
			if err != nil {
				t.Fatalf("split: %v", err)
			}
			if !handled {
				t.Fatal("the split declined a radical equation with f free of y")
			}
			if res == nil || !res.HasSolution || res.Y == nil {
				t.Fatalf("no solution reported for an equation built from v = %v", tc.v)
			}
			sol, err := polyOverFieldToRationalFuncMultivariate(res.Y)
			if err != nil {
				t.Fatal(err)
			}
			residual := D.DerivRationalFunc(sol).Add(tc.f.Mul(sol)).Sub(g).Simplify()
			if !residual.IsZero() && !IsZeroInField(residual, field) {
				t.Fatalf("solution %v leaves residual %v", sol, residual)
			}
			// The public entry point takes the same route.
			pub, err := RischDEAlgebraic(NewPolyOverFieldConst(tc.f), radicalSplitElem(t, g, minPoly), minPoly, "y", D, field)
			if err != nil || pub == nil || !pub.HasSolution {
				t.Fatalf("RischDEAlgebraic: res=%+v err=%v", pub, err)
			}
		})
	}
}

// TestRischDERadicalSplitCertifiedNegatives: equations with no solution in k0(y), each proved by one
// component over k0 = Q(x)(exp x). N8 and B5eq of PART3_INVESTIGATION.md §8 are the first two; before
// the split they were uncertified negatives of the bounded general solver.
func TestRischDERadicalSplitCertifiedNegatives(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	th := NewRationalFunc(NewPolyVar("theta"), polyOne)
	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	two := NewRationalFuncFromInt(2)
	cases := []struct {
		name string
		n    int
		Z    *RationalFunc
		f, g *RationalFunc
	}{
		{"N8: y^3 = x+theta, f = 2x, g = 1/(theta+1)", 3, x.Add(th), two.Mul(x), rationalOne.Div(th.Add(rationalOne))},
		{"B5eq: y^3 = x+theta, f = 2x, g = y", 3, x.Add(th), two.Mul(x), y},
		{"y^3 = x+theta, f = 2x, g = 1 + y^2", 3, x.Add(th), two.Mul(x), rationalOne.Add(y.Mul(y))},
		{"y^4 = x+theta, f = 2x, g = y^3", 4, x.Add(th), two.Mul(x), y.Mul(y).Mul(y)},
		{"y^6 = theta^2*(theta+x)^3, f = 2x, g = 1", 6, th.Mul(th).Mul(th.Add(x)).Mul(th.Add(x)).Mul(th.Add(x)), two.Mul(x), rationalOne},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			field, minPoly := radicalSplitField(t, tc.n, tc.Z)
			D := field.DerivOp
			res, err := RischDEAlgebraic(NewPolyOverFieldConst(tc.f), radicalSplitElem(t, tc.g, minPoly), minPoly, "y", D, field)
			if err != nil {
				t.Fatalf("RischDEAlgebraic: %v", err)
			}
			if res == nil || res.HasSolution {
				t.Fatalf("want a negative, got %+v", res)
			}
			if res.Certificate == nil || res.Certificate.Inner == nil {
				t.Fatalf("the negative carries no certificate chain: %v", res.Certificate)
			}
			if res.Certificate.Step != radicalSplitNoSolutionStep {
				t.Fatalf("certificate step = %q", res.Certificate.Step)
			}
			// RischDEGeneral reports it as a decided negative, not as undecided.
			fRF, gRF := tc.f, tc.g
			gen, err := RischDEGeneral(fRF, gRF, D, field, "y")
			if err != nil {
				t.Fatalf("RischDEGeneral: %v", err)
			}
			if gen == nil || gen.HasSolution || gen.Certificate == nil {
				t.Fatalf("RischDEGeneral: want a certified negative, got %+v", gen)
			}
		})
	}
}

// TestRischDERadicalSplitUncertifiedBasisStaysUndecided: when X^n - Z is not proved irreducible, a
// component negative is NOT a proof (the powers of y need not be independent). The split returns
// the negative without a certificate and RischDEGeneral reports it undecided.
func TestRischDERadicalSplitUncertifiedBasisStaysUndecided(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	th := NewRationalFunc(NewPolyVar("theta"), polyOne)
	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	two := NewRationalFuncFromInt(2)
	cube := x.Add(th).Mul(x.Add(th)).Mul(x.Add(th))
	cases := []struct {
		name string
		n    int
		Z    *RationalFunc
	}{
		{"perfect cube radicand", 3, cube},
		{"sixth root of a cube: 2 not excluded", 6, cube},
		{"fourth root of a square", 4, x.Add(th).Mul(x.Add(th))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			field, minPoly := radicalSplitField(t, tc.n, tc.Z)
			D := field.DerivOp
			if radicalBasisCertified(field, D, minPoly, "y") {
				t.Fatal("certified a basis for a radicand that is a perfect power")
			}
			res, handled, err := rischDERadicalSplit(NewPolyOverFieldConst(two.Mul(x)), radicalSplitElem(t, y, minPoly), minPoly, "y", D, field)
			if err != nil || !handled {
				return // a decline or an undecided component decides nothing
			}
			if res != nil && !res.HasSolution && res.Certificate != nil {
				t.Fatalf("certified a negative over an uncertified basis: %v", res.Certificate)
			}
			if _, err := RischDEGeneral(two.Mul(x), y, D, field, "y"); err == nil || !errors.Is(err, ErrRischDEUndecided) {
				if res != nil && !res.HasSolution {
					t.Fatalf("RischDEGeneral did not report the uncertified negative as undecided: err=%v", err)
				}
			}
		})
	}
}

// TestRadicandOrdersExcludePowers: the valuation test behind Capelli's hypothesis.
func TestRadicandOrdersExcludePowers(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	th := NewRationalFunc(NewPolyVar("theta"), polyOne)
	lin := th.Add(x)
	cases := []struct {
		name string
		Z    *RationalFunc
		n    int
		want bool
	}{
		{"theta+x, n=3", lin, 3, true},
		{"theta+x, n=12", lin, 12, true},
		{"(theta+x)^2, n=3", lin.Mul(lin), 3, true},
		{"(theta+x)^2, n=4", lin.Mul(lin), 4, false},
		{"(theta+x)^3, n=3", lin.Mul(lin).Mul(lin), 3, false},
		{"(theta+x)^3, n=6", lin.Mul(lin).Mul(lin), 6, false},
		{"theta^2*(theta+x)^3, n=6", th.Mul(th).Mul(lin).Mul(lin).Mul(lin), 6, true},
		{"1/(theta+x), n=5", rationalOne.Div(lin), 5, true},
		{"(theta+x)/theta^4, n=3: pole of order 4, zero of order 1", lin.Div(th.Mul(th).Mul(th).Mul(th)), 3, true},
		{"x^3 (free of theta), n=3", x.Mul(x).Mul(x), 3, false},
		{"x (free of theta), n=3: not seen by a valuation in theta", x, 3, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := radicandOrdersExcludePowers(tc.Z.Simplify(), "theta", tc.n); got != tc.want {
				t.Fatalf("got %v, want %v", got, tc.want)
			}
		})
	}
}
