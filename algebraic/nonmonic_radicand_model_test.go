package algebraic

// Non-monic cubic radicands in the sqrt-cubic Weierstrass model.
//
// weierstrassSqrtCubicModel used to reject any radicand whose leading coefficient was not 1
// ("require monic"). That was a bookkeeping restriction, not a mathematical one: Trager's
// procedure (Ch. 6, §6.2) requires the defining polynomial to be monic in Y — which y^2 - M(x)
// always is — and says nothing about M's leading coefficient in x. The consequence was severe
// and silent: y^2 = 1 - x^3 is isomorphic to Y^2 = X^3 + 1 under X = -x, Y = -y, yet
// int x/((4-x^3)*sqrt(1-x^3)) dx — which has the closed form Rubi reports — came back
// "Non-elementary integral", a false mathematical claim rather than an honest decline.
//
// The normalisation is: for y^2 = a3*x^3 + a2*x^2 + a1*x + a0, multiply by a3^2 and set
// X = a3*x, Y = a3*y, giving the MONIC Y^2 = X^3 + a2*X^2 + (a1*a3)*X + a0*a3^2. Because the
// X^2 coefficient is unchanged (A = a2), the depressing shift is unchanged too; the only new
// obligation is that every curve->model coordinate map multiply BOTH coordinates by a3, which
// is what model.coordScale carries.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func TestWeierstrassSqrtCubicModel_NonMonicRadicand(t *testing.T) {
	one := big.NewRat(1, 1)
	negOne := big.NewRat(-1, 1)

	cases := []struct {
		name      string
		m         *polynomial.PolyMV
		wantShift *big.Rat
		wantB     *big.Rat
		wantScale *big.Rat
	}{
		{
			// The regression: y^2 = 1 - x^3. Under X = -x, Y = -y this is Y^2 = X^3 + 1.
			name:      "1 - x^3 (a3 = -1)",
			m:         polynomial.NewPolyConst(one).Add(xPow(negOne, 3)),
			wantShift: new(big.Rat),
			wantB:     big.NewRat(1, 1),
			wantScale: big.NewRat(-1, 1),
		},
		{
			// Monic control: scale must be exactly 1 so the model is untouched.
			name:      "x^3 + 1 (a3 = 1, monic)",
			m:         xPow(one, 3).Add(polynomial.NewPolyConst(one)),
			wantShift: new(big.Rat),
			wantB:     big.NewRat(1, 1),
			wantScale: big.NewRat(1, 1),
		},
		{
			// a3 = 8: Y^2 = X^3 + a0*a3^2 = X^3 + 64.
			name:      "8*x^3 + 1 (a3 = 8)",
			m:         xPow(big.NewRat(8, 1), 3).Add(polynomial.NewPolyConst(one)),
			wantShift: new(big.Rat),
			wantB:     big.NewRat(64, 1),
			wantScale: big.NewRat(8, 1),
		},
		{
			// Fractional leading coefficient: a3 = 1/2, C = a0*a3^2 = 1/4.
			name:      "(1/2)*x^3 + 1 (a3 = 1/2)",
			m:         xPow(big.NewRat(1, 2), 3).Add(polynomial.NewPolyConst(one)),
			wantShift: new(big.Rat),
			wantB:     big.NewRat(1, 4),
			wantScale: big.NewRat(1, 2),
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			shift, curveB, scale, ok := weierstrassSqrtCubicModel(tc.m, "x")
			if !ok {
				t.Fatalf("declined %s; a non-zero leading coefficient is always normalisable", tc.name)
			}
			if shift.Cmp(tc.wantShift) != 0 {
				t.Errorf("shift = %s, want %s", shift, tc.wantShift)
			}
			if curveB.Cmp(tc.wantB) != 0 {
				t.Errorf("curveB = %s, want %s", curveB, tc.wantB)
			}
			if scale.Cmp(tc.wantScale) != 0 {
				t.Errorf("scale = %s, want %s", scale, tc.wantScale)
			}
		})
	}
}

// TestWeierstrassSqrtCubicModel_StillRejectsUnrepresentable guards the OTHER precondition, which
// is genuinely mathematical and must survive: the model is the DEPRESSED curve Y^2 = X^3 + b, so
// a cubic whose depression leaves a linear term cannot be represented. Relaxing the monic check
// must not have relaxed this one — accepting such a curve would silently produce wrong answers
// rather than an honest decline.
func TestWeierstrassSqrtCubicModel_StillRejectsUnrepresentable(t *testing.T) {
	one := big.NewRat(1, 1)
	// y^2 = x^3 + x: depressed already (a2 = 0) but p = a1 = 1 != 0, so not of the form X^3 + b.
	m := xPow(one, 3).Add(xPow(one, 1))
	if _, _, _, ok := weierstrassSqrtCubicModel(m, "x"); ok {
		t.Fatal("accepted x^3 + x, which is not of the form Y^2 = X^3 + b (j-invariant != 0)")
	}
	// Same shape with a non-monic leading coefficient must also still decline.
	m2 := xPow(big.NewRat(3, 1), 3).Add(xPow(one, 1))
	if _, _, _, ok := weierstrassSqrtCubicModel(m2, "x"); ok {
		t.Fatal("accepted 3*x^3 + x after scaling; the depressed form still has a linear term")
	}
	// A zero leading coefficient is not a cubic at all.
	m3 := xPow(one, 2).Add(polynomial.NewPolyConst(one))
	if _, _, _, ok := weierstrassSqrtCubicModel(m3, "x"); ok {
		t.Fatal("accepted a quadratic as a cubic radicand")
	}
}

// TestModelCoordScale_DefaultsToOne pins the invariant every coordinate map relies on: the other
// model kinds never set coordScale, and must behave exactly as before.
func TestModelCoordScale_DefaultsToOne(t *testing.T) {
	var nilModel *genus1WeierstrassModel
	if got := nilModel.modelCoordScale(); got.Cmp(big.NewRat(1, 1)) != 0 {
		t.Errorf("nil model scale = %s, want 1", got)
	}
	empty := &genus1WeierstrassModel{kind: g1ModelDirect}
	if got := empty.modelCoordScale(); got.Cmp(big.NewRat(1, 1)) != 0 {
		t.Errorf("unset coordScale = %s, want 1", got)
	}
}
