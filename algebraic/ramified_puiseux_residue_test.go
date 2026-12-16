package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-syp3: higher-order residues on RAMIFIED branches with InitialExp != 0.
//
// 4mwq covered v_P(f) < -e only for CONSTANT branches: higherOrderPuiseuxResidue required
// InitialExp == 0, because evaluatePuiseux returned a bare slice whose index meant the absolute
// exponent for a regular branch but a MinExp-relative offset otherwise, and reading a fixed index
// out of an offset slice silently returns the wrong coefficient. The expansion now carries its
// base (puiseuxExpansion), so the guard is gone and this file is the coverage for what it blocked.
//
// THE CURVE. y^2 = x, at x = 0. This is the simplest genuinely ramified place: e = 2, a single
// place above x = 0, local uniformizer t with x = t^2 and y = t, so InitialExp = 1/2 -- exactly
// the shape 4mwq declined.
//
// THE IDENTITY, as in 4mwq: res_P(f dx) = e * [t^(-e)] f = 2 * [t^-2] f.
//
// TWO INDEPENDENT ORACLES are used below.
//
//  1. Hand expansion. Writing f = (P(x) + Q(x) y) / x^k and substituting x = t^2, y = t, the
//     P-part contributes only EVEN powers of t and the Q-part only ODD ones. So [t^-2] f comes
//     entirely from P, and equals the coefficient of x^-1 in P(x)/x^k.
//
//  2. The trace identity, which does not use the Puiseux machinery at all:
//
//     sum_{P | a} res_P(f dx) = res_{x=a} ( Tr_{K/k(x)}(f) dx )
//
//     Here Tr(P/x^k + (Q/x^k) y) = 2P/x^k because Tr(y) = 0, and x = 0 has a single place, so
//
//     res_P(f dx) = 2 * [x^-1] (P(x)/x^k) = 2 * (coefficient of x^(k-1) in P).
//
//     That is a closed form in the INPUT coefficients, so the expected value below is computed
//     from P directly rather than restating the implementation's own expansion.
//
// ramifiedResidueCurve builds y^2 = x (wantNegExp false, InitialExp = +1/2) or x*y^2 = 1
// (wantNegExp true, InitialExp = -1/2). Both are ramified of degree 2 over x = 0 with a single
// place, and both were declined by the old InitialExp == 0 guard; the second additionally has a
// branch whose own expansion carries a negative exponent (y = x^(-1/2)).
func ramifiedResidueCurve(t *testing.T, wantNegExp bool) (*AlgebraicExtension, *PuiseuxPlace) {
	t.Helper()
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	var minPoly *polynomial.PolyOverField
	if wantNegExp {
		// x*y^2 - 1 = 0, i.e. y = x^(-1/2): the branch itself has a pole at x = 0.
		minPoly = polynomial.NewPolyOverFieldMonomial("y",
			polynomial.NewRationalFunc(x.ToPolyMV(), one), 2)
		minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalConst(big.NewRat(-1, 1))))
	} else {
		// y^2 - x = 0, i.e. y = x^(1/2).
		minPoly = polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
		minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(x.Neg().ToPolyMV(), one)))
	}
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil || places == nil {
		t.Fatalf("places above x=0: %v", err)
	}
	if len(places.Places) != 1 {
		t.Fatalf("ramified at x=0: expected a single place, got %d", len(places.Places))
	}
	p := places.Places[0]
	if p.Ramification != 2 {
		t.Fatalf("expected ramification e=2 at x=0, got %d", p.Ramification)
	}
	// Non-vacuity: this must be the shape 4mwq declined, or the test proves nothing new.
	if p.PuiseuxBranch == nil || p.PuiseuxBranch.InitialExp == nil ||
		p.PuiseuxBranch.InitialExp.Sign() == 0 {
		t.Fatalf("expected a branch with InitialExp != 0 (the syp3 case), got %v",
			p.PuiseuxBranch.InitialExp)
	}
	if wantNegExp != (p.PuiseuxBranch.InitialExp.Sign() < 0) {
		t.Fatalf("wanted negative InitialExp = %v, got %v", wantNegExp, p.PuiseuxBranch.InitialExp)
	}
	return ext, p
}

// buildXPoly builds sum_i cs[i] * x^i.
func buildXPoly(cs []*big.Rat) *polynomial.PolyMV {
	p := polynomial.NewPolyZero()
	pow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for _, c := range cs {
		if c != nil && c.Sign() != 0 {
			p = p.Add(polynomial.NewPolyConst(c).Mul(pow))
		}
		pow = pow.Mul(polynomial.NewPolyVar("x"))
	}
	return p
}

func TestRamifiedHigherOrderPuiseuxResidue(t *testing.T) {
	for _, curve := range []struct {
		name       string
		wantNegExp bool
	}{
		{"y^2=x (InitialExp=+1/2)", false},
		{"x*y^2=1 (InitialExp=-1/2)", true},
	} {
		t.Run(curve.name, func(t *testing.T) {
			runRamifiedResidueCases(t, curve.wantNegExp)
		})
	}
}

// runRamifiedResidueCases checks the same integrands on whichever ramified curve is selected.
// The residue is the SAME on both curves -- res = 2*[x^(k-1)]P by the trace identity, which does
// not depend on the branch -- while the valuations differ, because y has a zero of order 1 in t
// on y^2=x and a pole of order 1 on x*y^2=1. Sharing the table makes that contrast explicit.
func runRamifiedResidueCases(t *testing.T, wantNegExp bool) {
	t.Helper()
	ext, place := ramifiedResidueCurve(t, wantNegExp)

	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }

	// f = (P(x) + Q(x)*y) / x^k
	mk := func(pc, qc []*big.Rat, k int) *AlgebraicFunction {
		xk := polynomial.NewPolyConst(big.NewRat(1, 1))
		for i := 0; i < k; i++ {
			xk = xk.Mul(polynomial.NewPolyVar("x"))
		}
		rep := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(buildXPoly(pc), xk))
		if len(qc) > 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y",
				polynomial.NewRationalFunc(buildXPoly(qc), xk), 1))
		}
		return NewAlgebraicFunction(rep, ext)
	}

	cases := []struct {
		name       string
		pc, qc     []*big.Rat // coefficients of P and Q, lowest degree first
		k          int
		wantVal    int    // hand-computed v_P(f) on y^2=x, in units of t
		wantValNeg int    // hand-computed v_P(f) on x*y^2=1
		wantRes    string // hand-computed residue (identical on both curves)
	}{
		// f = (x + y)/x^2 = 1/x + y/x^2 -> t^-2 + t^-3. v = -3 < -2.
		// [t^-2] = 1, so res = 2. Trace oracle: 2 * [x^1](x) = 2.
		{"(x+y)/x^2", []*big.Rat{r(0, 1), r(1, 1)}, []*big.Rat{r(1, 1)}, 2, -3, -5, "2"},

		// f = y/x^2 -> t^-3 only. No even-power term, so res = 0 even though v = -3 < -2.
		// This is the case that separates "deep pole" from "nonzero residue".
		{"y/x^2", nil, []*big.Rat{r(1, 1)}, 2, -3, -5, "0"},

		// f = (1+x)/x^2 = 1/x^2 + 1/x -> t^-4 + t^-2. v = -4. res = 2*[x^1](1+x) = 2.
		// Purely rational in x: exercises a deep pole with no y-part at all.
		{"(1+x)/x^2", []*big.Rat{r(1, 1), r(1, 1)}, nil, 2, -4, -4, "2"},

		// f = (1 + x/2)/x^2 -> t^-4 + (1/2)t^-2. res = 2*(1/2) = 1. Non-integer coefficient.
		{"(1+x/2)/x^2", []*big.Rat{r(1, 1), r(1, 2)}, nil, 2, -4, -4, "1"},

		// f = 1/x^3 -> t^-6. res = 2*[x^2](1) = 0.
		{"1/x^3", []*big.Rat{r(1, 1)}, nil, 3, -6, -6, "0"},

		// f = (x^2 + y)/x^3 = 1/x + y/x^3 -> t^-2 + t^-5. v = -5, deeper than the 4mwq cases.
		// res = 2*[x^2](x^2) = 2.
		{"(x^2+y)/x^3", []*big.Rat{r(0, 1), r(0, 1), r(1, 1)}, []*big.Rat{r(1, 1)}, 3, -5, -7, "2"},

		// f = (3x^2 - x)/x^3 = 3/x - 1/x^2 -> 3t^-2 - t^-4. res = 2*3 = 6.
		{"(3x^2-x)/x^3", []*big.Rat{r(0, 1), r(-1, 1), r(3, 1)}, nil, 3, -4, -4, "6"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f := mk(tc.pc, tc.qc, tc.k)

			wantVal := tc.wantVal
			if wantNegExp {
				wantVal = tc.wantValNeg
			}
			val, err := place.PuiseuxValuation(f)
			if err != nil {
				t.Fatalf("valuation: %v", err)
			}
			if val != wantVal {
				t.Fatalf("v_P(f) = %d, want %d (hand expansion)", val, wantVal)
			}
			if val >= -place.Ramification {
				t.Fatalf("v=%d does not exceed e=%d, so this case does not exercise the "+
					"higher-order path", val, place.Ramification)
			}

			res, err := computePuiseuxResidue(f, place, nil)
			if err != nil {
				t.Fatalf("ramified higher-order residue must now be computed, got: %v", err)
			}
			got, ok := ratFromConstRationalFunc(res)
			if !ok {
				t.Fatalf("residue %v is not a rational constant", res)
			}

			want := new(big.Rat)
			if _, ok := want.SetString(tc.wantRes); !ok {
				t.Fatalf("bad expected value %q", tc.wantRes)
			}
			if got.Cmp(want) != 0 {
				t.Fatalf("residue = %v, want %v (hand expansion)", got, want)
			}

			// Independent oracle: res = 2 * (coefficient of x^(k-1) in P), from the trace
			// identity. Computed from the INPUT coefficients, not from the series machinery.
			traceWant := new(big.Rat)
			if idx := tc.k - 1; idx >= 0 && idx < len(tc.pc) && tc.pc[idx] != nil {
				traceWant.Mul(tc.pc[idx], big.NewRat(2, 1))
			}
			if got.Cmp(traceWant) != 0 {
				t.Fatalf("residue = %v contradicts the trace identity "+
					"sum_{P|0} res = res_{x=0}(Tr(f) dx) = 2*[x^%d]P = %v",
					got, tc.k-1, traceWant)
			}
		})
	}
}

// TestRamifiedHigherOrderResidueNonVacuous guards the suite against silently reverting to the
// typed decline: if the InitialExp guard came back, every case above would fail with an error
// rather than a wrong value, and this states that expectation directly.
func TestRamifiedHigherOrderResidueNonVacuous(t *testing.T) {
	ext, place := ramifiedResidueCurve(t, false)
	xk := polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x"))
	rep := polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(buildXPoly([]*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1)}), xk))
	rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalFunc(buildXPoly([]*big.Rat{big.NewRat(1, 1)}), xk), 1))
	f := NewAlgebraicFunction(rep, ext) // (x + y)/x^2

	if _, err := computePuiseuxResidue(f, place, nil); err != nil {
		t.Fatalf("the ramified higher-order path must not decline: %v", err)
	}
}
