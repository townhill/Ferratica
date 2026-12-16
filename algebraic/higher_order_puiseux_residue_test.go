package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-4mwq: residues at finite places whose pole order EXCEEDS the ramification.
//
// Phase 2 certified the Puiseux consumers only to the depth they demanded and typed-declined
// anything deeper: computeFinitePuiseuxResidue returned "higher-order pole requires deeper
// series" for v_P(f) < -e. That is reachable -- 1/x^2 on y^2 = 1-x^2 at x = 0 has e = 1 and
// v = -2 -- so real residues were unavailable.
//
// THE IDENTITY. With x - alpha = t^e the differential is f dx = e*t^(e-1)*f dt, so
//
//	res_P(f dx) = e * [t^(-e)] f
//
// When v = -e that coefficient is the leading term (the branch-limit case). When v < -e it lies
// deeper in the expansion, which is what this covers.
//
// THE VALUES BELOW ARE COMPUTED BY HAND on y^2 = 1-x^2 at x = 0, where the two branches are
// y = +(1 - x^2/2 - x^4/8 - ...) and its negative:
//
//	1/x^2 = t^-2                              -> [t^-1] = 0
//	1/x^3 = t^-3                              -> 0
//	y/x^2 = 1/x^2 - 1/2 - x^2/8 - ...         -> 0
//	y/x^3 = 1/x^3 - 1/(2x) - x/8 - ...        -> -1/2
//	y/x^5 = 1/x^5 - 1/(2x^3) - 1/(8x) - ...   -> -1/8

func higherOrderResidueCurve(t *testing.T) (*AlgebraicExtension, *PuiseuxPlaceCollection) {
	t.Helper()
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	g := one.Sub(x.Mul(x)) // y^2 = 1 - x^2
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(g.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil || places == nil || len(places.Places) != 2 {
		t.Fatalf("expected two places above x=0 on y^2=1-x^2: %v", err)
	}
	return ext, places
}

func TestHigherOrderPuiseuxResidueMatchesHandExpansion(t *testing.T) {
	ext, places := higherOrderResidueCurve(t)
	x := polynomial.NewPolyOverFieldVar("x")
	den1 := polynomial.NewPolyConst(big.NewRat(1, 1))

	// f = y^numY / x^k
	mk := func(numY, k int) *AlgebraicFunction {
		coeff := polynomial.NewRationalFunc(polynomial.PolyPow(x, k).ToPolyMV(), den1).Inv()
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, numY), ext)
	}

	cases := []struct {
		name       string
		f          *AlgebraicFunction
		wantVal    int
		wantAbsRes string // |residue|; the two conjugate branches differ only in sign
	}{
		{"1/x^2", mk(0, 2), -2, "0"},
		{"1/x^3", mk(0, 3), -3, "0"},
		{"y/x^2", mk(1, 2), -2, "0"},
		{"y/x^3", mk(1, 3), -3, "1/2"},
		{"y/x^5", mk(1, 5), -5, "1/8"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var got []*big.Rat
			for i, p := range places.Places {
				val, err := p.PuiseuxValuation(tc.f)
				if err != nil {
					t.Fatalf("valuation at place %d: %v", i, err)
				}
				if val != tc.wantVal {
					t.Fatalf("place %d: valuation %d, want %d", i, val, tc.wantVal)
				}
				if val >= -p.Ramification {
					t.Fatalf("place %d: v=%d does not exceed the ramification e=%d, so this case "+
						"does not exercise the higher-order path", i, val, p.Ramification)
				}
				res, err := computePuiseuxResidue(tc.f, p, nil)
				if err != nil {
					t.Fatalf("place %d: higher-order residue must now be computed, got: %v", i, err)
				}
				r, ok := ratFromConstRationalFunc(res)
				if !ok {
					t.Fatalf("place %d: residue %v is not a rational constant", i, res)
				}
				got = append(got, r)
			}

			want := new(big.Rat)
			if _, ok := want.SetString(tc.wantAbsRes); !ok {
				t.Fatalf("bad expected value %q", tc.wantAbsRes)
			}
			for i, r := range got {
				if new(big.Rat).Abs(r).Cmp(want) != 0 {
					t.Fatalf("place %d: |residue| = %v, want %v (hand expansion)", i, new(big.Rat).Abs(r), want)
				}
			}
			// The two places are the conjugate branches y and -y, so the residues must sum to
			// zero: an implementation that ignored the branch would return the same value twice.
			sum := new(big.Rat).Add(got[0], got[1])
			if sum.Sign() != 0 {
				t.Fatalf("residues %v and %v over conjugate branches must cancel, got sum %v",
					got[0], got[1], sum)
			}
		})
	}
}

// TestHigherOrderPuiseuxResidueDistinguishesBranches is the non-vacuity guard for the value: a
// nonzero case must actually differ between the two branches, so the test above is not satisfied
// by an implementation that returns zero everywhere.
func TestHigherOrderPuiseuxResidueDistinguishesBranches(t *testing.T) {
	ext, places := higherOrderResidueCurve(t)
	x := polynomial.NewPolyOverFieldVar("x")
	den1 := polynomial.NewPolyConst(big.NewRat(1, 1))
	coeff := polynomial.NewRationalFunc(polynomial.PolyPow(x, 3).ToPolyMV(), den1).Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext) // y/x^3

	seen := map[string]bool{}
	for _, p := range places.Places {
		res, err := computePuiseuxResidue(f, p, nil)
		if err != nil {
			t.Fatalf("y/x^3: %v", err)
		}
		seen[res.String()] = true
	}
	if len(seen) != 2 {
		t.Fatalf("y/x^3 must have DIFFERENT residues on the two conjugate branches, saw %v", seen)
	}
}

// TestHigherOrderPuiseuxResidueUnitDenominator pins the fix to localTaylorCoeffs.
//
// The series helper used to replace an x-dependent denominator 1/den(x) by the CONSTANT
// 1/den(a). That multiplies the function by the unit den(a)/den(x), which preserves the ORDER
// of vanishing -- sound for the leading-coefficient consumers the helper originally had -- but
// wrong for every later coefficient, which is exactly what a higher-order residue reads.
//
// f = y / (x^3 * (x+1)) on y^2 = 1 - x^2 at x = 0 separates the two. By hand, on the branch
// y = 1 - x^2/2 - x^4/8 - ...:
//
//	y/x^3    = 1/x^3 - 1/(2x) - x/8 - ...
//	1/(1+x)  = 1 - x + x^2 - x^3 + ...
//	residue  = [x^-1] = (1/x^3)(+x^2) + (-1/(2x))(1) = 1 - 1/2 = 1/2
//
// Dropping the denominator's x-dependence (1/(1+x) -> 1) leaves y/x^3, whose residue is -1/2:
// the WRONG SIGN, not merely an inaccurate magnitude.
func TestHigherOrderPuiseuxResidueUnitDenominator(t *testing.T) {
	ext, places := higherOrderResidueCurve(t)
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	den1 := polynomial.NewPolyConst(big.NewRat(1, 1))

	// coeff = 1 / (x^3 * (x+1))
	denom := polynomial.PolyPow(x, 3).Mul(x.Add(one))
	coeff := polynomial.NewRationalFunc(denom.ToPolyMV(), den1).Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)

	want := big.NewRat(1, 2)
	wrong := big.NewRat(-1, 2) // what the unit-approximation produced

	var got []*big.Rat
	for i, p := range places.Places {
		res, err := computePuiseuxResidue(f, p, nil)
		if err != nil {
			t.Fatalf("place %d: %v", i, err)
		}
		r, ok := ratFromConstRationalFunc(res)
		if !ok {
			t.Fatalf("place %d: residue %v is not a rational constant", i, res)
		}
		got = append(got, r)
	}

	// One branch carries +1/2 and the conjugate -1/2 (f is odd in y).
	if new(big.Rat).Abs(got[0]).Cmp(want) != 0 || new(big.Rat).Add(got[0], got[1]).Sign() != 0 {
		t.Fatalf("residues %v, %v: want +/-%v summing to zero", got[0], got[1], want)
	}
	// Guard the sign specifically: this is what the old unit-approximation got wrong.
	if got[0].Cmp(wrong) == 0 && got[1].Cmp(want) == 0 {
		t.Fatalf("branch residues have the sign the unit-denominator approximation produced")
	}
}

// TestLocalTaylorCoeffsBinomialExpansion covers polyLocalTaylorCoeffs directly, including the
// a != 0 branch that the residue tests above (all at x = 0) never reach.
//
// The expansion MUST NOT be done with shiftPolyByConstant: that helper substitutes x -> x+a
// inside the COEFFICIENTS of a polynomial in some other main variable, so on a polynomial whose
// own main variable is x it leaves the x-powers untouched and silently returns the input
// unchanged. Getting that wrong mixes the global coordinate into a local series -- it produced a
// constant term of 2 where the true value was 0, turning order 1 into order 0.
func TestLocalTaylorCoeffsBinomialExpansion(t *testing.T) {
	cases := []struct {
		name  string
		build func() *polynomial.PolyMV
		a     *big.Rat
		want  []string
	}{
		{
			// (2+u)^3 - 2(2+u) + 5 = 9 + 10u + 6u^2 + u^3
			name: "x^3-2x+5 at a=2",
			build: func() *polynomial.PolyMV {
				x := polynomial.NewPolyVar("x")
				return x.Mul(x).Mul(x).
					Sub(polynomial.NewPolyConst(big.NewRat(2, 1)).Mul(x)).
					Add(polynomial.NewPolyConst(big.NewRat(5, 1)))
			},
			a:    big.NewRat(2, 1),
			want: []string{"9", "10", "6", "1", "0"},
		},
		{
			// a = 0 must be the identity on the coefficient list.
			name: "x^2+3 at a=0",
			build: func() *polynomial.PolyMV {
				x := polynomial.NewPolyVar("x")
				return x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(3, 1)))
			},
			a:    new(big.Rat),
			want: []string{"3", "0", "1", "0"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := polyLocalTaylorCoeffs(tc.build(), "x", tc.a, len(tc.want))
			if !ok {
				t.Fatalf("polyLocalTaylorCoeffs declined")
			}
			for i, w := range tc.want {
				want := new(big.Rat)
				if _, okp := want.SetString(w); !okp {
					t.Fatalf("bad expectation %q", w)
				}
				if got[i].Cmp(want) != 0 {
					t.Fatalf("coefficient %d = %v, want %v (full: %v)", i, got[i], want, got)
				}
			}
		})
	}
}

// TestConstantBranchSeriesExactUnitDenominatorAtNonZeroPoint exercises the exact denominator
// expansion at a place with a NON-ZERO base point, which is where the binomial expansion above
// actually matters.
//
// On y^3 = x above x = 1 the rational branch is y = 1 + u/3 - u^2/9 + ... with u = x - 1, and
// 1/(x+1) = 1/(2+u) = 1/2 - u/4 + u^2/8 - ..., so by hand
//
//	y/(x+1) = 1/2 - u/12 - u^2/72 + ...
//
// The u^2 coefficient is (1)(1/8) + (1/3)(-1/4) + (-1/9)(1/2) = 1/8 - 1/12 - 1/18 = -1/72.
//
// Substituting the CONSTANT 1/(a+1) = 1/2 instead would give (1 + u/3 - u^2/9)/2, i.e.
// [1/2, 1/6, -1/18] -- right leading term, wrong everywhere after it.
func TestConstantBranchSeriesExactUnitDenominatorAtNonZeroPoint(t *testing.T) {
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	x := polynomial.NewPolyOverFieldVar("x")
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	a := big.NewRat(1, 1)
	// Above x = 1 the places are y = 1 (rational, historic index 0) and the degree-2 place
	// y^2 + y + 1 = 0, which has no rational branch (listed since Ferratica-0y53q.7).
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(a))
	if err != nil || places == nil || len(places.Places) != 2 || !places.IsComplete() ||
		places.Places[0].PuiseuxBranch == nil || places.Places[1].ResidueDegree != 2 {
		t.Fatalf("expected the rational place and the degree-2 place above x=1 on y^3=x: %v", err)
	}
	place := places.Places[0]

	den := polynomial.NewPolyVar("x").Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)

	got, ok := place.constantBranchSeriesCoeffs(f, a, 6)
	if !ok {
		t.Fatalf("constantBranchSeriesCoeffs declined for y/(x+1) at x=1")
	}
	want := []string{"1/2", "-1/12", "-1/72"}
	wrong := []string{"1/2", "1/6", "-1/18"} // the constant-substitution answer

	if len(got) < len(want) {
		t.Fatalf("series too short: %v", got)
	}
	for i, w := range want {
		exp := new(big.Rat)
		if _, okp := exp.SetString(w); !okp {
			t.Fatalf("bad expectation %q", w)
		}
		if got[i].Cmp(exp) != 0 {
			bad := new(big.Rat)
			bad.SetString(wrong[i])
			extra := ""
			if got[i].Cmp(bad) == 0 {
				extra = " (this is the constant-denominator approximation)"
			}
			t.Fatalf("coefficient %d = %v, want %v%s (full: %v)", i, got[i], exp, extra, got)
		}
	}
}
