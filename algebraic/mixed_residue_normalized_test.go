package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// At θ=1 on y^n=θ, y−1 cuts out one of n points. The
// complementary argument cuts out the other n−1. Exercise both
// signs, including a split where only one sheet has residue zero.
func TestMixedHigherDegreeFiniteResidues(t *testing.T) {
	for _, log := range []bool{true, false} {
		for _, n := range []int{3, 4, 5} {
			s := newMRTestSetting(t, log, n, func(_, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th })
			b, err := ComputeIntegralBasis(s.ext)
			if err != nil {
				t.Fatal(err)
			}
			v := s.y().Add(s.el(mrRat(-1, 1)))
			for i, u := range []*AlgebraicFunction{v, s.el(s.th.Sub(mrRat(1, 1))).Mul(s.inv(v))} {
				f := s.deriv(u).Mul(s.inv(u))
				groups, why := mixedFiniteResidueGroups(f, b, s.D, s.field)
				want := 1 + i*(n-2)
				if why != "" || len(groups) != 1 || groups[0].degree != want || groups[0].tau.RatString() != "1" || groups[0].group.Factor == nil || groups[0].group.Factor.Degree() != want {
					t.Fatalf("n=%d log=%t want degree %d: %v %s", n, log, want, groups, why)
				}
				if log {
					out, ok := mixedLogCaseOutcome(f, b, s.D, s.field)
					if !ok || out == nil || !out.VerifiedExactly {
						t.Fatalf("log n=%d: %+v", n, out)
					}
				} else {
					p, why := newMixedExpProblem(f, s.D, s.field)
					if p == nil {
						t.Fatal(why)
					}
					out, ok := p.residueDivisorStage(f, b)
					if !ok || out.Result == nil {
						t.Fatalf("exp n=%d: %+v", n, out)
					}
				}
			}
		}
	}
}

// W=y²/(θ−1) satisfies W²=θ. W−1 vanishes to order two
// at one of the two partially ramified points over θ=1.
func TestMixedSingularFiniteResidues(t *testing.T) {
	for _, log := range []bool{true, false} {
		one := mrRat(1, 1)
		s := newMRTestSetting(t, log, 4, func(_, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return th.Mul(powRationalFunc(th.Sub(one), 2))
		})
		for _, sign := range []int64{1, -1} {
			u := s.el(mrRat(sign, 1), nil, s.th.Sub(one).Inv())
			f := s.deriv(u).Mul(s.inv(u))
			groups, why := mixedNormalizedResidues(f, s.D, s.field)
			if why != "" || len(groups) != 1 || groups[0].degree != 1 || groups[0].tau.RatString() != "2" {
				t.Fatalf("log=%t: %v %s", log, groups, why)
			}
			c, err := NewMixedRadicalCurve(4, s.ext.MinimalPoly.Const.Neg(), "theta", "y")
			if err != nil {
				t.Fatal(err)
			}
			point := groups[0].group
			point.Coeff = 2
			D := []MixedPlaceGroup{point, {AtInfinity: true, Coeff: -2}}
			mxtExpectOrder(t, c, D, 1, u)
		}
	}
}

// At θ=0 the value of Dlog(y+1) is genuinely algebraic over Q(x).
// The necessity test traces the logarithmic derivative, retaining
// the original integrand for the final exact check.
func TestMixedExponentialMovingSpecialValue(t *testing.T) {
	one := mrRat(1, 1)
	for _, n := range []int{2, 3} {
		s := newMRTestSetting(t, false, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Add(x) })
		b, err := ComputeIntegralBasis(s.ext)
		if err != nil {
			t.Fatal(err)
		}
		u := s.y().Add(s.el(one))
		f := s.deriv(u).Mul(s.inv(u))
		out, ok := mixedExponentialGeneralCase(f, b, s.D, s.field, nil)
		if !ok || out == nil || !out.VerifiedExactly || len(out.LogTerms) == 0 {
			t.Fatalf("degree %d: %+v", n, out)
		}
		bad := s.inv(s.y())
		out, ok = mixedExponentialGeneralCase(bad, b, s.D, s.field, nil)
		if !ok || out == nil || out.IsElementary || out.Certificate == nil || out.Certificate.MixedExponentialCase == nil {
			t.Fatalf("degree %d: missing remainder obstruction: %+v", n, out)
		}
	}
	// y²=θ+2 has two constant conjugates with different η'
	// coefficients, ∓1/√2 at the special places over θ = 0. A rational divisor would give a
	// false negative. The stage declined here until the algebraic values at special places were
	// handled (mixed_outer_places.go); it now returns the conjugate sum over z² − 1/2, and the
	// integral, (1/√2)·log((y − √2)/(y + √2)), is verified exactly. It must never return a proof.
	s := newMRTestSetting(t, false, 2, func(_, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Add(mrRat(2, 1)) })
	f := s.inv(s.y())
	p, why := newMixedExpProblem(f, s.D, s.field)
	if p == nil {
		t.Fatal(why)
	}
	stage, ok := p.residueDivisorStage(f, mirBasis(s.ext))
	if !ok || stage == nil || stage.Proof != nil || stage.Result == nil || !stage.Result.IsElementary {
		t.Fatalf("lost the irrational conjugate coefficients: %+v", stage)
	}
	full, ok := mixedExponentialGeneralCase(f, mirBasis(s.ext), s.D, s.field, nil)
	if !ok || full == nil || !full.IsElementary || !full.VerifiedExactly {
		t.Fatalf("1/sqrt(θ+2): %+v", full)
	}
}
