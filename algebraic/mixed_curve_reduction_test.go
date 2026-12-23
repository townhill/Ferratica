package algebraic

import (
	"fmt"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestMixedCurveReductions(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, n := range []int{2, 3} {
		t.Run(fmt.Sprintf("exponential/n=%d", n), func(t *testing.T) {
			s := mrGeneralSetting(t, false, n, func(x *polynomial.RationalFunc) *polynomial.RationalFunc { return x })
			b, err := ComputeIntegralBasis(s.ext)
			if err != nil {
				t.Fatal(err)
			}
			// Simultaneous poles at 0 and infinity, plus a base-field log.
			z := s.el(s.th.Mul(s.x), s.th.Add(s.x.Div(s.th.Mul(s.th))))
			f := s.deriv(z).Add(s.el(one.Div(s.x)))
			cv, ok := mrCurveBase(s.ext, s.D, s.field)
			if !ok {
				t.Fatal("setup")
			}
			reduced, _ := cv.reduceCurveLaurent(f, s.field)
			if reduced == nil || reduced.Proof != nil || reduced.Steps < 2 || !decomposesExactly(f, reduced.V, reduced.Rest, s.D, s.field) {
				t.Fatalf("Laurent reduction: %+v", reduced)
			}
			res, ok := mixedExponentialGeneralCase(f, b, s.D, s.field, nil)
			if !ok || !res.IsElementary || !res.VerifiedExactly {
				t.Fatalf("exponential integration: %+v", res)
			}
			// No rational u has u'-u=1/x. The simple pole at x=0
			// obstructs the first coupled row.
			bad := s.el(nil, one.Div(s.x.Mul(s.th)))
			res, ok = mixedExponentialGeneralCase(bad, b, s.D, s.field, nil)
			if !ok || res.IsElementary || res.Certificate == nil || res.Certificate.MixedExponentialCase == nil {
				t.Fatalf("missing coupled obstruction: %+v", res)
			}
		})
		t.Run(fmt.Sprintf("logarithmic/n=%d", n), func(t *testing.T) {
			s := mrGeneralSetting(t, true, n, func(x *polynomial.RationalFunc) *polynomial.RationalFunc { return x })
			b, err := ComputeIntegralBasis(s.ext)
			if err != nil {
				t.Fatal(err)
			}
			z := s.el(s.th.Mul(s.x), s.th)
			f := s.deriv(z).Add(s.el(one.Div(s.x.Add(one))))
			alg := SolveLogarithmicGlobalAlgebraicPart(f, s.D, s.field)
			if alg.Status != GlobalAlgebraicPartSolved || !alg.Result.VerifiedExactly || len(alg.LogTerms) == 0 {
				t.Fatalf("logarithmic system: %+v", alg)
			}
			res, ok := mixedLogCaseOutcome(f, b, s.D, s.field)
			if !ok || !res.IsElementary || !res.VerifiedExactly {
				t.Fatalf("logarithmic integration: %+v", res)
			}
			alg = SolveLogarithmicGlobalAlgebraicPart(s.y(), s.D, s.field)
			if alg.Status != GlobalAlgebraicPartNoSolution {
				t.Fatalf("no trace-free primitive: %+v", alg)
			}
		})
	}
}

// y⁴ = θ²+1 has two places of index two at infinity, distinguished
// by y²/θ → ±1. At zero the fibre includes a quadratic closed point.
func TestMixedPartiallyRamifiedLogDivisor(t *testing.T) {
	for _, logarithm := range []bool{false, true} {
		s := newMRTestSetting(t, logarithm, 4, func(_, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th).Add(mrRat(1, 1)) })
		b, err := ComputeIntegralBasis(s.ext)
		if err != nil {
			t.Fatal(err)
		}
		for _, sign := range []int64{1, -1} {
			u := s.el(s.th, nil, mrRat(sign, 1))
			f := s.deriv(u).Mul(s.inv(u))
			var res *IntegrationResult
			if logarithm {
				out, ok := mixedLogCaseOutcome(f, b, s.D, s.field)
				if !ok || out == nil || !out.VerifiedExactly || len(out.LogTerms) == 0 {
					t.Fatalf("log, sign %d: %+v", sign, out)
				}
				continue
			}
			p, why := newMixedExpProblem(f, s.D, s.field)
			if p == nil {
				t.Fatal(why)
			}
			stage, ok := p.residueDivisorStage(f, b)
			if !ok || stage == nil || stage.Result == nil {
				t.Fatalf("exp, sign %d: %+v", sign, stage)
			}
			res = stage.Result
			if len(res.LogTerms) != 1 {
				t.Fatalf("expected one logarithm: %+v", res)
			}
			log := res.LogTerms[0]
			got := s.deriv(log.Argument).Mul(s.inv(log.Argument)).Scale(log.Coeff)
			if !s.isZero(got.Add(f.Scale(mrRat(-1, 1)))) {
				t.Fatalf("wrong logarithm for sign %d", sign)
			}
		}
	}
}

func TestMixedNormalizationOverCoefficientField(t *testing.T) {
	s := mrGeneralSetting(t, false, 2, func(x *polynomial.RationalFunc) *polynomial.RationalFunc { return x })
	// The sheared global basis is still unimodular. Its second
	// element requires more than 16*n cancellations over Q(x).
	one := s.el(mrRat(1, 1))
	local := []*AlgebraicFunction{one, s.y().Scale(s.th.Inv())}
	shear := s.el()
	for i := 2; i <= 36; i++ {
		shear = shear.Add(s.el(s.x.Mul(thetaPower("theta", i))))
	}
	global := []*AlgebraicFunction{one, s.y().Add(shear)}
	w, r, err := normalizeGlobalBasisAtInfinity(s.ext, local, global)
	if err != nil {
		t.Fatal(err)
	}
	if !s.isZero(w[1].Scale(r[1]).Add(local[1].Scale(mrRat(-1, 1)))) {
		t.Fatal("incorrect local basis after normalization")
	}
}

func TestMixedExponentialOverlappingPrincipalParts(t *testing.T) {
	s := mrGeneralSetting(t, false, 2, func(x *polynomial.RationalFunc) *polynomial.RationalFunc { return x })
	F := s.ext.MinimalPoly.Sub(polynomial.NewPolyOverFieldConst(thetaPower("theta", 4)))
	s.ext = NewAlgebraicExtension(F, "theta", "y")
	s.field = polynomial.NewDifferentialField("x")
	if err := s.field.AddExpExtension(s.x, "theta"); err != nil {
		t.Fatal(err)
	}
	if err := s.field.AddAlgebraicExtension(F, "y"); err != nil {
		t.Fatal(err)
	}
	s.D = s.field.DerivOp
	// y²−y=θ⁴+θ. In the y coordinate the power θ^(-1)
	// occurs at both ends. Its derivative multiplier is −1 at
	// zero and +1 at infinity. Equal demands are incompatible.
	cv, ok := mrCurveBase(s.ext, s.D, s.field)
	if !ok {
		t.Fatal("setup")
	}
	u := s.y().Scale(s.th.Inv())
	out, _ := cv.reduceCurveLaurent(u, s.field)
	if out == nil || out.Proof == nil || !strings.Contains(out.Proof.Reason, "incompatible") {
		t.Fatalf("incompatible Laurent coefficients: %+v", out)
	}
	f := s.deriv(u)
	out, _ = cv.reduceCurveLaurent(f, s.field)
	if out == nil || out.Proof != nil || !decomposesExactly(f, out.V, out.Rest, s.D, s.field) {
		t.Fatalf("compatible Laurent coefficients: %+v", out)
	}
}
