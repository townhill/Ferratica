package algebraic

import (
	"fmt"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func mrOrbitProblem(t *testing.T, s *mrTestSetting, f, g *AlgebraicFunction) *mixedRischProblem {
	t.Helper()
	p, why := newMixedRischProblem(f, g, s.D, s.field)
	if p == nil {
		t.Fatal(why)
	}
	return p
}

func TestMixedRischEquationExactResidueExponent(t *testing.T) {
	one := polynomial.NewRationalOne()
	s := newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
		return th.Mul(th.Mul(th).Add(x))
	})
	zero := newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
		return th.Add(one)
	})
	// Tr(ω)/2=-1/2 would give W=3c/2 or q=c/2, even above
	// the weight budget. Neither primitive cube root allows the pole.
	for _, c := range []int64{4, 6, 40, 1 << 62} {
		f := s.y().Scale(mrRat(c, 1).Div(s.th))
		p := mrOrbitProblem(t, s, f, s.el(one))
		if A, ok := p.regularOrbitBound(p.f, p.g); !ok || A != 0 || len(p.gaps) != 0 {
			t.Fatalf("c=%d: W=%d ok=%v gaps=%v", c, A, ok, p.gaps)
		}
		s.requireProof("nonreal leading coefficient", f, s.el(one))
		f = zero.y().Scale(mrRat(-c, 1))
		p = mrOrbitProblem(t, zero, f, zero.el(one))
		if q, why := p.specialExponent(); q != 0 || why != "" || len(p.gaps) != 0 {
			t.Fatalf("c=%d: q=%d %s gaps=%v", c, q, why, p.gaps)
		}
	}
	// Even after the polynomial part cancels, a proper simple-pole
	// remainder need not be a logarithmic derivative in the field.
	f := s.el(mrRat(-2, 1), one.Div(s.th.Mul(one.Add(s.x.Mul(s.x)))))
	p := mrOrbitProblem(t, s, f, s.el(one))
	if A, ok := p.regularOrbitBound(p.f, p.g); !ok || A != 0 {
		t.Fatalf("nonintegral residues: W=%d ok=%v", A, ok)
	}
	// On the degree-two orbit the residue is exactly 2. On the
	// rational orbit it is -1, so only the former witnesses q=2.
	f = zero.el(one, mrRat(-1, 1), mrRat(-1, 1))
	p = mrOrbitProblem(t, zero, f, zero.el(one))
	if q, why := p.specialExponent(); q != 2 || why != "" || len(p.gaps) != 0 {
		t.Fatalf("lost a genuine exceptional order: q=%d %s gaps=%v", q, why, p.gaps)
	}
}

func TestMixedRischEquationCoupledCubic(t *testing.T) {
	s := newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
		return th.Mul(th.Mul(th).Add(x))
	})
	one := polynomial.NewRationalOne()
	th2 := s.th.Mul(s.th)
	f := s.y().Scale(mrRat(4, 1).Div(s.th))
	// Repeat the original probe with deliberately loose bounds.
	// At weight six the old triangular recursion declined.
	p := mrOrbitProblem(t, s, f, s.el(one))
	for _, A := range []int{0, 3, 6} {
		gens, incomplete, declined := p.cv.eliminate(p.f, p.g, A)
		if incomplete != "" || declined != "" {
			t.Fatalf("W=%d: incomplete=%q declined=%q", A, incomplete, declined)
		}
		if _, found, why := p.cv.combine(gens, p.f, p.g); found || why != "" {
			t.Fatalf("W=%d: found=%v declined=%q", A, found, why)
		}
	}
	// The forcing itself now has weight 6. The cyclic leading
	// equations involve θ², θy and y². A constant RHS at that weight
	// forces a nonzero y² coefficient, impossible at θ²+x=0.
	cert := s.requireProof("forced tie", f, s.el(th2))
	if !strings.Contains(cert.String(), "W(Z) ≤ 6") || !strings.Contains(cert.String(), "system (S)") {
		t.Fatalf("expected a proof through the coupled rows: %v", cert)
	}
	for _, den := range []*polynomial.RationalFunc{one, s.x.Mul(s.x).Add(one), powRationalFunc(s.x.Sub(one), 3)} {
		z := s.el(th2.Mul(s.x), s.th.Add(one), one).Scale(den.Inv())
		s.requireSolution("forced tie with x denominators", f, s.rhs(f, z))
	}
	// F_0=-2 on the quadratic orbit and 1 on the rational one.
	// The two homogeneous constants on Q(ω)(x) must survive until
	// lower rows determine them. Neither leading term occurs in G.
	f = s.el(mrRat(-1, 1), s.th.Inv(), th2.Inv())
	for _, z := range []*AlgebraicFunction{s.el(th2, s.th.Neg()), s.el(nil, s.th, one.Neg())} {
		g := s.rhs(f, z)
		p := mrOrbitProblem(t, s, f, g)
		if w, _, ok := p.cv.topWeight(p.g); !ok || w >= 6 {
			t.Fatalf("construction did not hide the leading term: %d", w)
		}
		if A, ok := p.regularOrbitBound(p.f, p.g); !ok || A != 6 {
			t.Fatalf("lost the degree-two orbit: W=%d ok=%v", A, ok)
		}
		s.requireSolution("homogeneous tie", f, g)
	}
}

func TestMixedRischEquationNonconstantResidueField(t *testing.T) {
	// b³=x. The homogeneous leading coefficient 1+b gives
	// F_0=-2-Dlog(1+b)=-2-(b-b²+x)/(3x(1+x)).
	s := newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
		return x.Mul(th).Mul(th.Mul(th).Add(polynomial.NewRationalOne()))
	})
	one := polynomial.NewRationalOne()
	u := mrRat(1, 3).Div(s.x.Mul(s.x.Add(one)))
	f := s.el(mrRat(-2, 1).Sub(s.x.Mul(u)), u.Neg().Div(s.th), u.Div(s.th.Mul(s.th)))
	z := s.el(s.th.Mul(s.th), s.th)
	g := s.rhs(f, z)
	p := mrOrbitProblem(t, s, f, g)
	if w, _, ok := p.cv.topWeight(p.g); !ok || w >= 6 {
		t.Fatalf("expected cancellation in G, got W=%d", w)
	}
	if A, ok := p.regularOrbitBound(p.f, p.g); !ok || A != 6 {
		t.Fatalf("W=%d ok=%v, expected a genuine hidden pole", A, ok)
	}
	s.requireSolution("x-dependent residue basis", f, g)
	// Adding b to the coefficient does not change its trace, but
	// prevents any rational solution to the leading equation.
	p = mrOrbitProblem(t, s, f.Add(s.y().Scale(s.th.Inv())), s.el(one))
	if A, ok := p.regularOrbitBound(p.f, p.g); !ok || A != 0 {
		t.Fatalf("spurious trace order: W=%d ok=%v", A, ok)
	}
}

func TestMixedRischEquationPrincipalParts(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, logarithm := range []bool{false, true} {
		for _, n := range []int{3, 4} {
			t.Run(fmt.Sprintf("n=%d/log=%v", n, logarithm), func(t *testing.T) {
				s := newMRTestSetting(t, logarithm, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
					return th.Mul(powRationalFunc(th, n-1).Add(x))
				})
				// θ-y has a pole on all but one sheet. Higher weights
				// contribute to lower ones through both U and the derivation.
				f := s.el(s.th, one.Neg())
				z := s.el(powRationalFunc(s.th, 3), s.x.Mul(s.th), one)
				s.requireSolution("polar and regular sheets", f, s.rhs(f, z))
				f = s.y().Scale(s.th.Inv())
				s.requireSolution("regular leading equations", f, s.rhs(f, z))
			})
		}
	}
}

func TestMixedRischEquationRamifiedCoupling(t *testing.T) {
	// g=3, r=2. At odd local orders the coefficients lie in
	// b·Q(x)[b²], rather than the untwisted residue field.
	s := newMRTestSetting(t, false, 6, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
		return th.Mul(th.Mul(th).Add(x))
	})
	f := s.el(nil, nil, mrRat(4, 1).Div(s.th))
	z := s.el(nil, s.th.Mul(s.th), nil, s.th, nil, s.x)
	s.requireSolution("partially ramified cubic cycle", f, s.rhs(f, z))
}

func TestMixedRischEquationLogOrbitExponent(t *testing.T) {
	s := newMRTestSetting(t, true, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
		return th.Mul(th.Mul(th).Add(x))
	})
	one := polynomial.NewRationalOne()
	u := s.th.Inv()
	for _, tc := range []struct {
		a    *AlgebraicFunction
		want int
	}{
		// 4ω/x has mean -2/x but no rational μ on the orbit.
		{s.el(nil, mrRat(4, 1).Mul(u)), 3},
		// (-1+ω+ω²)/x=-2/x admits m=2.
		{s.el(one.Neg(), u, u.Mul(u)), 6},
	} {
		p := mrOrbitProblem(t, s, tc.a.Scale(u.Div(s.x)), s.el(one))
		if A, ok := p.regularOrbitBound(p.f, p.g); !ok || A != tc.want {
			t.Fatalf("W=%d ok=%v, want %d", A, ok, tc.want)
		}
	}
}

func TestMixedRischEquationProperExponentialDerivative(t *testing.T) {
	// η=1/x has no polynomial part. The double pole determines m
	// even when the leading equation also has simple poles in x.
	s := newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
		return th.Mul(th.Mul(th).Add(x))
	})
	field := polynomial.NewDifferentialField("x")
	if err := field.AddExpExtension(s.x.Inv(), "theta"); err != nil {
		t.Fatal(err)
	}
	if err := field.AddAlgebraicExtension(s.ext.MinimalPoly, "y"); err != nil {
		t.Fatal(err)
	}
	s.field, s.D = field, field.DerivOp
	u := s.th.Inv()
	c := s.x.Mul(s.x).Inv()
	f := s.el(c.Sub(s.x.Inv()), c.Neg().Mul(u), c.Neg().Mul(u.Mul(u)))
	z := s.el(s.th.Mul(s.th), s.th.Neg()).Scale(s.x)
	g := s.rhs(f, z)
	p := mrOrbitProblem(t, s, f, g)
	if A, ok := p.regularOrbitBound(p.f, p.g); !ok || A != 6 {
		t.Fatalf("W=%d ok=%v, want 6", A, ok)
	}
	s.requireSolution("proper η' with a hidden quadratic-orbit pole", f, g)
}

func TestMixedRischEquationRationalSystemBasis(t *testing.T) {
	// Writing Y=R·(u,v), the system is u'+v=(c0+2c1)/x, v'=c2.
	// There is one compatibility condition c0+2c1=0 and there are
	// two independent homogeneous constants. The gauge forces both
	// a pole at an irreducible quadratic and positive degree at infinity.
	s := mrC3(t)
	cv := mrOrbitProblem(t, s, s.y(), s.el(s.x)).cv
	one := polynomial.NewRationalOne()
	R := powRationalFunc(s.x.Sub(one), 7).Div(powRationalFunc(one.Add(s.x.Mul(s.x)), 2))
	a := s.D.DerivRationalFunc(R).Neg().Div(R)
	A := []mxPoly{{a, one}, {nil, a}}
	b := R.Div(s.x)
	B := []mxPoly{{b}, {b.Mul(mrRat(2, 1))}, {nil, R}}
	sols, ok := cv.rationalSystem(A, B)
	if !ok || len(sols) != 4 {
		t.Fatalf("got %d generators, complete=%v, want 4", len(sols), ok)
	}
	for _, sol := range sols {
		if !polynomial.NewRationalConst(sol.c[0]).Add(polynomial.NewRationalConst(sol.c[1]).Mul(mrRat(2, 1))).IsZero() {
			t.Fatalf("incompatible parameter vector %v", sol.c)
		}
		u, v := sol.y[0].Div(R), sol.y[1].Div(R)
		if !s.D.DerivRationalFunc(u).Add(v).Simplify().IsZero() || !s.D.DerivRationalFunc(v).Sub(polynomial.NewRationalConst(sol.c[2])).Simplify().IsZero() {
			t.Fatalf("invalid basis element %v for %v", sol.y, sol.c)
		}
	}
}

func TestMixedRischLargeFamilies(t *testing.T) {
	one := polynomial.NewRationalOne()
	t.Run("forced degree", func(t *testing.T) {
		s := mrC1(t)
		power := one
		for i := 0; i < 30; i++ {
			power = power.Mul(s.th)
		}
		s.requireProof("weight 60", s.el(mrRat(2, 1).Mul(s.x)), s.el(power))
	})
	t.Run("eleven homogeneous constants", func(t *testing.T) {
		// At weight n(n-1) the shift by (n-1)Dθ/θ cancels 1-n on every
		// sheet. All n rational homogeneous directions survive.
		const n = 11
		s := newMRTestSetting(t, false, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			h := one
			for i := 0; i < n; i++ {
				h = h.Mul(th)
			}
			return h.Add(x)
		})
		f, g := s.el(mrRat(1-n, 1)), s.el(mxToRF(mxMonomial(one, n-1), "theta"))
		p := mrOrbitProblem(t, s, f, g)
		gens, incomplete, why := p.cv.eliminate(p.f, p.g, n*(n-1))
		if why != "" || incomplete != "" || len(gens) != n+1 {
			t.Fatalf("%d generators: %s %s", len(gens), why, incomplete)
		}
		s.requireSolution("z=xθ^(n-1)", f, g)
	})
}
