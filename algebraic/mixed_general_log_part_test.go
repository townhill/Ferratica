package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// requireLogPartCandidate runs the general-curve log part on the Hermite remainder of f and
// checks that the candidate terms c_i·log(u_i) have the expected coefficients, in any order, and
// that f − D(g) − Σ c_i·D(u_i)/u_i vanishes exactly.
func (s *mrTestSetting) requireLogPartCandidate(name string, f *AlgebraicFunction, wantCoeffs ...*big.Rat) {
	s.t.Helper()
	b := s.basis()
	g, h, err := HermiteReduceWithField(f, b, s.D, s.field)
	if err != nil || h == nil {
		s.t.Fatalf("%s: Hermite reduction: %v", name, err)
	}
	terms, ok := mixedGeneralCurveLogPart(h, b, s.D, s.field)
	if !ok || len(terms) != len(wantCoeffs) {
		s.t.Fatalf("%s: expected %d candidate log term(s), got ok = %v, %d term(s)", name, len(wantCoeffs), ok, len(terms))
	}
	missing := append([]*big.Rat(nil), wantCoeffs...)
	for _, term := range terms {
		if term.Coeff == nil || term.Argument == nil || s.isZero(term.Argument) {
			s.t.Fatalf("%s: a term without a coefficient or with a zero argument", name)
		}
		c, isRat := mxRFRat(term.Coeff)
		found := -1
		for i, want := range missing {
			if isRat && c.Cmp(want) == 0 {
				found = i
				break
			}
		}
		if found < 0 {
			s.t.Fatalf("%s: unexpected coefficient %v (want %v)", name, term.Coeff, wantCoeffs)
		}
		missing = append(missing[:found], missing[found+1:]...)
	}
	// (f − D(g))·Π u_i = Σ c_i·D(u_i)·Π_{j≠i} u_j with every u_i ≠ 0: the identity without an
	// inverse.
	left := f
	if g != nil && g.Rep != nil {
		left = left.Add(s.deriv(g).Scale(mrRat(-1, 1)))
	}
	right := s.el()
	for i, term := range terms {
		left = left.Mul(term.Argument)
		part := s.deriv(term.Argument).Scale(term.Coeff)
		for j, other := range terms {
			if j != i {
				part = part.Mul(other.Argument)
			}
		}
		right = right.Add(part)
	}
	if !s.isZero(left.Add(right.Scale(mrRat(-1, 1)))) {
		s.t.Fatalf("%s: f − D(g) − Σ c·D(u)/u is not 0", name)
	}
}

// TestMixedGeneralCurveLogPart_Candidates: the divisor construction of Bronstein Prop 2.13 on
// curves that are not radicals, and the M-fold multiple on a radical one.
func TestMixedGeneralCurveLogPart_Candidates(t *testing.T) {
	one := polynomial.NewRationalOne()
	ratio := func(s *mrTestSetting) *AlgebraicFunction { // (y − x)/(y + x)
		return s.el(s.x.Neg(), one).Mul(s.inv(s.el(s.x, one)))
	}
	t.Run("nested radical over log, u'/u", func(t *testing.T) {
		s := mgcNestedCurve(t, mgcLog, 1)
		s.requireLogPartCandidate("log", s.dlog(ratio(s)), big.NewRat(1, 1))
	})
	t.Run("nested radical over exp, u'/u", func(t *testing.T) {
		s := mgcNestedCurve(t, mgcExp, 1)
		s.requireLogPartCandidate("exp", s.dlog(ratio(s)), big.NewRat(1, 1))
	})
	t.Run("residues ±1/2", func(t *testing.T) {
		s := mgcNestedCurve(t, mgcLog, 1)
		s.requireLogPartCandidate("half", s.dlog(ratio(s)).Scale(mrRat(1, 2)), big.NewRat(1, 2))
	})
	t.Run("two logarithms with coefficients 2 and −3", func(t *testing.T) {
		s := mgcNestedCurve(t, mgcLog, 1)
		f := s.dlog(ratio(s)).Scale(mrRat(2, 1)).Add(s.dlog(s.el(mrRat(-1, 1), one)).Scale(mrRat(-3, 1)))
		// Residues 2, −2 and −3 at three places: one term per residue.
		s.requireLogPartCandidate("2·log − 3·log", f, big.NewRat(2, 1), big.NewRat(-2, 1), big.NewRat(-3, 1))
	})
	t.Run("lower field Q(x, exp x) under log x", func(t *testing.T) {
		s := mgcSetting(t, mgcLogExp, 4, func(x, th, E *polynomial.RationalFunc) *polynomial.PolyOverField {
			return mgcPoly(E.Mul(E).Sub(x).Sub(th), nil, E.Mul(mrRat(-2, 1)), nil, one)
		})
		s.requireLogPartCandidate("Q(x, E)", s.dlog(ratio(s)), big.NewRat(1, 1))
	})
	t.Run("two places at infinity", func(t *testing.T) {
		// y^2 − 2x·y − θ^2 is not a binomial and θ = ∞ splits: the candidate is integral there.
		s := mgcSetting(t, mgcLog, 2, func(x, th, _ *polynomial.RationalFunc) *polynomial.PolyOverField {
			return mgcPoly(th.Mul(th).Neg(), x.Mul(mrRat(-2, 1)), one)
		})
		u := s.el(s.x.Mul(mrRat(-3, 1)), one).Mul(s.inv(s.el(s.x, one)))
		s.requireLogPartCandidate("split infinity", s.dlog(u), big.NewRat(1, 1))
	})
	t.Run("3-torsion divisor on a genus-1 radical", func(t *testing.T) {
		// On y^2 = θ^3 + x^2 the point (0, x) has order 3: div(y − x) = 3·(0, x) − 3·∞. The
		// residue 1 at (0, x) needs the multiple M = 3 before a generator exists.
		s := newMRTestSetting(t, true, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return th.Mul(th).Mul(th).Add(x.Mul(x))
		})
		s.requireLogPartCandidate("torsion", s.dlog(s.el(s.x.Neg(), one)).Scale(mrRat(1, 3)), big.NewRat(1, 3))
	})
	t.Run("no generator per residue, the single divisor has one", func(t *testing.T) {
		// The same point with residue 2: D_2 = (0, x) − ∞ has order 3 and no generator, so the
		// search with one term per residue fails, and 3·(2·(0, x) − 2·∞) = div((y − x)^2).
		s := newMRTestSetting(t, true, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return th.Mul(th).Mul(th).Add(x.Mul(x))
		})
		f := s.dlog(s.el(s.x.Neg(), one)).Scale(mrRat(2, 3))
		_, h, err := HermiteReduceWithField(f, s.basis(), s.D, s.field)
		if err != nil || h == nil {
			t.Fatalf("Hermite reduction: %v", err)
		}
		p, ok := newMixedGeneralLogProblem(newMixedCurveResidues(h, s.D, s.field), h, s.basis())
		if !ok {
			t.Fatal("the log problem was not built")
		}
		if terms, ok := p.termPerResidue(); ok {
			t.Fatalf("a point of order 3 got a generator: %v", terms[0].Argument.Rep)
		}
		s.requireLogPartCandidate("order 3, residue 2", f, big.NewRat(1, 3))
	})
}

// TestMixedGeneralCurveLogPart_TermPerResidue: with multiplicities beyond ±1 the search returns
// one term per residue when each residue divisor has a generator, and does not apply otherwise.
func TestMixedGeneralCurveLogPart_TermPerResidue(t *testing.T) {
	one := polynomial.NewRationalOne()
	s := mgcNestedCurve(t, mgcLog, 1)
	problem := func(f *AlgebraicFunction) *mixedGeneralLogProblem {
		t.Helper()
		b := s.basis()
		_, h, err := HermiteReduceWithField(f, b, s.D, s.field)
		if err != nil || h == nil {
			t.Fatalf("Hermite reduction: %v", err)
		}
		p, ok := newMixedGeneralLogProblem(newMixedCurveResidues(h, s.D, s.field), h, b)
		if !ok {
			t.Fatal("the log problem was not built")
		}
		return p
	}
	u, v := s.el(s.x.Neg(), one), s.el(s.x, one)
	f := s.dlog(u).Scale(mrRat(2, 1)).Add(s.dlog(v).Scale(mrRat(-3, 1)))
	terms, ok := problem(f).termPerResidue()
	if !ok || len(terms) != 2 {
		t.Fatalf("2·log(y − x) − 3·log(y + x): ok = %v, %d term(s)", ok, len(terms))
	}
	s.requireLogPartCandidate("2·log(y − x) − 3·log(y + x)", f, big.NewRat(2, 1), big.NewRat(-3, 1))
	// Residues ±1: the single divisor is searched directly, and the answer is one logarithm.
	if terms, ok := problem(s.dlog(u.Mul(s.inv(v)))).termPerResidue(); ok {
		t.Fatalf("residues ±1 were split into %d terms", len(terms))
	}
}

// TestMixedGeneralCurveLogPart_Declines: a residue divisor that is not torsion has
// no generator for any multiple, and all-zero residues leave nothing to construct. Both are
// declines: the function never issues a verdict.
func TestMixedGeneralCurveLogPart_Declines(t *testing.T) {
	one := polynomial.NewRationalOne()
	t.Run("non-torsion divisor", func(t *testing.T) {
		// y^2 = θ^3 + θ + x^2, P = (0, x). At x = 1 the point (0, 1) of y^2 = θ^3 + θ + 1 is not
		// torsion, so neither is P. f has τ = 1 at P and τ = 0 at (0, −x).
		s := newMRTestSetting(t, true, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return th.Mul(th).Mul(th).Add(th).Add(x.Mul(x))
		})
		den := s.x.Mul(s.x).Mul(s.th).Mul(mrRat(2, 1))
		f := s.el(s.x.Div(den), one.Div(den))
		b := s.basis()
		if terms, ok := mixedGeneralCurveLogPart(f, b, s.D, s.field); ok {
			t.Fatalf("a non-torsion residue divisor produced a candidate: %v", terms[0].Argument.Rep)
		}
	})
	t.Run("all residues zero", func(t *testing.T) {
		s := mgcNestedCurve(t, mgcLog, 1)
		f := s.deriv(s.el(nil, s.x)) // D(x·y): simple poles of order < r at the branch places
		b := s.basis()
		if _, ok := mixedGeneralCurveLogPart(f, b, s.D, s.field); ok {
			t.Fatal("a remainder with no residue produced a log term")
		}
	})
}
