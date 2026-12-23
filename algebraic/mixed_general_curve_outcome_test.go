package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// Ferratica-6nbz4: mixedGeneralCurveOutcome on curves K = k(θ)[y]/(F) that are not
// radicals. Every elementary case asserts a verified result and re-checks it by exact
// differentiation (requireAntiderivative); no answer text is pinned.

// mgcRatio is (y − x)/(y + x).
func mgcRatio(s *mrTestSetting) *AlgebraicFunction {
	one := polynomial.NewRationalOne()
	return s.el(s.x.Neg(), one).Mul(s.inv(s.el(s.x, one)))
}

// mgcSextic is y^6 − 2x·y^3 + x^2 − x − θ: y = cbrt(x + sqrt(x + θ)).
func mgcSextic(t *testing.T) *mrTestSetting {
	return mgcSetting(t, mgcLog, 6, func(x, th, _ *polynomial.RationalFunc) *polynomial.PolyOverField {
		return mgcPoly(x.Mul(x).Sub(x).Sub(th), nil, nil, x.Mul(mrRat(-2, 1)), nil, nil, polynomial.NewRationalOne())
	})
}

// mgcOverExp is y^4 − 2E·y^2 + E^2 − x − θ over k = Q(x, E), E = exp(x), θ = log(x):
// y = sqrt(exp(x) + sqrt(x + log(x))).
func mgcOverExp(t *testing.T) *mrTestSetting {
	return mgcSetting(t, mgcLogExp, 4, func(x, th, E *polynomial.RationalFunc) *polynomial.PolyOverField {
		return mgcPoly(E.Mul(E).Sub(x).Sub(th), nil, E.Mul(mrRat(-2, 1)), nil, polynomial.NewRationalOne())
	})
}

func TestMixedGeneralCurveOutcome_Elementary(t *testing.T) {
	one := polynomial.NewRationalOne()
	yMinusOne := func(s *mrTestSetting) *AlgebraicFunction { return s.el(mrRat(-1, 1), one) }
	xTimesY := func(s *mrTestSetting) *AlgebraicFunction { return s.el(nil, s.x) }
	for _, tc := range []struct {
		name    string
		setting func(t *testing.T) *mrTestSetting
		f       func(s *mrTestSetting) *AlgebraicFunction
	}{
		{name: "nested radical over log, u'/u",
			setting: func(t *testing.T) *mrTestSetting { return mgcNestedCurve(t, mgcLog, 1) },
			f:       func(s *mrTestSetting) *AlgebraicFunction { return s.dlog(mgcRatio(s)) }},
		{name: "nested radical over exp, u'/u",
			setting: func(t *testing.T) *mrTestSetting { return mgcNestedCurve(t, mgcExp, 1) },
			f:       func(s *mrTestSetting) *AlgebraicFunction { return s.dlog(mgcRatio(s)) }},
		{name: "half a logarithm",
			setting: func(t *testing.T) *mrTestSetting { return mgcNestedCurve(t, mgcLog, 1) },
			f:       func(s *mrTestSetting) *AlgebraicFunction { return s.dlog(mgcRatio(s)).Scale(mrRat(1, 2)) }},
		{name: "sextic curve, x·y + log(y − 1)",
			setting: mgcSextic,
			f: func(s *mrTestSetting) *AlgebraicFunction {
				return s.deriv(xTimesY(s)).Add(s.dlog(yMinusOne(s)))
			}},
		{name: "genus 3, x·y + log((y − x)/(y + x))",
			setting: func(t *testing.T) *mrTestSetting { return mgcNestedCurve(t, mgcLog, 3) },
			f: func(s *mrTestSetting) *AlgebraicFunction {
				return s.deriv(xTimesY(s)).Add(s.dlog(mgcRatio(s)))
			}},
		{name: "two logarithms with coefficients 2 and −3",
			setting: func(t *testing.T) *mrTestSetting { return mgcNestedCurve(t, mgcLog, 1) },
			f: func(s *mrTestSetting) *AlgebraicFunction {
				return s.dlog(mgcRatio(s)).Scale(mrRat(2, 1)).Add(s.dlog(yMinusOne(s)).Scale(mrRat(-3, 1)))
			}},
		{name: "2·log(y − x) − 3·log(y + x)",
			setting: func(t *testing.T) *mrTestSetting { return mgcNestedCurve(t, mgcLog, 1) },
			f: func(s *mrTestSetting) *AlgebraicFunction {
				return s.dlog(s.el(s.x.Neg(), one)).Scale(mrRat(2, 1)).Add(s.dlog(s.el(s.x, one)).Scale(mrRat(-3, 1)))
			}},
		{name: "lower field Q(x, exp x) under log x",
			setting: mgcOverExp,
			f:       func(s *mrTestSetting) *AlgebraicFunction { return s.dlog(mgcRatio(s)) }},
		{name: "exp(exp x) over Q(x, exp x), u'/u",
			setting: func(t *testing.T) *mrTestSetting { return mgcNestedCurve(t, mgcExpExp, 1) },
			f:       func(s *mrTestSetting) *AlgebraicFunction { return s.dlog(mgcRatio(s)) }},
		{name: "log(log x) over Q(x, log x), u'/u",
			setting: func(t *testing.T) *mrTestSetting { return mgcNestedCurve(t, mgcLogLog, 1) },
			f:       func(s *mrTestSetting) *AlgebraicFunction { return s.dlog(mgcRatio(s)) }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := tc.setting(t)
			f := tc.f(s)
			res, ok := mixedGeneralCurveOutcome(f, s.basis(), s.D, s.field, nil)
			if !ok {
				t.Fatalf("%s: declined", tc.name)
			}
			s.requireAntiderivative(tc.name, f, res)
		})
	}
}

// TestMixedGeneralCurveOutcome_Declines: a search that finds nothing, or a remainder that no step
// solves, is a decline. The only negative verdict of mixedGeneralCurveOutcome on these curves is
// Prop 2.9, and in both cases here every residue is a constant, so it cannot fire.
func TestMixedGeneralCurveOutcome_Declines(t *testing.T) {
	one := polynomial.NewRationalOne()
	requireDecline := func(t *testing.T, s *mrTestSetting, f *AlgebraicFunction) {
		t.Helper()
		res, ok := mixedGeneralCurveOutcome(f, s.basis(), s.D, s.field, nil)
		if ok || res != nil {
			t.Fatalf("expected a decline, got ok = %v and %+v", ok, res)
		}
	}
	t.Run("no generator for the residue divisor", func(t *testing.T) {
		// F = y^2 + y − (θ^3 + x·θ + x^2 + x) has the places (0, x) and (0, −x − 1) over θ = 0.
		// f = D(θ)·(y + x + 1)/((2x + 1)·θ) has residue 1 at the first and 0 at the second. At
		// x = 1 the curve is y^2 + y = θ^3 + θ + 2 and the place is the point (0, 1).
		s := mgcSetting(t, mgcLog, 2, func(x, th, _ *polynomial.RationalFunc) *polynomial.PolyOverField {
			return mgcPoly(th.Mul(th).Mul(th).Add(x.Mul(th)).Add(x.Mul(x)).Add(x).Neg(), one, one)
		})
		den := s.x.Mul(s.x.Mul(mrRat(2, 1)).Add(one)).Mul(s.th)
		requireDecline(t, s, s.el(s.x.Add(one).Div(den), one.Div(den)))
	})
	t.Run("log part found, remainder not solved", func(t *testing.T) {
		// D(u)/u + y·θ: the log part is found and y·θ is left, which this sequence has no solver
		// for. Elementary or not, the answer must be a decline.
		s := mgcNestedCurve(t, mgcLog, 1)
		requireDecline(t, s, s.dlog(mgcRatio(s)).Add(s.el(nil, s.th)))
	})
}

// TestMixedLogTermsAnswer: the one exact check of g + Σ c_i·log(u_i) against f accepts the
// antiderivative and nothing else. A coefficient that is not a constant, a zero argument and a
// wrong term must each be refused: with u = 0 the identity (f − D(g))·u = c·D(u) holds for every
// f, and c·log(u) has the derivative c·D(u)/u only for a constant c.
func TestMixedLogTermsAnswer(t *testing.T) {
	one := polynomial.NewRationalOne()
	s := mgcNestedCurve(t, mgcLog, 1)
	u, v := s.el(s.x.Neg(), one), s.el(s.x, one)
	g := s.el(nil, s.x) // x·y
	f := s.deriv(g).Add(s.dlog(u).Scale(mrRat(2, 1))).Add(s.dlog(v).Scale(mrRat(-3, 1)))
	b := s.basis()
	_, h, err := HermiteReduceWithField(f, b, s.D, s.field)
	if err != nil || h == nil {
		t.Fatalf("Hermite reduction: %v", err)
	}
	res := newMixedCurveResidues(h, s.D, s.field)
	if res == nil || !res.nonzeroResidue() {
		t.Fatalf("residue data: %+v", res)
	}
	term := func(c *polynomial.RationalFunc, arg *AlgebraicFunction) LogTerm {
		return LogTerm{Coeff: c, Argument: arg}
	}
	good := []LogTerm{term(mrRat(2, 1), u), term(mrRat(-3, 1), v)}
	ans, ok := mixedLogTermsAnswer(res, f, g, good, s.D, s.field)
	if !ok || ans == nil || !ans.IsElementary || !ans.VerifiedExactly || len(ans.LogTerms) != 2 {
		t.Fatalf("the antiderivative was refused: ok = %v, %+v", ok, ans)
	}
	s.requireAntiderivative("x·y + 2·log(y − x) − 3·log(y + x)", f, ans)
	zero := s.el()
	for name, tc := range map[string]struct {
		g     *AlgebraicFunction
		terms []LogTerm
	}{
		"wrong coefficient":        {g, []LogTerm{term(mrRat(2, 1), u), term(mrRat(3, 1), v)}},
		"missing rational part":    {zero, good},
		"missing term":             {g, good[:1]},
		"zero argument":            {g, []LogTerm{term(mrRat(2, 1), u), term(mrRat(-3, 1), v), term(one, zero)}},
		"coefficient not constant": {g, []LogTerm{term(mrRat(2, 1), u), term(mrRat(-3, 1), v), term(s.x, s.el(one))}},
		"no terms":                 {g, nil},
	} {
		if ans, ok := mixedLogTermsAnswer(res, f, tc.g, tc.terms, s.D, s.field); ok || ans != nil {
			t.Errorf("%s: accepted", name)
		}
	}
	if ans, ok := mixedLogTermsAnswer(nil, f, g, good, s.D, s.field); ok || ans != nil {
		t.Error("accepted without the residue data that certifies the field")
	}

	// The value at a point refutes a wrong candidate and says nothing about a right one.
	derivs := []*AlgebraicFunction{s.deriv(u), s.deriv(v)}
	left := f.Add(s.deriv(g).Scale(mrRat(-1, 1)))
	if mixedLogIdentityRefutedAtPoint(res.in, left, good, derivs) {
		t.Error("the point test refuted the antiderivative")
	}
	if !mixedLogIdentityRefutedAtPoint(res.in, f, good, derivs) {
		t.Error("the point test did not refute a candidate without its rational part")
	}
	// An error that vanishes at the point: W = (x − x0)·y·u·v is not zero, the point test cannot
	// see it, and the exact identity must refuse it.
	x0 := mxRationalPoint([]string{"theta", "x"}, 0)["x"]
	hidden := f.Add(s.el(nil, s.x.Sub(polynomial.NewRationalConst(x0))))
	if mixedLogIdentityRefutedAtPoint(res.in, hidden.Add(s.deriv(g).Scale(mrRat(-1, 1))), good, derivs) {
		t.Fatal("setup: the error does not vanish at the point of the first try")
	}
	if ans, ok := mixedLogTermsAnswer(res, hidden, g, good, s.D, s.field); ok || ans != nil {
		t.Error("an error that vanishes at the test point was accepted")
	}
}

// TestMixedCurveResiduesNonzeroResidue: D(x·y) has simple poles at the branch places and no
// residue there, so R(z) is a power of z; a logarithmic derivative has a nonzero one.
func TestMixedCurveResiduesNonzeroResidue(t *testing.T) {
	s := mgcNestedCurve(t, mgcLog, 1)
	exact := newMixedCurveResidues(s.deriv(s.el(nil, s.x)), s.D, s.field)
	if exact == nil || exact.nonzeroResidue() {
		t.Fatalf("D(x·y): residue data %+v, want data with every residue 0", exact)
	}
	if log := newMixedCurveResidues(s.dlog(mgcRatio(s)), s.D, s.field); log == nil || !log.nonzeroResidue() {
		t.Fatalf("D(u)/u: residue data %+v, want a nonzero residue", log)
	}
	var none *mixedCurveResidues
	if none.nonzeroResidue() {
		t.Fatal("no residue data reported a nonzero residue")
	}
}

// TestMixedExponentialIntegrandCriterion: Prop 2.9 applied to f as it stands, the last step of
// the exponential driver on a general curve when no residue could be read from the remainder.
func TestMixedExponentialIntegrandCriterion(t *testing.T) {
	s := mgcNestedCurve(t, mgcExp, 1)
	res, ok := mixedExponentialIntegrandCriterion(mgcControl(s), s.D, s.field, nil)
	s.requireProp29("control", res, ok)
	if res, ok := mixedExponentialIntegrandCriterion(s.dlog(mgcRatio(s)), s.D, s.field, nil); ok || res != nil {
		t.Fatalf("a logarithmic derivative got a verdict: %+v", res)
	}
	if res, ok := mixedExponentialIntegrandCriterion(s.el(nil, s.x), s.D, s.field, nil); ok || res != nil {
		t.Fatalf("an integrand without a pole got a verdict: %+v", res)
	}
}
