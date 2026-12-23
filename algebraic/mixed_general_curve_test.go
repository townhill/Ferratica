package algebraic

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Shared harness for the general (non-radical) mixed curves of Ferratica-6nbz4.

type mgcKind int

const (
	mgcLog    mgcKind = iota // θ = log x over k = Q(x)
	mgcExp                   // θ = exp x over k = Q(x)
	mgcLogExp                // θ = log x over k = Q(x, E), E = exp x
	mgcExpExp                // θ = exp E over k = Q(x, E), E = exp x
	mgcLogLog                // θ = log E over k = Q(x, E), E = log x
)

// mgcSetting builds K = k(θ)[y]/(F) for the F that build returns; E is the lower generator of k
// named in the kind, and nil when k = Q(x).
func mgcSetting(t *testing.T, kind mgcKind, n int, build func(x, th, E *polynomial.RationalFunc) *polynomial.PolyOverField) *mrTestSetting {
	t.Helper()
	s := &mrTestSetting{t: t, n: n, x: mrVar("x"), th: mrVar("theta"), field: polynomial.NewDifferentialField("x")}
	var E *polynomial.RationalFunc
	var err error
	switch kind {
	case mgcExp:
		err = s.field.AddExpExtension(s.x, "theta")
	case mgcLogExp:
		E = mrVar("E")
		if err = s.field.AddExpExtension(s.x, "E"); err == nil {
			err = s.field.AddLogExtension(s.x, "theta")
		}
	case mgcExpExp:
		E = mrVar("E")
		if err = s.field.AddExpExtension(s.x, "E"); err == nil {
			err = s.field.AddExpExtension(E, "theta")
		}
	case mgcLogLog:
		E = mrVar("E")
		if err = s.field.AddLogExtension(s.x, "E"); err == nil {
			err = s.field.AddLogExtension(E, "theta")
		}
	default:
		err = s.field.AddLogExtension(s.x, "theta")
	}
	if err != nil {
		t.Fatalf("field tower: %v", err)
	}
	F := build(s.x, s.th, E)
	if err := s.field.AddAlgebraicExtension(F, "y"); err != nil {
		t.Fatalf("algebraic extension: %v", err)
	}
	s.ext = NewAlgebraicExtension(F, "theta", "y")
	s.D = s.field.DerivOp
	return s
}

// mgcPoly is Σ coeffs[i]·y^i.
func mgcPoly(coeffs ...*polynomial.RationalFunc) *polynomial.PolyOverField {
	p := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffs {
		switch {
		case c == nil || c.IsZero():
		case i == 0:
			p = p.Add(polynomial.NewPolyOverFieldConst(c))
		default:
			p = p.Add(polynomial.NewPolyOverFieldMonomial("y", c, i))
		}
	}
	return p
}

// mgcNestedCurve is y^4 − 2x·y^2 + x^2 − x − θ^e: y = sqrt(x + sqrt(x + θ^e)).
func mgcNestedCurve(t *testing.T, kind mgcKind, e int) *mrTestSetting {
	return mgcSetting(t, kind, 4, func(x, th, _ *polynomial.RationalFunc) *polynomial.PolyOverField {
		g := th
		for i := 1; i < e; i++ {
			g = g.Mul(th)
		}
		return mgcPoly(x.Mul(x).Sub(x).Sub(g), nil, x.Mul(mrRat(-2, 1)), nil, polynomial.NewRationalOne())
	})
}

func (s *mrTestSetting) dlog(u *AlgebraicFunction) *AlgebraicFunction {
	return s.deriv(u).Mul(s.inv(u))
}

func (s *mrTestSetting) basis() *IntegralBasis {
	s.t.Helper()
	b, err := ComputeIntegralBasis(s.ext)
	if err != nil || b == nil {
		s.t.Fatalf("integral basis: %v", err)
	}
	return b
}

// requireAntiderivative asserts a verified elementary result g + Σ c_i·log(u_i) and re-checks
// f = D(g) + Σ c_i·D(u_i)/u_i by exact differentiation. The identity is multiplied by Π u_i,
// which is not zero in the field K, so no inverse of a u_i is taken: on the large arguments the
// divisor construction returns, one inverse costs more than the rest of the test.
func (s *mrTestSetting) requireAntiderivative(name string, f *AlgebraicFunction, res *IntegrationResult) {
	s.t.Helper()
	if res == nil || !res.IsElementary || !res.VerifiedExactly {
		s.t.Fatalf("%s: expected a verified elementary result, got %+v", name, res)
	}
	if len(res.ArctanTerms) > 0 {
		s.t.Fatalf("%s: unexpected arctangent terms", name)
	}
	rest := f
	if res.RationalPart != nil && res.RationalPart.Rep != nil {
		rest = rest.Add(s.deriv(res.RationalPart).Scale(mrRat(-1, 1)))
	}
	for _, term := range res.LogTerms {
		if term.Coeff == nil || term.Argument == nil || term.CoeffPoly != nil || s.isZero(term.Argument) {
			s.t.Fatalf("%s: unexpected log term shape %+v", name, term)
		}
	}
	// rest·Π u_i − Σ_i c_i·D(u_i)·Π_{j≠i} u_j
	sum := rest
	for _, term := range res.LogTerms {
		sum = sum.Mul(term.Argument)
	}
	for i, term := range res.LogTerms {
		part := s.deriv(term.Argument).Scale(term.Coeff).Scale(mrRat(-1, 1))
		for j, other := range res.LogTerms {
			if j != i {
				part = part.Mul(other.Argument)
			}
		}
		sum = sum.Add(part)
	}
	if !s.isZero(sum) {
		s.t.Fatalf("%s: the returned antiderivative does not differentiate to f", name)
	}
}

// TestMixedResultantCriterionGeneralCurve_BronsteinExample reproduces the first example of the
// criterion in Bronstein 1990 (pp.138-139), which is on the non-binomial curve
// y^4 − 2θ·y^2 + θ^2 − θ with θ = log x: for f = (y + θ)/(1 + θ),
// R(z) = z^4 + 4x·z^3 + 8x^2·z^2 + 8x^3·z + 5x^4, so ∫f is not elementary.
func TestMixedResultantCriterionGeneralCurve_BronsteinExample(t *testing.T) {
	s := mgcSetting(t, mgcLog, 4, func(_, th, _ *polynomial.RationalFunc) *polynomial.PolyOverField {
		return mgcPoly(th.Mul(th).Sub(th), nil, th.Mul(mrRat(-2, 1)), nil, polynomial.NewRationalOne())
	})
	one := polynomial.NewRationalOne()
	den := one.Add(s.th)
	f := s.el(s.th.Div(den), one.Div(den))
	T := polynomial.NewPolyOverFieldMonomial("theta", one, 1).Add(polynomial.NewPolyOverFieldConst(one))

	in, why := newMixedResultantInput(f, T, s.D, s.field)
	if in == nil {
		t.Fatalf("the general curve was declined: %s", why)
	}
	R, why := in.residuePolynomial()
	if R == nil {
		t.Fatalf("R(z): %s", why)
	}
	want := []*polynomial.RationalFunc{mrRat(5, 1), mrRat(8, 1), mrRat(8, 1), mrRat(4, 1), mrRat(1, 1)}
	lc := R.LeadingCoeff()
	got := coeffsFromPoly(R, 5)
	xPow := s.x.Mul(s.x).Mul(s.x).Mul(s.x)
	for i := 0; i <= 4; i++ {
		if !got[i].Div(lc).Sub(want[i].Mul(xPow)).Simplify().IsZero() {
			t.Fatalf("coefficient of z^%d in R/lc(R) is %v, want %v·x^%d", i, got[i].Div(lc), want[i], 4-i)
		}
		xPow = xPow.Div(s.x)
	}
	cert, why := certifyMixedResultantCriterion(f, T, s.D, s.field)
	if cert == nil {
		t.Fatalf("Prop 2.9 did not fire: %s", why)
	}
	if cert.Radicand != "" || cert.DefiningPolynomial == "" || cert.Irreducibility == "" || cert.Degree != 4 {
		t.Fatalf("the certificate does not describe a general curve: %+v", cert)
	}
	if !strings.Contains(cert.Proof, "not a radical") {
		t.Fatalf("the proof text does not state the general-curve hypotheses: %q", cert.Proof)
	}
}

// TestMixedResiduePolynomialFromReducedNorm: the two shortcuts of the residue polynomial are
// exact. The norm N from the traces of the powers of A is res_y(F, A − z·T') itself, and R(z)
// from N reduced modulo T is res_θ(N, T) itself, sign and leading-coefficient factor included
// (Lang IV §8 (2)-(3)): on a general curve, on radical curves of even and odd degree, for deg T
// odd and even, and for a T that is not monic.
func TestMixedResiduePolynomialFromReducedNorm(t *testing.T) {
	one := polynomial.NewRationalOne()
	thetaPoly := func(coeffs ...*polynomial.RationalFunc) *polynomial.PolyOverField {
		p := polynomial.NewPolyOverFieldZero()
		for i, c := range coeffs {
			if c != nil {
				p = p.Add(polynomial.NewPolyOverFieldMonomial("theta", c, i))
			}
		}
		return p
	}
	type fixture struct {
		name string
		s    *mrTestSetting
		f    *AlgebraicFunction
		T    *polynomial.PolyOverField
	}
	var cases []fixture
	{
		// 1/((θ − 1)·y) has poles over θ = 1 and over the norm x^2 − x − θ of y.
		s := mgcNestedCurve(t, mgcLog, 1)
		T, why := mixedPoleDenominator(mgcControl(s), "theta")
		if T == nil || T.Degree() != 2 {
			t.Fatalf("pole denominator of the control: %v %s", T, why)
		}
		cases = append(cases, fixture{"general curve, T = (θ − 1)(θ − x^2 + x)", s, mgcControl(s), T})
		// θ = x^2 − x is a branch point of y (F = y^2·(y^2 − 2x) there) and θ = 1 is not, so T
		// is split and the product over its two factors is exercised.
		in, why := newMixedResultantInput(mgcControl(s), T, s.D, s.field)
		if in == nil {
			t.Fatalf("input declined: %s", why)
		}
		dense, err := mxFromPolyOverField(T, "theta")
		if err != nil || len(in.poleFactors(dense)) != 2 {
			t.Fatalf("expected T to split at the branch point: %v (%v)", in.poleFactors(dense), err)
		}
	}
	{
		// y^2 = θ^3 + x: f = (y + x)/(θ^2 − x) has the quadratic pole denominator θ^2 − x.
		s := newMRTestSetting(t, true, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return th.Mul(th).Mul(th).Add(x)
		})
		den := s.th.Mul(s.th).Sub(s.x)
		cases = append(cases, fixture{"radical curve, T = θ^2 − x", s, s.el(s.x.Div(den), one.Div(den)), thetaPoly(s.x.Neg(), nil, one)})
	}
	{
		// The same curve with T = θ − x: N = (x − z·T')^2 − θ^3 − x has degree 3 and a constant
		// remainder, so the sign (−1)^{3·1} of the identity is exercised.
		s := newMRTestSetting(t, true, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return th.Mul(th).Mul(th).Add(x)
		})
		den := s.th.Sub(s.x)
		cases = append(cases, fixture{"radical curve, T = θ − x", s, s.el(s.x.Div(den), one.Div(den)), thetaPoly(s.x.Neg(), one)})
	}
	{
		// The same curve over exp, with the cubic 2x·θ^3 + θ − x, which is not monic.
		s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return th.Mul(th).Mul(th).Add(x)
		})
		den := s.x.Mul(mrRat(2, 1)).Mul(s.th).Mul(s.th).Mul(s.th).Add(s.th).Sub(s.x)
		cases = append(cases, fixture{"radical curve, T = 2x·θ^3 + θ − x", s, s.el(one.Div(den), s.th.Div(den)),
			thetaPoly(s.x.Neg(), one, nil, s.x.Mul(mrRat(2, 1)))})
	}
	signChanges := false
	{
		// y^3 = θ^2 + x: an odd degree in y, so the sign (−1)^n of the norm is exercised.
		s := newMRTestSetting(t, true, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return th.Mul(th).Add(x)
		})
		den := s.th.Sub(s.x)
		cases = append(cases, fixture{"cubic radical curve, T = θ − x", s, s.el(s.x.Div(den), one.Div(den), s.th.Div(den)), thetaPoly(s.x.Neg(), one)})
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			in, why := newMixedResultantInput(tc.f, tc.T, tc.s.D, tc.s.field)
			if in == nil {
				t.Fatalf("input declined: %s", why)
			}
			norm, why := in.residueNorm()
			if norm == nil {
				t.Fatalf("norm: %s", why)
			}
			// The norm from the traces of the powers of A is the resultant in y itself.
			tPrime, err := polyOverFieldToRationalFuncExact(in.TPrime)
			if err != nil {
				t.Fatalf("T': %v", err)
			}
			byTraces := in.residueNormByTraces(tPrime)
			byResultant, why := in.residueNormByResultant(tPrime)
			if byTraces == nil || byResultant == nil {
				t.Fatalf("norm by traces %v, by resultant %v (%s)", byTraces != nil, byResultant != nil, why)
			}
			if !byTraces.Sub(byResultant).Simplify().IsZero() {
				t.Fatalf("the norm from traces is %v, res_y is %v", byTraces.Simplify(), byResultant.Simplify())
			}
			byZ, ok := in.normModuloT(norm)
			if !ok {
				t.Fatal("the norm was not reduced modulo T")
			}
			reduced, why := in.resultantFromReducedNorm(norm, byZ)
			if reduced == nil {
				t.Fatalf("reduced route: %s", why)
			}
			direct, why := mixedResultantStep(norm, in.T)
			if direct == nil {
				t.Fatalf("direct resultant: %s", why)
			}
			if !reduced.Sub(direct).Simplify().IsZero() {
				t.Fatalf("res_θ from N mod T is %v, the resultant of N and T is %v", reduced.Simplify(), direct.Simplify())
			}
			rho := -1
			for _, nj := range byZ {
				rho = max(rho, mxDeg(nj))
			}
			drop := norm.Degree() - rho
			if drop <= 0 {
				t.Fatalf("the fixture does not reduce anything: deg N = %d, deg T = %d", norm.Degree(), in.T.Degree())
			}
			signChanges = signChanges || drop*in.T.Degree()%2 != 0
		})
	}
	if !signChanges {
		t.Fatal("no fixture has (deg N − deg r)·deg T odd: the sign of the identity is not tested")
	}
}

// TestMixedCurveIrreducibilityCertificates: the two certificates fire where they should, and a
// reducible curve gets none (so the criterion declines on it).
func TestMixedCurveIrreducibilityCertificates(t *testing.T) {
	one := polynomial.NewRationalOne()
	t.Run("Newton polygon at infinity", func(t *testing.T) {
		for _, e := range []int{1, 3} {
			s := mgcNestedCurve(t, mgcLog, e)
			d0, ok := mixedCurveInfinityNewton(s.ext.MinimalPoly, "theta", "y")
			if !ok || d0 != e {
				t.Fatalf("θ^%d: got d_0 = %d, ok = %v", e, d0, ok)
			}
		}
		// d_0 = 2 is not prime to n = 4: no certificate from the polygon.
		if _, ok := mixedCurveInfinityNewton(mgcNestedCurve(t, mgcLog, 2).ext.MinimalPoly, "theta", "y"); ok {
			t.Fatal("θ^2 under a degree-4 curve was certified totally ramified")
		}
	})
	t.Run("specialization", func(t *testing.T) {
		s := mgcNestedCurve(t, mgcLog, 2)
		if how := mixedCurveIrreducibleBySpecialization(s.ext.MinimalPoly, "theta", "y", []string{"x"}); how == "" {
			t.Fatal("y^4 − 2x·y^2 + x^2 − x − θ^2 got no specialization certificate")
		}
	})
	t.Run("reducible curve is declined", func(t *testing.T) {
		// (y^2 − θ)(y^2 − θ − x) is monic and squarefree but reducible.
		s := mgcSetting(t, mgcLog, 4, func(x, th, _ *polynomial.RationalFunc) *polynomial.PolyOverField {
			return mgcPoly(th.Mul(th.Add(x)), nil, th.Mul(mrRat(-2, 1)).Sub(x), nil, one)
		})
		F := s.ext.MinimalPoly
		if how := mixedCurveIrreducibilityCertificate(F, "theta", "y", []string{"x"}, s.ext, s.D, s.field); how != "" {
			t.Fatalf("a reducible curve was certified irreducible: %s", how)
		}
		den := s.th.Sub(one)
		f := s.el(nil, one.Div(den))
		T := polynomial.NewPolyOverFieldMonomial("theta", one, 1).Add(polynomial.NewPolyOverFieldConst(mrRat(-1, 1)))
		if in, _ := newMixedResultantInput(f, T, s.D, s.field); in != nil {
			t.Fatal("the resultant criterion accepted a reducible curve")
		}
	})
}

// mgcControl is 1/((θ − 1)·y) on y^4 − 2x·y^2 + x^2 − x − θ, i.e.
// 1/((log(x) − 1)·sqrt(x + sqrt(x + log(x)))) and its exponential analogue.
func mgcControl(s *mrTestSetting) *AlgebraicFunction {
	one := polynomial.NewRationalOne()
	return s.inv(s.el(nil, s.th.Sub(one)))
}

func TestMixedResultantCriterionGeneralCurve_Controls(t *testing.T) {
	for _, tc := range []struct {
		name string
		kind mgcKind
	}{{"log", mgcLog}, {"exp", mgcExp}} {
		t.Run(tc.name, func(t *testing.T) {
			s := mgcNestedCurve(t, tc.kind, 1)
			f := mgcControl(s)
			T, why := mixedPoleDenominator(f, "theta")
			if T == nil || T.Degree() != 2 {
				t.Fatalf("pole denominator: %v (%s)", T, why)
			}
			cert, why := certifyMixedResultantCriterion(f, T, s.D, s.field)
			if cert == nil {
				t.Fatalf("Prop 2.9 did not fire: %s", why)
			}
			if cert.BaseVar != "theta" || cert.ExtVar != "y" || cert.Degree != 4 || cert.Radicand != "" ||
				cert.DefiningPolynomial == "" || !strings.Contains(cert.Irreducibility, "Newton polygon") {
				t.Fatalf("certificate fields: %+v", cert)
			}
			// Recompute the witness: the coefficient of z^ZDegree in R/lc(R) has D ≠ 0.
			in, _ := newMixedResultantInput(f, T, s.D, s.field)
			R, _ := in.residuePolynomial()
			if R == nil || R.Degree() != 8 {
				t.Fatalf("R(z) = %v", R)
			}
			q := coeffsFromPoly(R, 9)[cert.ZDegree].Div(R.LeadingCoeff())
			if d := s.D.DerivRationalFunc(q); d == nil || d.Simplify().IsZero() {
				t.Fatalf("the witness coefficient %v is a constant", q)
			}
			// z^4 divides R: the four places over θ = x^2 − x, where y = 0, carry residue 0.
			for i, c := range coeffsFromPoly(R, 4) {
				if c != nil && !c.Simplify().IsZero() {
					t.Fatalf("coefficient of z^%d in R is %v, want 0", i, c)
				}
			}
		})
	}
}

// requireProp29 asserts a non-elementary outcome proved by the resultant criterion on a general
// curve, and re-derives the witness: the named coefficient of R/lc(R) has a nonzero derivative.
func (s *mrTestSetting) requireProp29(name string, res *IntegrationResult, ok bool) {
	s.t.Helper()
	if !ok || res == nil || res.IsElementary || !res.Certificate.provesNonElementary() {
		s.t.Fatalf("%s: expected a certified non-elementary outcome, got ok = %v, %+v", name, ok, res)
	}
	cert := res.Certificate.MixedResultantCriterion
	if cert == nil {
		s.t.Fatalf("%s: the verdict is not from Prop 2.9: %s", name, res.Certificate.Reason)
	}
	if cert.BaseVar != "theta" || cert.ExtVar != "y" || cert.Degree != s.n || cert.Radicand != "" ||
		cert.DefiningPolynomial == "" || cert.Irreducibility == "" || cert.PoleDenominator == "" {
		s.t.Fatalf("%s: certificate fields: %+v", name, cert)
	}
	if !strings.Contains(res.Certificate.Reason, "Prop 2.9") {
		s.t.Fatalf("%s: reason %q does not name Prop 2.9", name, res.Certificate.Reason)
	}
	rem := res.NonElementaryRemainder
	if rem == nil || rem.Rep == nil {
		s.t.Fatalf("%s: no remainder to re-derive the witness from", name)
	}
	T, why := mixedPoleDenominator(rem, "theta")
	if T == nil || T.Degree() < 1 {
		s.t.Fatalf("%s: pole denominator of the remainder: %s", name, why)
	}
	in, why := newMixedResultantInput(rem, T, s.D, s.field)
	if in == nil {
		s.t.Fatalf("%s: criterion input: %s", name, why)
	}
	R, why := in.residuePolynomial()
	if R == nil || R.Degree() < cert.ZDegree {
		s.t.Fatalf("%s: R(z): %s", name, why)
	}
	q := coeffsFromPoly(R, R.Degree()+1)[cert.ZDegree].Div(R.LeadingCoeff())
	if d := s.D.DerivRationalFunc(q); d == nil || d.Simplify().IsZero() {
		s.t.Fatalf("%s: the witness coefficient %v is a constant", name, q)
	}
}

// TestMixedGeneralCurveOutcome_NonElementaryControls: 1/((θ − 1)·sqrt(x + sqrt(x + θ))) has no
// elementary integral for θ = log(x) and for θ = exp(x), by Prop 2.9 on the degree-4 curve.
func TestMixedGeneralCurveOutcome_NonElementaryControls(t *testing.T) {
	for _, tc := range []struct {
		name string
		kind mgcKind
	}{{"log", mgcLog}, {"exp", mgcExp}, {"log over Q(x, exp x)", mgcLogExp}} {
		t.Run(tc.name, func(t *testing.T) {
			s := mgcNestedCurve(t, tc.kind, 1)
			res, ok := mixedGeneralCurveOutcome(mgcControl(s), s.basis(), s.D, s.field, nil)
			s.requireProp29(tc.name, res, ok)
		})
	}
}
