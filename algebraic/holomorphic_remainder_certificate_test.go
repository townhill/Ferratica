package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the holomorphic-remainder non-elementarity certificate (Ferratica-c557, part b,
// algebraic/holomorphic_remainder_certificate.go).
//
// The motivating family. On y^3 = 1 + x^3, int y/(1 + k x^3)^2 dx = int (1+x^3)^(1/3)/(1+kx^3)^2 dx.
// For k = 2 the residue pipeline builds residue-correct candidate log terms L, but h - L' is NOT
// zero: it is y/(6(1+x^3)) = dx/(6 y^2), the holomorphic differential of the Fermat cubic. A nonzero
// holomorphic differential is never exact, so (Liouville + Trager Lemma 4.4, p.269) the integral is
// not elementary whatever the terms were. The certificate proves exactly that, from four exact
// checks on Delta = h - L'.

// holoTraceCollector records trace steps so an end-to-end test can see which core route answered.
type holoTraceCollector struct{ steps []string }

func (t *holoTraceCollector) AddStep(title, description, formula string) {
	t.steps = append(t.steps, title+"|"+description)
}
func (t *holoTraceCollector) PushSection(string)        {}
func (t *holoTraceCollector) PopSection()               {}
func (t *holoTraceCollector) SetIntegrationVar(string)  {}
func (t *holoTraceCollector) GetIntegrationVar() string { return "x" }
func (t *holoTraceCollector) Progress(string)           {}

func (t *holoTraceCollector) find(prefix string) string {
	for _, s := range t.steps {
		if strings.HasPrefix(s, prefix) {
			return s
		}
	}
	return ""
}

// holoCandidateRemainder runs the lattice pipeline on a c557 fixture and returns the typed
// candidate terms and the remainder Delta = h - sum dlog(terms), exactly as IntegrateWithField
// hands them to the certificate.
func holoCandidateRemainder(t *testing.T, fx *lbk5Fixture) ([]LogTerm, *AlgebraicFunction) {
	t.Helper()
	_, err := IntegrateLogPart(fx.h, fx.basis, fx.D, fx.field, nil)
	var eg *ElementaryGeneratorUnsupportedError
	if !errors.As(err, &eg) || len(eg.CandidateTerms) == 0 {
		t.Fatalf("expected an elementary-generator decline carrying candidate terms, got %v", err)
	}
	omega, ok := logPartRemainderAfterTerms(fx.h, eg.CandidateTerms, fx.basis, fx.D, fx.field)
	if !ok || omega == nil {
		t.Fatalf("remainder after the candidate terms unavailable")
	}
	return eg.CandidateTerms, omega
}

// holoMonomialOverD builds  c * y^pow / den(x)  on ext.
func holoMonomialOverD(ext *AlgebraicExtension, num, den *polynomial.PolyMV, pow int) *AlgebraicFunction {
	return NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalFunc(num, den), pow), ext)
}

func holoPolyX(coeffs ...int64) *polynomial.PolyMV {
	x := polynomial.NewPolyVar("x")
	out := polyConst(0)
	for e, c := range coeffs {
		term := polyConst(c)
		for i := 0; i < e; i++ {
			term = term.Mul(x)
		}
		out = out.Add(term)
	}
	return out
}

// holoBasis returns the integral basis and plain d/dx for y^n = M(x).
func holoBasis(t *testing.T, M *polynomial.PolyMV, n int) (*AlgebraicExtension, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	ext := lbk5Extension(M, n)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	return ext, basis, polynomial.CreateBaseDiffOperator("x")
}

// TestHolomorphicRemainder_CertifiesTheMotivatingFamily: the certified Delta of the k = 2 integrand
// is EXACTLY y/(6(1+x^3)) (and y/(3(1+x^3)) for the 4/3 power), R(Z) is a pure monomial of degree
// n*deg D = 9 against the full squarefree D, and the infinity bound is tight (beta = 2 = 1 + 1/1).
func TestHolomorphicRemainder_CertifiesTheMotivatingFamily(t *testing.T) {
	cases := []struct {
		name   string
		numer4 bool
		want   int64 // Delta = y / (want * (1 + x^3))
	}{
		{"(1+x^3)^(1/3)/(1+2x^3)^2", false, 6},
		{"(1+x^3)^(4/3)/(1+2x^3)^2", true, 3},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			fx := lbk5Cubic(t, 2, tc.numer4)
			_, omega := holoCandidateRemainder(t, fx)

			expected := holoMonomialOverD(fx.basis.Extension, polyConst(1), holoPolyX(tc.want, 0, 0, tc.want), 1)
			diff := omega.Add(expected.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
			if !algebraicFunctionIsZero(diff) {
				t.Fatalf("Delta = %s, want y/(%d(1+x^3))", omega.Rep.String(), tc.want)
			}

			cert, reason := certifyHolomorphicRemainderWithReason(omega, fx.basis, fx.D, fx.field)
			if cert == nil {
				t.Fatalf("not certified: %s", reason)
			}
			if cert.Denominator.Degree() != 3 || cert.ResidueDegree != 9 || cert.ResiduePolynomial == nil {
				t.Fatalf("D degree %d, residue degree %d (R=%v), want 3 and 9", cert.Denominator.Degree(), cert.ResidueDegree, cert.ResiduePolynomial)
			}
			if len(cert.InfinityBounds) != 1 {
				t.Fatalf("want one infinity segment, got %d", len(cert.InfinityBounds))
			}
			ib := cert.InfinityBounds[0]
			if ib.ValuationY.Cmp(big.NewRat(-1, 1)) != 0 || ib.Q != 1 ||
				ib.Beta.Cmp(big.NewRat(2, 1)) != 0 || ib.Threshold.Cmp(big.NewRat(2, 1)) != 0 {
				t.Fatalf("infinity bound: v(y)=%s q=%d beta=%s threshold=%s, want -1, 1, 2, 2",
					ib.ValuationY, ib.Q, ib.Beta, ib.Threshold)
			}
			if !strings.Contains(cert.Description, "Liouville") || len(cert.SourceCitations) == 0 {
				t.Fatalf("certificate carries no audit text: %q", cert.Description)
			}
			t.Logf("R(Z) = %s; %s", cert.ResiduePolynomial.String(), cert.Description)

			// The public entry point agrees.
			if c2, ok, err := CertifyHolomorphicRemainder(omega, fx.basis, fx.D, fx.field); err != nil || !ok || c2 == nil {
				t.Fatalf("CertifyHolomorphicRemainder: ok=%v err=%v", ok, err)
			}
		})
	}
}

// TestHolomorphicRemainder_ResiduePolynomialMatchesDirectNestedResultant checks the monomial
// claim against the literal formula (7), R(Z) = res_X(res_Y(Z D'(X) - g(X,Y), F(X,Y)), D(X)),
// computed with bivariate resultants and no interpolation, for g = y, D = 6x^3 + 6, F = y^3 - x^3 - 1.
func TestHolomorphicRemainder_ResiduePolynomialMatchesDirectNestedResultant(t *testing.T) {
	x, z := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("z")
	one := polyConst(1)
	rf := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	Dx := holoPolyX(6, 0, 0, 6)
	DPrimeX := holoPolyX(0, 0, 18) // 18 x^2
	// Z D'(X) - Y, as a polynomial in Y with coefficients in Q[x, z].
	P1 := polynomial.NewPolyOverFieldConst(rf(z.Mul(DPrimeX))).
		Add(polynomial.NewPolyOverFieldMonomial("y", rf(polyConst(-1)), 1))
	F := polynomial.NewPolyOverFieldMonomial("y", rf(one), 3).
		Add(polynomial.NewPolyOverFieldConst(rf(holoPolyX(-1, 0, 0, -1))))
	inner, err := polynomial.Resultant(P1, F)
	if err != nil || inner == nil || inner.Const == nil {
		t.Fatalf("inner resultant: %v %v", inner, err)
	}
	innerX := polynomial.RationalFuncToPolyOverField(inner.Const, "x")
	DX, err := polynomial.PolyMVToPolyOverFieldByVar(Dx, "x")
	if err != nil {
		t.Fatal(err)
	}
	outer, err := polynomial.Resultant(innerX, DX)
	if err != nil || outer == nil || outer.Const == nil {
		t.Fatalf("outer resultant: %v %v", outer, err)
	}
	Rz := polynomial.RationalFuncToPolyOverField(outer.Const, "z")
	k, ok := holomorphicPureMonomialExponent(Rz, nil)
	if !ok || k != 9 {
		t.Fatalf("direct nested resultant R(Z) = %s, want c*Z^9", Rz.String())
	}
	_ = x
}

// TestHolomorphicRemainder_TamperedTermsAreNotCertified: a wrong L is only a proposal. Scaling one
// candidate term's coefficient leaves nonzero residues in Delta, so check (2) refuses and no
// verdict is given.
func TestHolomorphicRemainder_TamperedTermsAreNotCertified(t *testing.T) {
	fx := lbk5Cubic(t, 2, false)
	terms, good := holoCandidateRemainder(t, fx)
	if c, reason := certifyHolomorphicRemainderWithReason(good, fx.basis, fx.D, fx.field); c == nil {
		t.Fatalf("control (untampered terms) must certify: %s", reason)
	}
	for _, scale := range []int64{2, 3, -1} {
		for ti := range terms {
			tampered := append([]LogTerm(nil), terms...)
			tm := tampered[ti]
			if tm.RootCoeffPoly == nil {
				t.Fatalf("term %d has no RootCoeffPoly to scale", ti)
			}
			tm.RootCoeffPoly = tm.RootCoeffPoly.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(scale, 1))))
			tampered[ti] = tm
			omega, ok := logPartRemainderAfterTerms(fx.h, tampered, fx.basis, fx.D, fx.field)
			if !ok {
				t.Fatalf("scale %d term %d: remainder unavailable", scale, ti)
			}
			cert, reason := certifyHolomorphicRemainderWithReason(omega, fx.basis, fx.D, fx.field)
			if cert != nil {
				t.Fatalf("scale %d on term %d was certified: %s", scale, ti, cert.Description)
			}
			if !strings.HasPrefix(reason, "check 2") {
				t.Errorf("scale %d on term %d declined at %q, want check 2 (nonzero residues)", scale, ti, reason)
			}
		}
	}
}

// TestHolomorphicRemainder_PoleAtInfinityDeclines: holomorphic at every finite place but with a
// pole at infinity. On y^3 = 1 + x^3 (one infinity segment, v_t(y) = -1):
//
//	x*y      (D = 1):        beta = -2
//	y^2/(1+x^3) = dx/y:      beta = 3 - 2 = 1 < 2
//	x^2 y/(1+x^3):           beta = 1 - 1 = 0
func TestHolomorphicRemainder_PoleAtInfinityDeclines(t *testing.T) {
	M := holoPolyX(1, 0, 0, 1)
	ext, basis, D := holoBasis(t, M, 3)
	cases := []struct {
		name string
		f    *AlgebraicFunction
	}{
		{"x*y", holoMonomialOverD(ext, holoPolyX(0, 1), polyConst(1), 1)},
		{"y^2/(1+x^3) = dx/y", holoMonomialOverD(ext, polyConst(1), M, 2)},
		{"x^2*y/(1+x^3)", holoMonomialOverD(ext, holoPolyX(0, 0, 1), M, 1)},
	}
	for _, tc := range cases {
		cert, reason := certifyHolomorphicRemainderWithReason(tc.f, basis, D)
		if cert != nil {
			t.Errorf("%s: certified although Delta dx has a pole at infinity: %s", tc.name, cert.Description)
			continue
		}
		if !strings.HasPrefix(reason, "check 3") {
			t.Errorf("%s: declined at %q, want check 3", tc.name, reason)
		}
	}
	// Positive control on the same curve: y/(1+x^3) = dx/y^2 is holomorphic.
	good := holoMonomialOverD(ext, polyConst(1), M, 1)
	if cert, reason := certifyHolomorphicRemainderWithReason(good, basis, D); cert == nil {
		t.Errorf("dx/y^2 on the Fermat cubic must certify: %s", reason)
	}
}

// TestHolomorphicRemainder_OtherChecksDecline pins the remaining refusal paths.
func TestHolomorphicRemainder_OtherChecksDecline(t *testing.T) {
	M := holoPolyX(1, 0, 0, 1)
	ext, basis, D := holoBasis(t, M, 3)
	cases := []struct {
		name   string
		f      *AlgebraicFunction
		prefix string
	}{
		// Delta = 0: check (4).
		{"zero", NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext), "check 4"},
		// Double pole over the roots of 1 + x^3: D is not squarefree, check (1).
		{"y/(1+x^3)^2", holoMonomialOverD(ext, polyConst(1), M.Mul(M), 1), "check 1"},
		// A simple pole at x = 0 over three places with residue 1/(1*3) each: nonzero residues.
		{"1/x", holoMonomialOverD(ext, polyConst(1), holoPolyX(0, 1), 0), "check 2"},
		// A simple pole with a y-dependent value at the place: g(0, y0) = y0 != 0.
		{"y/x", holoMonomialOverD(ext, polyConst(1), holoPolyX(0, 1), 1), "check 2"},
	}
	for _, tc := range cases {
		cert, reason := certifyHolomorphicRemainderWithReason(tc.f, basis, D)
		if cert != nil {
			t.Errorf("%s: certified: %s", tc.name, cert.Description)
			continue
		}
		if !strings.HasPrefix(reason, tc.prefix) {
			t.Errorf("%s: declined at %q, want %s", tc.name, reason, tc.prefix)
		}
	}
}

// TestHolomorphicRemainder_RamifiedInfinityUsesTheDenominator: on y^2 = 1 + x^3 the two sheets meet
// at infinity with e = 2 and v_t(y) = -3/2 (q = 2), so the threshold is 1 + 1/2. dx/y = y/(1+x^3) dx
// is the holomorphic differential (beta = 3 - 3/2 = 3/2, exactly on the threshold), while x dx/y is
// the second-kind differential with a pole at infinity (beta = 1/2).
func TestHolomorphicRemainder_RamifiedInfinityUsesTheDenominator(t *testing.T) {
	M := holoPolyX(1, 0, 0, 1)
	ext, basis, D := holoBasis(t, M, 2)
	good := holoMonomialOverD(ext, polyConst(1), M, 1)
	cert, reason := certifyHolomorphicRemainderWithReason(good, basis, D)
	if cert == nil {
		t.Fatalf("dx/y on y^2 = 1 + x^3 must certify: %s", reason)
	}
	ib := cert.InfinityBounds[0]
	if ib.ValuationY.Cmp(big.NewRat(-3, 2)) != 0 || ib.Q != 2 ||
		ib.Beta.Cmp(big.NewRat(3, 2)) != 0 || ib.Threshold.Cmp(big.NewRat(3, 2)) != 0 {
		t.Fatalf("v(y)=%s q=%d beta=%s threshold=%s, want -3/2, 2, 3/2, 3/2", ib.ValuationY, ib.Q, ib.Beta, ib.Threshold)
	}
	bad := holoMonomialOverD(ext, holoPolyX(0, 1), M, 1)
	if c, reason := certifyHolomorphicRemainderWithReason(bad, basis, D); c != nil || !strings.HasPrefix(reason, "check 3") {
		t.Fatalf("x dx/y has a pole at infinity and must decline at check 3: cert=%v reason=%q", c != nil, reason)
	}
}

// TestHolomorphicRemainder_NewtonDataMatchesReciprocalModel cross-checks the degree-based valuations
// against the independent coefficient table of buildScaledReciprocalModel (t^{mn} F(1/t, Y/t^m)).
func TestHolomorphicRemainder_NewtonDataMatchesReciprocalModel(t *testing.T) {
	cases := []struct {
		M *polynomial.PolyMV
		n int
	}{
		{holoPolyX(1, 0, 0, 1), 3},
		{holoPolyX(1, 0, 0, 1), 2},
		{holoPolyX(2, 0, 1), 3},
		{holoPolyX(-1, 3, -3, 1), 3},
		{holoPolyX(0, 1, -1), 4},
	}
	for _, tc := range cases {
		ext := lbk5Extension(tc.M, tc.n)
		model, ok := buildScaledReciprocalModel(ext)
		if !ok {
			t.Fatalf("reciprocal model unavailable for %s", ext.MinimalPoly.String())
		}
		allowed := map[string]bool{"x": true}
		aDeg, okF := holomorphicMinimalPolyDegrees(ext, allowed)
		if !okF {
			t.Fatalf("minimal polynomial degrees unavailable")
		}
		m, vals := holomorphicNewtonData(aDeg, tc.n)
		if m != model.Scale {
			t.Errorf("%s: m = %d, reciprocal model says %d", ext.MinimalPoly.String(), m, model.Scale)
		}
		for j := 0; j <= tc.n; j++ {
			want := -1
			if model.Coeffs[j] != nil {
				want = ratSliceLowestNonzero(model.Coeffs[j])
			}
			if vals[j] != want {
				t.Errorf("%s: v_t(G_%d) = %d, reciprocal model says %d", ext.MinimalPoly.String(), j, vals[j], want)
			}
		}
	}
}

// TestHolomorphicRemainder_ParametricCoefficientField: the valuations and the residue test only use
// degrees in x, so a symbolic K = Q(a, b) is supported. y/(a + b x^3) on y^3 = a + b x^3 is
// dx/y^2, holomorphic for all a, b; x*y/(a + b x^3) has a pole at infinity.
func TestHolomorphicRemainder_ParametricCoefficientField(t *testing.T) {
	x, a, b := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("a"), polynomial.NewPolyVar("b")
	M := b.Mul(x).Mul(x).Mul(x).Add(a)
	ext := lbk5Extension(M, 3)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	D.ConstantVars = map[string]bool{"a": true, "b": true}

	good := holoMonomialOverD(ext, polyConst(1), M, 1)
	cert, reason := certifyHolomorphicRemainderWithReason(good, basis, D)
	if cert == nil {
		t.Fatalf("parametric dx/y^2 must certify: %s", reason)
	}
	if cert.ResidueDegree != 9 {
		t.Fatalf("residue degree %d, want 9", cert.ResidueDegree)
	}
	bad := holoMonomialOverD(ext, holoPolyX(0, 1), M, 1)
	if c, reason := certifyHolomorphicRemainderWithReason(bad, basis, D); c != nil || !strings.HasPrefix(reason, "check 3") {
		t.Fatalf("parametric x*y/(a+b x^3): cert=%v reason=%q, want a check 3 decline", c != nil, reason)
	}
	// An undeclared parameter is an unknown variable, not a constant: decline, never a verdict.
	D2 := polynomial.CreateBaseDiffOperator("x")
	if c, reason := certifyHolomorphicRemainderWithReason(good, basis, D2); c != nil || !strings.HasPrefix(reason, "scope") {
		t.Fatalf("undeclared parameters must decline with a scope reason: cert=%v reason=%q", c != nil, reason)
	}
}

// TestHolomorphicRemainder_NilpotentCrossCheck exercises the independent nilpotency test directly:
// g = y is nilpotent modulo (x^3 + 1, y^3 - x^3 - 1) (y^3 = x^3 + 1 = 0 there), g = 1 and g = y + 1 are not.
func TestHolomorphicRemainder_NilpotentCrossCheck(t *testing.T) {
	M := holoPolyX(1, 0, 0, 1)
	ext := lbk5Extension(M, 3)
	aPolys, ok := holomorphicMinimalPolyCoefficients(ext)
	if !ok {
		t.Fatal("coefficients")
	}
	Dpoly, err := polynomial.PolyMVToPolyOverFieldByVar(M, "x")
	if err != nil {
		t.Fatal(err)
	}
	mk := func(c0, c1 int64) []*polynomial.PolyOverField {
		out := []*polynomial.PolyOverField{polynomial.NewPolyOverFieldZero(), polynomial.NewPolyOverFieldZero(), polynomial.NewPolyOverFieldZero()}
		if c0 != 0 {
			out[0] = polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c0, 1)))
		}
		if c1 != 0 {
			out[1] = polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c1, 1)))
		}
		return out
	}
	if !holomorphicNilpotentModulo(mk(0, 1), aPolys, Dpoly, 3) {
		t.Errorf("y must be nilpotent modulo (x^3+1, y^3-x^3-1)")
	}
	if holomorphicNilpotentModulo(mk(1, 0), aPolys, Dpoly, 3) {
		t.Errorf("1 is not nilpotent")
	}
	if holomorphicNilpotentModulo(mk(1, 1), aPolys, Dpoly, 3) {
		t.Errorf("y + 1 is a unit modulo a nilpotent, not nilpotent")
	}
	if holomorphicNilpotentModulo(mk(0, 0), aPolys, Dpoly, 3) != true {
		t.Errorf("0 is (trivially) nilpotent")
	}
}

// TestHolomorphicRemainder_CoreResultCarriesTheCertificate: IntegrateWithField itself (the core,
// before any special-function replacement) returns a NON-elementary result carrying the new
// certificate, whose reason and semantics survive the algebraic -> polynomial boundary.
func TestHolomorphicRemainder_CoreResultCarriesTheCertificate(t *testing.T) {
	fx := lbk5Cubic(t, 2, false)
	res, err := IntegrateWithField(fx.f, fx.basis, fx.D, fx.field)
	if err != nil || res == nil {
		t.Fatalf("IntegrateWithField: res=%v err=%v", res, err)
	}
	if res.IsElementary {
		t.Fatalf("a non-elementary integral was reported elementary")
	}
	if res.Certificate == nil || res.Certificate.HolomorphicRemainder == nil {
		t.Fatalf("no holomorphic-remainder certificate on the core result: %+v", res.Certificate)
	}
	if reason := certifiedNonElementaryReason(res); !strings.Contains(reason, "certified_non_elementary_holomorphic_remainder") {
		t.Fatalf("reason %q does not carry the status token", reason)
	}
	if sem := certifiedNonElementarySemantics(res); sem != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("semantics %q, want proved_non_elementary", sem)
	}
	if len(res.LogTerms) == 0 {
		t.Errorf("the candidate log terms should be kept on the result")
	}
}

// TestHolomorphicRemainder_EndToEnd goes through polynomial.IntegrateString (a stage test alone does
// not prove reachability): the trace of the algebraic core must show the new certificate's verdict
// for the torsion-family members with a nonzero first-kind remainder, while the elementary members
// of the same family must not touch it. The public answer for the non-elementary members is the
// AppellF1 special-function antiderivative (the post-failure route replaces the core's outcome, as
// it does for the multi-place mixed-residue-lattice certificate), never an elementary primitive.
func TestHolomorphicRemainder_EndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		certified bool
	}{
		{"(1+x^3)^(1/3)/(1+2*x^3)^2", true},
		{"(1+x^3)^(4/3)/(1+2*x^3)^2", true},
		// Elementary members of the ad = 2bc family (multi_place_generators_e2e_test.go): the
		// certificate must never fire on them.
		{"1/((1+2*x^3)*(1+x^3)^(2/3))", false},
		{"1/((1+16*x^3)*(1+8*x^3)^(2/3))", false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			tr := &holoTraceCollector{}
			out, err := polynomial.IntegrateString(tc.integrand, "x", tr)
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			t.Logf("answer: %s", out)
			verdict := tr.find("Certified verdict|certified_non_elementary_holomorphic_remainder")
			step := tr.find("Holomorphic remainder|")
			if tc.certified {
				if verdict == "" || step == "" {
					t.Fatalf("the algebraic core did not certify via the holomorphic remainder; trace: %v", tr.steps)
				}
				if !strings.Contains(verdict, "Delta = (y1)/(") {
					t.Errorf("unexpected certified remainder in %q", verdict)
				}
				if strings.Contains(out, "log(") {
					t.Errorf("a non-elementary integral was printed as an elementary primitive: %s", out)
				}
			} else {
				if verdict != "" || step != "" {
					t.Fatalf("the certificate fired on an ELEMENTARY integral: %s", verdict)
				}
				if !strings.Contains(out, "log(") && !strings.Contains(out, "Sum") && !strings.Contains(out, "RootSum") {
					t.Errorf("expected an elementary answer, got %s", out)
				}
			}
		})
	}
}

// TestHolomorphicRemainder_ParametricEndToEnd: the parametric integrand is declined by the core
// BEFORE the candidate-terms branch ("branch-blind norm-gcd log argument" over Q(a, b)), so the
// new certificate is not reached and the answer is the special-function antiderivative. The pin is
// that it never becomes a wrong verdict: no certificate fires and no elementary primitive appears.
func TestHolomorphicRemainder_ParametricEndToEnd(t *testing.T) {
	tr := &holoTraceCollector{}
	out, err := polynomial.IntegrateString("(a+b*x^3)^(1/3)/(a+2*b*x^3)^2", "x", tr)
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	t.Logf("answer: %s", out)
	if strings.Contains(out, "log(") {
		t.Errorf("a non-elementary integral printed as an elementary primitive: %s", out)
	}
	if v := tr.find("Certified verdict|certified_non_elementary_holomorphic_remainder"); v != "" {
		// Reaching it would be correct (the integral is non-elementary); record, do not fail.
		t.Logf("the parametric integrand now reaches the certificate: %s", v)
	}
}
