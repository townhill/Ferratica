package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-s3bey. On a conic w^2 = m(u) over K = Q(params), a Hermite remainder whose
// poles sit over a prime f(u) that is irreducible over K of degree 2 has residues forming a
// quadratic orbit z^2 + p0 with PARAMETRIC p0. The branch-aware log argument used to `continue`
// past every non-linear prime, so the log part fell to the branch-blind norm-gcd decline. The
// secant g_z = y - z*T(u), T = D'/A1 mod f, is Trager's building block h = (G - zD')/A1 modulo f
// (Ch.5 §5.3, printed p.277), and the lucky-norm test c*T^2 - m = lambda*f (c = z^2) proves its
// finite divisor. These tests pin quadraticSecantBranchArgument stage by stage and the log part
// that uses it, with an exact derivative check on the internal representation.

type s3beyConicFixture struct {
	ext   *AlgebraicExtension
	basis *IntegralBasis
	D     *polynomial.DiffOperator
	field *polynomial.DifferentialField
	m     *polynomial.PolyOverField // the radicand in K[x]
}

func s3beyVar(name string) *polynomial.PolyMV { return polynomial.NewPolyVar(name) }

func s3beyInt(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }

func s3beyRF(p *polynomial.PolyMV) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(p, s3beyInt(1))
}

// s3beyConic builds y^2 = m(x) over K = Q(params) with its integral basis and d/dx
// (D(y) = m'/(2y), D(param) = 0).
func s3beyConic(t *testing.T, m *polynomial.PolyMV, params ...string) s3beyConicFixture {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(s3beyRF(m).Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	field := polynomial.NewDifferentialField("x")
	D := polynomial.CreateBaseDiffOperator("x")
	for _, p := range params {
		field.DerivOp.VarDeriv[p] = polynomial.NewRationalZero()
		D.VarDeriv[p] = polynomial.NewRationalZero()
	}
	mPoly := polynomial.PolyMVToPolyOverField(m, "x")
	mPrime, err := polynomial.PolyOverFieldToRationalFuncMultivariate(formalDerivativePolyOverField(mPoly))
	if err != nil {
		t.Fatalf("m': %v", err)
	}
	D.VarDeriv["y"] = mPrime.Div(polynomial.NewRationalFunc(s3beyInt(2).Mul(s3beyVar("y")), s3beyInt(1)))
	return s3beyConicFixture{ext: ext, basis: basis, D: D, field: field, m: mPoly}
}

// s3beyYTimes is (num/den)*y in the conic's function field.
func s3beyYTimes(fx s3beyConicFixture, num, den *polynomial.PolyMV) *AlgebraicFunction {
	return NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(num, den), 1), fx.ext)
}

// s3beyOrbit is z^2 + p0 with p0 a polynomial in the parameters, in the variable z.
func s3beyOrbit(p0 *polynomial.PolyMV) *polynomial.PolyOverField {
	return polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(s3beyRF(p0)))
}

func s3beyPoly(p *polynomial.PolyMV) *polynomial.PolyOverField {
	return polynomial.PolyMVToPolyOverField(p, "x")
}

// s3beyLogPart runs IntegrateLogPart and the exact derivative check on the internal
// representation. It returns the terms; the check must report verified.
func s3beyLogPart(t *testing.T, fx s3beyConicFixture, f *AlgebraicFunction) []LogTerm {
	t.Helper()
	terms, err := IntegrateLogPart(f, fx.basis, fx.D, fx.field, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart: %v", err)
	}
	if len(terms) == 0 {
		t.Fatal("IntegrateLogPart returned no terms")
	}
	verified, mismatch, verr := verifyLogPartDerivative(f, terms, fx.basis, fx.D, fx.field)
	if verr != nil || !verified || mismatch {
		t.Fatalf("exact derivative check: verified=%v mismatch=%v err=%v terms=%v", verified, mismatch, verr, terms)
	}
	return terms
}

// The worked example of the plan: y^2 = 2a(1-x^2), D = 8d(x^4-1), numerator A1*y with
// A1 = 8A+6B+5C, pole prime f = x^2+1. T = -32 d x/A1, z^2 = -a A1^2/(256 d^2), and
// c*T^2 - m = -a A1^2/(256 d^2) * 1024 d^2 x^2/A1^2 - 2a(1-x^2) = -4a x^2 - 2a + 2a x^2 ... which
// equals -2a(x^2+1) = lambda*f with lambda = -2a.
func TestQuadraticSecantBranchArgument_WorkedExample(t *testing.T) {
	a, d := s3beyVar("a"), s3beyVar("d")
	A, B, C := s3beyVar("A"), s3beyVar("B"), s3beyVar("C")
	x := s3beyVar("x")
	m := s3beyInt(2).Mul(a).Mul(s3beyInt(1).Sub(x.Mul(x)))
	fx := s3beyConic(t, m, "a", "d", "A", "B", "C")
	A1 := s3beyInt(8).Mul(A).Add(s3beyInt(6).Mul(B)).Add(s3beyInt(5).Mul(C))

	// P(z) = 256 d^2 z^2 + a*A1^2  (non-monic on purpose: the construction normalizes).
	P := polynomial.NewPolyOverFieldMonomial("z", s3beyRF(s3beyInt(256).Mul(d).Mul(d)), 2).
		Add(polynomial.NewPolyOverFieldConst(s3beyRF(a.Mul(A1).Mul(A1))))
	Dpoly := s3beyPoly(s3beyInt(8).Mul(d).Mul(x.Mul(x).Mul(x).Mul(x).Sub(s3beyInt(1))))
	DPrime := formalDerivativePolyOverField(Dpoly)
	f := s3beyPoly(x.Mul(x).Add(s3beyInt(1)))
	Afn := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", s3beyRF(A1), 1), fx.ext)

	arg, ok := quadraticSecantBranchArgument(P, Afn, DPrime, f, fx.ext, fx.field)
	if !ok || arg == nil {
		t.Fatal("the secant construction declined on the worked example")
	}
	// g_z = y - z*T with T = -32 d x / A1, i.e. the constant term is +32 d x z / A1.
	if arg.Degree() != 1 || arg.LeadingCoeff() == nil || !arg.LeadingCoeff().IsOne() {
		t.Fatalf("g_z must be monic of y-degree 1, got %v", arg)
	}
	z := s3beyRF(s3beyVar("z"))
	wantConst := z.Mul(s3beyRF(s3beyInt(32).Mul(d).Mul(x))).Div(s3beyRF(A1))
	if !polynomial.IsZeroInField(arg.Const.Sub(wantConst), fx.field) {
		t.Fatalf("g_z constant term = %v, want %v", arg.Const, wantConst)
	}
	// The RootSum coefficient stays z: the norm -lambda*f is squarefree, so no tangent contact.
	if rc := quadraticTangentRootCoefficient(P, arg, fx.ext, fx.field); rc != nil {
		t.Fatalf("a secant argument must not be read as a tangent (coefficient %v)", rc)
	}
}

// The reproduction's Hermite remainder with the PARAMETER d in the pole denominator D = 8d(x^4-1)
// (the support factorization must still isolate the prime x^2+1 although D carries d) and a
// symbolic numerator K standing for A1 = 8A+6B+5C: the orbit is z^2 = -a K^2/(256 d^2).
func TestIntegrateLogPart_ParametricQuadraticOrbitOverQuadraticPrime(t *testing.T) {
	a, d, K, x := s3beyVar("a"), s3beyVar("d"), s3beyVar("K"), s3beyVar("x")
	m := s3beyInt(2).Mul(a).Mul(s3beyInt(1).Sub(x.Mul(x)))
	fx := s3beyConic(t, m, "a", "d", "K")
	h := s3beyYTimes(fx, K, s3beyInt(8).Mul(d).Mul(x.Mul(x).Mul(x).Mul(x).Sub(s3beyInt(1))))
	terms := s3beyLogPart(t, fx, h)
	if len(terms) != 1 || terms[0].CoeffPoly == nil || terms[0].CoeffPoly.Degree() != 2 {
		t.Fatalf("want exactly one degree-2 RootSum term, got %v", terms)
	}
	P := terms[0].CoeffPoly
	monic := P.Mul(polynomial.NewPolyOverFieldConst(P.LeadingCoeff().Inv()))
	want := s3beyRF(a.Mul(K).Mul(K)).Div(s3beyRF(s3beyInt(256).Mul(d).Mul(d)))
	if !polynomial.IsZeroInField(monic.Const.Sub(want), fx.field) {
		t.Fatalf("orbit constant term %v, want %v", monic.Const, want)
	}
	if got := terms[0].AlgArgument.String(); !strings.Contains(got, "y") {
		t.Fatalf("log argument %q does not involve y", got)
	}
}

// s3beyFamilyCase is h = k*y/D with D = g*f for a pole prime f, over y^2 = m, where g is the
// product of the branch factors of m (residue 0 there, so they carry no orbit). The numerator is a
// PARAMETER k, so the residue orbit is z^2 + p0 with p0 parametric in (a, k); wantP0 is p0 as
// derived by hand from c = m/T^2 mod f, T = D'/k, z^2 = c.
type s3beyFamilyCase struct {
	name  string
	m     func(a, x *polynomial.PolyMV) *polynomial.PolyMV
	g     func(x *polynomial.PolyMV) *polynomial.PolyMV
	f     func(x *polynomial.PolyMV) *polynomial.PolyMV
	wantC func(a, k *polynomial.PolyMV) *polynomial.PolyMV // c = z^2
}

func s3beyFamily() []s3beyFamilyCase {
	oneMinusX2 := func(x *polynomial.PolyMV) *polynomial.PolyMV { return s3beyInt(1).Sub(x.Mul(x)) }
	xSqMinusOne := func(x *polynomial.PolyMV) *polynomial.PolyMV { return x.Mul(x).Sub(s3beyInt(1)) }
	xSqPlus := func(n int64) func(x *polynomial.PolyMV) *polynomial.PolyMV {
		return func(x *polynomial.PolyMV) *polynomial.PolyMV { return x.Mul(x).Add(s3beyInt(n)) }
	}
	ratConst := func(num, den int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(num, den)) }
	return []s3beyFamilyCase{
		// c0*a*(1-x^2): D = (x^2-1) f, T = D'/k mod f, c = m/T^2.
		{"2a(1-x^2) f=x^2+1",
			func(a, x *polynomial.PolyMV) *polynomial.PolyMV { return s3beyInt(2).Mul(a).Mul(oneMinusX2(x)) },
			xSqMinusOne, xSqPlus(1),
			func(a, k *polynomial.PolyMV) *polynomial.PolyMV { return ratConst(-1, 4).Mul(a).Mul(k).Mul(k) }},
		{"3a(1-x^2) f=x^2+1",
			func(a, x *polynomial.PolyMV) *polynomial.PolyMV { return s3beyInt(3).Mul(a).Mul(oneMinusX2(x)) },
			xSqMinusOne, xSqPlus(1),
			func(a, k *polynomial.PolyMV) *polynomial.PolyMV { return ratConst(-3, 8).Mul(a).Mul(k).Mul(k) }},
		{"2a(1-x^2) f=x^2+2",
			func(a, x *polynomial.PolyMV) *polynomial.PolyMV { return s3beyInt(2).Mul(a).Mul(oneMinusX2(x)) },
			xSqMinusOne, xSqPlus(2),
			func(a, k *polynomial.PolyMV) *polynomial.PolyMV { return ratConst(-1, 12).Mul(a).Mul(k).Mul(k) }},
		{"3a(1-x^2) f=x^2+2",
			func(a, x *polynomial.PolyMV) *polynomial.PolyMV { return s3beyInt(3).Mul(a).Mul(oneMinusX2(x)) },
			xSqMinusOne, xSqPlus(2),
			func(a, k *polynomial.PolyMV) *polynomial.PolyMV { return ratConst(-1, 8).Mul(a).Mul(k).Mul(k) }},
		// m = a(x-1)(x+2) is the constant -3a modulo x^2+x+1 and (2x+1)^2 is the constant -3, so
		// c = m/T^2 = a k^2/9 with T = -3(2x+1)/k.
		{"a(x-1)(x+2) f=x^2+x+1",
			func(a, x *polynomial.PolyMV) *polynomial.PolyMV {
				return a.Mul(x.Sub(s3beyInt(1))).Mul(x.Add(s3beyInt(2)))
			},
			func(x *polynomial.PolyMV) *polynomial.PolyMV { return x.Sub(s3beyInt(1)).Mul(x.Add(s3beyInt(2))) },
			func(x *polynomial.PolyMV) *polynomial.PolyMV { return x.Mul(x).Add(x).Add(s3beyInt(1)) },
			func(a, k *polynomial.PolyMV) *polynomial.PolyMV { return ratConst(1, 9).Mul(a).Mul(k).Mul(k) }},
	}
}

func TestIntegrateLogPart_SecantFamilyQuadraticPrimes(t *testing.T) {
	a, k, x := s3beyVar("a"), s3beyVar("k"), s3beyVar("x")
	for _, tc := range s3beyFamily() {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			fx := s3beyConic(t, tc.m(a, x), "a", "k")
			f := tc.f(x)
			D := tc.g(x).Mul(f)
			h := s3beyYTimes(fx, k, D)
			terms := s3beyLogPart(t, fx, h)
			if len(terms) != 1 {
				t.Fatalf("want one RootSum term, got %v", terms)
			}
			term := terms[0]
			t.Logf("term: P=%v  arg=%v  coeff=%v", term.CoeffPoly, term.AlgArgument, term.RootCoeffPoly)
			// The orbit is z^2 - c up to a constant factor of the (non-monic) P.
			P := term.CoeffPoly
			if P == nil || P.Degree() != 2 || !quadraticResiduePolynomialHasZeroLinearTerm(P) {
				t.Fatalf("not a quadratic orbit z^2 + p0: %v", P)
			}
			monic := P.Mul(polynomial.NewPolyOverFieldConst(P.LeadingCoeff().Inv()))
			wantC := s3beyRF(tc.wantC(a, k))
			if !polynomial.IsZeroInField(monic.Const.Add(wantC), fx.field) {
				t.Fatalf("orbit constant term %v, want %v", monic.Const, wantC.Neg())
			}
			// The argument is the secant y - z*T(x): monic of y-degree 1, and RootCoeffPoly is
			// the default z (nil), because the norm c*T^2 - m = lambda*f is squarefree.
			if term.AlgArgument == nil || term.AlgArgument.Degree() != 1 || term.RootCoeffPoly != nil {
				t.Fatalf("expected a degree-1 secant with the default coefficient z, got arg=%v coeff=%v",
					term.AlgArgument, term.RootCoeffPoly)
			}
		})
	}
}

// A numeric orbit is a valid input of the function itself (the CALL SITE keeps Q-only orbits on
// their established genus-0 completion). The numeric reproduction: R(z) has the orbit
// 256 z^2 + 1225 with A1 = 35 on y^2 = 2 - 2x^2 and D = 8x^4 - 8; T = -32 x / 35.
func TestQuadraticSecantBranchArgument_NumericOrbit(t *testing.T) {
	x := s3beyVar("x")
	m := s3beyInt(2).Sub(s3beyInt(2).Mul(x).Mul(x))
	fx := s3beyConic(t, m)
	P := polynomial.NewPolyOverFieldMonomial("z", s3beyRF(s3beyInt(256)), 2).
		Add(polynomial.NewPolyOverFieldConst(s3beyRF(s3beyInt(1225))))
	DPrime := formalDerivativePolyOverField(s3beyPoly(s3beyInt(8).Mul(x.Mul(x).Mul(x).Mul(x).Sub(s3beyInt(1)))))
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", s3beyRF(s3beyInt(35)), 1), fx.ext)
	f := s3beyPoly(x.Mul(x).Add(s3beyInt(1)))
	arg, ok := quadraticSecantBranchArgument(P, A, DPrime, f, fx.ext, fx.field)
	if !ok {
		t.Fatal("numeric orbit declined")
	}
	want := s3beyRF(s3beyVar("z")).Mul(s3beyRF(s3beyInt(32).Mul(x))).Div(s3beyRF(s3beyInt(35)))
	if !polynomial.IsZeroInField(arg.Const.Sub(want), fx.field) {
		t.Fatalf("g_z constant term = %v, want %v", arg.Const, want)
	}
}

// Every failed hypothesis returns (nil, false), so the caller proceeds exactly as before.
func TestQuadraticSecantBranchArgument_DeclinesEveryFailedHypothesis(t *testing.T) {
	a := s3beyVar("a")
	x := s3beyVar("x")
	m := s3beyInt(2).Mul(a).Mul(s3beyInt(1).Sub(x.Mul(x)))
	fx := s3beyConic(t, m, "a")
	f := s3beyPoly(x.Mul(x).Add(s3beyInt(1)))
	// A = y, D' = -4x (so T = -4x mod f): c = m/T^2 = 2a*2/(16 x^2) = -a/4... compute below.
	DPrime := s3beyPoly(s3beyInt(-4).Mul(x))
	Ay := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), fx.ext)
	// m mod f = 2a*(1-x^2) = 4a, T^2 = 16 x^2 = -16, so c = 4a/(-16) = -a/4 and P = z^2 + a/4.
	good := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(s3beyRF(a.Mul(polynomial.NewPolyConst(big.NewRat(1, 4))))))
	if _, ok := quadraticSecantBranchArgument(good, Ay, DPrime, f, fx.ext, fx.field); !ok {
		t.Fatal("control: the consistent orbit must be accepted")
	}

	type decline struct {
		name string
		call func() (*polynomial.PolyOverField, bool)
	}
	wrongOrbit := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(s3beyRF(a)))
	linearTerm := good.Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 1))
	withA0 := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())), fx.ext)
	a1ZeroModF := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", s3beyRF(x.Mul(x).Add(s3beyInt(1))), 1), fx.ext)
	constantOnly := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), fx.ext)
	repeatedPole := polynomial.NewPolyOverFieldZero()
	branchPrime := s3beyPoly(x.Mul(x).Sub(s3beyInt(1))) // divides m: a ramified prime
	cases := []decline{
		{"orbit does not live over f", func() (*polynomial.PolyOverField, bool) {
			return quadraticSecantBranchArgument(wrongOrbit, Ay, DPrime, f, fx.ext, fx.field)
		}},
		{"linear term in the orbit", func() (*polynomial.PolyOverField, bool) {
			return quadraticSecantBranchArgument(linearTerm, Ay, DPrime, f, fx.ext, fx.field)
		}},
		{"A0 not zero mod f", func() (*polynomial.PolyOverField, bool) {
			return quadraticSecantBranchArgument(good, withA0, DPrime, f, fx.ext, fx.field)
		}},
		{"A1 not a unit mod f", func() (*polynomial.PolyOverField, bool) {
			return quadraticSecantBranchArgument(good, a1ZeroModF, DPrime, f, fx.ext, fx.field)
		}},
		{"A has no y-term", func() (*polynomial.PolyOverField, bool) {
			return quadraticSecantBranchArgument(good, constantOnly, DPrime, f, fx.ext, fx.field)
		}},
		{"D' = 0 mod f (repeated pole)", func() (*polynomial.PolyOverField, bool) {
			return quadraticSecantBranchArgument(good, Ay, repeatedPole, f, fx.ext, fx.field)
		}},
		{"f divides m (ramified prime)", func() (*polynomial.PolyOverField, bool) {
			return quadraticSecantBranchArgument(good, Ay, DPrime, branchPrime, fx.ext, fx.field)
		}},
		{"f not squarefree", func() (*polynomial.PolyOverField, bool) {
			sq := s3beyPoly(x.Mul(x).Add(s3beyInt(1)).Mul(x.Mul(x).Add(s3beyInt(1))))
			return quadraticSecantBranchArgument(good, Ay, DPrime, sq, fx.ext, fx.field)
		}},
		{"orbit of degree 3", func() (*polynomial.PolyOverField, bool) {
			cubic := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 3).
				Add(polynomial.NewPolyOverFieldConst(s3beyRF(a)))
			return quadraticSecantBranchArgument(cubic, Ay, DPrime, f, fx.ext, fx.field)
		}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if arg, ok := tc.call(); ok || arg != nil {
				t.Fatalf("expected a decline, got %v", arg)
			}
		})
	}
}

// The lucky-norm test is what proves the finite divisor of g_z. On the genus-1 curve
// y^2 = (x - 1/2)(x^2 + 1), with A = y and D' = 1 - x/2 (so T = 1 - x/2 modulo f = x^2 + 2), the
// orbit z^2 = 1 DOES live over f: c*T^2 - m = T^2 - m = -x^3 + (3/4)x^2 - 2x + 3/2 vanishes at
// x^2 = -2. But its degree is 3, not deg f = 2, so c*T^2 - m is not lambda*f: g_z has a further
// finite zero (the third root) that is not a place of the residue divisor, and the construction
// must refuse. The test first proves the orbit check alone would have passed.
func TestQuadraticSecantBranchArgument_LuckyNormRejectsGenusOne(t *testing.T) {
	x := s3beyVar("x")
	half := polynomial.NewPolyConst(big.NewRat(1, 2))
	m := x.Sub(half).Mul(x.Mul(x).Add(s3beyInt(1)))
	fx := s3beyConic(t, m)
	f := s3beyPoly(x.Mul(x).Add(s3beyInt(2)))
	T := s3beyPoly(s3beyInt(1).Sub(half.Mul(x)))
	P := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), fx.ext)

	norm := T.Mul(T).Sub(fx.m)
	_, rem, err := polynomial.PolyDivideModuloField(norm, f, fx.field)
	if err != nil || rem == nil || !rem.IsZero() {
		t.Fatalf("test premise: the orbit must live over f (remainder %v, err %v)", rem, err)
	}
	if norm.Degree() != 3 {
		t.Fatalf("test premise: c*T^2 - m must have degree 3, got %d", norm.Degree())
	}
	if arg, ok := quadraticSecantBranchArgument(P, A, T, f, fx.ext, fx.field); ok || arg != nil {
		t.Fatalf("the lucky-norm test must reject the genus-1 curve, got %v", arg)
	}
}

// A secant over a prime of a CUBIC extension is not defined; the function must decline instead of
// misreading the model.
func TestQuadraticSecantBranchArgument_DeclinesNonQuadraticExtension(t *testing.T) {
	x := s3beyVar("x")
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(s3beyRF(x).Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).Add(polynomial.NewPolyOverFieldConst(one))
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	f := s3beyPoly(x.Mul(x).Add(s3beyInt(1)))
	if arg, ok := quadraticSecantBranchArgument(P, A, s3beyPoly(x), f, ext, nil); ok || arg != nil {
		t.Fatalf("a cubic extension must be declined, got %v", arg)
	}
}

// Two pole primes carrying the SAME orbit. On y^2 = 2a(1-x^2) with D = (x^2-1)(x^2+1)(x^2-2) and a
// constant numerator k: modulo x^2+1, D' = 12x and m = 4a, so T = 12x/k and c = m/T^2 = -a k^2/36;
// modulo x^2-2, D' = 6x and m = -2a, so T = 6x/k and again c = -a k^2/36. The two secants lie over
// disjoint primes, so their product has every place with multiplicity one (multiplySecantBlocks),
// and the exact derivative check accepts the Σ z log of the product.
func TestIntegrateLogPart_SecantProductOverTwoPrimesSharingAnOrbit(t *testing.T) {
	a, k, x := s3beyVar("a"), s3beyVar("k"), s3beyVar("x")
	m := s3beyInt(2).Mul(a).Mul(s3beyInt(1).Sub(x.Mul(x)))
	fx := s3beyConic(t, m, "a", "k")
	D := x.Mul(x).Sub(s3beyInt(1)).Mul(x.Mul(x).Add(s3beyInt(1))).Mul(x.Mul(x).Sub(s3beyInt(2)))
	h := s3beyYTimes(fx, k, D)
	terms := s3beyLogPart(t, fx, h)
	if len(terms) != 1 {
		t.Fatalf("want one RootSum term, got %v", terms)
	}
	t.Logf("term: P=%v  arg=%v", terms[0].CoeffPoly, terms[0].AlgArgument)
	P := terms[0].CoeffPoly
	if P == nil || P.Degree() != 2 || !quadraticResiduePolynomialHasZeroLinearTerm(P) {
		t.Fatalf("not a quadratic orbit: %v", P)
	}
	monic := P.Mul(polynomial.NewPolyOverFieldConst(P.LeadingCoeff().Inv()))
	want := s3beyRF(a.Mul(k).Mul(k).Mul(polynomial.NewPolyConst(big.NewRat(1, 36))))
	if !polynomial.IsZeroInField(monic.Const.Sub(want), fx.field) {
		t.Fatalf("orbit constant term %v, want %v", monic.Const, want)
	}
	// The product reduces to y-degree 1 with a base-variable leading coefficient, which is NOT
	// divided out (that would change the divisor): the argument is not monic.
	if arg := terms[0].AlgArgument; arg == nil || arg.Degree() != 1 || arg.LeadingCoeff().IsOne() {
		t.Fatalf("expected the unnormalized degree-1 product, got %v", arg)
	}
}

// An orbit that lives over a LINEAR prime and over a QUADRATIC prime at once. On
// y^2 = 2a(1-x^2) with D = x(x^2+3) and a constant numerator k both primes carry z^2 = 2a k^2/9
// (x = 0: z^2 = k^2 m(0)/D'(0)^2 = 2a k^2/9; x^2+3: T = -6/k, c = m/T^2 = 8a k^2/36). The linear
// prime is handled by the tangent block, whose RootSum coefficient is z/2; the secant's is z. A
// single product cannot carry both coefficients, so the secant is dropped and the term is exactly
// the pre-secant one (the tangent block alone, which the exact derivative gate in integrate.go
// rejects as a mismatch: IntegrateLogPart returns candidates, it does not certify them).
func TestIntegrateLogPart_OrbitOverLinearAndQuadraticPrimeKeepsTheTangentBlock(t *testing.T) {
	a, k, x := s3beyVar("a"), s3beyVar("k"), s3beyVar("x")
	m := s3beyInt(2).Mul(a).Mul(s3beyInt(1).Sub(x.Mul(x)))
	fx := s3beyConic(t, m, "a", "k")
	D := x.Mul(x.Mul(x).Add(s3beyInt(3)))
	h := s3beyYTimes(fx, k, D)
	terms, err := IntegrateLogPart(h, fx.basis, fx.D, fx.field, nil)
	if err != nil || len(terms) != 1 {
		t.Fatalf("terms=%v err=%v", terms, err)
	}
	term := terms[0]
	// Tangent block at x = 0: y - 3z/k, free of x, with the contact coefficient z/2.
	if term.AlgArgument == nil || term.AlgArgument.Degree() != 1 || term.AlgArgument.LeadingCoeff() == nil ||
		!term.AlgArgument.LeadingCoeff().IsOne() || polyMVContainsVar(term.AlgArgument.Const.Num, "x") ||
		polyMVContainsVar(term.AlgArgument.Const.Den, "x") {
		t.Fatalf("expected the x-free tangent block, got %v", term.AlgArgument)
	}
	if term.RootCoeffPoly == nil || term.RootCoeffPoly.String() != "(1/2)*z" {
		t.Fatalf("expected the tangent coefficient z/2, got %v", term.RootCoeffPoly)
	}
	// The mixed case is unchanged, so the gate must still see the incompleteness.
	if verified, _, _ := verifyLogPartDerivative(h, terms, fx.basis, fx.D, fx.field); verified {
		t.Fatal("the partial tangent block unexpectedly verifies; revisit the mixed-prime handling")
	}
}

// Over a coefficient field with an ALGEBRAIC constant (s^2 = 2) the modular arithmetic runs
// through PolyDivideModuloField, where s is an element of K and not a free variable: on
// y^2 = s*(1-x^2) with A1 = k and D' = 4x^3 the orbit is z^2 = -s*k^2/8, and the lucky norm is
// c*T^2 - m = (-s k^2/8)(16 x^2/k^2) - s(1-x^2) = -s(x^2+1) = lambda*f with lambda = -s. The
// residue polynomial's FACTORIZATION over such a field is a separate matter (it leaves the square
// (z^2 + s k^2/8)^2 as a quartic), so the construction is exercised directly here.
func TestQuadraticSecantBranchArgument_AlgebraicConstantField(t *testing.T) {
	s, k, x := s3beyVar("s"), s3beyVar("k"), s3beyVar("x")
	m := s.Mul(s3beyInt(1).Sub(x.Mul(x)))
	fx := s3beyConic(t, m, "k")
	if err := fx.field.AddAlgebraicConstant(s.Mul(s).Sub(s3beyInt(2)), "s", 0); err != nil {
		t.Fatalf("add algebraic constant: %v", err)
	}
	fx.field.CanonicalConstantArithmetic = true

	P := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(s3beyRF(s.Mul(k).Mul(k).Mul(polynomial.NewPolyConst(big.NewRat(1, 8))))))
	DPrime := formalDerivativePolyOverField(s3beyPoly(x.Mul(x).Mul(x).Mul(x).Sub(s3beyInt(1))))
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", s3beyRF(k), 1), fx.ext)
	f := s3beyPoly(x.Mul(x).Add(s3beyInt(1)))

	arg, ok := quadraticSecantBranchArgument(P, A, DPrime, f, fx.ext, fx.field)
	if !ok || arg == nil {
		t.Fatal("the secant declined over a field with an algebraic constant")
	}
	// g_z = y - z*T with T = D'/k mod f = -4x/k.
	want := s3beyRF(s3beyVar("z")).Mul(s3beyRF(s3beyInt(4).Mul(x))).Div(s3beyRF(k))
	if !polynomial.IsZeroInField(arg.Const.Sub(want), fx.field) {
		t.Fatalf("g_z constant term = %v, want %v", arg.Const, want)
	}
	// Control: the same orbit with the WRONG algebraic constant (z^2 = +s k^2/8) is rejected.
	wrong := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(s3beyRF(s.Mul(k).Mul(k).Mul(polynomial.NewPolyConst(big.NewRat(1, 8))))))
	if arg, ok := quadraticSecantBranchArgument(wrong, A, DPrime, f, fx.ext, fx.field); ok || arg != nil {
		t.Fatalf("an orbit that does not live over f was accepted: %v", arg)
	}
}
