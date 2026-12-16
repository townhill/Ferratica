package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-gulq3. Three defects met on (b*d+2*c*d*x)^4*sqrt(a+b*x+c*x^2) over
// K = Q(a,b,c,d):
//
//  1. extractExactPartQuadratic accepted only rational NUMBERS as the exact-part constant, so the
//     parametric exact part was never removed and the remainder kept a pole of order 2 over x = ∞;
//  2. the Hermite certification compared D(g)+h against the preprocessed remainder with g already
//     holding the preprocessing's exact part, so it failed whenever that part was nonzero;
//  3. with the residues at the two places over x = ∞ of the genus-0 conic unrealized, the core
//     declined an elementary integral and the string cascade's Euler chart answered instead, with
//     a canonicalization that ran for 37+ minutes.
//
// These tests pin the three fixes at the algebraic level: the parametric exact part, the certified
// Hermite step, and the conic infinity log term (Trager Ch.5 p.273).

func gulq3Var(name string) *polynomial.PolyMV { return polynomial.NewPolyVar(name) }

func gulq3Int(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }

// gulq3Conic builds y^2 = c0 + c1*x + c2*x^2 with its integral basis and d/dx, D(y) = q'/(2y).
func gulq3Conic(t *testing.T, c0, c1, c2 *polynomial.PolyMV) (*AlgebraicExtension, *IntegralBasis, *polynomial.DiffOperator, *polynomial.PolyMV) {
	t.Helper()
	x := gulq3Var("x")
	q := c0.Add(c1.Mul(x)).Add(c2.Mul(x).Mul(x))
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(q, polyOneMV()).Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	qPrime := c1.Add(gulq3Int(2).Mul(c2).Mul(x))
	D.VarDeriv["y"] = polynomial.NewRationalFunc(qPrime, gulq3Int(2).Mul(gulq3Var("y")))
	return ext, basis, D, q
}

func gulq3YTimes(ext *AlgebraicExtension, coeff *polynomial.RationalFunc) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)
}

func gulq3YCoeff(t *testing.T, f *AlgebraicFunction) *polynomial.RationalFunc {
	t.Helper()
	for term := f.Rep.Head; term != nil; term = term.Next {
		if term.Exp == 1 {
			return term.Coeff
		}
	}
	t.Fatalf("no y term in %v", f)
	return nil
}

func gulq3MinusOne() *polynomial.RationalFunc { return polynomial.NewRationalConst(big.NewRat(-1, 1)) }

func TestExtractExactPartQuadraticAcceptsParametricConstant(t *testing.T) {
	a, b, c, d := gulq3Var("a"), gulq3Var("b"), gulq3Var("c"), gulq3Var("d")
	x := gulq3Var("x")
	ext, _, D, q := gulq3Conic(t, a, b, c)
	// The remainder the polynomial reduction leaves for (b*d+2*c*d*x)^2*sqrt(q):
	// N(x)/(16 q) * y with N = d^2*(6*a*b^2 - 8*a^2*c) + x*d^2*b*(4*a*c + b^2).
	N := d.Mul(d).Mul(gulq3Int(6).Mul(a).Mul(b).Mul(b).Sub(gulq3Int(8).Mul(a).Mul(a).Mul(c))).
		Add(x.Mul(d).Mul(d).Mul(b).Mul(gulq3Int(4).Mul(a).Mul(c).Add(b.Mul(b))))
	f := gulq3YTimes(ext, polynomial.NewRationalFunc(N, gulq3Int(16).Mul(q)))

	exact, rem, ok := extractExactPartQuadratic(f, ext, D, nil)
	if !ok || exact == nil || rem == nil {
		t.Fatal("the exact part with a parametric constant c = d^2*b*(4*a*c+b^2)/(16*c) must be extracted")
	}
	de, err := exact.Deriv(D)
	if err != nil {
		t.Fatal(err)
	}
	diff := de.Add(rem).Add(f.Scale(gulq3MinusOne()))
	if !algebraicFunctionIsZero(diff) {
		t.Fatalf("f != D(exact) + rem: %v", diff)
	}
	coeff := gulq3YCoeff(t, rem)
	if deg := polynomial.PolyMVToPolyOverField(coeff.Num, "x").Degree(); deg != 0 {
		t.Fatalf("remainder numerator must be constant in x, got degree %d: %v", deg, coeff)
	}
	if deg := polynomial.PolyMVToPolyOverField(coeff.Den, "x").Degree(); deg != 2 {
		t.Fatalf("remainder must be K/y = (K/q)*y, got denominator degree %d: %v", deg, coeff)
	}
	// A constant that is NOT a constant of the derivation is still refused: a remainder whose
	// linear coefficient carries y itself.
	bad := gulq3YTimes(ext, polynomial.NewRationalFunc(x.Mul(gulq3Var("y")), q))
	if _, _, ok := extractExactPartQuadratic(bad, ext, D, nil); ok {
		t.Fatal("a coefficient containing the generator y is not a constant of the derivation")
	}
}

func TestHermiteCertificationIncludesPreprocessedExactPart(t *testing.T) {
	a, b, c := gulq3Var("a"), gulq3Var("b"), gulq3Var("c")
	ext, basis, D, _ := gulq3Conic(t, a, b, c)
	// f = sqrt(q): the polynomial reduction extracts (x/2)*y and leaves (2a+bx)/(4q)*y, the exact
	// part extraction removes b/(4c)*y, and Hermite has nothing left to reduce. Before the fix the
	// certification compared D(g)+h with the preprocessed remainder while g held those exact parts.
	f := gulq3YTimes(ext, polynomial.NewRationalOne())
	tr := &hyperTraceCollector{}
	res, err := IntegrateWithFieldTraced(f, basis, D, nil, tr)
	if err != nil {
		t.Fatal(err)
	}
	found := false
	for _, s := range tr.steps {
		if !strings.HasPrefix(s, "Hermite reduction|") {
			continue
		}
		found = true
		if strings.Contains(s, "did not certify") {
			t.Fatalf("the Hermite decomposition of the preprocessed remainder was not certified: %s", s)
		}
	}
	if !found {
		t.Fatal("no Hermite reduction step recorded")
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("sqrt(a+b*x+c*x^2) is elementary, got %+v", res)
	}
}

func TestQuadraticInfinityResidueLogTermParametricConic(t *testing.T) {
	a, b, c := gulq3Var("a"), gulq3Var("b"), gulq3Var("c")
	ext, basis, D, q := gulq3Conic(t, a, b, c)
	// h = 1/y = (1/q)*y: residues ∓1/sqrt(c) at the two places over x = ∞ and none elsewhere.
	h := gulq3YTimes(ext, polynomial.NewRationalFunc(polyOneMV(), q))
	term, ok := quadraticInfinityResidueLogTermCandidate(h, basis, D, "z", nil)
	if !ok || term == nil {
		t.Fatal("the conic infinity log term must be constructed over Q(a,b,c)")
	}
	if term.CoeffPoly == nil || term.CoeffPoly.Degree() != 2 || term.RootCoeffPoly == nil || term.AlgArgument == nil {
		t.Fatalf("expected a RootSum term over z^2 - c with coefficient kappa*z, got %+v", term)
	}
	// CoeffPoly = z^2 - c: the branch roots of the conic at infinity.
	if cc := term.CoeffPoly.Const; cc == nil || !cc.Add(polynomial.NewRationalFunc(c, polyOneMV())).Simplify().IsZero() {
		t.Fatalf("CoeffPoly constant term must be -c, got %v", term.CoeffPoly)
	}
	// RootCoeffPoly = (1/(2c))*z: lambda(z) = -rho(z)/2 with rho(z) = -z/c.
	kappa := term.RootCoeffPoly.LeadingCoeff()
	want := polynomial.NewRationalFunc(polyOneMV(), gulq3Int(2).Mul(c))
	if kappa == nil || !kappa.Sub(want).Simplify().IsZero() {
		t.Fatalf("kappa must be 1/(2c), got %v", kappa)
	}
	field := polynomial.NewDifferentialField("x")
	verified, mismatch, err := verifyLogPartDerivative(h, []LogTerm{*term}, basis, D, field)
	if err != nil || !verified || mismatch {
		t.Fatalf("exact derivative gate: verified=%v mismatch=%v err=%v", verified, mismatch, err)
	}
	RzInf := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2)
	if _, ok := quadraticInfinityResidueLogTerm(h, basis, D, RzInf, field); !ok {
		t.Fatal("the verified entry point must accept the term")
	}
}

func TestQuadraticInfinityResidueLogTermSquareLeadingCoefficient(t *testing.T) {
	// y^2 = 1 + 3x + 4x^2 over Q(d): c2 = 2^2, so both places over x = ∞ are K-rational and the
	// log part is one plain term. For h = d/y: kappa = d/8, s = 2, coefficient 2*kappa*s = d/2 and
	// argument 4y + 8x + 3.
	d := gulq3Var("d")
	ext, basis, D, q := gulq3Conic(t, gulq3Int(1), gulq3Int(3), gulq3Int(4))
	h := gulq3YTimes(ext, polynomial.NewRationalFunc(d, q))
	term, ok := quadraticInfinityResidueLogTermCandidate(h, basis, D, "z", nil)
	if !ok || term == nil {
		t.Fatal("expected a log term")
	}
	if term.CoeffPoly != nil || term.Coeff == nil || term.Argument == nil {
		t.Fatalf("a square leading coefficient must give a plain K-coefficient term, got %+v", term)
	}
	want := polynomial.NewRationalFunc(d, gulq3Int(2))
	if !term.Coeff.Sub(want).Simplify().IsZero() {
		t.Fatalf("coefficient must be d/2, got %v", term.Coeff)
	}
	verified, mismatch, err := verifyLogPartDerivative(h, []LogTerm{*term}, basis, D, polynomial.NewDifferentialField("x"))
	if err != nil || !verified || mismatch {
		t.Fatalf("exact derivative gate: verified=%v mismatch=%v err=%v", verified, mismatch, err)
	}
}

func TestQuadraticInfinityResidueLogTermDeclinesNonLogarithmicShapes(t *testing.T) {
	a, b, c := gulq3Var("a"), gulq3Var("b"), gulq3Var("c")
	x := gulq3Var("x")
	ext, basis, D, q := gulq3Conic(t, a, b, c)
	// x/y has a pole of order 2 at both places over x = ∞: not logarithmic there (the exact part
	// y/c should have been removed first).
	if _, ok := quadraticInfinityResidueLogTermCandidate(gulq3YTimes(ext, polynomial.NewRationalFunc(x, q)), basis, D, "z", nil); ok {
		t.Fatal("a pole of order 2 at infinity must decline")
	}
	// 1/x has residue -1 at BOTH places over x = ∞ (and +1 at x = 0, a finite residue this
	// construction does not own): the infinity residues do not sum to zero, so it declines.
	if _, ok := quadraticInfinityResidueLogTermCandidate(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polyOneMV(), x)), ext), basis, D, "z", nil); ok {
		t.Fatal("equal residues at the two places over infinity must decline")
	}
}

func TestConicInfinityLogPartIntegratesParametricPolynomialTimesRadical(t *testing.T) {
	x := gulq3Var("x")
	cases := []struct {
		name       string
		c0, c1, c2 *polynomial.PolyMV
		numerator  *polynomial.PolyMV
		// The parametric radicand reaches the conic infinity divisor; a numeric radicand with a
		// parametric numerator may be settled by an earlier genus-0 route, and only the exact
		// identity is required of it.
		wantInfinityStep bool
	}{
		{"(b+2cx)^2*sqrt(a+bx+cx^2) over Q(a,b,c)", gulq3Var("a"), gulq3Var("b"), gulq3Var("c"),
			func() *polynomial.PolyMV {
				l := gulq3Var("b").Add(gulq3Int(2).Mul(gulq3Var("c")).Mul(x))
				return l.Mul(l)
			}(), true},
		{"(b+2cx)^4*sqrt(a+bx+cx^2) over Q(a,b,c)", gulq3Var("a"), gulq3Var("b"), gulq3Var("c"),
			func() *polynomial.PolyMV {
				l := gulq3Var("b").Add(gulq3Int(2).Mul(gulq3Var("c")).Mul(x))
				return l.Mul(l).Mul(l).Mul(l)
			}(), true},
		{"d^2*(3+4x)^2*sqrt(1+3x+2x^2) over Q(d)", gulq3Int(1), gulq3Int(3), gulq3Int(2),
			func() *polynomial.PolyMV {
				l := gulq3Int(3).Add(gulq3Int(4).Mul(x))
				return gulq3Var("d").Mul(gulq3Var("d")).Mul(l).Mul(l)
			}(), false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext, basis, D, _ := gulq3Conic(t, tc.c0, tc.c1, tc.c2)
			f := gulq3YTimes(ext, polynomial.NewRationalFunc(tc.numerator, polyOneMV()))
			tr := &hyperTraceCollector{}
			res, err := IntegrateWithFieldTraced(f, basis, D, nil, tr)
			if err != nil {
				t.Fatal(err)
			}
			if res == nil || !res.IsElementary {
				t.Fatalf("elementary genus-0 integral reported non-elementary: %+v", res)
			}
			if tc.wantInfinityStep && !tr.has("Infinity divisor") {
				t.Fatalf("expected the conic infinity divisor step, steps: %v", tr.steps)
			}
			if len(res.LogTerms) == 0 {
				t.Fatal("expected a logarithmic part")
			}
			// f = D(rational part) + Σ dlog(log terms), exactly.
			dr, err := res.RationalPart.Deriv(D)
			if err != nil {
				t.Fatal(err)
			}
			rem := f.Add(dr.Scale(gulq3MinusOne()))
			verified, mismatch, verr := verifyLogPartDerivative(rem, res.LogTerms, basis, D, polynomial.NewDifferentialField("x"))
			if verr != nil || !verified || mismatch {
				t.Fatalf("whole result does not differentiate to f: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
			}
		})
	}
}
