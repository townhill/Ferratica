package algebraic

// The two exact routes to Σ_{P(z)=0} c(z)·dlog(v) must agree.
//
// algebraicLogTermDerivative can reach that trace two ways:
//
//	algebraicDLogTraceByTowerInverse   — invert v in K(x)[y,z]/(minpoly, P), then trace
//	solveAlgebraicDLogTraceOverField   — a direct solve over the coefficient field
//
// The tower route used to be reachable only for the normalized coefficient c(z) = z, because of
// a `cPoly == nil` guard. Every VerifyAs factor of the compact direct-generator path carries a
// generalized c(z), so all of them were diverted to the direct solve — measured at 7.55 s
// against 573 ms for the tower route on the SAME v and dv, a 13.2x penalty on inputs of
// identical structural size. The tower route never depended on the coefficient (it forms dv/v
// first and applies the multiplier only at the trace), so it now accepts any c(z).
//
// These tests are the guard on that generalization: if the two routes ever diverge, the compact
// path's derivative proof would silently change meaning depending on which one it took.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// assertRoutesAgree requires both exact routes to produce the same differential, when both are
// applicable. A decline from either is not a failure — the tower route legitimately declines on
// shapes it cannot handle, and the direct solve remains the fallback — but disagreement is.
func assertRoutesAgree(
	t *testing.T,
	label string,
	P *polynomial.PolyOverField,
	v, dv *AlgebraicFunction,
	cPoly *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (compared bool) {
	t.Helper()
	tower, okT, errT := algebraicDLogTraceByTowerInverse(P, v, dv, cPoly)
	if errT != nil {
		t.Fatalf("%s: tower route errored: %v", label, errT)
	}
	slow, okS, errS := solveAlgebraicDLogTraceOverField(P, v, dv, cPoly, field)
	if errS != nil {
		t.Fatalf("%s: direct solve errored: %v", label, errS)
	}
	if !okT || !okS {
		t.Logf("%s: not comparable (tower ok=%v, direct ok=%v)", label, okT, okS)
		return false
	}
	diff := tower.Add(slow.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if diff.Rep != nil && !diff.Rep.IsZero() {
		t.Errorf("%s: the two exact routes DISAGREE\n  tower = %v\n  direct = %v", label, tower.Rep, slow.Rep)
	}
	return true
}

// TestDLogTraceRoutes_AgreeOnGeneralizedCoefficients sweeps a range of c(z) shapes — the
// historical bare root, a scalar multiple, an affine and a quadratic coefficient, and a
// high-degree one resembling the real GPE6 residue coefficients — against a real log argument.
func TestDLogTraceRoutes_AgreeOnGeneralizedCoefficients(t *testing.T) {
	t.Setenv("BL_REDUCED_GENERATOR", "1")
	fx := buildGPE6Fixture(t)
	terms, _, ok, err := EmitElementaryGeneratorLogTerms(fx.lattice, fx.elem, fx.basis, fx.divisors, fx.denPoly)
	if err != nil || !ok || len(terms) == 0 {
		t.Fatalf("emission: ok=%v err=%v", ok, err)
	}
	sub := terms[0].VerifyAs[0]
	ext := fx.basis.Extension
	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	zVar := sub.CoeffPoly.Var

	v := NewAlgebraicFunction(sub.AlgArgument, ext)
	dv, derr := v.Deriv(D)
	if derr != nil {
		t.Fatalf("deriv: %v", derr)
	}

	one := polynomial.NewRationalOne()
	mono := func(coeff *big.Rat, exp int) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalConst(coeff), exp)
	}

	cases := []struct {
		name string
		c    *polynomial.PolyOverField
	}{
		{"nil (historical c(z)=z)", nil},
		{"z", polynomial.NewPolyOverFieldMonomial(zVar, one, 1)},
		{"3z", mono(big.NewRat(3, 1), 1)},
		{"2z + 1", mono(big.NewRat(2, 1), 1).Add(polynomial.NewPolyOverFieldConst(one))},
		{"z^2 - 1/3", mono(big.NewRat(1, 1), 2).Add(
			polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 3))))},
		{"z^5 + (1/6)z - 2", mono(big.NewRat(1, 1), 5).
			Add(mono(big.NewRat(1, 6), 1)).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-2, 1))))},
	}
	compared := 0
	for _, tc := range cases {
		if assertRoutesAgree(t, "c(z)="+tc.name, sub.CoeffPoly, v, dv, tc.c, field) {
			compared++
		}
	}
	if compared == 0 {
		t.Fatal("no coefficient shape was comparable; the guard proves nothing")
	}
	t.Logf("exact agreement across %d/%d coefficient shapes", compared, len(cases))
}

// TestDLogTraceRoutes_AgreeOnRealVerifyAsFactors checks the actual factors the compact path
// differentiates. Bounded to a handful because the comparison must run the slow route, which is
// the very thing the generalization avoids.
func TestDLogTraceRoutes_AgreeOnRealVerifyAsFactors(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the slow comparison route")
	}
	t.Setenv("BL_REDUCED_GENERATOR", "1")
	fx := buildGPE6Fixture(t)
	terms, _, ok, err := EmitElementaryGeneratorLogTerms(fx.lattice, fx.elem, fx.basis, fx.divisors, fx.denPoly)
	if err != nil || !ok {
		t.Fatalf("emission: ok=%v err=%v", ok, err)
	}
	ext := fx.basis.Extension
	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")

	const budget = 6
	compared := 0
	for ti, term := range terms {
		for si, sub := range term.VerifyAs {
			if compared >= budget {
				break
			}
			if sub.RootCoeffPoly == nil {
				continue // the historical path; the generalization is what needs guarding
			}
			v := NewAlgebraicFunction(sub.AlgArgument, ext)
			dv, derr := v.Deriv(D)
			if derr != nil {
				t.Fatalf("term %d slot %d deriv: %v", ti, si, derr)
			}
			label := "real VerifyAs factor"
			if assertRoutesAgree(t, label, sub.CoeffPoly, v, dv, sub.RootCoeffPoly, field) {
				compared++
			}
		}
	}
	if compared == 0 {
		t.Fatal("no real VerifyAs factor was compared")
	}
	t.Logf("exact agreement on %d real VerifyAs factors", compared)
}
