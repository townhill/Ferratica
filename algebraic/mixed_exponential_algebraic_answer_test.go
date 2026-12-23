package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// The scope admits a candidate; only exact differentiation certifies it. On y² = θ²(a + bθ),
// θ' = nθ/x, the primitive of y/x is R = 2(a + bθ)y/(3nbθ).
func TestCertifyMixedRadicalResultRejectsAWrongAlgebraicPart(t *testing.T) {
	x, th := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("t")
	a, b, n := polynomial.NewPolyVar("a"), polynomial.NewPolyVar("b"), polynomial.NewPolyVar("n")
	num := func(p, q int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(p, q)) }
	one := num(1, 1)
	linear := a.Add(b.Mul(th))
	radicand := th.Mul(th).Mul(linear)

	field := polynomial.NewDifferentialField("x")
	field.DerivOp.ConstantVars = map[string]bool{"a": true, "b": true, "n": true}
	dth := polynomial.NewRationalFunc(n.Mul(th), x)
	field.DerivOp.VarDeriv["t"] = dth
	field.Extensions = append(field.Extensions, &polynomial.Extension{Var: "t", Type: polynomial.ExtensionExp, Deriv: dth})
	ext := mixedAlgebraicAnswerCurve(radicand)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	overY := func(c *polynomial.RationalFunc) *AlgebraicFunction {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", c, 1), ext)
	}
	f := overY(polynomial.NewRationalFunc(one, x))
	den := num(3, 1).Mul(n).Mul(b).Mul(th)

	for _, tc := range []struct {
		name   string
		factor *polynomial.PolyMV
		want   bool
	}{
		{"primitive", num(2, 1), true},
		{"wrong constant factor", num(3, 1), false},
		{"factor that is not constant", num(2, 1).Mul(x), false},
	} {
		res := &IntegrationResult{IsElementary: true, RationalPart: overY(polynomial.NewRationalFunc(tc.factor.Mul(linear), den))}
		certifyMixedRadicalResult(f, basis, field.DerivOp, field, res)
		if res.VerifiedExactly != tc.want {
			t.Errorf("%s: VerifiedExactly = %v, want %v", tc.name, res.VerifiedExactly, tc.want)
		}
	}
}

// mixedAlgebraicAnswerCurve is y² − radicand over Q(params, x)(t).
func mixedAlgebraicAnswerCurve(radicand *polynomial.PolyMV) *AlgebraicExtension {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	constant := polynomial.NewRationalFunc(radicand.Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).Add(polynomial.NewPolyOverFieldMonomial("y", constant, 0))
	return NewAlgebraicExtension(minPoly, "t", "y")
}
