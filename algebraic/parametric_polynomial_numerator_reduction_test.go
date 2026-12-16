package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-ttnva. reducePolynomialNumeratorQuadratic rejected every symbol other than the
// base variable, parameters included, so a parametric polynomial-times-radical integrand such as
// (d+e*x)^3*(d^2-e^2*x^2)^(7/2) = P(x)*y with deg P = 9 was never reduced and the core declined at
// the pole of order about 12 at infinity. The guard now rejects only tower generators.

func TestPolyMVContainsNonConstantVarDistinguishesParametersFromGenerators(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")
	y := polynomial.NewPolyVar("y")
	D.VarDeriv["y"] = polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), y)
	D.ConstantVars = map[string]bool{"c1": true}
	mk := func(vars ...string) *polynomial.PolyMV {
		p := polynomial.NewPolyConst(big.NewRat(1, 1))
		for _, v := range vars {
			p = p.Mul(polynomial.NewPolyVar(v))
		}
		return p
	}
	if polyMVContainsNonConstantVar(mk("x", "d", "e"), "x", D, nil) {
		t.Fatal("free parameters d, e are constants of the derivation")
	}
	if polyMVContainsNonConstantVar(mk("x", "c1"), "x", D, nil) {
		t.Fatal("a declared ConstantVars symbol is a constant")
	}
	if !polyMVContainsNonConstantVar(mk("x", "y"), "x", D, nil) {
		t.Fatal("the tower generator y must be rejected")
	}
	if !polyMVContainsNonConstantVar(mk("x", "d"), "x", nil, nil) {
		t.Fatal("without a derivation nothing but the base variable is known to be constant")
	}
}

func TestReducePolynomialNumeratorQuadraticAcceptsParametricRadicand(t *testing.T) {
	// y^2 = d^2 - e^2*x^2, h = (d+e*x)^3*(d^2-e^2*x^2)^3 * y.
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	d, e := polynomial.NewPolyVar("d"), polynomial.NewPolyVar("e")
	f := d.Mul(d).Sub(e.Mul(e).Mul(x).Mul(x))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(f, polyOneMV()).Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	D := polynomial.CreateBaseDiffOperator("x")
	D.VarDeriv["y"] = polynomial.NewRationalFunc(x.Mul(e).Mul(e).Neg(), polynomial.NewPolyVar("y"))
	lin := d.Add(e.Mul(x))
	P := lin.Mul(lin).Mul(lin).Mul(f).Mul(f).Mul(f)
	h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(P, polyOneMV()), 1), ext)
	g, rest, ok := reducePolynomialNumeratorQuadratic(h, ext, D, nil)
	if !ok || g == nil || rest == nil {
		t.Fatal("the parametric radicand must be reduced")
	}
	// Exact identity in the function field: h = D(g) + rest.
	dg, err := g.Deriv(D)
	if err != nil {
		t.Fatal(err)
	}
	diff := h.Add(dg.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))).Add(rest.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !algebraicFunctionIsZero(diff) {
		t.Fatalf("h != D(g) + rest: %v", diff)
	}
	// The remainder's y-coefficient is a rational function whose numerator has degree < 2 in x.
	var coeff *polynomial.RationalFunc
	for term := rest.Rep.Head; term != nil; term = term.Next {
		if term.Exp == 1 {
			coeff = term.Coeff
		}
	}
	if coeff == nil {
		t.Fatal("remainder has no y term")
	}
	if numDeg := polynomial.PolyMVToPolyOverField(coeff.Num, "x").Degree(); numDeg >= 2 {
		t.Fatalf("remainder numerator degree %d is not below 2", numDeg)
	}
}

func polyOneMV() *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(1, 1)) }
