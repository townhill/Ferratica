package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-hdo74: integrateQuadraticPolynomial integrates the y^0 part A of f = A + B*y in
// a subfield that copied the tower and the derivation but not the constant field, so an A carrying
// i was integrated with i free. For A = (1 + i*x)/(1 + x^2) = 1/(1 - i*x) that gave the residue
// polynomial 4z^2 - 4iz + i^2 + 1, which is 4z(z - i) modulo i^2 + 1: a degenerate root sum (the
// klwpd lift artefact). With i^2 + 1 = 0 known, the residue is the single z = i.
func TestQuadraticAPartKeepsImaginaryUnit(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	x, i := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("i")
	field := polynomial.NewDifferentialField("x")
	if err := field.AddAlgebraicConstant(i.Mul(i).Add(one), "i", 0); err != nil {
		t.Fatal(err)
	}
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x, one)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	A := polynomial.NewRationalFunc(one.Add(i.Mul(x)), one.Add(x.Mul(x)))
	rep := polynomial.NewPolyOverFieldConst(A).Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1))

	res, err := integrateQuadraticPolynomial(NewAlgebraicFunction(rep, ext), ext, field.DerivOp, field)
	if err != nil || res == nil || !res.IsElementary {
		t.Fatalf("want an elementary result, got res=%v err=%v", res, err)
	}
	if len(res.LogParts) != 1 {
		t.Fatalf("want one log part for the A part, got %d", len(res.LogParts))
	}
	lp := res.LogParts[0]
	if lp.CoeffPoly == nil || lp.CoeffPoly.Degree() != 1 {
		t.Fatalf("the residue of 1/(1 - i*x) is the single z = i; got residue polynomial %v", lp.CoeffPoly)
	}
	if s := lp.CoeffPoly.String() + " " + lp.ArgPoly.String(); strings.Contains(s, "i^2") {
		t.Fatalf("log part still carries i^2 (computed with i free): %s", s)
	}
}
