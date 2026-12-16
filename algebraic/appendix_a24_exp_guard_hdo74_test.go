package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-hdo74: tryIntegrateAppendixA24ExpCase views y^n = theta as a hyperexponential
// monomial over F only when theta'/theta = v' lies in F (Trager App. A.2, printed p.290). With
// D(theta) = -u/theta (theta = sqrt(1-u^2), algebraic over k(u)) the quotient -u/theta^2 mentions
// theta, so the route must decline instead of running a Risch DE outside its theorem (it took
// 56-72 s on sec(x)^(7/2)/(1+i*tan(x))^4).

func a24Model(theta string) *AlgebraicExtension {
	minPoly := polynomial.NewPolyOverFieldMonomial("w", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polynomial.NewPolyVar(theta), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	return NewAlgebraicExtension(minPoly, theta, "w")
}

func a24IntegrandW(ext *AlgebraicExtension) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("w", polynomial.NewRationalOne(), 1), ext)
}

func TestAppendixA24ExpCaseDeclinesWhenThetaIsNotExponential(t *testing.T) {
	ext := a24Model("t")
	D := polynomial.CreateBaseDiffOperator("u")
	t2 := polynomial.NewPolyVar("t")
	D.VarDeriv["t"] = polynomial.NewRationalFunc(polynomial.NewPolyVar("u").Neg(), t2) // D(t) = -u/t
	if res, ok, err := tryIntegrateAppendixA24ExpCase(a24IntegrandW(ext), ext, D); ok || res != nil || err != nil {
		t.Fatalf("theta'/theta = -u/t^2 is not in F: want a decline, got ok=%v res=%v err=%v", ok, res, err)
	}
}

func TestAppendixA24ExpCaseStillHandlesExponential(t *testing.T) {
	// theta = exp(x): D(theta) = theta, so theta'/theta = 1 is in F and w = sqrt(theta) has the
	// elementary integral 2*w.
	ext := a24Model("t")
	D := polynomial.CreateBaseDiffOperator("x")
	D.VarDeriv["t"] = polynomial.NewRationalFunc(polynomial.NewPolyVar("t"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	res, ok, err := tryIntegrateAppendixA24ExpCase(a24IntegrandW(ext), ext, D)
	if err != nil || !ok || res == nil {
		t.Fatalf("exp case must still be handled: ok=%v res=%v err=%v", ok, res, err)
	}
	if !res.IsElementary {
		t.Fatalf("int sqrt(exp(x)) dx is elementary, got %+v", res)
	}
}
