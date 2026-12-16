package polynomial

import "testing"

func xPolyOverFieldPow(deg int) *PolyOverField {
	if deg <= 0 {
		return pofInt(1)
	}
	x := NewPolyOverFieldVar("x")
	out := pofInt(1)
	for i := 0; i < deg; i++ {
		out = out.Mul(x)
	}
	return out
}

func TestAZSolveHyperexponentialRationalPart_Example2216(t *testing.T) {
	// g'/g = (x^2+4x+2)/(x^2+x)
	x := NewPolyOverFieldVar("x")
	a := x.Mul(x).Add(x.Mul(pofInt(4))).Add(pofInt(2))
	b := x.Mul(x).Add(x)

	res, err := azSolveHyperexponentialRationalPart(a, b)
	if err != nil {
		t.Fatalf("azSolveHyperexponentialRationalPart failed: %v", err)
	}
	if res == nil || !res.HasSolution || res.U == nil || res.V == nil {
		t.Fatalf("expected a rational solution, got %+v", res)
	}

	// Validate equation (5): b u' v - b u v' + a u v = b v^2.
	uPrime, err := res.U.Differentiate()
	if err != nil {
		t.Fatalf("u' failed: %v", err)
	}
	vPrime, err := res.V.Differentiate()
	if err != nil {
		t.Fatalf("v' failed: %v", err)
	}
	lhs := b.Mul(uPrime).Mul(res.V).Sub(b.Mul(res.U).Mul(vPrime)).Add(a.Mul(res.U).Mul(res.V))
	rhs := b.Mul(res.V).Mul(res.V)
	if !lhs.Sub(rhs).IsZero() {
		t.Fatalf("solution does not satisfy equation (5)\nLHS: %s\nRHS: %s\nU: %s\nV: %s", lhs, rhs, res.U, res.V)
	}
}

func TestAZSolveHyperexponentialRationalPart_UnsolvableInvX(t *testing.T) {
	// g = 1/x, so sigma = g'/g = -1/x => a=-1,b=x.
	// There is no rational tau solving tau' + sigma*tau = 1.
	x := NewPolyOverFieldVar("x")
	a := pofInt(-1)
	b := x

	res, err := azSolveHyperexponentialRationalPart(a, b)
	if err != nil {
		t.Fatalf("azSolveHyperexponentialRationalPart failed: %v", err)
	}
	if res == nil {
		t.Fatalf("expected non-nil result")
	}
	if res.HasSolution {
		t.Fatalf("expected unsolvable, got U=%s V=%s", res.U, res.V)
	}
}

func TestTryIntegrateHyperexponentialAZ_X5ExpX(t *testing.T) {
	field := NewDifferentialField("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(xRF, "t"); err != nil {
		t.Fatalf("failed to add exp extension: %v", err)
	}

	xPow5 := NewPolyVar("x")
	for i := 0; i < 4; i++ {
		xPow5 = xPow5.Mul(NewPolyVar("x"))
	}
	coeff := NewRationalFunc(xPow5, polyOne)
	fNum := NewPolyOverFieldMonomial("t", coeff, 1)
	fDen := NewPolyOverFieldConst(rationalOne)

	azResult, ok, err := tryIntegrateHyperexponentialAZ(fNum, fDen, field, "t")
	if err != nil {
		t.Fatalf("tryIntegrateHyperexponentialAZ errored: %v", err)
	}
	if !ok || azResult == nil || !azResult.IsElementary {
		t.Fatalf("expected AZ solver to integrate x^5*exp(x), got ok=%v result=%+v", ok, azResult)
	}

	verified, err := VerifyHyperexponentialIntegral(azResult, fNum, fDen, field.DerivOp)
	if err != nil {
		t.Fatalf("verification failed: %v", err)
	}
	if !verified {
		t.Fatalf("AZ result failed derivative verification")
	}
}

func TestIntegrateHyperexponentialAZ_XnExpXFamily(t *testing.T) {
	field := NewDifferentialField("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(xRF, "t"); err != nil {
		t.Fatalf("failed to add exp extension: %v", err)
	}
	fDen := NewPolyOverFieldConst(rationalOne)

	for n := 0; n <= 6; n++ {
		xPow := xPolyOverFieldPow(n)
		coeffRF, err := PolyOverFieldToRationalFuncMultivariate(xPow)
		if err != nil {
			t.Fatalf("n=%d: failed to convert x^n coeff: %v", n, err)
		}
		fNum := NewPolyOverFieldMonomial("t", coeffRF, 1) // x^n * exp(x)

		res, err := IntegrateHyperexponential(fNum, fDen, field, "t")
		if err != nil {
			t.Fatalf("n=%d: IntegrateHyperexponential failed: %v", n, err)
		}
		if res == nil || !res.IsElementary {
			t.Fatalf("n=%d: expected elementary integral for x^n*exp(x), got %+v", n, res)
		}
		ok, err := VerifyHyperexponentialIntegral(res, fNum, fDen, field.DerivOp)
		if err != nil {
			t.Fatalf("n=%d: verification failed: %v", n, err)
		}
		if !ok {
			t.Fatalf("n=%d: derivative check failed for integrated x^n*exp(x)", n)
		}
	}
}

func TestIntegrateHyperexponentialAZ_Example2216Style(t *testing.T) {
	// Keith Ex. 22.16 uses g=(x^3+x^2)exp(x), whose logarithmic derivative is
	// sigma=(x^2+4x+2)/(x^2+x). Verify we integrate this integrand elementarily.
	field := NewDifferentialField("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(xRF, "t"); err != nil {
		t.Fatalf("failed to add exp extension: %v", err)
	}

	x := NewPolyOverFieldVar("x")
	coeff := x.Mul(x).Mul(x).Add(x.Mul(x)) // x^3 + x^2
	coeffRF, err := PolyOverFieldToRationalFuncMultivariate(coeff)
	if err != nil {
		t.Fatalf("failed converting coeff: %v", err)
	}
	fNum := NewPolyOverFieldMonomial("t", coeffRF, 1)
	fDen := NewPolyOverFieldConst(rationalOne)

	res, err := IntegrateHyperexponential(fNum, fDen, field, "t")
	if err != nil {
		t.Fatalf("IntegrateHyperexponential failed: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("expected elementary result, got %+v", res)
	}
	ok, err := VerifyHyperexponentialIntegral(res, fNum, fDen, field.DerivOp)
	if err != nil {
		t.Fatalf("verification failed: %v", err)
	}
	if !ok {
		t.Fatalf("result failed derivative verification")
	}
}

func TestAZSolveLinearEquationRUS_SparseHighDegree(t *testing.T) {
	// Solve U' = x^20 with a generous degree bound.
	// The sparse high-degree RHS exercises row/column pruning in the linear system.
	r := pofInt(1)
	s := NewPolyOverFieldZero()
	tPoly := xPolyOverFieldPow(20)

	U, ok, err := azSolveLinearEquationRUS(r, s, tPoly, 30)
	if err != nil {
		t.Fatalf("azSolveLinearEquationRUS failed: %v", err)
	}
	if !ok || U == nil || U.IsZero() {
		t.Fatalf("expected a nonzero solution, got ok=%v U=%v", ok, U)
	}

	UPrime, err := U.Differentiate()
	if err != nil {
		t.Fatalf("U' failed: %v", err)
	}
	if !UPrime.Sub(tPoly).IsZero() {
		t.Fatalf("solution mismatch for U' = x^20\nU: %s\nU': %s\nrhs: %s", U, UPrime, tPoly)
	}
}

func TestAZSolveLinearEquationRUSConstant_SolvesSparseHighDegree(t *testing.T) {
	// U' - U = x^30 has a unique polynomial solution (no free constant term),
	// so the constant-coefficient recurrence path should solve it directly.
	r := pofInt(1)
	s := pofInt(1)
	tPoly := xPolyOverFieldPow(30)

	coeffs, handled, hasSolution := azSolveLinearEquationRUSConstant(r, s, tPoly, 40)
	if !handled {
		t.Fatalf("expected constant-coefficient recurrence path to handle equation")
	}
	if !hasSolution || coeffs == nil {
		t.Fatalf("expected a solution from recurrence path")
	}

	U := NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		U = U.Add(NewPolyOverFieldMonomial("x", NewRationalConst(c), k))
	}
	U = normalizePolyOverFieldInput(U)
	if U.IsZero() {
		t.Fatalf("expected non-zero reconstructed polynomial solution")
	}

	UPrime, err := U.Differentiate()
	if err != nil {
		t.Fatalf("U' failed: %v", err)
	}
	if !UPrime.Sub(U).Sub(tPoly).IsZero() {
		t.Fatalf("recurrence solution mismatch for U' - U = x^30\nU: %s\nU': %s\nrhs: %s", U, UPrime, tPoly)
	}
}

func TestAZSolveLinearEquationRUSConstant_FreePivotFallsBack(t *testing.T) {
	// r=x, s=0, t=0 has a free constant term for U (any additive constant works),
	// so the recurrence should signal "not handled" and let the generic solver
	// choose a particular solution.
	r := NewPolyOverFieldVar("x")
	s := NewPolyOverFieldZero()
	tPoly := NewPolyOverFieldZero()

	_, handled, _ := azSolveLinearEquationRUSConstant(r, s, tPoly, 1)
	if handled {
		t.Fatalf("expected recurrence to defer when free pivots are present")
	}
}
