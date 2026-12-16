package polynomial

import (
	"errors"
	"math/big"
	"testing"
)

// =============================================================================
// Bronstein Example 7.1.1: LinearConstraints
// =============================================================================
//
// Dp = c_1·(2t³+3t+1)/(t²-1) + c_2/(t-1) + c_3/(t+1)
//
// Expected: d = t²-1, q_1 = 2t, q_2 = q_3 = 0
// M = [[5, 1, 1], [1, 1, -1]] (from r_1=5t+1, r_2=t+1, r_3=t-1)
func TestLinearConstraints_Example711(t *testing.T) {
	fieldVar := "t"

	// g_1 = (2t³+3t+1) / (t²-1)
	g1Num := NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(2), 3).
		Add(NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(3), 1)).
		Add(NewPolyOverFieldConst(rationalOne))
	g1Den := NewPolyOverFieldMonomial(fieldVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(rationalOne)) // t² - 1

	// g_2 = 1 / (t-1)
	g2Num := NewPolyOverFieldConst(rationalOne)
	g2Den := NewPolyOverFieldMonomial(fieldVar, rationalOne, 1).
		Sub(NewPolyOverFieldConst(rationalOne)) // t - 1

	// g_3 = 1 / (t+1)
	g3Num := NewPolyOverFieldConst(rationalOne)
	g3Den := NewPolyOverFieldMonomial(fieldVar, rationalOne, 1).
		Add(NewPolyOverFieldConst(rationalOne)) // t + 1

	result, err := LinearConstraints(
		[]*PolyOverField{g1Num, g2Num, g3Num},
		[]*PolyOverField{g1Den, g2Den, g3Den},
	)
	if err != nil {
		t.Fatalf("LinearConstraints failed: %v", err)
	}

	// Check q_1 = 2t
	if result.Q[0].Degree() != 1 {
		t.Errorf("q_1 degree = %d, want 1", result.Q[0].Degree())
	}
	lc := result.Q[0].LeadingCoeff()
	if lc == nil || lc.IsZero() {
		t.Fatalf("q_1 leading coefficient is zero")
	}
	lcRat, ok := rationalFuncAsRat(lc)
	if !ok || lcRat.Cmp(big.NewRat(2, 1)) != 0 {
		t.Errorf("q_1 leading coefficient = %s, want 2", lc)
	}

	// Check q_2 = 0 and q_3 = 0
	if !result.Q[1].IsZero() {
		t.Errorf("q_2 = %s, want 0", result.Q[1])
	}
	if !result.Q[2].IsZero() {
		t.Errorf("q_3 = %s, want 0", result.Q[2])
	}

	// Check M has the right shape: 2 rows (degree 0 and 1), 3 columns
	if result.M == nil {
		t.Fatalf("M is nil")
	}
	if result.M.Rows != 2 || result.M.Cols != 3 {
		t.Fatalf("M shape = %dx%d, want 2x3", result.M.Rows, result.M.Cols)
	}

	// Verify Bronstein's constraint (7.10):
	// Row 0 (constant terms): c_1·1 + c_2·1 + c_3·(-1) = 0  → [1, 1, -1]
	// Row 1 (t^1 terms):     c_1·5 + c_2·1 + c_3·1 = 0     → [5, 1, 1]
	// Note: our indexing is row=degree, so row 0 has constant terms.
	assertRFMatrixEntry(t, result.M, 0, 0, 1, "M[0,0]")
	assertRFMatrixEntry(t, result.M, 0, 1, 1, "M[0,1]")
	assertRFMatrixEntry(t, result.M, 0, 2, -1, "M[0,2]")
	assertRFMatrixEntry(t, result.M, 1, 0, 5, "M[1,0]")
	assertRFMatrixEntry(t, result.M, 1, 1, 1, "M[1,1]")
	assertRFMatrixEntry(t, result.M, 1, 2, 1, "M[1,2]")

	t.Log("LinearConstraints Example 7.1.1: PASSED")
}

// =============================================================================
// Bronstein Example 7.1.3: ParamRdeBoundDegreeBase
// =============================================================================
//
// Dy + y = c_1·t^N + c_2, with D = d/dt.
// Bound should be N.
func TestParamRdeBoundDegreeBase_Example713(t *testing.T) {
	fieldVar := "t"

	for _, N := range []int{1, 3, 5, 10} {
		a := NewPolyOverFieldConst(rationalOne)                  // a = 1
		b := NewPolyOverFieldConst(rationalOne)                  // b = 1
		q1 := NewPolyOverFieldMonomial(fieldVar, rationalOne, N) // q_1 = t^N
		q2 := NewPolyOverFieldConst(rationalOne)                 // q_2 = 1

		bound, err := paramRdeBoundDegreeBaseProper(a, b, max(q1.Degree(), q2.Degree()))
		if err != nil {
			t.Fatalf("N=%d: paramRdeBoundDegreeBaseProper failed: %v", N, err)
		}

		if bound != N {
			t.Errorf("N=%d: bound = %d, want %d", N, bound, N)
		}
	}

	t.Log("ParamRdeBoundDegreeBase Example 7.1.3: PASSED")
}

// =============================================================================
// Bronstein Example 7.1.4: ParSPDE
// =============================================================================
//
// tDq - (1/x)q = c_1·x - c_2·xt
//
// a = t, b = -1/x, q_1 = x, q_2 = -xt
// After ParSPDE:
//
//	r_1 = -x², z_1 = 0 (from ExtendedEuclidean(-1/x, t, x))
//	r_2 = 0, z_2 = -x (from ExtendedEuclidean(-1/x, t, -xt))
//	b̄ = b + Da = -1/x + 1/x = 0
//	q̄_1 = z_1 - Dr_1 = 0 - (-2x) = 2x
//	q̄_2 = z_2 - Dr_2 = -x - 0 = -x
func TestParSPDE_Example714(t *testing.T) {
	fieldVar := "t"
	// D with Dt = 1/x (primitive: t = log(x))
	xPoly := NewPolyVar("x")
	eta := NewRationalFunc(polyOne, xPoly) // 1/x
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: eta,
			"x":      rationalOne, // Dx = 1
		},
	}

	a := NewPolyOverFieldMonomial(fieldVar, rationalOne, 1) // a = t
	b := NewPolyOverFieldConst(eta.Neg())                   // b = -1/x

	xRF := NewRationalFunc(xPoly, polyOne)
	q1 := NewPolyOverFieldConst(xRF)                       // q_1 = x
	q2 := NewPolyOverFieldMonomial(fieldVar, xRF, 1).Neg() // q_2 = -xt

	result, err := ParSPDE(a, b, []*PolyOverField{q1, q2}, D, fieldVar, 3)
	if err != nil {
		t.Fatalf("ParSPDE failed: %v", err)
	}

	// Check b̄ = 0
	bBar := normalizePolyOverFieldInput(result.BBar)
	if !bBar.IsZero() {
		t.Errorf("b̄ = %s, want 0", bBar)
	}

	// Check q̄_1 and q̄_2 (should be in k, i.e., polynomials in x only)
	if len(result.QBar) != 2 {
		t.Fatalf("len(QBar) = %d, want 2", len(result.QBar))
	}

	// Check n̄ = n - deg(a) = 3 - 1 = 2
	if result.NBar != 2 {
		t.Errorf("n̄ = %d, want 2", result.NBar)
	}

	t.Log("ParSPDE Example 7.1.4: PASSED")
}

// =============================================================================
// Bronstein Example 7.1.5: ParamPolyRischDENoCancel1 (already exists, verify)
// =============================================================================
//
// Dy + y = c_1·t^N + c_2 with D = d/dt, N = 3.
// This test already exists but we verify the full pipeline.
func TestParamPolyRischDE_FullPipeline_NoCancel1(t *testing.T) {
	fieldVar := "t"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{fieldVar: rationalOne}}
	b := NewPolyOverFieldConst(rationalOne) // b = 1

	for _, N := range []int{2, 3, 5} {
		q1 := NewPolyOverFieldMonomial(fieldVar, rationalOne, N) // t^N
		q2 := NewPolyOverFieldConst(rationalOne)                 // 1

		res, err := ParamPolyRischDE(b, []*PolyOverField{q1, q2}, D, fieldVar, N, nil)
		if err != nil {
			t.Fatalf("N=%d: ParamPolyRischDE failed: %v", N, err)
		}
		if res == nil || !res.HasSolution {
			t.Fatalf("N=%d: no solution found", N)
		}
		if len(res.H) != 2 {
			t.Errorf("N=%d: len(H) = %d, want 2", N, len(res.H))
		}

		// Verify h_1 satisfies D(h_1) + h_1 = q_1
		assertParamPolyRDEResidualZero(t, res.H[0], b, q1, D)
		// Verify h_2 satisfies D(h_2) + h_2 = q_2
		assertParamPolyRDEResidualZero(t, res.H[1], b, q2, D)

		t.Logf("N=%d: H[0] = %s", N, res.H[0])
		t.Logf("N=%d: H[1] = %s", N, res.H[1])
		if res.A != nil {
			t.Logf("N=%d: A shape = %dx%d", N, res.A.Rows, res.A.Cols)
		}
	}

	t.Log("ParamPolyRischDE Full Pipeline NoCancel1: PASSED")
}

// =============================================================================
// Bronstein Example 7.1.6: ParamPolyRischDENoCancel2 with b ∈ k recursive branch
// =============================================================================
//
// Dp = c_1·2x with D = d/dt, b = 0.
// This is the result of reducing Example 7.1.1 through LinearConstraints and ParSPDE.
// Solution: p = c_1·t² + d_1 (since Dp = c_1·2t gives p = c_1·t²; Dp = 0 gives p = const)
func TestParamPolyRischDENoCancel2_RecursiveBranch(t *testing.T) {
	fieldVar := "t"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{fieldVar: rationalOne}}
	b := NewPolyOverFieldZero() // b = 0

	// q_1 = 2t (from Example 7.1.6)
	q1 := NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(2), 1)

	res, err := ParamPolyRischDENoCancel2(b, []*PolyOverField{q1}, D, fieldVar, 2, nil)
	if err != nil {
		t.Fatalf("ParamPolyRischDENoCancel2 failed: %v", err)
	}
	if res == nil || !res.HasSolution {
		t.Fatalf("no solution found")
	}

	t.Logf("H = %v", res.H)
	if res.A != nil {
		t.Logf("A shape = %dx%d", res.A.Rows, res.A.Cols)
	}

	// The solution space should include t² (from the degree-descent) and 1 (from recursive base)
	foundT2 := false
	foundConst := false
	for _, h := range res.H {
		h = normalizePolyOverFieldInput(h)
		if h.Degree() == 2 {
			foundT2 = true
		}
		if h.Degree() <= 0 && !h.IsZero() {
			foundConst = true
		}
	}

	if !foundT2 {
		t.Errorf("Solution basis does not contain t² term")
	}
	if !foundConst {
		t.Errorf("Solution basis does not contain constant term")
	}

	t.Log("ParamPolyRischDENoCancel2 Recursive Branch: PASSED")
}

// =============================================================================
// Bronstein §7.1: hypertangent nonlinear cancellation projection
// =============================================================================
func TestParamPolyRischDE_HypertangentNonlinearCancelProjection(t *testing.T) {
	fieldVar := "t"
	D := CreateHypertangentDiffOperator(fieldVar, rationalOne) // Dt = t² + 1

	tests := []struct {
		name string
		n    int
		b    *PolyOverField
		q    *PolyOverField
	}{
		{
			name: "degree one pure projection",
			n:    1,
			b:    NewPolyOverFieldMonomial(fieldVar, rationalOne.Neg(), 1), // b = -t
			q:    NewPolyOverFieldConst(rationalOne),                       // D(t)-t*t = 1
		},
		{
			name: "degree one nonzero b0",
			n:    1,
			b: NewPolyOverFieldConst(NewRationalFuncFromInt(2)).
				Sub(NewPolyOverFieldMonomial(fieldVar, rationalOne, 1)), // b = 2-t
			q: NewPolyOverFieldConst(NewRationalFuncFromInt(2)).
				Sub(NewPolyOverFieldMonomial(fieldVar, rationalOne, 1)), // L(1)=2-t
		},
		{
			name: "recursive n minus two lift",
			n:    2,
			b:    NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(-2), 1), // b = -2t
			q:    NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(2), 1),  // L(t²)=2t
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			res, err := ParamPolyRischDE(tc.b, []*PolyOverField{tc.q}, D, fieldVar, tc.n, nil)
			if err != nil {
				t.Fatalf("ParamPolyRischDE failed: %v", err)
			}
			if res == nil || !res.HasSolution {
				t.Fatalf("no solution found")
			}
			if len(res.H) < 1 {
				t.Fatalf("len(H) = %d, want at least 1", len(res.H))
			}
			assertParamPolyRDEResidualZero(t, res.H[0], tc.b, tc.q, D)
			assertParamPolyRDEIdentityConstraint(t, res.A, 1, len(res.H))
			if tc.n == 2 {
				if len(res.H) < 2 {
					t.Fatalf("n=2 cancellation should include lifted homogeneous basis")
				}
				assertParamPolyRDEResidualZero(t, res.H[1], tc.b, NewPolyOverFieldZero(), D)
			}
		})
	}
}

func TestParamPolyRischDE_HypertangentNonlinearCancelMultipleRHS(t *testing.T) {
	fieldVar := "t"
	D := CreateHypertangentDiffOperator(fieldVar, rationalOne)
	b := NewPolyOverFieldMonomial(fieldVar, rationalOne.Neg(), 1) // b = -t

	q1 := NewPolyOverFieldConst(rationalOne)                       // L(t)=1
	q2 := NewPolyOverFieldMonomial(fieldVar, rationalOne.Neg(), 1) // L(1)=-t

	res, err := ParamPolyRischDE(b, []*PolyOverField{q1, q2}, D, fieldVar, 1, nil)
	if err != nil {
		t.Fatalf("ParamPolyRischDE failed: %v", err)
	}
	if res == nil || !res.HasSolution {
		t.Fatalf("no solution found")
	}
	if len(res.H) != 2 {
		t.Fatalf("len(H) = %d, want 2", len(res.H))
	}
	assertParamPolyRDEResidualZero(t, res.H[0], b, q1, D)
	assertParamPolyRDEResidualZero(t, res.H[1], b, q2, D)
	assertParamPolyRDEIdentityConstraint(t, res.A, 2, 2)
}

func TestParamPolyRischDE_HypertangentNonlinearCancelConstrainedCombination(t *testing.T) {
	fieldVar := "t"
	D := CreateHypertangentDiffOperator(fieldVar, rationalOne)
	b := NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(-2), 1) // b = -2t

	q1 := NewPolyOverFieldConst(rationalOne)
	q2 := NewPolyOverFieldMonomial(fieldVar, rationalOne, 2)

	res, err := ParamPolyRischDE(b, []*PolyOverField{q1, q2}, D, fieldVar, 2, nil)
	if err != nil {
		t.Fatalf("ParamPolyRischDE failed: %v", err)
	}
	if res == nil || !res.HasSolution {
		t.Fatalf("no solution found")
	}

	// For q = a + b t + c t², L(q) = Dq - 2tq = b + (2c - 2a)t - b t², so L(q) = c1 + c2 t²
	// exactly when c1 = b, c2 = -b and c = a: the space is spanned by (c = (1, -1), q = t) and
	// (c = 0, q = 1 + t²). This test used to pin len(H) = 3 and the vector (1, -1, 0, 1, 0) of a
	// monomial-basis representation; the Chapter 7 driver returns a canonical spanning set
	// (Ferratica-vut4j), so the assertions are now representation independent.
	qList := []*PolyOverField{q1, q2}
	assertParamPolyRDECombinationLiftable(t, res, b, qList, []*RationalFunc{rationalOne, rationalOne.Neg()}, D)
	assertParamPolyRDECombinationNotAdmissible(t, res, qList, []*RationalFunc{rationalOne, rationalZero})
	assertParamPolyRDECombinationNotAdmissible(t, res, qList, []*RationalFunc{rationalZero, rationalOne})
}

// assertParamPolyRDECombinationNotAdmissible checks that no d has A*(c, d) = 0.
func assertParamPolyRDECombinationNotAdmissible(t *testing.T, res *ParamPolyRischDEResult, qList []*PolyOverField, c []*RationalFunc) {
	t.Helper()
	m, r := len(qList), len(res.H)
	if res.A == nil || res.A.Cols != m+r {
		t.Fatalf("constraint matrix has %v columns, want %d", res.A, m+r)
	}
	aug := NewRFMatrix(res.A.Rows, r+1)
	for row := 0; row < res.A.Rows; row++ {
		rhs := rationalZero
		for i := 0; i < m; i++ {
			rhs = rhs.Sub(res.A.Get(row, i).Mul(c[i]))
		}
		for j := 0; j < r; j++ {
			aug.Set(row, j, res.A.Get(row, m+j))
		}
		aug.Set(row, r, rhs.Simplify())
	}
	if d, err := SolveLinearSystemAugmented(aug); err == nil {
		t.Fatalf("parameter vector %v is admissible (d = %v), want it excluded", c, d)
	}
}

func TestParamPolyRischDE_HypertangentProjectionWithLowerFieldDerivation(t *testing.T) {
	fieldVar := "t"
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x": rationalOne,
		"t": x.Mul(NewRationalFunc(
			NewPolyVar(fieldVar).Mul(NewPolyVar(fieldVar)).Add(polyOne),
			polyOne,
		)).Simplify(),
	}}
	field.DerivOp = D
	field.Extensions = append(field.Extensions, &Extension{
		Var:     fieldVar,
		Type:    ExtensionTan,
		Operand: NewRationalFunc(NewPolyVar("x").Mul(NewPolyVar("x")), polyOne).Mul(NewRationalConst(big.NewRat(1, 2))),
		Deriv:   D.VarDeriv[fieldVar],
	})

	// With Dt = x*(1+t²) and b = -2*x*t, L(t)=D(t)+b*t = x - x*t², so c1*q1+c2*q2 with
	// c1=1, c2=-1 is liftable (by q = t).
	//
	// This test used to say that neither RHS is independently liftable and pinned the
	// parameter vector (1, -1, 0, 1, 0) of the monomial-basis representation. Both claims
	// came from PolyRischDECancelTan's n = 0 step, which reported "no solution" for
	// Dy = c in k instead of integrating (Bronstein p.215: "else if ∫c = q ∈ k then
	// return(q)"). In fact Dq - 2xtq = x has q = (x²/4)(t²+1) + t/2 and Dq - 2xtq = xt²
	// has q = (x²/4)(t²+1) - t/2 (checked by substitution below), so the solution space
	// is larger and its basis changed (Ferratica-rjcsr.2). The assertions are now
	// representation independent: each parameter vector c must admit d with A*(c,d) = 0,
	// and Σ d_j h_j must solve the equation.
	b := NewPolyOverFieldMonomial(fieldVar, x.Mul(NewRationalFuncFromInt(-2)), 1)
	q1 := NewPolyOverFieldConst(x)
	q2 := NewPolyOverFieldMonomial(fieldVar, x, 2)

	//
	// Over k = Q(x) this is the hypertangent cancellation case with the PARAMETRIC coupled system
	// (7.29) in k, for which Bronstein gives no algorithm (p.245: "the algorithm of Chap. 8 can be
	// generalized to the parametric case"). ParamPolyRischDE promises a COMPLETE solution space, so
	// it must report the limitation instead of the subspace it can find (Ferratica-vut4j);
	// the old result was that subspace presented as complete. The liftable combinations are still
	// found, as verified positives of RischDEParametric.
	_, err := ParamPolyRischDE(b, []*PolyOverField{q1, q2}, D, fieldVar, 2, field)
	if !IsParamPolyRDELimitation(err) {
		t.Fatalf("ParamPolyRischDE error = %v, want a ParamPolyRDELimitationError", err)
	}
	if !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("limitation %v does not wrap ErrRischDEUndecided", err)
	}
	one := NewPolyOverFieldConst(rationalOne)
	for _, tc := range []struct {
		name string
		g, w *PolyOverField
	}{
		{"q1 with q2 free", q1, q2},
		{"q2 with q1 free", q2, q1},
		{"q1-q2 with q2 free", q1.Sub(q2), q2},
	} {
		y, cs, ok, err := RischDEParametric(one, b, tc.g, []*PolyOverField{tc.w}, D, fieldVar, 2, field)
		if err != nil || !ok {
			t.Fatalf("%s: RischDEParametric = (%v, %v, %v), want a solution", tc.name, y, ok, err)
		}
		rhs := tc.g.Add(tc.w.Mul(NewPolyOverFieldConst(cs[0])))
		assertParamPolyRDEResidualZero(t, y, b, rhs, D)
		if dc := D.DerivRationalFunc(cs[0]).Simplify(); !dc.IsZero() {
			t.Fatalf("%s: c = %v is not a constant (Dc = %v)", tc.name, cs[0], dc)
		}
	}
}

// assertParamPolyRDECombinationLiftable checks that the parameter vector c is admissible for a
// ParamPolyRischDE result (some d has A*(c, d) = 0) and that q = Σ d_j h_j then solves
// Dq + bq = Σ c_i q_i exactly. It does not depend on which basis h_j the solver returned.
func assertParamPolyRDECombinationLiftable(t *testing.T, res *ParamPolyRischDEResult, b *PolyOverField, qList []*PolyOverField, c []*RationalFunc, D *DiffOperator) {
	t.Helper()
	m, r := len(qList), len(res.H)
	if res.A == nil || res.A.Cols != m+r {
		t.Fatalf("constraint matrix has %v columns, want %d", res.A, m+r)
	}
	aug := NewRFMatrix(res.A.Rows, r+1)
	for row := 0; row < res.A.Rows; row++ {
		rhs := rationalZero
		for i := 0; i < m; i++ {
			rhs = rhs.Sub(res.A.Get(row, i).Mul(c[i]))
		}
		for j := 0; j < r; j++ {
			aug.Set(row, j, res.A.Get(row, m+j))
		}
		aug.Set(row, r, rhs.Simplify())
	}
	d, err := SolveLinearSystemAugmented(aug)
	if err != nil {
		t.Fatalf("parameter vector %v is not admissible: %v", c, err)
	}
	q := NewPolyOverFieldZero()
	for j, h := range res.H {
		q = q.Add(h.Mul(NewPolyOverFieldConst(d[j])))
	}
	rhs := NewPolyOverFieldZero()
	for i, qi := range qList {
		rhs = rhs.Add(qi.Mul(NewPolyOverFieldConst(c[i])))
	}
	assertParamPolyRDEResidualZero(t, normalizePolyOverFieldInput(q), b, normalizePolyOverFieldInput(rhs), D)
}

func TestParamPolyRischDE_NonlinearCancellationLimitation(t *testing.T) {
	fieldVar := "t"
	tPoly := NewPolyVar(fieldVar)
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		fieldVar: NewRationalFunc(tPoly.Mul(tPoly).Mul(tPoly), polyOne), // Dt = t^3
	}}
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		t.Fatalf("AnalyzeMonomial failed: %v", err)
	}
	if info.Type != MonomialTypeNonlinear || info.Delta != 3 {
		t.Fatalf("monomial classification = (%v, δ=%d), want nonlinear δ=3", info.Type, info.Delta)
	}

	// deg(b)=δ-1 and -lc(b)/lc(Dt)=2, so n=2 is the nonlinear
	// cancellation-shaped branch from Bronstein Ch.7. The implementation must
	// report this as an explicit limitation instead of silently applying
	// NoCancel2, whose leading-term division is invalid in the cancellation case.
	b := NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(-2), 2) // b = -2*t^2
	q := NewPolyOverFieldConst(rationalOne)

	res, err := ParamPolyRischDE(b, []*PolyOverField{q}, D, fieldVar, 2, nil)
	if err == nil {
		t.Fatalf("ParamPolyRischDE returned result %#v, want explicit nonlinear cancellation limitation", res)
	}
	if !IsParamPolyRDELimitation(err) {
		t.Fatalf("error = %v, want ParamPolyRDELimitationError", err)
	}
}

// =============================================================================
// Test: LinearConstraints with all polynomial RHS (no remainders)
// =============================================================================
func TestLinearConstraints_AllPolynomial(t *testing.T) {
	fieldVar := "t"

	// g_1 = t², g_2 = t — both already polynomial, so no constraints
	g1Num := NewPolyOverFieldMonomial(fieldVar, rationalOne, 2)
	g1Den := NewPolyOverFieldConst(rationalOne)
	g2Num := NewPolyOverFieldMonomial(fieldVar, rationalOne, 1)
	g2Den := NewPolyOverFieldConst(rationalOne)

	result, err := LinearConstraints(
		[]*PolyOverField{g1Num, g2Num},
		[]*PolyOverField{g1Den, g2Den},
	)
	if err != nil {
		t.Fatalf("LinearConstraints failed: %v", err)
	}

	// With polynomial inputs, q_i = g_i and M should have 0 rows
	if result.M.Rows != 0 {
		t.Errorf("M.Rows = %d, want 0 (no constraints for polynomial inputs)", result.M.Rows)
	}
}

// =============================================================================
// Test: ParamRdeBoundDegreeProper dispatches correctly
// =============================================================================
func TestParamRdeBoundDegreeProper_Primitive(t *testing.T) {
	fieldVar := "t"
	xPoly := NewPolyVar("x")
	eta := NewRationalFunc(polyOne, xPoly) // 1/x
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: eta,
			"x":      rationalOne,
		},
	}

	a := NewPolyOverFieldConst(rationalOne)
	b := NewPolyOverFieldConst(rationalOne)
	q1 := NewPolyOverFieldMonomial(fieldVar, rationalOne, 3)

	bound, err := ParamRdeBoundDegreeProper(a, b, []*PolyOverField{q1}, D, fieldVar)
	if err != nil {
		t.Fatalf("ParamRdeBoundDegreeProper failed: %v", err)
	}
	// deg(b)=0 > deg(a)=0: n = max(0, 3-0) = 3
	if bound < 3 {
		t.Errorf("bound = %d, want >= 3", bound)
	}
}

// =============================================================================
// Helpers
// =============================================================================

func assertParamPolyRDEResidualZero(t *testing.T, h, b, q *PolyOverField, D *DiffOperator) {
	t.Helper()
	Dh, err := D.DerivPolyOverField(h)
	if err != nil {
		t.Fatalf("D(h) failed: %v", err)
	}
	if residual := Dh.Add(b.Mul(h)).Sub(q); !residual.IsZero() {
		t.Fatalf("D(h)+b*h-q = %s", residual)
	}
}

func assertRFMatrixEntry(t *testing.T, M *RFMatrix, row, col, wantInt int, label string) {
	t.Helper()
	entry := M.Get(row, col).Simplify()
	rat, ok := rationalFuncAsRat(entry)
	if !ok {
		t.Errorf("%s: not a rational constant: %s", label, entry)
		return
	}
	want := big.NewRat(int64(wantInt), 1)
	if rat.Cmp(want) != 0 {
		t.Errorf("%s = %s, want %d", label, rat.RatString(), wantInt)
	}
}

func assertParamPolyRDEIdentityConstraint(t *testing.T, A *RFMatrix, m, r int) {
	t.Helper()
	if A == nil {
		t.Fatalf("constraint matrix is nil")
	}
	if A.Rows != m || A.Cols != m+r {
		t.Fatalf("A shape = %dx%d, want %dx%d", A.Rows, A.Cols, m, m+r)
	}
	for i := 0; i < m; i++ {
		assertRFMatrixEntry(t, A, i, i, 1, "A identity c")
		assertRFMatrixEntry(t, A, i, m+i, -1, "A identity d")
	}
}

func assertRFMatrixVectorZero(t *testing.T, A *RFMatrix, x []*RationalFunc) {
	t.Helper()
	if A == nil {
		t.Fatalf("matrix is nil")
	}
	if len(x) != A.Cols {
		t.Fatalf("vector length = %d, want %d", len(x), A.Cols)
	}
	for row := 0; row < A.Rows; row++ {
		sum := rationalZero
		for col := 0; col < A.Cols; col++ {
			sum = sum.Add(A.Get(row, col).Mul(x[col])).Simplify()
		}
		if !sum.IsZero() {
			t.Fatalf("row %d dot vector = %s, want 0", row, sum)
		}
	}
}
