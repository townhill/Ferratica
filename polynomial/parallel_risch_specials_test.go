package polynomial

import (
	"math/big"
	"testing"
)

func TestFindSpecialsMV_FindsLinearSpecialInNonlinearTower(t *testing.T) {
	field := NewDifferentialField("x")
	// Adjoin a nonlinear "monomial" t with Dt = t^2.
	tVar := "t"
	tPoly := NewPolyVar(tVar)
	field.DerivOp.VarDeriv[tVar] = NewRationalFunc(tPoly.Mul(tPoly), polyOne)
	field.Extensions = append(field.Extensions, &Extension{
		Var:   tVar,
		Type:  ExtensionPrimitive,
		Deriv: field.DerivOp.VarDeriv[tVar],
	})

	specials := findSpecialsMV(field, polyOne, nil)
	found := false
	for _, p := range specials {
		if p != nil && p.String() == tPoly.String() {
			found = true
			break
		}
	}
	if !found {
		t.Fatalf("expected FindSpecials(hD) to include %s, got %v", tPoly, specials)
	}
}

func TestFindSpecialsMV_FindsOnePlusUSquaredInHypertangentLikeTower(t *testing.T) {
	field := NewDifferentialField("x")
	uVar := "u"
	u := NewPolyVar(uVar)
	u2Plus1 := polyMVPow(u, 2).Add(polyOne)
	two := NewPolyConst(big.NewRat(2, 1))

	// Du = (1+u^2)/2
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(u2Plus1, two)
	field.Extensions = append(field.Extensions, &Extension{
		Var:   uVar,
		Type:  ExtensionTan,
		Deriv: field.DerivOp.VarDeriv[uVar],
	})

	// clearDen = 2 so D̄ u = 1+u^2 and (1+u^2) should be special.
	specials := findSpecialsMV(field, two, nil)
	found := false
	for _, p := range specials {
		if p != nil && p.String() == u2Plus1.String() {
			found = true
			break
		}
	}
	if !found {
		t.Fatalf("expected FindSpecials(hD) to include %s, got %v", u2Plus1, specials)
	}
}

func TestFindSpecialsMV_FactorsClearedGeneratorDerivatives(t *testing.T) {
	field := NewDifferentialField("x")
	tVar := "t"
	tv := NewPolyVar(tVar)
	linear := tv.Add(NewPolyConst(big.NewRat(2, 1)))
	quadratic := polyMVPow(tv, 2).Add(tv.Mul(NewPolyConst(big.NewRat(2, 1)))).Add(NewPolyConst(big.NewRat(2, 1)))
	dt := NewRationalFunc(linear.Mul(quadratic), polyOne)
	field.DerivOp.VarDeriv[tVar] = dt
	field.Extensions = append(field.Extensions, &Extension{
		Var:   tVar,
		Type:  ExtensionPrimitive,
		Deriv: dt,
	})

	specials := findSpecialsMV(field, polyOne, nil)
	foundLinear := false
	foundQuadratic := false
	for _, p := range specials {
		if p == nil {
			continue
		}
		if p.Sub(linear).IsZero() {
			foundLinear = true
		}
		if p.Sub(quadratic).IsZero() {
			foundQuadratic = true
		}
	}
	if !foundLinear || !foundQuadratic {
		t.Fatalf("expected derivative factor specials %s and %s, got %v", linear, quadratic, specials)
	}
}

func TestFindSpecialsMV_LinearDarbouxSolverFindsAlgebraicEigenforms(t *testing.T) {
	field := NewDifferentialField("x")
	uVar := "u"
	vVar := "v"
	u := NewPolyVar(uVar)
	v := NewPolyVar(vVar)
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(v, polyOne)
	field.DerivOp.VarDeriv[vVar] = NewRationalFunc(u.Neg(), polyOne)
	field.Extensions = append(field.Extensions,
		&Extension{Var: uVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[uVar]},
		&Extension{Var: vVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[vVar]},
	)

	specials := findSpecialsMV(field, polyOne, nil)
	if !field.HasAlgebraicConstants() {
		t.Fatalf("expected linear Darboux solver to adjoin an algebraic eigenvalue constant")
	}
	foundMixed := 0
	for _, p := range specials {
		if p == nil {
			continue
		}
		if polyMVDegreeInVar(p, uVar) == 1 && polyMVDegreeInVar(p, vVar) == 1 {
			foundMixed++
		}
	}
	if foundMixed < 2 {
		t.Fatalf("expected conjugate algebraic linear Darboux eigenforms, got %v", specials)
	}
}

func TestFindSpecialsMV_QuadraticDarbouxSolverFindsInvariant(t *testing.T) {
	field := NewDifferentialField("x")
	uVar := "u"
	vVar := "v"
	u := NewPolyVar(uVar)
	v := NewPolyVar(vVar)
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(v, polyOne)
	field.DerivOp.VarDeriv[vVar] = NewRationalFunc(u.Neg(), polyOne)
	field.Extensions = append(field.Extensions,
		&Extension{Var: uVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[uVar]},
		&Extension{Var: vVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[vVar]},
	)

	want := polyMVPow(u, 2).Add(polyMVPow(v, 2)).PrimitivePart()
	specials := findSpecialsMV(field, polyOne, nil)
	for _, p := range specials {
		if p != nil && (p.Sub(want).IsZero() || p.Add(want).IsZero()) {
			return
		}
	}
	t.Fatalf("expected quadratic Darboux invariant %s, got %v", want, specials)
}

func TestFindSpecialsMV_ExtacticFindsNonlinearQuadraticDarbouxCurve(t *testing.T) {
	field := NewDifferentialField("u")
	uVar := "u"
	vVar := "v"
	u := NewPolyVar(uVar)
	v := NewPolyVar(vVar)
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(u, polyOne)
	field.DerivOp.VarDeriv[vVar] = NewRationalFunc(v.Add(polyMVPow(u, 2)), polyOne)
	field.Extensions = append(field.Extensions, &Extension{
		Var:   vVar,
		Type:  ExtensionPrimitive,
		Deriv: field.DerivOp.VarDeriv[vVar],
	})

	want := v.Sub(polyMVPow(u, 2)).PrimitivePart()
	wantNorm := want.PrimitivePart()
	if wantNorm.Sign() < 0 {
		wantNorm = wantNorm.Neg()
	}
	specials := findSpecialsMV(field, polyOne, nil)
	for _, p := range specials {
		if p == nil {
			continue
		}
		got := p.PrimitivePart()
		if got.Sign() < 0 {
			got = got.Neg()
		}
		if got.Sub(wantNorm).IsZero() {
			return
		}
	}
	t.Fatalf("expected extactic degree-2 Darboux curve %s, got %v", want, specials)
}

func TestFindSpecialsMV_GlobalFiniteSubspaceFindsThreeVariableEigenform(t *testing.T) {
	field := NewDifferentialField("x")
	uVar := "u"
	vVar := "v"
	wVar := "w"
	u := NewPolyVar(uVar)
	v := NewPolyVar(vVar)
	w := NewPolyVar(wVar)
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(v, polyOne)
	field.DerivOp.VarDeriv[vVar] = NewRationalFunc(w, polyOne)
	field.DerivOp.VarDeriv[wVar] = NewRationalFunc(u, polyOne)
	field.Extensions = append(field.Extensions,
		&Extension{Var: uVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[uVar]},
		&Extension{Var: vVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[vVar]},
		&Extension{Var: wVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[wVar]},
	)

	want := u.Add(v).Add(w).PrimitivePart()
	specials := findSpecialsMV(field, polyOne, nil)
	for _, p := range specials {
		if p != nil && (p.Sub(want).IsZero() || p.Add(want).IsZero()) {
			return
		}
	}
	t.Fatalf("expected global degree-1 Darboux eigenform %s, got %v", want, specials)
}

func TestFindSpecialsMV_SharedPositiveDegreeCofactorFindsThreeVariableLinearForm(t *testing.T) {
	field := NewDifferentialField("x")
	zVar := "z"
	uVar := "u"
	vVar := "v"
	wVar := "w"
	z := NewPolyVar(zVar)
	u := NewPolyVar(uVar)
	v := NewPolyVar(vVar)
	w := NewPolyVar(wVar)
	field.DerivOp.VarDeriv[zVar] = NewRationalFunc(polyOne, polyOne)
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(z.Mul(u).Add(v), polyOne)
	field.DerivOp.VarDeriv[vVar] = NewRationalFunc(z.Mul(v).Add(w), polyOne)
	field.DerivOp.VarDeriv[wVar] = NewRationalFunc(z.Mul(w).Add(u), polyOne)
	field.Extensions = append(field.Extensions,
		&Extension{Var: zVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[zVar]},
		&Extension{Var: uVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[uVar]},
		&Extension{Var: vVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[vVar]},
		&Extension{Var: wVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[wVar]},
	)

	want := u.Add(v).Add(w).PrimitivePart()
	specials := findSpecialsMV(field, polyOne, nil)
	for _, p := range specials {
		if p != nil && (p.Sub(want).IsZero() || p.Add(want).IsZero()) {
			return
		}
	}
	t.Fatalf("expected shared positive-degree cofactor Darboux form %s, got %v", want, specials)
}

func TestFindSpecialsMV_SharedPositiveDegreeCofactorFindsThreeVariableQuadraticForm(t *testing.T) {
	field := NewDifferentialField("x")
	zVar := "z"
	uVar := "u"
	vVar := "v"
	wVar := "w"
	z := NewPolyVar(zVar)
	u := NewPolyVar(uVar)
	v := NewPolyVar(vVar)
	w := NewPolyVar(wVar)
	field.DerivOp.VarDeriv[zVar] = NewRationalFunc(polyOne, polyOne)
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(z.Mul(u), polyOne)
	field.DerivOp.VarDeriv[vVar] = NewRationalFunc(z.Mul(v), polyOne)
	field.DerivOp.VarDeriv[wVar] = NewRationalFunc(z.Mul(w), polyOne)
	field.Extensions = append(field.Extensions,
		&Extension{Var: zVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[zVar]},
		&Extension{Var: uVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[uVar]},
		&Extension{Var: vVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[vVar]},
		&Extension{Var: wVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[wVar]},
	)

	want := polyMVPow(u, 2).Add(polyMVPow(v, 2)).Add(polyMVPow(w, 2)).PrimitivePart()
	specials := findSpecialsMV(field, polyOne, nil)
	for _, p := range specials {
		if p != nil && (p.Sub(want).IsZero() || p.Add(want).IsZero()) {
			return
		}
	}
	t.Fatalf("expected shared positive-degree cofactor quadratic Darboux form %s, got %v", want, specials)
}

func TestFindSpecialsMV_GroebnerFindsNonhomogeneousThreeVariableDarbouxFactor(t *testing.T) {
	field := NewDifferentialField("x")
	uVar := "u"
	vVar := "v"
	wVar := "w"
	u := NewPolyVar(uVar)
	v := NewPolyVar(vVar)
	w := NewPolyVar(wVar)
	p := polyMVPow(u, 2).Add(v).Add(w).Add(polyOne)
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(polyZero, polyOne)
	field.DerivOp.VarDeriv[vVar] = NewRationalFunc(polyZero, polyOne)
	field.DerivOp.VarDeriv[wVar] = NewRationalFunc(u.Mul(p), polyOne)
	field.Extensions = append(field.Extensions,
		&Extension{Var: uVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[uVar]},
		&Extension{Var: vVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[vVar]},
		&Extension{Var: wVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[wVar]},
	)

	want := p.PrimitivePart()
	specials := findSpecialsMV(field, polyOne, nil)
	for _, got := range specials {
		if got != nil && (got.Sub(want).IsZero() || got.Add(want).IsZero()) {
			return
		}
	}
	t.Fatalf("expected Groebner coefficient-system Darboux factor %s, got %v", want, specials)
}

func TestFindSpecialsMV_GroebnerFindsAlgebraicConstantCoefficient(t *testing.T) {
	field := NewDifferentialField("x")
	alpha := ensureSqrtAlgebraicConstant(field, big.NewRat(2, 1))
	if alpha == "" {
		t.Fatal("expected sqrt algebraic constant")
	}
	uVar := "u"
	vVar := "v"
	wVar := "w"
	u := NewPolyVar(uVar)
	v := NewPolyVar(vVar)
	w := NewPolyVar(wVar)
	a := NewPolyVar(alpha)
	p := polyMVPow(u, 2).Add(a.Mul(v)).Add(w).Add(polyOne)
	field.DerivOp.VarDeriv[uVar] = NewRationalFunc(polyZero, polyOne)
	field.DerivOp.VarDeriv[vVar] = NewRationalFunc(polyZero, polyOne)
	field.DerivOp.VarDeriv[wVar] = NewRationalFunc(u.Mul(p), polyOne)
	field.Extensions = append(field.Extensions,
		&Extension{Var: uVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[uVar]},
		&Extension{Var: vVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[vVar]},
		&Extension{Var: wVar, Type: ExtensionPrimitive, Deriv: field.DerivOp.VarDeriv[wVar]},
	)

	want := p.PrimitivePart()
	specials := findSpecialsMV(field, polyOne, nil)
	for _, got := range specials {
		if got != nil && (got.Sub(want).IsZero() || got.Add(want).IsZero()) {
			return
		}
	}
	t.Fatalf("expected Groebner coefficient-system Darboux factor %s over %s^2=2, got %v", want, alpha, specials)
}
