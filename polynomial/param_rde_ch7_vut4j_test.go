package polynomial

import (
	"errors"
	"testing"
)

// Regression tests for Ferratica-vut4j (review findings C1 and C4): the parametric Risch
// differential equation follows Bronstein, Symbolic Integration I, Chapter 7 (§7.1 pp.217-245,
// §7.3 pp.251-253). Every positive is checked against the ORIGINAL equation AND for Dc_i = 0;
// every negative asserted here is a decided one (ok = false with no error).

type vut4jParamCase struct {
	name, tower, a, b, g string
	ws                   []string
	n                    int
}

// vut4jPoly converts r, a polynomial in the top variable v, to a PolyOverField.
func vut4jPoly(t *testing.T, r *RationalFunc, v string) *PolyOverField {
	t.Helper()
	num := PolyMVToPolyOverField(r.Num, v)
	den := PolyMVToPolyOverField(r.Den, v)
	if den.Degree() != 0 {
		t.Fatalf("%v is not a polynomial in %s", r, v)
	}
	return num.Mul(NewPolyOverFieldConst(den.LeadingCoeff().Inv()))
}

// vut4jRun runs RischDEParametric on the case and checks every positive by substitution.
func vut4jRun(t *testing.T, c vut4jParamCase) (*PolyOverField, []*RationalFunc, bool, error) {
	t.Helper()
	fb := rjcsr3Field(t, c.tower)
	field := fb.Field
	v := field.GetTopVariable()
	a, b, g := rjcsr3RF(t, fb, c.a), rjcsr3RF(t, fb, c.b), rjcsr3RF(t, fb, c.g)
	ws := make([]*RationalFunc, len(c.ws))
	wp := make([]*PolyOverField, len(c.ws))
	for i, w := range c.ws {
		ws[i] = rjcsr3RF(t, fb, w)
		wp[i] = vut4jPoly(t, ws[i], v)
	}
	y, cs, ok, err := RischDEParametric(vut4jPoly(t, a, v), vut4jPoly(t, b, v), vut4jPoly(t, g, v), wp, field.DerivOp, v, c.n, field)
	if ok {
		vut4jAssertSolution(t, c.name, field, a, b, g, ws, y, cs)
	}
	return y, cs, ok, err
}

// vut4jAssertSolution checks a*Dy + b*y = g + Σ c_i w_i and Dc_i = 0 exactly.
func vut4jAssertSolution(t *testing.T, name string, field *DifferentialField, a, b, g *RationalFunc, ws []*RationalFunc, y *PolyOverField, cs []*RationalFunc) {
	t.Helper()
	if y == nil || len(cs) != len(ws) {
		t.Fatalf("%s: malformed solution y = %v, c = %v", name, y, cs)
	}
	yr, err := PolyOverFieldToRationalFuncMultivariate(y)
	if err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	D := field.DerivOp
	res := a.Mul(D.DerivRationalFunc(yr)).Add(b.Mul(yr)).Sub(g)
	for i, c := range cs {
		if dc := D.DerivRationalFunc(c).Simplify(); !dc.IsZero() {
			t.Fatalf("%s: c_%d = %v is not a constant: Dc = %v", name, i+1, c, dc)
		}
		res = res.Sub(c.Mul(ws[i]))
	}
	if r := res.Simplify(); !r.IsZero() {
		t.Fatalf("%s: y = %v, c = %v leaves the residual %v", name, y, cs, r)
	}
}

// The five probes of the 2026-10-10 review (§C1), a = 1, one parameter w, degree bound 2.
func TestVut4jReviewProbes(t *testing.T) {
	for _, c := range []struct {
		vut4jParamCase
		wantY string
	}{
		// Q(x); Dy = x + c: false "no solution" (NoCancel1 dispatch for b = 0, D = d/dx).
		{vut4jParamCase{"C1base", "base", "1", "0", "x", []string{"1"}, 2}, "x^2/2"},
		// Dt = t; Dy - y = t^2 + c: Liouvillian cancellation (7.23).
		{vut4jParamCase{"C1exp", "exp", "1", "-1", "t^2", []string{"1"}, 2}, "t^2"},
		// Dt = 1/x; Dy = 1/x + c: Liouvillian cancellation (7.22).
		{vut4jParamCase{"C1log", "log", "1", "0", "1/x", []string{"1"}, 2}, "t"},
		// Dt = t; Dy - y = x t + c t: c = -x was returned (Dc = -1). The forcing coefficient
		// is pinned and every other constant is 0 where the solution space allows it.
		{vut4jParamCase{"C1nonconstant", "exp", "1", "-1", "x*t", []string{"t"}, 2}, "x^2*t/2"},
	} {
		t.Run(c.name, func(t *testing.T) {
			y, cs, ok, err := vut4jRun(t, c.vut4jParamCase)
			if err != nil || !ok {
				t.Fatalf("RischDEParametric = (%v, %v, %v, %v), want y = %s, c = 0", y, cs, ok, err, c.wantY)
			}
			if !cs[0].IsZero() {
				t.Fatalf("c = %v, want 0", cs[0])
			}
			fb := rjcsr3Field(t, c.tower)
			want := vut4jPoly(t, rjcsr3RF(t, fb, c.wantY), fb.Field.GetTopVariable())
			if !y.Sub(want).IsZero() {
				t.Fatalf("y = %v, want %s", y, c.wantY)
			}
		})
	}
	// Dt = t; Dy + x y = t + c: y = 0, c = 0 was returned (residual -t). The coefficient of t
	// is Dy_1 + (x+1) y_1 = 1, which has no solution in Q(x) for any constant c: decided.
	t.Run("C1wrong", func(t *testing.T) {
		y, cs, ok, err := vut4jRun(t, vut4jParamCase{"C1wrong", "exp", "1", "x", "t", []string{"1"}, 2})
		if err != nil || ok {
			t.Fatalf("RischDEParametric = (%v, %v, %v, %v), want a decided negative", y, cs, ok, err)
		}
	})
}

func TestVut4jParametricVariations(t *testing.T) {
	positives := []vut4jParamCase{
		// Several parameters, independent: c_1 must vanish (log(x+1) is not in the field).
		{"log two parameters", "log", "1", "0", "1/x", []string{"1/(x+1)", "x"}, 2},
		// Dependent parameters (w_2 = 2 w_1).
		{"base dependent parameters", "base", "1", "0", "1", []string{"x", "2*x"}, 2},
		// A forced nonzero constant: Dy = 2t/x + 3/(x+1) + c/(x+1) needs c = -3, y = t^2.
		{"log forced constant", "log", "1", "0", "2*t/x+3/(x+1)", []string{"1/(x+1)"}, 2},
		// A forced constant in the t-coefficient of an exponential tower: c = -1/2.
		{"exp forced constant", "exp", "1", "-1", "t/(x+1)", []string{"2*t/(x+1)"}, 2},
		// Cancellation recursion at several degrees.
		{"exp degree three", "exp", "1", "-1", "t^3", []string{"t"}, 3},
		{"log degree three", "log", "1", "0", "t^2/x", []string{"t/x", "1/x"}, 3},
		{"log recursion with x", "log", "1", "0", "2*t/x+1", []string{"1"}, 3},
		// a != 1: ParSPDE (Theorem 7.1.2) with deg a > 0.
		{"base a = x", "base", "x", "1", "2*x^2", []string{"1", "x"}, 3},
		{"exp a = t", "exp", "t", "x", "(1+x)*t^2+x^2*t", []string{"t"}, 3},
		// Hypertangent, no cancellation (deg b = 1, -lc(b)/lambda = -2).
		{"tan NoCancel3", "tan", "1", "2*t", "2*x*t+1", []string{"t"}, 2},
		// Hyperexponential with deg b > 0 (NoCancel1) and a homogeneous-free equation.
		{"exp NoCancel1", "exp", "1", "t", "x*t^2+t+1", []string{"1"}, 2},
	}
	for _, c := range positives {
		t.Run(c.name, func(t *testing.T) {
			y, cs, ok, err := vut4jRun(t, c)
			if err != nil || !ok {
				t.Fatalf("RischDEParametric = (%v, %v, %v, %v), want a verified solution", y, cs, ok, err)
			}
		})
	}
	t.Run("forced constants have the right values", func(t *testing.T) {
		_, cs, ok, err := vut4jRun(t, positives[2])
		if err != nil || !ok || !cs[0].Sub(NewRationalFuncFromInt(-3)).Simplify().IsZero() {
			t.Fatalf("log forced constant: c = %v (%v, %v), want -3", cs, ok, err)
		}
		_, cs, ok, err = vut4jRun(t, positives[3])
		if err != nil || !ok || !cs[0].Add(rationalOne.Div(NewRationalFuncFromInt(2))).Simplify().IsZero() {
			t.Fatalf("exp forced constant: c = %v (%v, %v), want -1/2", cs, ok, err)
		}
	})

	negatives := []vut4jParamCase{
		// The residue 1 at x+1 cannot be cancelled by a multiple of 1/(x+2).
		{"log residue", "log", "1", "0", "1/(x+1)", []string{"1/(x+2)"}, 2},
		// The t-coefficient Dy_1 = 1/x + c/(x+1) has residue 1 at x for every c.
		{"exp residue", "exp", "1", "-1", "t/x", []string{"t/(x+1)"}, 2},
	}
	for _, c := range negatives {
		t.Run(c.name, func(t *testing.T) {
			y, cs, ok, err := vut4jRun(t, c)
			if err != nil || ok {
				t.Fatalf("RischDEParametric = (%v, %v, %v, %v), want a decided negative", y, cs, ok, err)
			}
		})
	}
}

// The full solution space through ParamPolyRischDE: dependent parameters and a homogeneous
// solution are represented, and each element solves the equation.
func TestVut4jParamPolyRischDESpaces(t *testing.T) {
	t.Run("dependent parameters", func(t *testing.T) {
		fb := rjcsr3Field(t, "base")
		D := fb.Field.DerivOp
		b := NewPolyOverFieldZero()
		qs := []*PolyOverField{NewPolyOverFieldConst(rationalOne), NewPolyOverFieldMonomial("x", rationalOne, 1), NewPolyOverFieldMonomial("x", NewRationalFuncFromInt(2), 1)}
		res, err := ParamPolyRischDE(b, qs, D, "x", 2, fb.Field)
		if err != nil {
			t.Fatalf("ParamPolyRischDE: %v", err)
		}
		two := NewRationalFuncFromInt(2)
		for _, c := range [][]*RationalFunc{
			{rationalOne, rationalZero, rationalZero},
			{rationalZero, rationalOne, rationalZero},
			{rationalZero, two, rationalOne.Neg()},
			{rationalOne, rationalOne, rationalOne},
		} {
			assertParamPolyRDECombinationLiftable(t, res, b, qs, c, D)
		}
		vut4jAssertBasisSolves(t, res, b, qs, D)
	})
	t.Run("homogeneous exponential solution", func(t *testing.T) {
		fb := rjcsr3Field(t, "exp")
		D := fb.Field.DerivOp
		b := NewPolyOverFieldConst(NewRationalFuncFromInt(-2))
		qs := []*PolyOverField{NewPolyOverFieldMonomial("t", rationalOne, 1)}
		res, err := ParamPolyRischDE(b, qs, D, "t", 2, fb.Field)
		if err != nil {
			t.Fatalf("ParamPolyRischDE: %v", err)
		}
		vut4jAssertBasisSolves(t, res, b, qs, D)
		assertParamPolyRDECombinationLiftable(t, res, b, qs, []*RationalFunc{rationalOne}, D)
		// t^2 solves Dy - 2y = 0, so a basis element with c = 0 must be a nonzero multiple of it.
		found := false
		for l, h := range res.H {
			if res.A.Get(0, 1+l).IsZero() && !h.IsZero() {
				ratio := h.LeadingCoeff()
				if h.Degree() == 2 && h.Sub(NewPolyOverFieldMonomial("t", ratio, 2)).IsZero() {
					found = true
				}
			}
		}
		if !found {
			t.Fatalf("the homogeneous solution t^2 is missing from H = %v (A = %v)", res.H, res.A)
		}
	})
	t.Run("Example 7.1.6 NoCancel2 with b = 0", func(t *testing.T) {
		D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"t": rationalOne}}
		b := NewPolyOverFieldZero()
		qs := []*PolyOverField{NewPolyOverFieldMonomial("t", NewRationalFuncFromInt(2), 1)}
		res, err := ParamPolyRischDE(b, qs, D, "t", 2, nil)
		if err != nil {
			t.Fatalf("ParamPolyRischDE: %v", err)
		}
		vut4jAssertBasisSolves(t, res, b, qs, D)
		// p = c_1 t^2 + d: two directions (Bronstein p.239).
		if len(res.H) != 2 {
			t.Fatalf("H = %v, want the span of t^2 (c = 1) and 1 (c = 0)", res.H)
		}
	})
}

// vut4jAssertBasisSolves checks every basis element of the [I | -C] form: H_l solves the equation
// with the constants c^(l) = -A[:, m+l].
func vut4jAssertBasisSolves(t *testing.T, res *ParamPolyRischDEResult, b *PolyOverField, qs []*PolyOverField, D *DiffOperator) {
	t.Helper()
	m := len(qs)
	if res.A.Rows != m || res.A.Cols != m+len(res.H) {
		t.Fatalf("A is %dx%d, want %dx%d", res.A.Rows, res.A.Cols, m, m+len(res.H))
	}
	for l, h := range res.H {
		rhs := NewPolyOverFieldZero()
		for i := 0; i < m; i++ {
			c := res.A.Get(i, m+l).Neg()
			if dc := D.DerivRationalFunc(c).Simplify(); !dc.IsZero() {
				t.Fatalf("basis element %d: constant %v is not constant", l, c)
			}
			rhs = rhs.Add(qs[i].Mul(NewPolyOverFieldConst(c)))
		}
		assertParamPolyRDEResidualZero(t, h, b, rhs, D)
	}
}

// Hypertangent cancellation over a field of constants (Bronstein p.244, (7.29) with D = 0 on k) is
// decided; a combination of the right-hand sides is forced.
func TestVut4jHypertangentConstantFieldCancellation(t *testing.T) {
	D := CreateHypertangentDiffOperator("t", rationalOne) // Dt = t^2 + 1, D = 0 on k = Q
	one := NewPolyOverFieldConst(rationalOne)
	b := NewPolyOverFieldMonomial("t", NewRationalFuncFromInt(-2), 1)
	g := one
	w := NewPolyOverFieldMonomial("t", rationalOne, 2)
	y, cs, ok, err := RischDEParametric(one, b, g, []*PolyOverField{w}, D, "t", 2, nil)
	if err != nil || !ok {
		t.Fatalf("RischDEParametric = (%v, %v, %v, %v), want c = -1, y = t (+ homogeneous)", y, cs, ok, err)
	}
	if !cs[0].Add(rationalOne).Simplify().IsZero() {
		t.Fatalf("c = %v, want -1", cs[0])
	}
	assertParamPolyRDEResidualZero(t, y, b, g.Add(w.Mul(NewPolyOverFieldConst(cs[0]))), D)
	// With only g = 1 there is no solution of degree <= 2: decided.
	y, cs, ok, err = RischDEParametric(one, b, g, nil, D, "t", 2, nil)
	if err != nil || ok {
		t.Fatalf("Dq - 2tq = 1: RischDEParametric = (%v, %v, %v, %v), want a decided negative", y, cs, ok, err)
	}
}

// An undecided step is a typed decline (ErrRischDEUndecided), never a negative: the nonlinear
// cancellation case has no general algorithm (Bronstein p.242).
func TestVut4jUndecidedIsTypedDecline(t *testing.T) {
	tp := NewPolyVar("t")
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"t": NewRationalFunc(tp.Mul(tp).Mul(tp), polyOne)}} // Dt = t^3
	one := NewPolyOverFieldConst(rationalOne)
	b := NewPolyOverFieldMonomial("t", NewRationalFuncFromInt(-2), 2) // -lc(b)/lambda = 2 = n
	y, cs, ok, err := RischDEParametric(one, b, one, nil, D, "t", 2, nil)
	if ok {
		assertParamPolyRDEResidualZero(t, y, b, one, D)
		return
	}
	if err == nil || !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("RischDEParametric = (%v, %v, %v, %v), want an ErrRischDEUndecided decline", y, cs, ok, err)
	}

	// A coefficient outside k(x) (the primitive LimitedIntegrate caller's shape: a tower
	// coefficient read as a polynomial in the base variable) is a decline, not a negative.
	fb := rjcsr3Field(t, "log")
	field := fb.Field
	a := NewPolyOverFieldConst(rationalOne)
	bb := NewPolyOverFieldZero()
	g := NewPolyOverFieldConst(rjcsr3RF(t, fb, "t/x"))
	y, cs, ok, err = RischDEParametric(a, bb, g, []*PolyOverField{NewPolyOverFieldConst(rationalOne)}, field.DerivOp, "x", 3, nil)
	if ok || err == nil || !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("Dy = t/x over k(x) with t = log x: (%v, %v, %v, %v), want an ErrRischDEUndecided decline", y, cs, ok, err)
	}
}

// ParamRdeBoundDegreePrim (p.228) tests alpha = s*Dt + Dz, z in k. With t = log x, a = t,
// b = -(3/x + 1): alpha = 3/x + 1 = 3*Dt + D(x), so s = 3, and q = t^3 + x t^2 solves
// aDq + bq = -(1+x) t^2. The misread test (alpha = m*eta + Du/u) bounded deg q by 2.
func TestVut4jParamRdeBoundDegreePrim(t *testing.T) {
	fb := rjcsr3Field(t, "log")
	field := fb.Field
	D := field.DerivOp
	a := NewPolyOverFieldMonomial("t", rationalOne, 1)
	b := NewPolyOverFieldConst(rjcsr3RF(t, fb, "-(3/x+1)"))
	q := vut4jPoly(t, rjcsr3RF(t, fb, "t^3+x*t^2"), "t")
	dq, err := D.DerivPolyOverField(q)
	if err != nil {
		t.Fatal(err)
	}
	c := a.Mul(dq).Add(b.Mul(q))
	want := vut4jPoly(t, rjcsr3RF(t, fb, "-(1+x)*t^2"), "t")
	if !c.Sub(want).IsZero() {
		t.Fatalf("bad test data: aDq + bq = %v", c)
	}
	n, err := ParamRdeBoundDegreeProper(a, b, []*PolyOverField{c}, D, "t")
	if err != nil {
		t.Fatalf("ParamRdeBoundDegreeProper: %v", err)
	}
	if n < 3 {
		t.Fatalf("bound = %d, but q = t^3 + x t^2 has degree 3", n)
	}
	// And the parametric solver finds a solution within that bound.
	y, cs, ok, err := RischDEParametric(a, b, c, nil, D, "t", n, field)
	if err != nil || !ok {
		t.Fatalf("RischDEParametric(n = %d) = (%v, %v, %v, %v), want a solution", n, y, cs, ok, err)
	}
	dy, _ := D.DerivPolyOverField(y)
	if r := a.Mul(dy).Add(b.Mul(y)).Sub(c); !r.IsZero() {
		t.Fatalf("y = %v leaves residual %v", y, r)
	}
}

// C4: ParametricLogarithmicDerivative recursed into a subfield, searched v there only, and
// reported the subfield's "no solution" as a decision. In Q(x)(t1 = e^(x^2/2))(t2 = e^x) with
// f = x and w = 1 the equation n f = Dv/v + m w has the solution n = 1, m = 0, v = t1.
func TestVut4jParametricLogDerivativeNarrowedSearchIsNotADecision(t *testing.T) {
	fb := NewFieldBuilder("x")
	x := rjcsr3RF(t, fb, "x")
	if err := fb.Field.AddExpExtension(rjcsr3RF(t, fb, "x^2/2"), "t1"); err != nil {
		t.Fatal(err)
	}
	if err := fb.Field.AddExpExtension(x, "t2"); err != nil {
		t.Fatal(err)
	}
	D := fb.Field.DerivOp
	res, err := ParametricLogarithmicDerivative(x, rationalOne, D, "t2")
	if err != nil {
		t.Fatalf("ParametricLogarithmicDerivative: %v", err)
	}
	switch res.Status {
	case ParametricLogDerivativeNoSolution:
		t.Fatalf("reported no solution, but v = t1 solves x = Dv/v")
	case ParametricLogDerivativeSolved:
		assertParametricLogDerivativeWitness(t, x, rationalOne, D, res)
	}
	// The same question with a constant shift only (Q(x)(e^x)) is still decided (d40q).
	D2 := d40qOperator()
	f := rjcsr3RF(t, fb, "x+1/x")
	res, err = ParametricLogarithmicDerivative(f, rationalOne, D2, "t")
	if err != nil || res.Status != ParametricLogDerivativeNoSolution {
		t.Fatalf("Q(x)(e^x), f = x + 1/x: %+v, %v; want a decided negative", res, err)
	}
}

// The erf decision consumes ParametricRischDESystemFor, whose polynomial step is ParamPolyRischDE.
// Dy - y = e^x has the solution y = x e^x; the Liouvillian cancellation case reported it as a
// proven negative (review §C1, "DecideErfElementary's inconsistent verdict").
func TestVut4jParametricRischDEParticularExpCancellation(t *testing.T) {
	fb := rjcsr3Field(t, "exp")
	field := fb.Field
	D := field.DerivOp
	f := NewRationalFuncFromInt(-1)
	A := rjcsr3RF(t, fb, "t")
	B, d, ok, err := ParametricRischDEParticular(f, A, nil, D, "t", field)
	if err != nil || !ok {
		t.Fatalf("ParametricRischDEParticular = (%v, %v, %v, %v), want B = x t", B, d, ok, err)
	}
	if r := D.DerivRationalFunc(B).Add(f.Mul(B)).Sub(A).Simplify(); !r.IsZero() {
		t.Fatalf("B = %v leaves residual %v", B, r)
	}
}

// Limited integration a = Db + c·Dt in the coefficient field k of a primitive t, as the parametric
// Risch DE Dy = c_0 a - c_1 Dt with c_0 = 1 (Bronstein p.245). P2 of the review: in
// k = Q(x)(t1 = log x) with t2 = log t1, a = (t1 - 1)/(x t1^2) = D(1/t1) + 1·Dt2. The primitive
// integrator read t1 as a coefficient of a polynomial in x and reported the integrand
// non-elementary.
func TestVut4jLimitedIntegrateInCoefficientField(t *testing.T) {
	fb := NewFieldBuilder("x")
	_ = rjcsr3RF(t, fb, "log(log(x))")
	field := fb.Field
	top := field.GetTopVariable()
	D := field.DerivOp
	a := rjcsr3RF(t, fb, "(log(x)-1)/(x*log(x)^2)")
	dt := D.VarDeriv[top]
	b, c, dec, reason := limitedIntegrateInCoefficientField(a, dt, D, field, top)
	if dec != rdeSolved {
		t.Fatalf("P2 coefficient: decision %v (%s), want a solution", dec, reason)
	}
	if dc := D.DerivRationalFunc(c).Simplify(); !dc.IsZero() {
		t.Fatalf("c = %v is not a constant", c)
	}
	if r := D.DerivRationalFunc(b).Add(c.Mul(dt)).Sub(a).Simplify(); !r.IsZero() {
		t.Fatalf("(b, c) = (%v, %v) leaves residual %v", b, c, r)
	}

	// A decided negative: in Q(x)(log x), 1/(x+1) = Db + c/x has no solution (the residue at -1).
	fb2 := rjcsr3Field(t, "log")
	f2 := fb2.Field
	a2 := rjcsr3RF(t, fb2, "1/(x+1)")
	if _, _, dec, reason := limitedIntegrateInCoefficientField(a2, f2.DerivOp.VarDeriv["t"], f2.DerivOp, f2, "t"); dec != rdeDecidedNoSolution {
		t.Fatalf("1/(x+1) = Db + c/x: decision %v (%s), want a decided negative", dec, reason)
	}

	// The whole P2 integrand is now integrated by the core: the result has no logarithmic part and
	// its rational part differentiates back to the integrand.
	f := rjcsr3RF(t, fb, "(log(log(x))*(log(x)-1)+1)/(x*log(x)^2)")
	res, err := Integrate(PolyMVToPolyOverField(f.Num, top), PolyMVToPolyOverField(f.Den, top), field)
	if err != nil || res == nil || !res.IsElementary {
		t.Fatalf("P2: Integrate = (%+v, %v), want elementary", res, err)
	}
	if len(res.LogParts) != 0 {
		t.Fatalf("P2: unexpected log parts %v", res.LogParts)
	}
	num, err := PolyOverFieldToRationalFuncMultivariate(res.RationalPartNum)
	if err != nil {
		t.Fatal(err)
	}
	den, err := PolyOverFieldToRationalFuncMultivariate(res.RationalPartDen)
	if err != nil {
		t.Fatal(err)
	}
	if r := D.DerivRationalFunc(num.Div(den)).Sub(f).Simplify(); !r.IsZero() {
		t.Fatalf("P2: D(%v) - integrand = %v", num.Div(den), r)
	}
}
