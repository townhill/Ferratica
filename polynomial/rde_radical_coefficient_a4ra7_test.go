package polynomial

import "testing"

// Ferratica-a4ra7: the Chapter 6 driver could not decide any RDE whose coefficient field
// contains a radical generator y5 = sqrt(c + a^2*c*x^2) (RUBI row e^(n*arctan(a*x))*x^m /
// (c+a^2*c*x^2)^(5/2)). These tests pin the norm-descent refutation (step A) and the basis split
// (step B), with controls whose solutions exist and must never be refuted.

func a4ra7V(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }

func a4ra7Constants(field *DifferentialField, names ...string) {
	if field.DerivOp.ConstantVars == nil {
		field.DerivOp.ConstantVars = map[string]bool{}
	}
	for _, n := range names {
		field.DerivOp.ConstantVars[n] = true
	}
}

// a4ra7Radicand is c + a^2*c*x^2.
func a4ra7Radicand() *RationalFunc {
	v := a4ra7V
	return v("c").Add(v("a").Mul(v("a")).Mul(v("c")).Mul(v("x")).Mul(v("x"))).Simplify()
}

// a4ra7Base is Q(a,c,m,n)(x)(y5).
func a4ra7Base(t *testing.T) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	a4ra7Constants(field, "a", "c", "m", "n")
	mp := NewPolyOverFieldMonomial("y5", rationalOne, 2).Add(NewPolyOverFieldConst(a4ra7Radicand().Neg()))
	if err := field.AddAlgebraicExtension(mp, "y5"); err != nil {
		t.Fatalf("y5: %v", err)
	}
	return field
}

func a4ra7Tower(t *testing.T) *DifferentialField {
	t.Helper()
	field := a4ra7Base(t)
	v := a4ra7V
	if err := field.AddArctanExtension(v("a").Mul(v("x")), "a1"); err != nil {
		t.Fatalf("a1: %v", err)
	}
	if info, err := AnalyzeMonomialWithField(field.DerivOp, "a1", field); err != nil || info.Type != MonomialTypePrimitive {
		t.Fatalf("a1 is not primitive: %v %v", info, err)
	}
	if err := field.AddLogExtension(v("x"), "t3"); err != nil {
		t.Fatalf("t3: %v", err)
	}
	if err := field.AddExpExtension(v("n").Mul(v("a1")), "t2"); err != nil {
		t.Fatalf("t2: %v", err)
	}
	if err := field.AddExpExtension(v("m").Mul(v("t3")), "t4"); err != nil {
		t.Fatalf("t4: %v", err)
	}
	return field
}

func a4ra7Eta() *RationalFunc { // n*a/(1+a^2*x^2)
	v := a4ra7V
	one := NewRationalFuncFromInt(1)
	return v("n").Mul(v("a")).Div(one.Add(v("a").Mul(v("a")).Mul(v("x")).Mul(v("x")))).Simplify()
}

func a4ra7Ly() *RationalFunc { // D y5/y5 = a^2 x/(1+a^2 x^2)
	v := a4ra7V
	one := NewRationalFuncFromInt(1)
	return v("a").Mul(v("a")).Mul(v("x")).Div(one.Add(v("a").Mul(v("a")).Mul(v("x")).Mul(v("x")))).Simplify()
}

func a4ra7K(t *testing.T, field *DifferentialField, above, wantTop string) *rdeCoeffField {
	t.Helper()
	return klbosCoeffField(t, field, above, wantTop)
}

func TestA4ra7StepAParametricLogDerivativeRefuted(t *testing.T) {
	field := a4ra7Tower(t)
	k := a4ra7K(t, field, "t2", "t3")
	alpha := a4ra7V("m").Neg().Div(a4ra7V("x")).Simplify()
	if _, d := k.parametricLogDerivative(alpha, a4ra7Eta()); d != rdeDecidedNoSolution {
		t.Fatalf("decision %v, want decided no solution", d)
	}
}

func TestA4ra7StepARefuteAndRadicalTop(t *testing.T) {
	field := a4ra7Tower(t)
	k := a4ra7K(t, field, "a1", "y5")
	rad, ok := k.radicalTop()
	if !ok || rad.r != 2 {
		t.Fatalf("radicalTop: ok=%v", ok)
	}
	alpha := a4ra7V("m").Neg().Div(a4ra7V("x")).Simplify()
	if !k.refuteParametricLogDerivative(alpha, []*RationalFunc{a4ra7Eta()}) {
		t.Fatalf("not refuted")
	}
}

func TestA4ra7StepALogDerivativeRefuted(t *testing.T) {
	field := a4ra7Tower(t)
	k := a4ra7K(t, field, "t3", "a1")
	v := a4ra7V
	a2x2 := v("a").Mul(v("a")).Mul(v("x")).Mul(v("x"))
	num := v("m").Mul(a2x2).Add(v("n").Mul(v("a")).Mul(v("x"))).Add(v("m"))
	b := num.Div(v("x").Mul(NewRationalFuncFromInt(1).Add(a2x2))).Simplify()
	if _, d := k.logDerivative(b); d != rdeDecidedNoSolution {
		t.Fatalf("decision %v, want decided no solution", d)
	}
}

func TestA4ra7StepAControlsNeverRefuted(t *testing.T) {
	field := a4ra7Tower(t)
	v := a4ra7V
	Ly := a4ra7Ly()
	cases := map[string]*RationalFunc{
		"Ly":     Ly,
		"3Ly":    NewRationalFuncFromInt(3).Mul(Ly),
		"1/x+Ly": NewRationalFuncFromInt(1).Div(v("x")).Add(Ly),
		"1/x":    NewRationalFuncFromInt(1).Div(v("x")),
	}
	for _, spec := range [][2]string{{"a1", "y5"}, {"t3", "a1"}} {
		k := a4ra7K(t, field, spec[0], spec[1])
		for name, f := range cases {
			f = f.Simplify()
			if _, d := k.logDerivative(f); d == rdeDecidedNoSolution {
				t.Errorf("%s: logDerivative of %s decided no", spec[0], name)
			}
			if k.refuteParametricLogDerivative(f, nil) {
				t.Errorf("%s: %s refuted", spec[0], name)
			}
		}
		alpha := NewRationalFuncFromInt(2).Mul(a4ra7Eta()).Add(Ly).Simplify()
		if _, d := k.parametricLogDerivative(alpha, a4ra7Eta()); d == rdeDecidedNoSolution {
			t.Errorf("%s: parametric control decided no", spec[0])
		}
	}
}

func a4ra7SquareField(t *testing.T, radicand *RationalFunc) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	a4ra7Constants(field, "c")
	mp := NewPolyOverFieldMonomial("y", rationalOne, 2).Add(NewPolyOverFieldConst(radicand.Neg()))
	if err := field.AddAlgebraicExtension(mp, "y"); err != nil {
		t.Fatalf("y: %v", err)
	}
	return field
}

func TestA4ra7SquareRadicandNotRadical(t *testing.T) {
	x := a4ra7V("x")
	one := NewRationalFuncFromInt(1)
	for name, P := range map[string]*RationalFunc{
		"(x+1)^2": x.Add(one).Mul(x.Add(one)),
		"4x^2":    NewRationalFuncFromInt(4).Mul(x).Mul(x),
	} {
		field := a4ra7SquareField(t, P.Simplify())
		if _, ok := rdeRadicalGenerator(field.DerivOp, field, "y", 0); ok {
			t.Errorf("%s accepted as a certified radical", name)
		}
		_, d, _, _, _ := rischDEChapter6(one.Div(x), one, field.DerivOp, field, "y", 0)
		if d == rdeDecidedNoSolution {
			t.Errorf("%s: decided no solution", name)
		}
	}
}

// The square test reads every symbol of Q(params)(x) as an indeterminate. With i in the constant
// field, -(x+1)^2 = (i*(x+1))^2 IS a square, so Y^2 + (x+1)^2 is reducible over k0 and the basis
// split could decide "no solution" for equations that have one. It must not be certified.
func TestA4ra7SquareOverAlgebraicConstantsNotRadical(t *testing.T) {
	field := NewDifferentialField("x")
	iPoly := NewPolyVar("i")
	if err := field.AddAlgebraicConstant(iPoly.Mul(iPoly).Add(polyOne), "i", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	x := a4ra7V("x")
	one := NewRationalFuncFromInt(1)
	P := x.Add(one).Mul(x.Add(one)).Neg().Simplify() // -(x+1)^2
	mp := NewPolyOverFieldMonomial("y", rationalOne, 2).Add(NewPolyOverFieldConst(P.Neg()))
	if err := field.AddAlgebraicExtension(mp, "y"); err != nil {
		t.Fatalf("y: %v", err)
	}
	if _, ok := rdeRadicalGenerator(field.DerivOp, field, "y", 0); ok {
		t.Fatal("y^2 = -(x+1)^2 over Q(i)(x) accepted as a certified radical")
	}
}

// a4ra7TowerWithI is Q(i)(a,c,m,n)(x)(y5)(t3), t3 = log(x): the constant field of the RUBI row's
// atanh rewrite e^(-i*n*atanh(i*a*x)), whose eta arrives as n*i^2*a/(x^2*i^2*a^2 - 1).
func a4ra7TowerWithI(t *testing.T) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	iPoly := NewPolyVar("i")
	if err := field.AddAlgebraicConstant(iPoly.Mul(iPoly).Add(polyOne), "i", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	a4ra7Constants(field, "a", "c", "m", "n")
	mp := NewPolyOverFieldMonomial("y5", rationalOne, 2).Add(NewPolyOverFieldConst(a4ra7Radicand().Neg()))
	if err := field.AddAlgebraicExtension(mp, "y5"); err != nil {
		t.Fatalf("y5: %v", err)
	}
	if err := field.AddLogExtension(a4ra7V("x"), "t3"); err != nil {
		t.Fatalf("t3: %v", err)
	}
	return field
}

// a4ra7EtaI is n*i^2*a/(x^2*i^2*a^2 - 1), equal to n*a/(1+a^2*x^2) since i^2 = -1.
func a4ra7EtaI() *RationalFunc {
	v := a4ra7V
	i2 := v("i").Mul(v("i"))
	return v("n").Mul(i2).Mul(v("a")).Div(v("x").Mul(v("x")).Mul(i2).Mul(v("a")).Mul(v("a")).Sub(NewRationalFuncFromInt(1)))
}

// With i in the constant field the radical is still certified (the factor 1+a^2*x^2 of odd
// multiplicity in x keeps Y^2 - P irreducible over every algebraic extension of the constants),
// and the base decisions run on the normal form of eta modulo i^2 = -1.
func TestA4ra7StepAWithAlgebraicConstantI(t *testing.T) {
	field := a4ra7TowerWithI(t)
	k := a4ra7K(t, field, "t3", "y5")
	if rad, ok := k.radicalTop(); !ok || rad.r != 2 {
		t.Fatalf("radicalTop with i in the constants: ok=%v", ok)
	}
	etaI := a4ra7EtaI()
	alpha := a4ra7V("m").Neg().Div(a4ra7V("x")).Simplify()
	if !k.refuteParametricLogDerivative(alpha, []*RationalFunc{etaI}) {
		t.Fatal("-m/x = j*eta + Dz/z not refuted with eta written over Q(i)")
	}
	if _, d := k.parametricLogDerivative(alpha, etaI); d != rdeDecidedNoSolution {
		t.Fatalf("parametricLogDerivative(-m/x, eta) = %v, want decided no solution", d)
	}
	// Controls: genuine solutions, z = y5 and (m, z) = (2, y5).
	Ly := a4ra7Ly()
	if k.refuteParametricLogDerivative(Ly, nil) {
		t.Fatal("Dy5/y5 refuted")
	}
	if _, d := k.logDerivative(Ly); d == rdeDecidedNoSolution {
		t.Fatal("Dy5/y5 decided not a logarithmic derivative")
	}
	if _, d := k.parametricLogDerivative(NewRationalFuncFromInt(2).Mul(etaI).Add(Ly).Simplify(), etaI); d == rdeDecidedNoSolution {
		t.Fatal("2*eta + Dy5/y5 decided to have no solution")
	}
}

// Step B with i in the constant field: the RUBI row's coefficient equation is still decided, and a
// known solution is still found.
func TestA4ra7StepBWithAlgebraicConstantI(t *testing.T) {
	field := a4ra7TowerWithI(t)
	f, g := a4ra7NoSolutionInputs()
	if _, d, reason, cert, _ := rischDEChapter6(f, g, field.DerivOp, field, "y5", 0); d != rdeDecidedNoSolution || cert == nil {
		t.Fatalf("decision %v (%s), want decided no solution with certificate", d, reason)
	}
	v := a4ra7V
	one := NewRationalFuncFromInt(1)
	sol := one.Div(v("x").Add(one)).Add(v("x").Mul(v("y5"))).Simplify()
	gs := field.DerivOp.DerivRationalFunc(sol).Add(f.Mul(sol)).Simplify()
	y, d, reason, _, _ := rischDEChapter6(f, gs, field.DerivOp, field, "y5", 0)
	if d != rdeSolved {
		t.Fatalf("known solution: decision %v (%s), want solved", d, reason)
	}
	a4ra7Check(t, field, f, y, gs)
}

func a4ra7Check(t *testing.T, field *DifferentialField, f, v, g *RationalFunc) {
	t.Helper()
	res := field.DerivOp.DerivRationalFunc(v).Add(f.Mul(v)).Sub(g)
	if !IsZeroInField(res, field) {
		t.Fatalf("Dv + f v - g = %v, not zero", res)
	}
}

func a4ra7Solve(t *testing.T, field *DifferentialField, f, g *RationalFunc) (*RationalFunc, rdeDecision, string, *NoSolutionCertificate) {
	t.Helper()
	y, d, reason, cert, err := rischDEChapter6(f, g, field.DerivOp, field, "y5", 0)
	if err != nil {
		t.Logf("err: %v", err)
	}
	return y, d, reason, cert
}

func TestA4ra7StepBKnownSolutions(t *testing.T) {
	field := a4ra7Base(t)
	v := a4ra7V
	one := NewRationalFuncFromInt(1)
	fm := v("m").Div(v("x")).Simplify()
	fRow, _ := a4ra7NoSolutionInputs() // the coefficient of the RUBI row's equation
	for name, fs := range map[string][2]*RationalFunc{
		"both components":          {fm, one.Div(v("x").Add(one)).Add(v("x").Mul(v("y5"))).Simplify()},
		"k0 only":                  {fm, one.Div(v("x").Add(one)).Simplify()},
		"y5 only":                  {fm, v("y5").Div(v("x").Add(one)).Simplify()},
		"row coefficient, both":    {fRow, v("x").Add(v("y5").Div(v("x").Mul(v("x")).Add(one))).Simplify()},
		"row coefficient, y5 only": {fRow, v("a").Mul(v("y5")).Simplify()},
	} {
		f, sol := fs[0], fs[1]
		g := field.DerivOp.DerivRationalFunc(sol).Add(f.Mul(sol)).Simplify()
		y, d, reason, _ := a4ra7Solve(t, field, f, g)
		if d != rdeSolved {
			t.Fatalf("%s: decision %v (%s), want solved", name, d, reason)
		}
		a4ra7Check(t, field, f, y, g)
	}
}

func a4ra7NoSolutionInputs() (f, g *RationalFunc) {
	v := a4ra7V
	one := NewRationalFuncFromInt(1)
	a2x2 := v("a").Mul(v("a")).Mul(v("x")).Mul(v("x"))
	num := v("m").Mul(a2x2).Add(v("n").Mul(v("a")).Mul(v("x"))).Add(v("m"))
	f = num.Div(v("x").Mul(one.Add(a2x2))).Simplify()
	P := a4ra7Radicand()
	g = one.Div(v("y5").Mul(P).Mul(P)).Simplify()
	return
}

func TestA4ra7StepBNoSolution(t *testing.T) {
	field := a4ra7Base(t)
	f, g := a4ra7NoSolutionInputs()
	_, d, reason, cert := a4ra7Solve(t, field, f, g)
	if d != rdeDecidedNoSolution || cert == nil {
		t.Fatalf("decision %v (%s), cert %v; want decided no solution with certificate", d, reason, cert)
	}
}

func TestA4ra7StepBNoSolutionThroughTower(t *testing.T) {
	field := a4ra7Tower(t)
	k := a4ra7K(t, field, "a1", "y5")
	f, g := a4ra7NoSolutionInputs()
	_, d, reason, _, _ := k.solveRDE(f, g)
	if d != rdeDecidedNoSolution {
		t.Fatalf("decision %v (%s), want decided no solution", d, reason)
	}
}

// A radical in the denominator used to leave the equation undecided. With P = y5^2, the part of 1/(y5 + x)
// free of y5 is -x/(P - x^2), and P - x^2 = c + (a^2*c - 1)*x^2 has two simple roots, none of them 0. There
// f = m/x has no pole, so a pole of order k of y gives one of order k + 1 >= 2 of Dy + f*y, and the pole on the
// right is simple: no solution. With g built from y = 1/(y5 + x) the equation has that solution.
func TestA4ra7StepBRadicalInTheDenominatorIsDecided(t *testing.T) {
	field := a4ra7Base(t)
	v := a4ra7V
	f := v("m").Div(v("x")).Simplify()
	planted := NewRationalFuncFromInt(1).Div(v("y5").Add(v("x"))).Simplify()
	if _, d, reason, _ := a4ra7Solve(t, field, f, planted); d != rdeDecidedNoSolution {
		t.Errorf("decision %v (%s), want no solution", d, reason)
	}
	g := field.DerivOp.DerivRationalFunc(planted).Add(f.Mul(planted)).Simplify()
	y, d, reason, _ := a4ra7Solve(t, field, f, g)
	if d != rdeSolved || y == nil {
		t.Fatalf("decision %v (%s), want the planted solution", d, reason)
	}
	if diff := field.DerivOp.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify(); !diff.IsZero() && !IsZeroInField(diff, field) {
		t.Errorf("Dy + f*y - g = %v, want 0", diff)
	}
}
