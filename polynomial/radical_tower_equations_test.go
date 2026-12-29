package polynomial

import (
	"strconv"
	"testing"
)

// Ferratica-uj1wd: the Risch equation, its parametric form and the parametric logarithmic
// derivative problem in towers whose generators include radicals.

// towerStep adjoins one generator: kind is "log", "exp", "tan" or a root index such as "3".
type towerStep struct{ name, kind, arg string }

func equationTower(t *testing.T, params []string, steps ...towerStep) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	if field.DerivOp.ConstantVars == nil {
		field.DerivOp.ConstantVars = map[string]bool{}
	}
	for _, p := range params {
		field.DerivOp.ConstantVars[p] = true
	}
	field.FreeParameters = NewParameterRegistry(params...)
	for _, s := range steps {
		arg := mustParseRational(t, s.arg)
		var err error
		switch s.kind {
		case "log":
			err = field.AddLogExtension(arg, s.name)
		case "exp":
			err = field.AddExpExtension(arg, s.name)
		case "tan":
			_, _, err = field.AddTanExtension(arg, s.name)
		default:
			n, convErr := strconv.Atoi(s.kind)
			if convErr != nil {
				t.Fatalf("unknown kind %q", s.kind)
			}
			relation := NewPolyOverFieldMonomial(s.name, rationalOne, n).Add(NewPolyOverFieldConst(arg.Neg()))
			err = field.AddAlgebraicExtension(relation, s.name)
		}
		if err != nil {
			t.Fatalf("adjoining %s: %v", s.name, err)
		}
	}
	field.SyncDerivationFromExtensions()
	return field
}

// wholeField is the solver on the whole tower.
func wholeField(field *DifferentialField) *rdeCoeffField {
	return &rdeCoeffField{D: field.DerivOp, field: field, rootD: field.DerivOp, rootField: field, top: field.GetTopVariable()}
}

var radicalEquationTowers = []struct {
	name  string
	steps []towerStep
	// v are elements to plant, f a coefficient free of the top radical.
	v []string
	f string
}{
	{"cube root over a logarithm", []towerStep{{"s", "log", "x"}, {"y", "3", "s + 2"}},
		[]string{"y", "x*y^2 + s", "y/(x + 1) + s*y^2"}, "1/x"},
	{"square root over an exponential", []towerStep{{"s", "exp", "x"}, {"y", "2", "s + x"}},
		[]string{"y", "x*s*y + x", "y/s"}, "1"},
	{"square root over a tangent", []towerStep{{"s", "tan", "x"}, {"y", "2", "s + 2"}},
		[]string{"y", "x*y + s", "s*y"}, "1"},
	{"fourth root of a polynomial below a logarithm", []towerStep{{"s", "log", "x"}, {"y", "4", "x^2 + 1"}},
		[]string{"y", "s*y^3 + x*y^2", "x*y + s"}, "1"},
	{"square root over a field with a cube root", []towerStep{{"r", "3", "x + 5"}, {"s", "log", "x"}, {"y", "2", "s + 1"}},
		[]string{"r*y", "r^2*y + s*r", "x*r*y"}, "1"},
}

// Dv + f*v = g with a planted v: the solver returns v, or a v that differs by a homogeneous solution.
func TestRischEquationOverRadicalTowersSolvesPlantedEquations(t *testing.T) {
	for _, tower := range radicalEquationTowers {
		t.Run(tower.name, func(t *testing.T) {
			field := equationTower(t, nil, tower.steps...)
			k, f := wholeField(field), mustParseRational(t, tower.f)
			for _, src := range tower.v {
				v := mustParseRational(t, src)
				g := field.DerivOp.DerivRationalFunc(v).Add(f.Mul(v)).Simplify()
				got, decision, _, _, err := k.solveRDE(f, g)
				if err != nil || decision != rdeSolved {
					t.Errorf("v = %s: decision %v, error %v", src, decision, err)
					continue
				}
				residual := field.DerivOp.DerivRationalFunc(got).Add(f.Mul(got)).Sub(g).Simplify()
				if !IsZeroInField(residual, field) {
					t.Errorf("v = %s: %s leaves the residual %s", src, got, residual)
				}
			}
		})
	}
}

// Dv + f*v = c_1*g_1 + c_2*g_2 with g_1 = Dv_1 + f*v_1 + h and g_2 = Dv_2 + f*v_2 - h. For v_1 and v_2 in
// different powers of the radical, c_1 = c_2 is one relation that all the components must agree on.
func TestParametricEquationOverRadicalTowersKeepsOneSetOfConstants(t *testing.T) {
	for _, tower := range radicalEquationTowers {
		t.Run(tower.name, func(t *testing.T) {
			field := equationTower(t, nil, tower.steps...)
			f := mustParseRational(t, tower.f)
			lhs := func(v *RationalFunc) *RationalFunc {
				return field.DerivOp.DerivRationalFunc(v).Add(f.Mul(v)).Simplify()
			}
			v1, v2 := mustParseRational(t, tower.v[0]), mustParseRational(t, tower.v[1])
			gs := []*RationalFunc{lhs(v1), lhs(v2)}
			sols, _, reason, handled := paramSolveOverRadical(f, gs, field.DerivOp, field, "y", 0)
			if !handled {
				t.Fatalf("not handled: %s", reason)
			}
			rank := map[int]bool{}
			for _, s := range sols {
				rhs := s.c[0].Mul(gs[0]).Add(s.c[1].Mul(gs[1]))
				if residual := lhs(s.y).Sub(rhs).Simplify(); !IsZeroInField(residual, field) {
					t.Errorf("(%v, %v) leaves the residual %s", s.c, s.y, residual)
				}
				for i, c := range s.c {
					if !c.IsZero() {
						rank[i] = true
					}
				}
			}
			if !rank[0] || !rank[1] {
				t.Errorf("the planted solutions are missing: %s, %d solutions", reason, len(sols))
			}
		})
	}
}

// 1/(x+1) needs log(x+1), which none of the towers has: with c_2 = 0 forced by the constant component and a
// planted g_1, a solution that uses g_2 would be wrong.
func TestParametricEquationOverRadicalsRejectsAnImpossibleTerm(t *testing.T) {
	field := equationTower(t, nil, towerStep{"s", "log", "x"}, towerStep{"y", "3", "s + 2"})
	g1 := field.DerivOp.DerivRationalFunc(mustParseRational(t, "x*y"))
	g2 := mustParseRational(t, "y^2/(x + 1)")
	sols, complete, reason, handled := paramSolveOverRadical(rationalZero, []*RationalFunc{g1, g2}, field.DerivOp, field, "y", 0)
	if !handled || !complete {
		t.Fatalf("handled %v, complete %v: %s", handled, complete, reason)
	}
	planted := false
	for _, s := range sols {
		if !s.c[1].IsZero() {
			t.Errorf("(%v, %v) uses y^2/(x+1), which has no antiderivative here", s.c, s.y)
		}
		planted = planted || !s.c[0].IsZero()
	}
	if !planted {
		t.Error("the planted solution is missing")
	}
}

// A relation that does not define a field gives no certified radical: y2^2 = 4*x is y2 = 2*y1 or -2*y1.
func TestEquationsDeclineOverAReducibleRadical(t *testing.T) {
	field := equationTower(t, nil, towerStep{"y1", "2", "x"}, towerStep{"s", "log", "x"}, towerStep{"y2", "2", "4*x"})
	if _, ok := rdeRadicalGenerator(field.DerivOp, field, "y2", 0); ok {
		t.Error("y2^2 = 4*x over Q(x)(sqrt(x)) was accepted as a radical")
	}
	if _, _, _, handled := paramSolveOverRadical(rationalZero, []*RationalFunc{rationalOne}, field.DerivOp, field, "y2", 0); handled {
		t.Error("the parametric equation was solved over a ring that is not a field")
	}
}

func TestRadicalTowerExcludesSqrtMinusOne(t *testing.T) {
	for _, tc := range []struct {
		name  string
		steps []towerStep
		want  bool
	}{
		{"one square root", []towerStep{{"y1", "2", "x"}}, true},
		{"two independent square roots", []towerStep{{"y1", "2", "x"}, {"y2", "2", "x + 1"}}, true},
		{"a cube root", []towerStep{{"y1", "3", "x + 1"}}, true},
		{"opposite radicands", []towerStep{{"y1", "2", "x"}, {"y2", "2", "-x"}}, false},
		{"radicands with product -(x+1)^2*x^2", []towerStep{{"y1", "2", "x*(x + 1)"}, {"y2", "2", "-x*(x + 1)"}}, false},
		{"x, x+1 and -x*(x+1)", []towerStep{{"y1", "2", "x"}, {"y2", "2", "x + 1"}, {"y3", "2", "-x*(x + 1)"}}, false},
		{"minus a square", []towerStep{{"y1", "2", "-x^2"}}, false},
		{"over a logarithm", []towerStep{{"s", "log", "x"}, {"y1", "2", "s + 1"}, {"y2", "2", "-s - 1"}}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			field := equationTower(t, nil, tc.steps...)
			if got := radicalTowerExcludesSqrtMinusOne(field); got != tc.want {
				t.Errorf("got %v, want %v", got, tc.want)
			}
		})
	}
}

// alpha = sum m_i*eta_i + Dz/z in a tower with radicals and tangents. The left column is refuted by the
// coefficients of the top generator or by the structure theorem; the right one has a solution, and must
// never be refuted.
func TestLogDerivativeRefutationInMixedTowers(t *testing.T) {
	for _, tc := range []struct {
		name     string
		steps    []towerStep
		eta      string
		none     []string // no solution
		solvable []string
	}{
		{"polynomials in a logarithm", []towerStep{{"s", "log", "x"}}, "1",
			[]string{"2*s/x", "s", "1/2 + s^2"}, []string{"3", "2/x - 1", "1 + 1/(x + 1)"}},
		{"polynomials in an exponential", []towerStep{{"s", "exp", "x"}}, "2*x",
			[]string{"s", "x + s^2", "1/s"}, []string{"4*x + 3", "1/x - 2*x"}},
		{"a square root below a logarithm", []towerStep{{"y", "2", "x + 1"}, {"s", "log", "x"}}, "1",
			[]string{"s*y", "s/x"}, []string{"1/(2*(x + 1))", "2 + 1/x"}},
		{"polynomials in a tangent", []towerStep{{"s", "tan", "x"}}, "1",
			[]string{"s^2", "x*s"}, []string{"2*s", "3 - 4*s", "5"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			k := wholeField(equationTower(t, nil, tc.steps...))
			etas := []*RationalFunc{mustParseRational(t, tc.eta)}
			for _, alpha := range tc.none {
				if !k.refuteParametricLogDerivative(mustParseRational(t, alpha), etas) {
					t.Errorf("%s = m*(%s) + Dz/z was not refuted", alpha, tc.eta)
				}
			}
			for _, alpha := range tc.solvable {
				if k.refuteParametricLogDerivative(mustParseRational(t, alpha), etas) {
					t.Errorf("%s = m*(%s) + Dz/z has a solution and was refuted", alpha, tc.eta)
				}
			}
		})
	}
}

// The coefficients of s fix m when eta mentions s.
func TestCoefficientsFixTheMultipleOfEta(t *testing.T) {
	k := wholeField(equationTower(t, nil, towerStep{"s", "log", "x"}))
	eta := mustParseRational(t, "2*s/x + 1")
	for _, tc := range []struct {
		alpha string
		m     int
		want  rdeDecision
	}{
		{"6*s/x + 3 + 2/x", 3, rdeSolved},
		{"-2*s/x - 1 + 1/(x + 1)", -1, rdeSolved},
		{"s/x + 1/2", 0, rdeDecidedNoSolution}, // m = 1/2
		{"2*s/x + 2", 0, rdeDecidedNoSolution}, // 1 is not Dz/z
		{"s^2", 0, rdeDecidedNoSolution},
	} {
		m, z, decision, ok := k.coefficientsParametricLogDerivative(mustParseRational(t, tc.alpha), eta)
		if !ok || decision != tc.want {
			t.Errorf("%s: decision %v (ok %v), want %v", tc.alpha, decision, ok, tc.want)
			continue
		}
		if decision != rdeSolved {
			continue
		}
		rest := mustParseRational(t, tc.alpha).Sub(NewRationalFuncFromInt(m).Mul(eta))
		if m != tc.m || !k.D.DerivRationalFunc(z).Div(z).Sub(rest).Simplify().IsZero() {
			t.Errorf("%s: m = %d, z = %s; want m = %d", tc.alpha, m, z, tc.m)
		}
	}
}

// The split of radicals over a tower needs independent radicals over the tower below all of them.
func TestRadicalTowerSplitScope(t *testing.T) {
	log := towerStep{"s", "log", "x"}
	for _, tc := range []struct {
		name  string
		steps []towerStep
		want  bool
	}{
		{"independent", []towerStep{{"y1", "2", "x + 6"}, log, {"y2", "2", "s + 5"}}, true},
		{"different indices", []towerStep{{"y1", "3", "x + 6"}, log, {"y2", "2", "s + 5"}}, true},
		{"a common factor, still independent", []towerStep{{"y1", "2", "x*(x + 1)"}, log, {"y2", "2", "x*(s + 1)"}}, true},
		{"the same square class", []towerStep{{"y1", "2", "x"}, log, {"y2", "2", "4*x"}}, false},
		{"dependent only over the closure of Q", []towerStep{{"y1", "2", "x"}, log, {"y2", "2", "3*x"}}, false},
		{"dependent powers", []towerStep{{"y1", "4", "x^2"}, log, {"y2", "2", "s"}}, false},
		{"nested", []towerStep{{"y1", "2", "x + 6"}, log, {"y2", "2", "s + y1"}}, false},
		{"a monomial over a radical", []towerStep{{"y1", "2", "x + 6"}, {"s", "exp", "y1"}, {"y2", "2", "s + 1"}}, false},
		{"one radical", []towerStep{log, {"y1", "2", "s + 5"}}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if got := newRadicalTowerSplit(equationTower(t, nil, tc.steps...)) != nil; got != tc.want {
				t.Errorf("split = %v, want %v", got, tc.want)
			}
		})
	}
}

// A proof about one of c and G = num/den proves c + G only when y is a radical over the field below it and
// G has no term free of y.
func TestSummandsAreIndependent(t *testing.T) {
	flat := []towerStep{{"y1", "2", "x"}, {"s", "log", "x"}}
	for _, tc := range []struct {
		name string
		top  towerStep
		G    string
		want bool
	}{
		{"a multiple of y", towerStep{"y2", "2", "s + 1"}, "x*y2", true},
		{"y in the denominator", towerStep{"y2", "2", "s + 1"}, "1/y2", true},
		{"y^2 is free of y", towerStep{"y2", "2", "s + 1"}, "y2 + y2^2", false},
		{"a hidden term free of y", towerStep{"y2", "2", "s + 1"}, "1/(y2 + 1)", false},
		{"a cube root", towerStep{"y2", "3", "s + 1"}, "y2 + x*y2^2", true},
		{"y2 is 2*y1 or -2*y1", towerStep{"y2", "2", "4*x"}, "s*y2", false},
		{"y2 is x*y1 or -x*y1", towerStep{"y2", "2", "x^3"}, "s*y2", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			field := equationTower(t, nil, append(append([]towerStep{}, flat...), tc.top)...)
			G := mustParseRational(t, tc.G).Simplify()
			num, e1 := PolyMVToPolyOverFieldSafe(G.Num, "y2")
			den, e2 := PolyMVToPolyOverFieldSafe(G.Den, "y2")
			if e1 != nil || e2 != nil {
				t.Fatal(e1, e2)
			}
			if got := summandsAreIndependent(num, den, field); got != tc.want {
				t.Errorf("independent = %v, want %v", got, tc.want)
			}
		})
	}
}

// A function of one monomial and radicals over it, without x, is an algebraic function of one variable: Trager's
// algorithm decides it, and integrateTopRadicalExactly leaves it alone. With x or a second monomial beside it
// the equations are what decides.
func TestAlgebraicInOneMonomialIsLeftToTrager(t *testing.T) {
	tangent := []towerStep{{"w", "tan", "x"}, {"y", "2", "a+b*w"}}
	for _, c := range []struct {
		steps []towerStep
		f     string
		want  bool
	}{
		{tangent, "y*(w^2+a)", true},
		{tangent, "x*y", false},
		{tangent, "y*(w+x)", false},
		{[]towerStep{{"w", "exp", "x"}, {"y", "3", "w+1"}}, "y^2*w", true},
		{[]towerStep{{"w", "exp", "x^2"}, {"y", "2", "w+1"}}, "y", false}, // D(t) = 2*x*t
		{[]towerStep{{"w", "log", "x"}, {"y", "2", "w+1"}}, "y", false},   // D(t) = 1/x
		{[]towerStep{{"w", "exp", "x"}, {"y", "2", "w+x"}}, "y", false},
		{[]towerStep{{"w", "exp", "x"}, {"u", "tan", "x"}, {"y", "2", "w+u"}}, "y", false},
	} {
		field := equationTower(t, []string{"a", "b"}, c.steps...)
		f := mustParseRational(t, c.f)
		if got := isAlgebraicInOneMonomial(f, field); got != c.want {
			t.Errorf("%v, f = %s: %v", c.steps, c.f, got)
		}
	}
	field := equationTower(t, []string{"a", "b"}, tangent...)
	f := field.DerivOp.DerivRationalFunc(mustParseRational(t, "y*w"))
	num, den := convertPolyMVToPolyOverField(f.Num, "y"), convertPolyMVToPolyOverField(f.Den, "y")
	if _, handled := integrateTopRadicalExactly(num, den, field, nil); handled {
		t.Error("an algebraic function of tan(x) was taken")
	}
	f = f.Mul(mustParseRational(t, "x")).Add(mustParseRational(t, "y*w"))
	num, den = convertPolyMVToPolyOverField(f.Num, "y"), convertPolyMVToPolyOverField(f.Den, "y")
	if res, handled := integrateTopRadicalExactly(num, den, field, nil); !handled || !res.IsElementary {
		t.Error("D(x*y*t) was not integrated")
	}
}
