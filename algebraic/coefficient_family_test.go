package algebraic

import (
	"strings"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// Ferratica-cwp38: Risch equations whose Chapter 6 steps ask a question in a coefficient field
// with an algebraic function generator.

type coefficientTower struct {
	name string
	gens [][3]string // name, kind (root, log, exp), relation without its leading power "n:radicand", or argument
}

func (tower coefficientTower) build(t *testing.T) *polynomial.FieldBuilder {
	t.Helper()
	fb := polynomial.NewFieldBuilder("x")
	for _, g := range tower.gens {
		var err error
		switch g[1] {
		case "root":
			n, radicand, _ := strings.Cut(g[2], ":")
			m := polynomial.NewPolyOverFieldMonomial(g[0], polynomial.NewRationalOne(), int(n[0]-'0')).
				Sub(polynomial.NewPolyOverFieldConst(coefficientElement(t, fb, radicand)))
			err = fb.Field.AddAlgebraicExtension(m, g[0])
		case "log":
			err = fb.Field.AddLogExtension(coefficientElement(t, fb, g[2]), g[0])
		case "exp":
			err = fb.Field.AddExpExtension(coefficientElement(t, fb, g[2]), g[0])
		}
		if err != nil {
			t.Fatalf("%s: adjoining %s: %v", tower.name, g[0], err)
		}
	}
	return fb
}

func coefficientElement(t *testing.T, fb *polynomial.FieldBuilder, src string) *polynomial.RationalFunc {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	r, err := fb.Build(e)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	return r
}

// "D:u" is Du and "L2:u" is 2*Du/u.
func coefficientFunction(t *testing.T, fb *polynomial.FieldBuilder, src string) *polynomial.RationalFunc {
	t.Helper()
	kind, rest, ok := strings.Cut(src, ":")
	if !ok {
		return coefficientElement(t, fb, src)
	}
	u := coefficientElement(t, fb, rest)
	du := fb.Field.DerivOp.DerivRationalFunc(u)
	if kind == "D" {
		return du.Simplify()
	}
	return coefficientElement(t, fb, kind[1:]).Mul(du).Div(u).Simplify()
}

var (
	towerRoot       = coefficientTower{"s", [][3]string{{"s", "root", "2:x^2+1"}}}
	towerCubic      = coefficientTower{"cbrt", [][3]string{{"s", "root", "3:x^2+1"}}}
	towerTwoRoots   = coefficientTower{"r, s", [][3]string{{"r", "root", "2:x"}, {"s", "root", "2:x+1"}}}
	towerRootLog    = coefficientTower{"s, log x", [][3]string{{"s", "root", "2:x^2+1"}, {"t", "log", "x"}}}
	towerRootExp    = coefficientTower{"s, exp x", [][3]string{{"s", "root", "2:x^2+1"}, {"t", "exp", "x"}}}
	towerRootLogS   = coefficientTower{"s, log(x+s)", [][3]string{{"s", "root", "2:x^2+1"}, {"t", "log", "x+s"}}}
	towerRootExpS   = coefficientTower{"s, exp s", [][3]string{{"s", "root", "2:x^2+1"}, {"t", "exp", "s"}}}
	towerCubicLog   = coefficientTower{"cbrt, log x", [][3]string{{"s", "root", "3:x^2+1"}, {"t", "log", "x"}}}
	towerCubicExp   = coefficientTower{"cbrt, exp x", [][3]string{{"s", "root", "3:x+1"}, {"t", "exp", "x"}}}
	towerRootLogExp = coefficientTower{"s, log x, exp s", [][3]string{{"s", "root", "2:x^2+1"}, {"u", "log", "x"}, {"t", "exp", "s"}}}
)

// Dy + f*y = Dw + f*w has the solution w.
func TestCoefficientFamilyFindsConstructedSolutions(t *testing.T) {
	for _, tc := range []struct {
		towers []coefficientTower
		eqs    [][2]string
	}{
		{[]coefficientTower{towerRoot, towerCubic}, [][2]string{
			{"0", "s"}, {"s", "s/x"}, {"1/s", "x"}, {"x/s", "s+1"}, {"1/(s-x)", "s*x"}, {"L2:s+x", "x/(s+x)^2"},
		}},
		{[]coefficientTower{towerTwoRoots}, [][2]string{{"r*s", "r+s"}, {"1/(r+s)", "r*s"}}},
		{[]coefficientTower{towerRootLog, towerRootExp, towerRootLogS, towerRootExpS, towerCubicLog, towerCubicExp}, [][2]string{
			{"s", "s*t"}, {"1/s", "t"}, {"s*t", "1/(t-s)"}, {"1/(t-s)", "s*t"}, {"s/(t^2+x)", "1/(t-s)"},
			{"L1:t-s", "x/(t-s)"}, {"L2:t-s", "(t+x)/(t-s)^2"}, {"L2:t^2-s", "t/(t^2-s)"}, {"0", "s*t"}, {"0", "x/(t-s)"},
		}},
		{[]coefficientTower{towerRootLogExp}, [][2]string{{"s*u", "s*t"}, {"0", "u*s/t"}, {"1/(t-s)", "u*t"}}},
	} {
		for _, tower := range tc.towers {
			for _, eq := range tc.eqs {
				t.Run(tower.name+" f="+eq[0]+" w="+eq[1], func(t *testing.T) {
					t.Parallel()
					fb := tower.build(t)
					f, w := coefficientFunction(t, fb, eq[0]), coefficientElement(t, fb, eq[1])
					D := fb.Field.DerivOp
					g := D.DerivRationalFunc(w).Add(f.Mul(w)).Simplify()
					res, err := polynomial.RischDEGeneral(f, g, D, fb.Field, fb.Field.GetTopVariable())
					if err != nil || !res.HasSolution {
						t.Fatalf("Dy + (%v)y = %v: %+v, %v; %v is a solution", f, g, res, err, w)
					}
					y := res.Y
					if y == nil {
						y = polynomial.NewRationalZero()
					}
					if !polynomial.IsZeroInField(D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify(), fb.Field) {
						t.Fatalf("y = %v does not solve Dy + (%v)y = %v", y, f, g)
					}
				})
			}
		}
	}
}

// Equations with no solution, for reasons independent of the solver.
func TestCoefficientFamilyProvesNegatives(t *testing.T) {
	for _, tc := range []struct {
		tower coefficientTower
		f, g  string
		why   string
	}{
		{towerRoot, "0", "1/s", "the integral is log(x+s), not in Q(x, s)"},
		{towerRoot, "0", "1/(x*s)", "nonzero residues"},
		{towerCubic, "0", "1/s", "exact only if the genus-1 differential dx/s is"},
		{towerRoot, "x/s", "1", "exp(sqrt(x^2+1)) has no elementary integral"},
		{towerRoot, "1", "1/s", "exp(x)/sqrt(x^2+1) has none"},
		{towerRootLog, "0", "1/(s*x)", "arcsinh(1/x) is not in the field"},
		{towerRootLog, "0", "t/s", "a dilogarithm"},
		{towerRootExp, "0", "t/s", "exp(x)/sqrt(x^2+1)"},
		{towerRootExp, "0", "1/(t-s)", "a simple normal pole"},
		{towerRootExpS, "0", "t", "exp(sqrt(x^2+1))"},
		{towerRootLogExp, "0", "t", "exp(sqrt(x^2+1)) beside log(x)"},
	} {
		t.Run(tc.tower.name+" f="+tc.f+" g="+tc.g, func(t *testing.T) {
			t.Parallel()
			fb := tc.tower.build(t)
			f, g := coefficientElement(t, fb, tc.f), coefficientElement(t, fb, tc.g)
			res, err := polynomial.RischDEGeneral(f, g, fb.Field.DerivOp, fb.Field, fb.Field.GetTopVariable())
			if err != nil || res.HasSolution || res.Certificate == nil {
				t.Fatalf("Dy + (%v)y = %v: %+v, %v; want a proof that there is no solution (%s)", f, g, res, err, tc.why)
			}
		})
	}
}

// A reducible relation (s = x^2+1 or -(x^2+1)) gives a ring that is not a field, and a dependent
// logarithm is no monomial: neither may yield a proof.
func TestCoefficientFamilyNeedsAField(t *testing.T) {
	field := polynomial.NewDifferentialField("x")
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewRationalOne().Num)
	p := x.Mul(x).Add(polynomial.NewRationalOne())
	m := polynomial.NewPolyOverFieldMonomial("s", polynomial.NewRationalOne(), 2).Sub(polynomial.NewPolyOverFieldConst(p.Mul(p)))
	field.Extensions = append(field.Extensions, &polynomial.Extension{Var: "s", Type: polynomial.ExtensionAlgebraic, MinimalPoly: m})
	s := polynomial.NewRationalFunc(polynomial.NewPolyVar("s"), polynomial.NewRationalOne().Num)
	field.DerivOp.VarDeriv["s"] = field.DerivOp.DerivRationalFunc(p).Div(p).Mul(s).Simplify()
	family, ok := coefficientFamilySolver{}.Family(polynomial.NewRationalZero(), []*polynomial.RationalFunc{x.Inv()}, field.DerivOp, field)
	if ok && family.Complete {
		t.Error("s^2 = (x^2+1)^2 was certified as a field")
	}

	field = polynomial.NewDifferentialField("x")
	if err := field.AddAlgebraicExtension(polynomial.NewPolyOverFieldMonomial("s", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(p)), "s"); err != nil {
		t.Fatal(err)
	}
	for name, u := range map[string]*polynomial.RationalFunc{"u": s, "v": p} { // log(s) = log(x^2+1)/2
		du := field.DerivOp.DerivRationalFunc(u).Div(u).Simplify()
		field.Extensions = append(field.Extensions, &polynomial.Extension{Var: name, Type: polynomial.ExtensionLog, Operand: u, Deriv: du})
		field.DerivOp.VarDeriv[name] = du
	}
	family, ok = coefficientFamilySolver{}.Family(polynomial.NewRationalZero(), []*polynomial.RationalFunc{x.Inv()}, field.DerivOp, field)
	if ok && family.Complete {
		t.Error("log(s) and log(s^2) were certified as independent monomials")
	}
}

// Parameters are outside the scope: undecided, never a proof.
func TestCoefficientFamilyDeclinesParameters(t *testing.T) {
	fb := towerRoot.build(t)
	a := polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), polynomial.NewRationalOne().Num)
	if _, ok := (coefficientFamilySolver{}).Family(a, nil, fb.Field.DerivOp, fb.Field); ok {
		t.Error("a parameter was accepted")
	}
}

// Chapter 7 over the same fields: every planted combination lies in the computed basis' span, and the
// basis has the right dimension.
func TestCoefficientFamilyParametricBasis(t *testing.T) {
	for _, tc := range []struct {
		tower coefficientTower
		f     string
		w     string // Dw + f*w is the first right side
		other string // no combination involving it is solvable
		dim   int    // 1, plus 1 if Dy + f*y = 0 is solvable
	}{
		{towerRoot, "0", "s", "1/s", 2},
		{towerRoot, "x/s", "s", "1", 1},
		{towerRootLog, "0", "s*t", "t/s", 2},
		{towerRootExp, "0", "s*t", "t/s", 2},
		{towerRootExp, "s", "s*t", "t", 1},
	} {
		t.Run(tc.tower.name+" f="+tc.f, func(t *testing.T) {
			t.Parallel()
			fb := tc.tower.build(t)
			D := fb.Field.DerivOp
			f, w := coefficientElement(t, fb, tc.f), coefficientElement(t, fb, tc.w)
			g := D.DerivRationalFunc(w).Add(f.Mul(w)).Simplify()
			sols, complete, reason := polynomial.ParametricRischDEBasis(f, []*polynomial.RationalFunc{g, coefficientElement(t, fb, tc.other)},
				D, fb.Field, fb.Field.GetTopVariable())
			if !complete || len(sols) != tc.dim {
				t.Fatalf("%d solutions, complete=%t (%s), want %d", len(sols), complete, reason, tc.dim)
			}
			found := false
			for _, s := range sols {
				found = found || !s.C[0].IsZero()
				if !s.C[1].IsZero() {
					t.Errorf("the combination %v is not solvable", s.C)
				}
			}
			if !found {
				t.Error("the planted solution is missing")
			}
		})
	}
}
