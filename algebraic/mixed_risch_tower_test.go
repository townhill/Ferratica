package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func mrTestTower(t *testing.T, reverse bool) *mixedAlgebraicBase {
	t.Helper()
	x, u, v := sfVar("x"), sfVar("u"), sfVar("v")
	k := polynomial.NewDifferentialField("x")
	log := &polynomial.Extension{Var: "u", Type: polynomial.ExtensionLog, Operand: x, Deriv: x.Inv()}
	exp := &polynomial.Extension{Var: "v", Type: polynomial.ExtensionExp, Operand: x, Deriv: v}
	k.Extensions = []*polynomial.Extension{log, exp}
	if reverse {
		k.Extensions = []*polynomial.Extension{exp, log}
	}
	k.DerivOp.VarDeriv["u"], k.DerivOp.VarDeriv["v"] = log.Deriv, exp.Deriv
	if err := k.AddAlgebraicExtension(sfQuadraticExtension(u.Add(v), k.GetTopVariable(), "s").MinimalPoly, "s"); err != nil {
		t.Fatal(err)
	}
	return &mixedAlgebraicBase{x: "x", lower: k.Extensions[2:], degree: 2, field: k}
}

// Solve the actual family, without the fallback. A known primitive
// cannot stand in for all the homogeneous directions or all the
// independent right sides. Check the dimension and every equation.
func TestMixedTowerCoupledCoefficients(t *testing.T) {
	x, u, v, s := sfVar("x"), sfVar("u"), sfVar("v"), sfVar("s")
	for _, reverse := range []bool{false, true} {
		b := mrTestTower(t, reverse)
		D := b.field.DerivOp.DerivRationalFunc
		z := s.Mul(v).Mul(u)
		for _, tc := range []struct {
			name string
			F, y *polynomial.RationalFunc
			hom  int
		}{
			{"homogeneous", D(z).Div(z).Neg(), s.Mul(x).Add(v), 1},
			{"coupling", s, s.Add(u).Add(v), 0},
			{"normal pole", polynomial.NewRationalZero(), s.Div(u.Sub(v)).Add(x), 1},
		} {
			t.Run(b.field.Extensions[1].Var+"/"+tc.name, func(t *testing.T) {
				gs := mxPoly{b.operator(tc.F, tc.y), b.operator(tc.F, x)}
				var sol []mrSystemSolution
				if err := mxFieldGuard(func() error { sol = b.family(tc.F, gs); return nil }); err != nil {
					t.Fatal(err)
				}
				if len(sol) != 2+tc.hom {
					t.Fatalf("got %d directions, want %d", len(sol), 2+tc.hom)
				}
				var cols mxPoly
				for _, a := range sol {
					y := mxAt(a.y, 0)
					if !mixedVanishesInField(b.operator(tc.F, y).Sub(mixedScalarProduct(gs, a.c)), b.field) {
						t.Fatalf("invalid solution %v", a)
					}
					cols = append(cols, y)
				}
				if !mixedColumnsIndependent(cols, b.lower, b.field) {
					t.Fatal("dependent solutions")
				}
			})
		}
	}
}

// The leading equation for log(x)^m is invisible through one
// lower order. With E=xD, L=t² E² - m(m-1) has t^m in its kernel.
func TestMixedTowerLogIndicial(t *testing.T) {
	cv := mrTowerCurve(mrTestTower(t, true).monomialField())
	x := sfVar("x")
	for _, m := range []int{4, 9} {
		L := mrOperator{a: []mxPoly{mxConst(mxRatConst(int64(-m * (m - 1)))), mxMonomial(x, 2), mxMonomial(x.Mul(x), 2)}}
		degree, ok := cv.logBound(L)
		if !ok || degree < m {
			t.Fatalf("lost degree %d: bound %d, ok=%v", m, degree, ok)
		}
		if !mxIsZero(cv.applyOperator(L, mxMonomial(polynomial.NewRationalOne(), m))) {
			t.Fatal("invalid witness")
		}
	}
}

// exp(x/(x²+1)) above exp(1/(x²+1)) gives two independent leading
// coefficients on x²+1. The leading equation for a product of powers
// sees both exponents at once. Check positive and negative shifts.
func TestMixedTowerExpIndicial(t *testing.T) {
	x, one := sfVar("x"), polynomial.NewRationalOne()
	den := x.Mul(x).Add(one)
	k := polynomial.NewDifferentialField("x")
	for i, arg := range (mxPoly{one.Div(den), x.Div(den)}) {
		name := []string{"u", "v"}[i]
		d := k.DerivOp.DerivRationalFunc(arg).Mul(sfVar(name))
		k.Extensions = append(k.Extensions, &polynomial.Extension{Var: name, Type: polynomial.ExtensionExp, Operand: arg, Deriv: d})
		k.DerivOp.VarDeriv[name] = d
	}
	cv := mrTowerCurve(k)
	D := k.DerivOp.DerivRationalFunc
	for _, m := range []int{-7, 5} {
		rate := D(k.Extensions[0].Operand).Mul(mxRatConst(3)).Add(cv.etaPrime.Mul(mxRatConst(int64(m))))
		// (D-rate)^2
		L := mrOperator{a: []mxPoly{mxConst(rate.Mul(rate).Sub(D(rate))), mxConst(rate.Mul(mxRatConst(-2))), mxOne()}}
		bound, ok := cv.expBound(L, m < 0)
		if !ok || bound < absInt(m) {
			t.Fatalf("lost order %d: bound %d, ok=%v", m, bound, ok)
		}
	}
}

func TestMixedTowerCompatibility(t *testing.T) {
	b := mrTestTower(t, false)
	x, u, v := sfVar("x"), sfVar("u"), sfVar("v")
	// A derivative cannot have an isolated simple pole on u-v.
	// The algebraic trace brings any such primitive back to Q(x,u,v).
	pole := u.Sub(v).Inv()
	gs := mxPoly{pole, pole.Add(b.field.DerivOp.DerivRationalFunc(x.Mul(u)))}
	var sols []mrSystemSolution
	if err := mxFieldGuard(func() error { sols = b.family(polynomial.NewRationalZero(), gs); return nil }); err != nil {
		t.Fatal(err)
	}
	if len(sols) != 2 {
		t.Fatalf("want one forcing and the constants, got %d", len(sols))
	}
	found := false
	for _, v := range sols {
		if new(big.Rat).Add(v.c[0], v.c[1]).Sign() != 0 {
			t.Fatalf("nonzero residue %v", v.c)
		}
		if v.c[0].Sign() != 0 {
			found = true
		}
		if !mixedVanishesInField(b.field.DerivOp.DerivRationalFunc(v.y[0]).Sub(mixedScalarProduct(gs, v.c)), b.field) {
			t.Fatal("incompatible solution")
		}
	}
	if !found {
		t.Fatal("lost cancellable forcing")
	}
}

// The top coefficient equations now live over Q(x, u, v), not Q(x).
// A pole in w = log(u) forces denominator reduction before descent.
func TestMixedTowerThreeMonomials(t *testing.T) {
	x, u, v, w, s := sfVar("x"), sfVar("u"), sfVar("v"), sfVar("w"), sfVar("s")
	k := mrTestTower(t, false).monomialField()
	d := x.Mul(u).Inv()
	k.Extensions = append(k.Extensions, &polynomial.Extension{Var: "w", Type: polynomial.ExtensionLog, Operand: u, Deriv: d})
	k.DerivOp.VarDeriv["w"] = d
	if err := k.AddAlgebraicExtension(sfQuadraticExtension(u.Add(v).Add(w), "w", "s").MinimalPoly, "s"); err != nil {
		t.Fatal(err)
	}
	b := &mixedAlgebraicBase{x: "x", lower: k.Extensions[3:], degree: 2, field: k}
	q := s.Div(w.Add(v)).Add(u)
	g := b.operator(s, q)
	got, ok := b.solveSystem(s, g)
	if !ok || !mixedVanishesInField(b.operator(s, got).Sub(g), k) {
		t.Fatalf("expected a solution such as %v, got %v, ok=%v", q, got, ok)
	}
}

// A mixed exponential with a logarithm and a nonconstant algebraic
// part. The coefficient field has s² = log x + exp x.
func TestMixedTowerCoupledIntegration(t *testing.T) {
	h := "sqrt(log(x)+exp(x))"
	dh := "(1/x+exp(x))/(2*" + h + ")"
	requireCertifiedLogAnswer(t, mixedTowerSum(h, dh, "log(x)", "1/x", "1"))
}

// Plant y1 in the kernel of (D-b)(D-y1'/y1) and y2 as a particular
// solution, over towers whose generators are nested or independent. The
// returned family must be valid, independent and contain both. A bound
// that is too small loses one of them.
func TestMixedTowerPlantedSolutions(t *testing.T) {
	x, u, v, w := sfVar("x"), sfVar("u"), sfVar("v"), sfVar("w")
	zero, one := polynomial.NewRationalZero(), polynomial.NewRationalOne()
	const log, exp = polynomial.ExtensionLog, polynomial.ExtensionExp
	type generator struct {
		name string
		exp  bool
		arg  *polynomial.RationalFunc
	}
	for _, tc := range []struct {
		name      string
		tower     []generator
		y1, y2, b *polynomial.RationalFunc
	}{
		{"log, exp(x log)", []generator{{"u", false, x}, {"v", true, x.Mul(u)}}, u.Mul(u).Div(v.Mul(v)), x.Mul(v).Mul(v), v},
		{"log, exp(log^2)", []generator{{"u", false, x}, {"v", true, u.Mul(u)}}, x.Mul(u), x.Mul(v).Div(v.Add(x)), zero},
		{"exp, exp(exp)", []generator{{"u", true, x}, {"v", true, u}}, v.Div(u), v.Mul(u).Add(one.Div(u)), u},
		{"exp, exp(x^2)", []generator{{"u", true, x}, {"v", true, x.Mul(x)}}, u.Mul(u).Div(v), x.Mul(v).Div(v.Add(x)), u},
		{"log, log(log)", []generator{{"u", false, x}, {"v", false, u}}, x.Mul(v).Mul(v).Mul(u), v.Mul(v).Add(x), v},
		{"exp, log(1+exp)", []generator{{"u", true, x}, {"v", false, u.Add(one)}}, v.Mul(v).Div(u), x.Mul(v).Add(u), zero},
		{"log, exp, exp(1/x)", []generator{{"u", false, x}, {"v", true, x}, {"w", true, x.Inv()}}, x.Mul(w), x.Mul(v).Add(w.Mul(u)), v},
	} {
		t.Run(tc.name, func(t *testing.T) {
			k := polynomial.NewDifferentialField("x")
			for _, g := range tc.tower {
				kind, d := log, k.DerivOp.DerivRationalFunc(g.arg)
				if g.exp {
					kind, d = exp, d.Mul(sfVar(g.name)).Simplify()
				} else {
					d = d.Div(g.arg).Simplify()
				}
				k.Extensions = append(k.Extensions, &polynomial.Extension{Var: g.name, Type: kind, Operand: g.arg, Deriv: d})
				k.DerivOp.VarDeriv[g.name] = d
			}
			D := k.DerivOp.DerivRationalFunc
			h := D(tc.y1).Div(tc.y1).Simplify()
			a := mxPoly{tc.b.Mul(h).Sub(D(h)).Simplify(), tc.b.Add(h).Neg().Simplify(), one}
			apply := func(y *polynomial.RationalFunc) *polynomial.RationalFunc {
				dy := D(y).Simplify()
				return a[0].Mul(y).Add(a[1].Mul(dy)).Add(D(dy)).Simplify()
			}
			rhs := mxPoly{apply(tc.y2)}
			var sols []mrSystemSolution
			ok := false
			if err := mxFieldGuard(func() error {
				sols, ok = (&mrCurve{x: "x", baseField: k}).solveLower(a, rhs)
				return nil
			}); err != nil || !ok {
				t.Fatalf("declined: %v", err)
			}
			nullity := func(family []mrSystemSolution) int {
				c, y := make([]*big.Rat, len(family)), make(mxPoly, len(family))
				for i, s := range family {
					c[i], y[i] = s.c[0], mxAt(s.y, 0)
				}
				return len(rationalNullspaceBasis(append(mixedExpRows(y), c), len(family)))
			}
			for _, s := range sols {
				if !apply(mxAt(s.y, 0)).Sub(mixedScalarProduct(rhs, s.c)).Simplify().IsZero() {
					t.Fatalf("invalid solution %v", s)
				}
			}
			if nullity(sols) != 0 {
				t.Fatal("dependent solutions")
			}
			planted := append(sols[:len(sols):len(sols)],
				mrSystemSolution{mxPoly{tc.y1}, []*big.Rat{new(big.Rat)}},
				mrSystemSolution{mxPoly{tc.y2}, []*big.Rat{big.NewRat(1, 1)}})
			if n := nullity(planted); n != 2 {
				t.Fatalf("the family contains %d of the 2 planted solutions", n)
			}
		})
	}
}
