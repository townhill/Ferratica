package algebraic

import (
	"slices"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-wmv7q: Bronstein's Ch. 6 over k0(t) with k0 = Q(x)(s), s² = x²+1. Every equation is
// built from its solution, and level().solve is called directly, without the fallback of solveOverTower.
func TestMixedTowerLevelSolve(t *testing.T) {
	x, s, u, one := sfVar("x"), sfVar("s"), sfVar("u"), polynomial.NewRationalOne()
	two, three := polynomial.NewRationalFuncFromInt(2), polynomial.NewRationalFuncFromInt(3)
	P := x.Mul(x).Add(one)
	for _, tower := range []struct {
		name      string
		kind      polynomial.ExtensionType
		du        *polynomial.RationalFunc
		solutions map[string]*polynomial.RationalFunc
	}{
		{"logarithm", polynomial.ExtensionLog, one.Div(x), nil},
		{"exponential", polynomial.ExtensionExp, u, map[string]*polynomial.RationalFunc{
			"pole at the special place":      s.Div(u.Mul(u)).Add(x),
			"special and normal poles":       one.Div(u.Mul(u.Add(s))),
			"both ends of a Laurent segment": u.Mul(u).Add(s.Div(u)),
		}},
	} {
		field := polynomial.NewDifferentialField("x")
		if err := field.AddAlgebraicExtension(sfQuadraticExtension(P, "x", "s").MinimalPoly, "s"); err != nil {
			t.Fatal(err)
		}
		lower := slices.Clone(field.Extensions)
		field.Extensions = append(field.Extensions, &polynomial.Extension{Var: "u", Type: tower.kind, Operand: x, Deriv: tower.du})
		field.DerivOp.VarDeriv["u"] = tower.du
		b := &mixedAlgebraicBase{x: "x", lower: lower, field: field, degree: 2}
		D := field.DerivOp.DerivRationalFunc
		half := D(s.Add(u.Mul(u))).Div(two)
		solutions := map[string]*polynomial.RationalFunc{
			"the radical":                s,
			"inverse of the radical":     one.Div(s),
			"both generators":            s.Mul(u).Add(one.Div(x)),
			"simple pole at u = 0 or -s": s.Div(u.Add(s)),
			"double pole":                x.Div(u.Add(s).Mul(u.Add(s))),
			"two poles":                  one.Div(u.Add(s)).Add(s.Div(u.Sub(x))),
			"degree three":               u.Mul(u).Mul(u).Sub(s.Mul(u)),
		}
		for name, y := range tower.solutions {
			solutions[name] = y
		}
		for coefficient, F := range map[string]*polynomial.RationalFunc{
			"h'/2":                       half,
			"in k0":                      D(s),
			"double pole":                D(s.Div(u.Add(s))),
			"residue 1/3":                half.Add(D(u.Add(x)).Div(u.Add(x)).Div(three)),
			"residue 1 at a pole of y":   half.Add(D(u.Add(s)).Div(u.Add(s))),
			"residue 2, no pole of g":    half.Add(D(u.Add(s)).Div(u.Add(s)).Mul(two)),
			"residue -1, never a pole":   half.Sub(D(u.Add(s)).Div(u.Add(s))),
			"two residues, one integral": half.Add(D(u.Add(s)).Div(u.Add(s))).Add(D(u.Add(x)).Div(u.Add(x)).Div(two)),
		} {
			for name, want := range solutions {
				t.Run(tower.name+"/"+coefficient+"/"+name, func(t *testing.T) {
					got, ok := b.level().solve(F, b.operator(F, want))
					if !ok || !mixedVanishesInField(got.Sub(want), b.field) {
						t.Errorf("got %v, %v, want %v", got, ok, want)
					}
				})
			}
		}
	}
}

// k = Q(x)(u, s) with s² = x²+1 above u = log(x) is k0(u) with k0 = Q(x)(s); an s that needs u stays above.
func TestMixedAlgebraicGeneratorsFirst(t *testing.T) {
	x, s, u, one := sfVar("x"), sfVar("s"), sfVar("u"), polynomial.NewRationalOne()
	for _, tc := range []struct {
		name string
		P    *polynomial.RationalFunc
		want string
	}{
		{"independent", x.Mul(x).Add(one), "Q(x)(s)(u)"},
		{"radical of the logarithm", u.Add(one), "Q(x)(u)(s)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			k := polynomial.NewDifferentialField("x")
			du := one.Div(x)
			k.DerivOp.VarDeriv["u"] = du
			k.Extensions = append(k.Extensions, &polynomial.Extension{Var: "u", Type: polynomial.ExtensionLog, Operand: x, Deriv: du})
			dP := k.DerivOp.DerivRationalFunc(tc.P).Div(s.Mul(polynomial.NewRationalFuncFromInt(2)))
			k.DerivOp.VarDeriv["s"] = dP
			minimal := polynomial.NewPolyOverFieldMonomial("s", one, 2).Sub(polynomial.NewPolyOverFieldConst(tc.P))
			k.Extensions = append(k.Extensions, &polynomial.Extension{Var: "s", Type: polynomial.ExtensionAlgebraic, MinimalPoly: minimal, Deriv: dP})
			if got := mixedExpFieldName(mixedAlgebraicGeneratorsFirst(k)); got != tc.want {
				t.Errorf("got %s, want %s", got, tc.want)
			}
			if got := mixedExpFieldName(k); got != "Q(x)(u)(s)" {
				t.Errorf("the argument changed to %s", got)
			}
		})
	}
}

// coprime must prove most coprime pairs coprime, and never a pair with a common factor, including one that
// only s² = x²+1 shows: (u+s)(u−s) = u² − x² − 1.
func TestMixedTowerLevelCoprime(t *testing.T) {
	x, s, u, one := sfVar("x"), sfVar("s"), sfVar("u"), polynomial.NewRationalOne()
	_, field := adjoinedTower(t, x.Mul(x).Add(one), map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, s.Add(u.Mul(u)))
	l := (&mixedAlgebraicBase{x: "x", lower: field.Extensions[:1], field: field.GetSubField().GetSubField(), degree: 2}).level()
	if l == nil || l.at == nil {
		t.Fatalf("no homomorphism from Q(x)(s): %+v", l)
	}
	for _, tc := range []struct {
		name string
		a, b *polynomial.RationalFunc
		want bool
	}{
		{"distinct linear factors", u.Add(s), u.Sub(s), true},
		{"coefficients with denominators", u.Div(s).Add(x), u.Mul(u).Add(one.Div(x)), true},
		{"common factor", u.Add(s).Mul(u.Add(x)), u.Add(s).Mul(u.Sub(x)), false},
		{"common factor modulo the relation", u.Mul(u).Sub(x.Mul(x)).Sub(one), u.Add(s), false},
		{"zero", polynomial.NewRationalZero(), u, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			a, errA := l.K.polyFromRF(tc.a, "u")
			b, errB := l.K.polyFromRF(tc.b, "u")
			if errA != nil || errB != nil {
				t.Fatal(errA, errB)
			}
			if got := l.coprime(a, b); got != tc.want {
				t.Errorf("coprime = %v, want %v", got, tc.want)
			}
			if exact := mxDeg(l.K.gcd(a, b)) == 0; exact != tc.want {
				t.Errorf("Euclid says coprime = %v, want %v", exact, tc.want)
			}
		})
	}
}

// Shapes outside the grid of TestMixedTowerLevelSolve, over k0(u) with k0 = Q(x)(s), s² = x²+1.
func TestMixedTowerLevelSolveSpecialShapes(t *testing.T) {
	x, s, u, one := sfVar("x"), sfVar("s"), sfVar("u"), polynomial.NewRationalOne()
	base := func(kind polynomial.ExtensionType, du *polynomial.RationalFunc) *mixedAlgebraicBase {
		field := polynomial.NewDifferentialField("x")
		if err := field.AddAlgebraicExtension(sfQuadraticExtension(x.Mul(x).Add(one), "x", "s").MinimalPoly, "s"); err != nil {
			t.Fatal(err)
		}
		lower := slices.Clone(field.Extensions)
		field.Extensions = append(field.Extensions, &polynomial.Extension{Var: "u", Type: kind, Operand: x, Deriv: du})
		field.DerivOp.VarDeriv["u"] = du
		return &mixedAlgebraicBase{x: "x", lower: lower, field: field, degree: 2}
	}
	logarithm, exponential := base(polynomial.ExtensionLog, one.Div(x)), base(polynomial.ExtensionExp, u)
	noImage := logarithm.level()
	noImage.at = nil // no homomorphism to F_p: every gcd by Euclid's algorithm
	exhausted := logarithm.level()
	exhausted.K.work = mxFieldWorkLimit
	h := s.Add(u.Mul(u))
	for _, tc := range []struct {
		name  string
		level *mixedTowerLevel
		b     *mixedAlgebraicBase
		F     *polynomial.RationalFunc
		y     *polynomial.RationalFunc
		want  bool
	}{
		{"F with a simple pole at the special place", exponential.level(), exponential, h.Add(one.Div(u)), s.Div(u.Add(s)), true},
		{"F with a double pole at the special place", exponential.level(), exponential, h.Add(one.Div(u.Mul(u))), s.Add(u), true},
		{"without a homomorphism", noImage, logarithm, h, one.Div(u.Add(s)), true},
		{"F = 0, no constant leading coefficient", logarithm.level(), logarithm, polynomial.NewRationalZero(), s.Mul(u).Mul(u), true},
		// A primitive can need one degree more than its derivative.
		{"F = 0, the logarithm itself", logarithm.level(), logarithm, polynomial.NewRationalZero(), u, true},
		{"residue nine", logarithm.level(), logarithm,
			h.Add(logarithm.field.DerivOp.DerivRationalFunc(u.Add(s)).Div(u.Add(s)).Mul(polynomial.NewRationalFuncFromInt(9))),
			one.Div(powRationalFunc(u.Add(s), 9)), true},
		{"work limit", exhausted, logarithm, h, s.Mul(u), false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := tc.level.solve(tc.F, tc.b.operator(tc.F, tc.y))
			if ok != tc.want {
				t.Fatalf("got %v, %v, want ok = %v", got, ok, tc.want)
			}
			if ok && !mixedVanishesInField(got.Sub(tc.y), tc.b.field) {
				t.Errorf("got %v, want %v", got, tc.y)
			}
		})
	}
	// Also check the caller path through the coefficient solver.
	if got, ok := logarithm.solve(polynomial.NewRationalZero(), one.Div(x)); !ok || !mixedVanishesInField(got.Sub(u), logarithm.field) {
		t.Errorf("γ' = 1/x: got %v, %v, want log(x)", got, ok)
	}
}

// Chapter 6, pp.190,198,200,211–213. Build the forcing from a known
// solution. In a resonant equation two answers may differ by a
// homogeneous solution, so compare their images under D + F.
func TestMixedTowerCancellation(t *testing.T) {
	x, s, u, one := sfVar("x"), sfVar("s"), sfVar("u"), polynomial.NewRationalOne()
	P := x.Mul(x).Add(one)
	for _, exp := range []bool{false, true} {
		k := polynomial.NewDifferentialField("x")
		if err := k.AddAlgebraicExtension(sfQuadraticExtension(P, "x", "s").MinimalPoly, "s"); err != nil {
			t.Fatal(err)
		}
		b := &mixedAlgebraicBase{x: "x", lower: slices.Clone(k.Extensions), degree: 2, field: k}
		D := k.DerivOp.DerivRationalFunc
		kind, arg, du := polynomial.ExtensionLog, x, one.Div(x)
		if exp {
			kind, arg, du = polynomial.ExtensionExp, s, D(s).Mul(u)
		}
		k.Extensions = append(k.Extensions, &polynomial.Extension{Var: "u", Type: kind, Operand: arg, Deriv: du})
		k.DerivOp.VarDeriv["u"] = du
		check := func(name string, F, y *polynomial.RationalFunc) {
			t.Run(name, func(t *testing.T) {
				g := b.operator(F, y)
				got, ok := b.level().solve(F, g)
				if !ok || !mixedVanishesInField(b.operator(F, got).Sub(g), k) {
					t.Fatalf("Dq + (%v)q = %v: got %v, ok=%v, known solution %v", F, g, got, ok, y)
				}
			})
		}
		dlog := D(s).Div(s)
		if !exp {
			check("radical times logarithm", x.Neg().Div(P), s.Mul(u))
			check("polynomial primitive", polynomial.NewRationalZero(), powRationalFunc(u, 4).Add(s.Mul(u)))
			check("integrating factor", dlog, powRationalFunc(u, 3).Div(s))
			for _, m := range []int{3, 6} {
				// The terms of degree m cancel. The next coefficient
				// determines m only modulo the derivative Ds.
				a := mxRatConst(int64(m)).Mul(du).Add(D(s)).Neg().Div(u)
				q := powRationalFunc(u, m-1).Mul(u.Add(s))
				check("primitive degree difference one", a, q)
				check("primitive equal degrees", a.Sub(dlog), s.Mul(q))
			}
			continue
		}
		// eta = x/s has zero trace. The shift must be found on the
		// sheets even though its rational trace contains no information.
		for _, m := range []int{2, 5} {
			e := powRationalFunc(u, m)
			shift := mxRatConst(int64(m)).Mul(D(s))
			check("special denominator", shift.Sub(dlog).Add(u), s.Div(e))
			check("degree at infinity", shift.Neg().Sub(dlog).Add(one.Div(u)), s.Mul(e))
			check("Laurent integrating factor", shift.Neg().Sub(dlog), s.Mul(e).Mul(x))
		}
	}
}

func TestMixedTowerResidueResultant(t *testing.T) {
	x, s, u, one := sfVar("x"), sfVar("s"), sfVar("u"), polynomial.NewRationalOne()
	_, field := adjoinedTower(t, x.Mul(x).Add(one), map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, s.Add(u.Mul(u)))
	b := &mixedAlgebraicBase{x: "x", lower: field.Extensions[:1], field: field.GetSubField().GetSubField(), degree: 2}
	l := b.level()
	D := b.field.DerivOp.DerivRationalFunc
	p, q, r := u.Add(s), u.Sub(s), u.Add(x)
	logD := func(v *polynomial.RationalFunc) *polynomial.RationalFunc { return D(v).Div(v) }
	for _, tc := range []struct {
		name string
		F, w *polynomial.RationalFunc
	}{
		{"distinct large roots", logD(p).Mul(mxRatConst(11)).Add(logD(q).Mul(mxRatConst(13))), powRationalFunc(p, 11).Mul(powRationalFunc(q, 13))},
		{"repeated root", logD(p.Mul(q)).Mul(mxRatConst(17)), powRationalFunc(p.Mul(q), 17)},
		{"moving and fractional", logD(p).Mul(s).Add(logD(q).Div(mxRatConst(2))).Add(logD(r).Mul(mxRatConst(19))), powRationalFunc(r, 19)},
		{"negative and multiple pole", logD(p).Mul(mxRatConst(-12)).Add(D(one.Div(q))), one},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f, err := l.fraction(tc.F)
			if err != nil {
				t.Fatal(err)
			}
			got := mxToRF(l.weakNormalizer(f), l.t)
			if !mixedVanishesInField(got.Sub(tc.w), b.field) {
				t.Fatalf("got %v, want %v", got, tc.w)
			}
		})
	}
}

// A normal pole in a lower logarithm and a lower exponential's
// special place both contribute to the integrating factor.
func TestMixedTowerRecursiveCancellation(t *testing.T) {
	x, s, u, v, w, one := sfVar("x"), sfVar("s"), sfVar("u"), sfVar("v"), sfVar("w"), polynomial.NewRationalOne()
	_, tower := adjoinedTower(t, x.Mul(x).Add(one), map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, s.Add(u.Mul(u)))
	k := tower.GetSubField().GetSubField()
	b := &mixedAlgebraicBase{x: "x", lower: k.Extensions[:1], field: k, degree: 2}
	D := k.DerivOp.DerivRationalFunc
	adjoin := func(tvar string, kind polynomial.ExtensionType, arg *polynomial.RationalFunc) {
		d := D(arg).Div(arg)
		if kind == polynomial.ExtensionExp {
			d = D(arg).Mul(sfVar(tvar))
		}
		k.Extensions = append(k.Extensions, &polynomial.Extension{Var: tvar, Type: kind, Operand: arg, Deriv: d})
		k.DerivOp.VarDeriv[tvar] = d
	}
	check := func(z, y *polynomial.RationalFunc) {
		t.Helper()
		F := D(z).Div(z).Neg()
		g := b.operator(F, y)
		got, ok := b.level().solve(F, g)
		if !ok || !mixedVanishesInField(b.operator(F, got).Sub(g), k) {
			t.Fatalf("known solution %v for F=%v, got %v, ok=%v", y, F, got, ok)
		}
	}
	adjoin("v", polynomial.ExtensionLog, u)
	z := s.Mul(u)
	check(z, z.Mul(v))
	k = k.GetSubField()
	D = k.DerivOp.DerivRationalFunc
	b.field = k
	adjoin("v", polynomial.ExtensionExp, x)
	adjoin("w", polynomial.ExtensionExp, s.Add(u.Mul(u)))
	l := b.level()
	z = v.Mul(u.Add(s))
	alpha := D(z).Div(z).Sub(l.eta.Mul(mxRatConst(3)))
	m, factor, ok := l.logShift(alpha)
	if !ok || m != -3 || !mixedVanishesInField(D(factor).Mul(z).Sub(D(z).Mul(factor)), k) {
		t.Fatalf("shift %d, factor %v, ok=%v", m, factor, ok)
	}
	check(z.Mul(w), z.Mul(w).Mul(x))
}

// s² = 1 + log x fixes the order of the generators. The lower
// homogeneous equation for a further primitive must retain 1/s.
func TestMixedTowerDependentRadicalCancellation(t *testing.T) {
	x, u, s, v, one := sfVar("x"), sfVar("u"), sfVar("s"), sfVar("v"), polynomial.NewRationalOne()
	k := polynomial.NewDifferentialField("x")
	adjoin := func(name string, arg *polynomial.RationalFunc) {
		d := k.DerivOp.DerivRationalFunc(arg).Div(arg)
		k.Extensions = append(k.Extensions, &polynomial.Extension{Var: name, Type: polynomial.ExtensionLog, Operand: arg, Deriv: d})
		k.DerivOp.VarDeriv[name] = d
	}
	adjoin("u", x)
	if err := k.AddAlgebraicExtension(sfQuadraticExtension(u.Add(one), "u", "s").MinimalPoly, "s"); err != nil {
		t.Fatal(err)
	}
	adjoin("v", x.Add(one))
	b := &mixedAlgebraicBase{x: "x", lower: k.Extensions[1:2], degree: 2, field: k}
	F := k.DerivOp.DerivRationalFunc(s).Div(s).Neg()
	g := b.operator(F, s.Mul(v))
	got, ok := b.level().solve(F, g)
	if !ok || !mixedVanishesInField(b.operator(F, got).Sub(g), k) {
		t.Fatalf("want a solution such as s v, got %v, ok=%v", got, ok)
	}
}

// At x=±1, Ds/(x²-1) alone would be simple. Differentiating the
// quotient gives higher poles on opposite sheets, invisible to Tr(eta).
func TestMixedTowerFiniteShift(t *testing.T) {
	x, s, one := sfVar("x"), sfVar("s"), polynomial.NewRationalOne()
	P := x.Mul(x).Add(one)
	h := s.Div(x.Mul(x).Sub(one))
	_, tower := adjoinedTower(t, P, nil, nil, h)
	k := tower.GetSubField()
	b := &mixedAlgebraicBase{x: "x", lower: k.Extensions[:1], field: k, degree: 2}
	D := k.DerivOp.DerivRationalFunc
	l := b.level()
	z := s.Add(x)
	dl := D(z).Div(z)
	for _, m := range []int{-7, 0, 12} {
		alpha := l.K.canon(dl.Add(l.eta.Mul(mxRatConst(int64(m)))))
		got, factor, ok := l.logShift(alpha)
		if !ok || got != m || !mixedVanishesInField(D(factor).Sub(dl.Mul(factor)), k) {
			t.Errorf("want shift %d and a multiple of %v, got %d, %v, %v", m, z, got, factor, ok)
		}
	}
	for _, alpha := range (mxPoly{dl.Add(l.eta.Div(mxRatConst(2))), dl.Add(x), dl.Div(mxRatConst(2))}) {
		if m, z, ok := l.logShift(alpha); ok {
			t.Errorf("unexpected witness for %v: m=%d z=%v", alpha, m, z)
		}
	}
}
