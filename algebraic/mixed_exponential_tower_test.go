package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// The derivative of the top exponent has no pole in the last lower
// generator for eta=x^2+log(x), yet it is independent of both lower
// columns. The exponent x+log(x) in the same field is dependent.
func TestMixedExpTowerIndependence(t *testing.T) {
	x, l := sfVar("x"), sfVar("l")
	k := polynomial.NewDifferentialField("x")
	if err := k.AddLogExtension(x, "l"); err != nil {
		t.Fatal(err)
	}
	if err := k.AddExpExtension(x, "s"); err != nil {
		t.Fatal(err)
	}
	eta := x.Mul(x).Add(l)
	if err := k.AddExpExtension(eta, "theta"); err != nil {
		t.Fatal(err)
	}
	ext := &AlgebraicExtension{BaseVar: "theta", ExtVar: "y"}
	if base := mixedExpLowerField(ext, k.DerivOp, k); base == nil || base.GetTopVariable() != "s" {
		t.Fatal("lost independent lower tower")
	}
	top := k.GetTopExtension()
	// Simulate a dependent extension supplied by a caller, with a consistent derivative.
	top.Operand = x.Add(l)
	k.DerivOp.VarDeriv[top.Var] = sfVar(top.Var).Mul(k.DerivOp.DerivRationalFunc(top.Operand))
	if mixedExpLowerField(ext, k.DerivOp, k) != nil || mixedExponentialMonomial(ext, k.DerivOp, k) {
		t.Fatal("admitted exp(x+log(x))=s*x")
	}
}

func TestMixedExpTowerSpecialValues(t *testing.T) {
	x, l, s := sfVar("x"), sfVar("l"), sfVar("s")
	one := polynomial.NewRationalOne()
	k := polynomial.NewDifferentialField("x")
	if err := k.AddLogExtension(x, "l"); err != nil {
		t.Fatal(err)
	}
	if err := k.AddExpExtension(l.Mul(l), "s"); err != nil {
		t.Fatal(err)
	}
	D := k.DerivOp
	dlog := func(r *polynomial.RationalFunc) *polynomial.RationalFunc { return D.DerivRationalFunc(r).Div(r) }
	for _, eta := range []*polynomial.RationalFunc{s.Add(l), one.Div(s), one.Div(l.Add(x)), x.Mul(x)} {
		p := &mixedExpProblem{baseField: k, etaPrime: D.DerivRationalFunc(eta)}
		for _, r := range []*polynomial.RationalFunc{
			dlog(s), dlog(s.Sub(x)), dlog(l.Add(x)), dlog(s.Mul(s).Add(l)), dlog(s.Mul(s).Add(one)), dlog(x.Add(one)),
		} {
			c, status := p.towerLogCoefficient(p.etaPrime.Mul(megConst(-5, 3)).Add(r))
			if status != mixedExpCoefficientDefined || c.Cmp(big.NewRat(-5, 3)) != 0 {
				t.Fatalf("eta=%s, R=-5/3 Deta + %s: c=%v status=%v", eta, r, c, status)
			}
		}
		for _, r := range []*polynomial.RationalFunc{x.Mul(dlog(s.Sub(x))), l.Mul(dlog(l.Add(x))), one.Div(s.Add(one).Mul(s.Add(one)))} {
			if _, status := p.towerLogCoefficient(r); status != mixedExpCoefficientUndefined {
				t.Fatalf("eta=%s, R=%s: expected obstruction, got %v", eta, r, status)
			}
		}
	}
}

func TestMixedExpTowerReduction(t *testing.T) {
	x, s, th := sfVar("x"), sfVar("s"), sfVar("theta")
	one := polynomial.NewRationalOne()
	for _, logarithm := range []bool{true, false} {
		k := polynomial.NewDifferentialField("x")
		var err error
		if logarithm {
			err = k.AddLogExtension(x, "s")
		} else {
			err = k.AddExpExtension(x, "s")
		}
		if err != nil {
			t.Fatal(err)
		}
		if err = k.AddExpExtension(x.Mul(s), "theta"); err != nil {
			t.Fatal(err)
		}
		a := x.Mul(x).Add(th)
		F := polynomial.NewPolyOverFieldMonomial("y", one, 2).Sub(polynomial.NewPolyOverFieldConst(a))
		ext := NewAlgebraicExtension(F, "theta", "y")
		if err = k.AddAlgebraicExtension(F, "y"); err != nil {
			t.Fatal(err)
		}
		D := k.DerivOp
		// Both poles, a lower-field derivative and a nontrivial divisor at zero.
		v := mirElem(ext, s.Mul(s), s.Div(th).Add(s.Mul(th)))
		logNum := x.Mul(D.DerivRationalFunc(x.Mul(s))).Sub(mxRatConst(2))
		f := megDeriv(t, v, D).Add(mirElem(ext, nil, logNum.Div(a)))
		res, ok := mixedExponentialGeneralCase(f, mirBasis(ext), D, k, nil)
		if !ok || !res.IsElementary || !res.VerifiedExactly {
			t.Fatalf("log=%v: missing certified result for %v", logarithm, f)
		}
		megCheckAntiderivative(t, f, res, D)
	}
}

func TestMixedExpTowerCoupledPoles(t *testing.T) {
	x, s, th := sfVar("x"), sfVar("s"), sfVar("theta")
	for _, n := range []int{2, 3} {
		k := polynomial.NewDifferentialField("x")
		if err := k.AddLogExtension(x, "s"); err != nil {
			t.Fatal(err)
		}
		if err := k.AddExpExtension(x.Mul(s), "theta"); err != nil {
			t.Fatal(err)
		}
		// y^n-y=θ gives a non-diagonal connection in the power basis.
		F := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).Sub(polynomial.NewPolyOverFieldVar("y")).Sub(polynomial.NewPolyOverFieldConst(th))
		ext := NewAlgebraicExtension(F, "theta", "y")
		if err := k.AddAlgebraicExtension(F, "y"); err != nil {
			t.Fatal(err)
		}
		v := mirElem(ext, x.Mul(th), th.Add(s.Div(th)))
		f := megDeriv(t, v, k.DerivOp).Add(mirElem(ext, s))
		res, ok := mixedExponentialGeneralCase(f, mirBasis(ext), k.DerivOp, k, nil)
		if !ok || !res.IsElementary || !res.VerifiedExactly {
			t.Fatalf("degree %d: no certified coupled solution", n)
		}
		megCheckAntiderivative(t, f, res, k.DerivOp)
	}
}

func TestMixedExpTowerFibrePowers(t *testing.T) {
	x, l, s := sfVar("x"), sfVar("l"), sfVar("s")
	u := x.Add(l).Div(s)
	for _, tc := range []struct {
		a    *polynomial.RationalFunc
		want int
	}{
		{powRationalFunc(u, 6).Mul(mxRatConst(2)), 6},
		{powRationalFunc(u, 6).Mul(s.Mul(s)), 2},
		{powRationalFunc(u, 6).Mul(l), 1},
	} {
		d, h, c, ok := mrSpecialPower(tc.a, "x", 6)
		if !ok || d != tc.want || d > 1 && !c.Mul(powRationalFunc(h, d)).Sub(tc.a).Simplify().IsZero() {
			t.Fatalf("a=%v: d=%d, h=%v, c=%v, ok=%v", tc.a, d, h, c, ok)
		}
	}
}

// The radicand and integrand involve an independent lower generator
// which does not occur in the exponent. The normal residues at θ=1
// are ±1/sqrt(1+s²); at the special places a non-logarithmic moving
// value also rules out an elementary integral.
func TestMixedExpTowerObstructions(t *testing.T) {
	x, s, th := sfVar("x"), sfVar("s"), sfVar("theta")
	one := polynomial.NewRationalOne()
	k := polynomial.NewDifferentialField("x")
	if err := k.AddLogExtension(x, "s"); err != nil {
		t.Fatal(err)
	}
	if err := k.AddExpExtension(x, "theta"); err != nil {
		t.Fatal(err)
	}
	a := s.Mul(s).Add(th)
	F := polynomial.NewPolyOverFieldMonomial("y", one, 2).Sub(polynomial.NewPolyOverFieldConst(a))
	ext := NewAlgebraicExtension(F, "theta", "y")
	if err := k.AddAlgebraicExtension(F, "y"); err != nil {
		t.Fatal(err)
	}
	D := k.DerivOp
	normal := mirElem(ext, nil, one.Div(th.Sub(one).Mul(a)))
	if _, ok := mixedExponentialIntegrandCriterion(normal, D, k, nil); !ok {
		t.Fatal("missing normal residue proof")
	}
	special := mirElem(ext, nil, s.Mul(s).Div(a))
	r, ok := mixedExponentialGeneralCase(special, mirBasis(ext), D, k, nil)
	if !ok || r.IsElementary || r.Certificate == nil || r.Certificate.MixedExponentialCase == nil || r.Certificate.MixedExponentialCase.Step != "special residue" {
		t.Fatalf("missing special residue obstruction: %+v", r)
	}
}

// Exercise the full reduction on two successive lower monomials.
// The leading coefficient at infinity involves both, so reading the
// sheets as a factorization over Q(x) would miss the logarithm.
func TestMixedExpTowerTwoLowerGenerators(t *testing.T) {
	x, l, s, th := sfVar("x"), sfVar("l"), sfVar("s"), sfVar("theta")
	k := polynomial.NewDifferentialField("x")
	if err := k.AddLogExtension(x, "l"); err != nil {
		t.Fatal(err)
	}
	if err := k.AddExpExtension(l.Mul(l), "s"); err != nil {
		t.Fatal(err)
	}
	if err := k.AddExpExtension(s, "theta"); err != nil {
		t.Fatal(err)
	}
	b := l.Mul(s)
	h := th.Add(polynomial.NewRationalOne())
	a := b.Mul(b).Mul(h).Mul(h).Add(h)
	F := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).Sub(polynomial.NewPolyOverFieldConst(a))
	ext := NewAlgebraicExtension(F, "theta", "y")
	if err := k.AddAlgebraicExtension(F, "y"); err != nil {
		t.Fatal(err)
	}
	D := k.DerivOp
	// D log((y-bh)/(y+bh))=(-b Dh-2h Db)/y.
	num := b.Mul(D.DerivRationalFunc(h)).Neg().Sub(h.Mul(D.DerivRationalFunc(b)).Mul(mxRatConst(2)))
	f := mirElem(ext, nil, num.Div(a))
	res, ok := mixedExponentialGeneralCase(f, mirBasis(ext), D, k, nil)
	if !ok || !res.IsElementary || !res.VerifiedExactly {
		t.Fatal("two lower generators: missing certified logarithm")
	}
	megCheckAntiderivative(t, f, res, D)
}

// A generator below θ that neither the curve nor the integrand uses must not
// stop the driver when η is rational: Q(x)(θ) is certified on its own. The
// tower certificate rejects tan and generators with a parameter. A coefficient
// that does involve such a generator stays out of scope.
func TestMixedExpTowerUnusedLowerGenerator(t *testing.T) {
	x, s, th := sfVar("x"), sfVar("s"), sfVar("theta")
	for _, tc := range []struct {
		name string
		add  func(k *polynomial.DifferentialField) error
	}{
		{"tan(x)", func(k *polynomial.DifferentialField) error { _, _, err := k.AddTanExtension(x, "s"); return err }},
		{"exp(a*x)", func(k *polynomial.DifferentialField) error { return k.AddExpExtension(sfVar("a").Mul(x), "s") }},
		{"log(x+a)", func(k *polynomial.DifferentialField) error { return k.AddLogExtension(sfVar("a").Add(x), "s") }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			k := polynomial.NewDifferentialField("x")
			if err := tc.add(k); err != nil {
				t.Fatal(err)
			}
			if err := k.AddExpExtension(x, "theta"); err != nil {
				t.Fatal(err)
			}
			a := x.Mul(x).Add(th)
			F := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).Sub(polynomial.NewPolyOverFieldConst(a))
			ext := NewAlgebraicExtension(F, "theta", "y")
			if err := k.AddAlgebraicExtension(F, "y"); err != nil {
				t.Fatal(err)
			}
			D := k.DerivOp
			// Poles at both special places, D log((y-x)/(y+x)), and a remainder in Q(x).
			f := megDeriv(t, mirElem(ext, nil, x.Div(th).Add(th)), D).
				Add(mirElem(ext, x, x.Sub(mxRatConst(2)).Div(a)))
			res, ok := mixedExponentialGeneralCase(f, mirBasis(ext), D, k, nil)
			if !ok || !res.IsElementary || !res.VerifiedExactly {
				t.Fatal("an unused lower generator stopped the driver over Q(x)")
			}
			megCheckAntiderivative(t, f, res, D)
			if p, _ := newMixedExpProblem(mirElem(ext, nil, s.Div(a)), D, k); p != nil {
				t.Fatal("admitted a coefficient outside the certified field Q(x)")
			}
		})
	}
}
