package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the residues at the infinite places in the logarithmic mixed case
// (mixed_infinite_residues.go; Bronstein 1990, Def 2.10, Props 2.11-2.12). The towers are built by
// hand like split_fibre_log_part_test.go: k = Q(x) (or Q(x)(t1)), θ a logarithm over k, y^n = A(θ).
// The oracles are the paper's worked example (p.147), hand-expanded Puiseux coefficients, and the
// family τ_p(u'/u) = ν_p(u) (Proposition 2.11 with the single log term u, v = 0), whose orders at
// infinity are read off the leading terms y ~ ρ·θ^(d/n).

// mirRadical returns y^n − A over the base t1.
func mirRadical(A *polynomial.RationalFunc, n int) *AlgebraicExtension {
	F := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
		Sub(polynomial.NewPolyOverFieldConst(A))
	return NewAlgebraicExtension(F, "t1", "y")
}

// mirBasis is the power basis 1, y, …, y^(n−1).
func mirBasis(ext *AlgebraicExtension) *IntegralBasis {
	n := ext.MinimalPoly.Degree()
	els := make([]*AlgebraicFunction, n)
	for i := 0; i < n; i++ {
		els[i] = NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), i), ext)
	}
	return &IntegralBasis{Elements: els, Extension: ext, Degree: n}
}

// mirElem returns Σ_j c[j]·y^j.
func mirElem(ext *AlgebraicExtension, c ...*polynomial.RationalFunc) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldZero()
	for j, cj := range c {
		if cj == nil || cj.IsZero() {
			continue
		}
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, cj, j))
	}
	return NewAlgebraicFunction(rep, ext)
}

// mirLogField is Q(x)(t1), t1 = log(x), as a DifferentialField.
func mirLogField(t *testing.T) *polynomial.DifferentialField {
	t.Helper()
	field := polynomial.NewDifferentialField("x")
	if err := field.AddLogExtension(sfVar("x"), "t1"); err != nil {
		t.Fatalf("AddLogExtension: %v", err)
	}
	return field
}

func mirEqual(a, b *polynomial.RationalFunc) bool {
	return a.Sub(b).Simplify().IsZero()
}

// mirPlaceByRho returns the degree-1 place whose residue ρ = s·ω equals rho.
func mirPlaceByRho(t *testing.T, res *MixedInfiniteResidueResult, rho *polynomial.RationalFunc) MixedInfinitePlace {
	t.Helper()
	for _, p := range res.Places {
		if p.Grouped || p.Degree != 1 || len(p.OmegaMinPoly) != 2 {
			continue
		}
		omega := new(big.Rat).Neg(p.OmegaMinPoly[0])
		if mirEqual(p.RhoScale.Mul(polynomial.NewRationalConst(omega)), rho) {
			return p
		}
	}
	t.Fatalf("no degree-1 place with rho = %s among %d places", rho, len(res.Places))
	return MixedInfinitePlace{}
}

func mirMustTauConst(t *testing.T, p MixedInfinitePlace) *polynomial.RationalFunc {
	t.Helper()
	if p.Status != InfiniteResidueDefined {
		t.Fatalf("place status %s, want defined (reason %q)", p.Status, p.Reason)
	}
	tau, ok := p.TauInConstants()
	if !ok {
		t.Fatalf("tau %v is not in the constants of k", p.Tau)
	}
	return tau
}

// mirPaperExample is Bronstein 1990, p.147: y² = θ + x, θ = log x and
// f = (((3x+1)θ − x³ + x²)·y − (2x²−x−1)θ − 2x³ + x² + x) / (xθ² − (x³−2x²)θ − x⁴ + x³).
func mirPaperExample() (*AlgebraicFunction, *AlgebraicExtension) {
	x, th := sfVar("x"), sfVar("t1")
	c := sfConst
	x2, x3, x4 := x.Mul(x), x.Mul(x).Mul(x), x.Mul(x).Mul(x).Mul(x)
	num1 := c(3, 1).Mul(x).Add(c(1, 1)).Mul(th).Sub(x3).Add(x2)
	num0 := c(2, 1).Mul(x2).Sub(x).Sub(c(1, 1)).Mul(th).Neg().Sub(c(2, 1).Mul(x3)).Add(x2).Add(x)
	den := x.Mul(th).Mul(th).Sub(x3.Sub(c(2, 1).Mul(x2)).Mul(th)).Sub(x4).Add(x3)
	ext := mirRadical(th.Add(x), 2)
	return mirElem(ext, num0.Div(den), num1.Div(den)), ext
}

func TestMixedInfiniteResiduesPaperExample(t *testing.T) {
	f, ext := mirPaperExample()
	x := sfVar("x")
	wantA := sfConst(-2, 1).Mul(x).Add(sfConst(1, 1)).Add(sfConst(1, 1).Div(x)) // −2x + 1 + 1/x
	for _, tc := range []struct {
		name  string
		D     *polynomial.DiffOperator
		field *polynomial.DifferentialField
	}{
		{"no field", logOverQx(), nil},
		{"field tower", nil, mirLogField(t)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			D := tc.D
			if tc.field != nil {
				D = tc.field.DerivOp
			}
			res := MixedInfiniteResidues(f, mirBasis(ext), D, tc.field)
			if res.Reason != "" {
				t.Fatalf("declined: %s", res.Reason)
			}
			if res.N != 2 || res.ThetaDegree != 1 || res.G != 1 || res.Ramification != 2 || len(res.Places) != 1 {
				t.Fatalf("n=%d d=%d g=%d r=%d places=%d, want 2 1 1 2 and one place", res.N, res.ThetaDegree, res.G, res.Ramification, len(res.Places))
			}
			p := res.Places[0]
			if p.Degree != 1 || p.Ramification != 2 || p.Grouped {
				t.Fatalf("place degree %d ramification %d grouped %v, want 1, 2, false", p.Degree, p.Ramification, p.Grouped)
			}
			if len(p.PuiseuxA) != 1 || !mirEqual(p.PuiseuxA[0], wantA) {
				t.Fatalf("a = %v, want −2x + 1 + 1/x", p.PuiseuxA)
			}
			if tau := mirMustTauConst(t, p); !mirEqual(tau, sfConst(-2, 1)) {
				t.Fatalf("tau_p∞(f) = %s, want −2", tau)
			}
			// Prop 2.12 with the paper's finite residues: τ = 0 above θ + x, τ = 0 and 2 above
			// θ − x² + x (all of degree 1), and −2 at p∞.
			finite := []MixedFiniteResidue{{sfConst(0, 1), 1}, {sfConst(0, 1), 1}, {sfConst(2, 1), 1}}
			chk := CheckMixedResidueSum(finite, true, res)
			if !chk.Decided || !chk.Zero || chk.ProvesNonElementary {
				t.Fatalf("residue sum: %+v, want a decided zero", chk)
			}
		})
	}
}

// TestMixedInfiniteResiduesHandCases pins hand-expanded Puiseux coefficients at θ = ∞.
func TestMixedInfiniteResiduesHandCases(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	x2 := x.Mul(x)

	t.Run("half-integer powers only: (1-2θ)/(θ·y), y^2 = θ + x^2", func(t *testing.T) {
		ext := mirRadical(th.Add(x2), 2)
		f := mirElem(ext, nil, one.Sub(sfConst(2, 1).Mul(th)).Div(th.Mul(th.Add(x2))))
		res := MixedInfiniteResidues(f, mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 1 || res.Places[0].Ramification != 2 {
			t.Fatalf("res = %+v", res)
		}
		if !res.Places[0].PuiseuxA[0].IsZero() {
			t.Fatalf("a = %s, want 0", res.Places[0].PuiseuxA[0])
		}
		if tau := mirMustTauConst(t, res.Places[0]); !tau.IsZero() {
			t.Fatalf("tau = %s, want 0", tau)
		}
	})

	t.Run("θ/y, y^2 = θ + x^2", func(t *testing.T) {
		ext := mirRadical(th.Add(x2), 2)
		f := mirElem(ext, nil, th.Div(th.Add(x2)))
		res := MixedInfiniteResidues(f, mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 1 {
			t.Fatalf("res = %+v", res)
		}
		if tau := mirMustTauConst(t, res.Places[0]); !tau.IsZero() {
			t.Fatalf("tau = %s, want 0", tau)
		}
	})

	t.Run("unramified: y/(xθ^2), y^2 = θ^2 + x", func(t *testing.T) {
		// d = 2, g = 2, r = 1: two places y ~ ±θ. α_1 = [T^2](T^2/x · P^(1/2)) = 1/x, so a = ±1/x.
		ext := mirRadical(th.Mul(th).Add(x), 2)
		f := mirElem(ext, nil, one.Div(x.Mul(th).Mul(th)))
		res := MixedInfiniteResidues(f, mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || res.G != 2 || res.Ramification != 1 || len(res.Places) != 2 {
			t.Fatalf("res = %+v", res)
		}
		plus, minus := mirPlaceByRho(t, res, one), mirPlaceByRho(t, res, one.Neg())
		if !mirEqual(plus.PuiseuxA[0], one.Div(x)) || !mirEqual(minus.PuiseuxA[0], one.Div(x).Neg()) {
			t.Fatalf("a = %v / %v, want 1/x and −1/x", plus.PuiseuxA, minus.PuiseuxA)
		}
		if tp, tm := mirMustTauConst(t, plus), mirMustTauConst(t, minus); !mirEqual(tp, sfConst(-1, 1)) || !mirEqual(tm, one) {
			t.Fatalf("tau = %s / %s, want −1 and 1", tp, tm)
		}
	})

	t.Run("unramified: 1/(xθ) + y/(xθ^2), y^2 = θ^2 + x", func(t *testing.T) {
		ext := mirRadical(th.Mul(th).Add(x), 2)
		f := mirElem(ext, one.Div(x.Mul(th)), one.Div(x.Mul(th).Mul(th)))
		res := MixedInfiniteResidues(f, mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 2 {
			t.Fatalf("res = %+v", res)
		}
		if tp := mirMustTauConst(t, mirPlaceByRho(t, res, one)); !mirEqual(tp, sfConst(-2, 1)) {
			t.Fatalf("tau(+) = %s, want −2", tp)
		}
		if tm := mirMustTauConst(t, mirPlaceByRho(t, res, one.Neg())); !tm.IsZero() {
			t.Fatalf("tau(−) = %s, want 0", tm)
		}
	})

	t.Run("cube root: 1/(xθ) and y^2/(xθ), y^3 = θ + x", func(t *testing.T) {
		ext := mirRadical(th.Add(x), 3)
		res := MixedInfiniteResidues(mirElem(ext, one.Div(x.Mul(th))), mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || res.G != 1 || res.Ramification != 3 || len(res.Places) != 1 {
			t.Fatalf("res = %+v", res)
		}
		if tau := mirMustTauConst(t, res.Places[0]); !mirEqual(tau, sfConst(-3, 1)) {
			t.Fatalf("tau = %s, want −3", tau)
		}
		res = MixedInfiniteResidues(mirElem(ext, nil, nil, one.Div(x.Mul(th))), mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 1 {
			t.Fatalf("res = %+v", res)
		}
		if tau := mirMustTauConst(t, res.Places[0]); !tau.IsZero() {
			t.Fatalf("tau = %s, want 0", tau)
		}
	})

	t.Run("one place of degree 2: y^2 = x − θ^2", func(t *testing.T) {
		// c = −1, g = 2: W^2 + 1 is irreducible, one place with residue field k(i).
		ext := mirRadical(x.Sub(th.Mul(th)), 2)
		res := MixedInfiniteResidues(mirElem(ext, one.Div(x.Mul(th))), mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 1 || res.Places[0].Degree != 2 {
			t.Fatalf("res = %+v", res)
		}
		p := res.Places[0]
		if tau := mirMustTauConst(t, p); !mirEqual(tau, sfConst(-1, 1)) {
			t.Fatalf("tau = %s, want −1", tau)
		}
		if s, ok := p.ResidueSumContribution(); !ok || !mirEqual(s, sfConst(-2, 1)) {
			t.Fatalf("contribution %v, want −2 (two conjugate places)", s)
		}
		// y/(xθ^2): a = (1/x)·ω, so τ = −ω, an algebraic constant whose trace is 0.
		res = MixedInfiniteResidues(mirElem(ext, nil, one.Div(x.Mul(th).Mul(th))), mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 1 {
			t.Fatalf("res = %+v", res)
		}
		p = res.Places[0]
		if p.Status != InfiniteResidueDefined || len(p.Tau) != 2 || !p.Tau[0].IsZero() || !mirEqual(p.Tau[1], sfConst(-1, 1)) {
			t.Fatalf("tau = %v (status %s, %q), want 0 + (−1)·ω", p.Tau, p.Status, p.Reason)
		}
		if _, ok := p.TauInConstants(); ok {
			t.Fatalf("tau = −ω reported as a constant of k")
		}
		if s, ok := p.ResidueSumContribution(); !ok || !s.IsZero() {
			t.Fatalf("contribution %v, want Tr(−ω) = 0", s)
		}
	})

	t.Run("nonconstant residue scale: y/(x^2θ^2), y^2 = x^2θ^2 + 1", func(t *testing.T) {
		// c = x² = 1·x²: places ρ = ±x, a = α_1·ρ = ±1/x.
		ext := mirRadical(x2.Mul(th).Mul(th).Add(one), 2)
		res := MixedInfiniteResidues(mirElem(ext, nil, one.Div(x2.Mul(th).Mul(th))), mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 2 {
			t.Fatalf("res = %+v", res)
		}
		if tp := mirMustTauConst(t, mirPlaceByRho(t, res, x)); !mirEqual(tp, sfConst(-1, 1)) {
			t.Fatalf("tau(ρ = x) = %s, want −1", tp)
		}
		if tm := mirMustTauConst(t, mirPlaceByRho(t, res, x.Neg())); !mirEqual(tm, one) {
			t.Fatalf("tau(ρ = −x) = %s, want 1", tm)
		}
	})

	t.Run("grouped places: 1/(xθ), y^2 = xθ^2 + 1", func(t *testing.T) {
		// c = x is not a rational multiple of a square: the split is not computed, but a = 1/x at
		// every place over θ = ∞.
		ext := mirRadical(x.Mul(th).Mul(th).Add(one), 2)
		res := MixedInfiniteResidues(mirElem(ext, one.Div(x.Mul(th))), mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 1 || !res.Places[0].Grouped || res.Places[0].Degree != 2 {
			t.Fatalf("res = %+v", res)
		}
		if tau := mirMustTauConst(t, res.Places[0]); !mirEqual(tau, sfConst(-1, 1)) {
			t.Fatalf("tau = %s, want −1", tau)
		}
		if s, ok := res.Places[0].ResidueSumContribution(); !ok || !mirEqual(s, sfConst(-2, 1)) {
			t.Fatalf("contribution %v, want −2", s)
		}
	})
}

// TestMixedInfiniteResiduesLogDerivativeFamily checks τ_p(u'/u) = ν_p(u) (Prop 2.11 with one log
// term) for u read off the leading terms at θ = ∞.
func TestMixedInfiniteResiduesLogDerivativeFamily(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	x2 := x.Mul(x)
	type want struct {
		rho *polynomial.RationalFunc // nil: the only place (or the Grouped entry)
		nu  int64
	}
	cases := []struct {
		name string
		A    *polynomial.RationalFunc
		n    int
		u    func(ext *AlgebraicExtension) *AlgebraicFunction
		want []want
	}{
		{"y, y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, one) }, []want{{nil, -1}}},
		{"y + x, y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, x, one) }, []want{{nil, -1}}},
		{"θ, y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th) }, []want{{nil, -2}}},
		{"θ·y, y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, th) }, []want{{nil, -3}}},
		{"y − θ, y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th.Neg(), one) }, []want{{nil, -2}}},
		{"y − θ, y^2 = θ^2 + x", th.Mul(th).Add(x), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th.Neg(), one) }, []want{{one, 1}, {one.Neg(), -1}}},
		{"y + θ, y^2 = θ^2 + x", th.Mul(th).Add(x), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th, one) }, []want{{one, -1}, {one.Neg(), 1}}},
		{"y, y^2 = θ^2 + x", th.Mul(th).Add(x), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, one) }, []want{{one, -1}, {one.Neg(), -1}}},
		{"y, y^3 = θ + x", th.Add(x), 3, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, one) }, []want{{nil, -1}}},
		{"θ, y^3 = θ + x", th.Add(x), 3, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th) }, []want{{nil, -3}}},
		{"y + 1, y^3 = θ + x", th.Add(x), 3, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, one, one) }, []want{{nil, -1}}},
		{"y^2 + θ, y^3 = θ + x", th.Add(x), 3, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th, nil, one) }, []want{{nil, -3}}},
		{"y − xθ, y^2 = x^2θ^2 + 1", x2.Mul(th).Mul(th).Add(one), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, x.Mul(th).Neg(), one) }, []want{{x, 1}, {x.Neg(), -1}}},
		{"θ, y^2 = xθ^2 + 1 (grouped)", x.Mul(th).Mul(th).Add(one), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th) }, []want{{nil, -1}}},
		{"y, y^2 = xθ^2 + 1 (grouped)", x.Mul(th).Mul(th).Add(one), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, one) }, []want{{nil, -1}}},
		{"y, y^2 = x − θ^2 (degree 2)", x.Sub(th.Mul(th)), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, one) }, []want{{nil, -1}}},
		{"θ, y^2 = x − θ^2 (degree 2)", x.Sub(th.Mul(th)), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th) }, []want{{nil, -1}}},
		// ρ = ±2 (W^2 − 4 splits over Q).
		{"y − 2θ, y^2 = 4θ^2 + x", sfConst(4, 1).Mul(th).Mul(th).Add(x), 2, func(e *AlgebraicExtension) *AlgebraicFunction {
			return mirElem(e, sfConst(-2, 1).Mul(th), one)
		}, []want{{sfConst(2, 1), 1}, {sfConst(-2, 1), -1}}},
		// A rational in θ with d = −1: y ~ θ^(-1/2), so ν_p∞(y) = +1.
		{"y, y^2 = (θ + x)/θ^2", th.Add(x).Div(th.Mul(th)), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, one) }, []want{{nil, 1}}},
		{"θ·y, y^2 = (θ + x)/θ^2", th.Add(x).Div(th.Mul(th)), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, th) }, []want{{nil, -1}}},
	}
	D := logOverQx()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := mirRadical(tc.A, tc.n)
			u := tc.u(ext)
			du, err := u.Deriv(D)
			if err != nil {
				t.Fatalf("u': %v", err)
			}
			inv, err := u.Inv()
			if err != nil {
				t.Fatalf("1/u: %v", err)
			}
			res := MixedInfiniteResidues(du.Mul(inv), mirBasis(ext), D, nil)
			if res.Reason != "" {
				t.Fatalf("declined: %s", res.Reason)
			}
			for _, w := range tc.want {
				var p MixedInfinitePlace
				if w.rho == nil {
					if len(res.Places) != 1 {
						t.Fatalf("%d places, want one", len(res.Places))
					}
					p = res.Places[0]
				} else {
					p = mirPlaceByRho(t, res, w.rho)
				}
				if tau := mirMustTauConst(t, p); !mirEqual(tau, sfConst(w.nu, 1)) {
					t.Fatalf("tau at rho = %v is %s, want ν_p(u) = %d", w.rho, tau, w.nu)
				}
			}
		})
	}
}

// TestMixedInfiniteResiduesUndefined builds integrands whose θ^(-1)-coefficient a has no
// antiderivative of the form v + c·log(x) in k: limited integration over k proves it, so τ_p is
// PROVED undefined and f has no elementary integral (Prop 2.11).
func TestMixedInfiniteResiduesUndefined(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	x2 := x.Mul(x)
	xp1 := x.Add(one)
	cases := []struct {
		name string
		A    *polynomial.RationalFunc
		n    int
		f    func(ext *AlgebraicExtension) *AlgebraicFunction
	}{
		// a = 1/(x+1): a pole at x = −1 that no v' + c/x matches (∫ dx/((x+1)·log x) is li-type).
		{"1/((x+1)θ), y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, one.Div(xp1.Mul(th))) }},
		// a = 1/(x^2+1): residues ±i/2.
		{"1/((x^2+1)θ), y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction {
			return mirElem(e, one.Div(x2.Add(one).Mul(th)))
		}},
		// The y-part contributes only half-integer powers and changes nothing.
		{"y/θ + 1/((x+1)θ), y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction {
			return mirElem(e, one.Div(xp1.Mul(th)), one.Div(th))
		}},
		{"1/((x+1)θ), y^3 = θ + x", th.Add(x), 3, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, one.Div(xp1.Mul(th))) }},
		{"1/((x+1)θ), y^2 = θ^2 + x (two places)", th.Mul(th).Add(x), 2, func(e *AlgebraicExtension) *AlgebraicFunction {
			return mirElem(e, one.Div(xp1.Mul(th)))
		}},
		// a = 1/(x(x+1)) = 1/x − 1/(x+1): the log part at 0 is admissible, the pole at −1 is not.
		{"1/(x(x+1)θ), y^2 = θ + x^2", th.Add(x2), 2, func(e *AlgebraicExtension) *AlgebraicFunction {
			return mirElem(e, one.Div(x.Mul(xp1).Mul(th)))
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := mirRadical(tc.A, tc.n)
			res := MixedInfiniteResidues(tc.f(ext), mirBasis(ext), logOverQx(), nil)
			if res.Reason != "" {
				t.Fatalf("declined: %s", res.Reason)
			}
			for _, p := range res.Places {
				if p.Status != InfiniteResidueUndefined {
					t.Fatalf("place status %s (%q), want proved undefined", p.Status, p.Reason)
				}
			}
			proved, why := res.ProvesNonElementary()
			if !proved || !strings.Contains(why, "Proposition 2.11") {
				t.Fatalf("ProvesNonElementary = %v %q", proved, why)
			}
			chk := CheckMixedResidueSum(nil, true, res)
			if !chk.ProvesNonElementary || !chk.Decided {
				t.Fatalf("residue sum check %+v, want a proof through Prop 2.11", chk)
			}
		})
	}
	// Control: 1/(xθ) + x/θ has a = 1/x + x = (x²/2)' + 1·(1/x): defined, τ = −2.
	t.Run("control: defined", func(t *testing.T) {
		ext := mirRadical(th.Add(x2), 2)
		res := MixedInfiniteResidues(mirElem(ext, one.Div(x.Mul(th)).Add(x.Div(th))), mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 1 {
			t.Fatalf("res = %+v", res)
		}
		if tau := mirMustTauConst(t, res.Places[0]); !mirEqual(tau, sfConst(-2, 1)) {
			t.Fatalf("tau = %s, want −2", tau)
		}
	})
}

// TestMixedInfiniteResiduesTwoLogarithmTower runs over k = Q(x)(t1), t1 = log x, θ = t2 = log t1.
func TestMixedInfiniteResiduesTwoLogarithmTower(t *testing.T) {
	x, t1, t2 := sfVar("x"), sfVar("t1"), sfVar("t2")
	one := sfConst(1, 1)
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x":  polynomial.NewRationalOne(),
		"t1": one.Div(x),
		"t2": one.Div(x.Mul(t1)),
	}}
	F := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(t2.Add(x.Mul(x))))
	ext := NewAlgebraicExtension(F, "t2", "y")

	// f = θ'/θ = 1/(x·t1·t2): τ = ν_p∞(θ) = −2.
	res := MixedInfiniteResidues(mirElem(ext, one.Div(x.Mul(t1).Mul(t2))), mirBasis(ext), D, nil)
	if res.Reason != "" || len(res.Places) != 1 {
		t.Fatalf("res = %+v", res)
	}
	if tau := mirMustTauConst(t, res.Places[0]); !mirEqual(tau, sfConst(-2, 1)) {
		t.Fatalf("tau = %s, want −2", tau)
	}

	// f = 1/(t1·t2): a = 1/log(x), whose integral li(x) is not elementary, so a ≠ b' + c/(x·t1)
	// over Q(x)(t1). The Chapter 7 solver over Q(x)(t1) must decide it; a decline would be honest
	// but is pinned here as the current behaviour.
	res = MixedInfiniteResidues(mirElem(ext, one.Div(t1.Mul(t2))), mirBasis(ext), D, nil)
	if res.Reason != "" || len(res.Places) != 1 {
		t.Fatalf("res = %+v", res)
	}
	p := res.Places[0]
	t.Logf("a = 1/t1: status %s, reason %q", p.Status, p.Reason)
	if p.Status == InfiniteResidueDefined {
		t.Fatalf("a = 1/log(x) reported defined with tau %v", p.Tau)
	}
	if p.Status != InfiniteResidueUndefined {
		t.Fatalf("status %s, want proved undefined (li(x) is not elementary)", p.Status)
	}
}

func TestMixedInfiniteResiduesDeclines(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	cases := []struct {
		name  string
		build func() (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator, *polynomial.DifferentialField)
		want  string
	}{
		{
			name: "non-radical minimal polynomial",
			build: func() (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator, *polynomial.DifferentialField) {
				F := polynomial.NewPolyOverFieldMonomial("y", one, 2).
					Add(polynomial.NewPolyOverFieldMonomial("y", th, 1)).
					Add(polynomial.NewPolyOverFieldConst(x))
				ext := NewAlgebraicExtension(F, "t1", "y")
				return mirElem(ext, one.Div(x.Mul(th))), mirBasis(ext), logOverQx(), nil
			},
			want: "not a radical",
		},
		{
			name: "exponential monomial (Dθ = θ)",
			build: func() (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator, *polynomial.DifferentialField) {
				ext := mirRadical(th.Add(x), 2)
				D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"x": one, "t1": th}}
				return mirElem(ext, one.Div(th)), mirBasis(ext), D, nil
			},
			want: "not primitive",
		},
		{
			name: "field says θ is an exponential",
			build: func() (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator, *polynomial.DifferentialField) {
				field := polynomial.NewDifferentialField("x")
				if err := field.AddExpExtension(x, "t1"); err != nil {
					t.Fatalf("AddExpExtension: %v", err)
				}
				ext := mirRadical(th.Add(x), 2)
				// A primitive-looking D with an exp field: the field's kind decides.
				return mirElem(ext, one.Div(th)), mirBasis(ext), logOverQx(), field
			},
			want: "not a logarithm",
		},
		{
			name: "missing input",
			build: func() (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator, *polynomial.DifferentialField) {
				return nil, nil, nil, nil
			},
			want: "missing input",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f, basis, D, field := tc.build()
			res := MixedInfiniteResidues(f, basis, D, field)
			if res.Reason == "" || !strings.Contains(res.Reason, tc.want) || len(res.Places) != 0 {
				t.Fatalf("reason %q places %d, want a decline mentioning %q", res.Reason, len(res.Places), tc.want)
			}
			if proved, _ := res.ProvesNonElementary(); proved {
				t.Fatalf("a decline proved non-elementarity")
			}
			if chk := CheckMixedResidueSum(nil, true, res); chk.Decided || chk.ProvesNonElementary {
				t.Fatalf("residue sum decided on a declined result: %+v", chk)
			}
		})
	}
}

// TestCheckMixedResidueSum exercises Proposition 2.12 on certified data.
func TestCheckMixedResidueSum(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)

	// f = θ'/θ on y^3 = θ + x: the finite place over θ = 0 has degree 3 (y^3 = x is irreducible
	// over Q(x)) and τ = ν(θ) = 1; the infinite place has τ = −3. 3·1 − 3 = 0.
	ext := mirRadical(th.Add(x), 3)
	res := MixedInfiniteResidues(mirElem(ext, one.Div(x.Mul(th))), mirBasis(ext), logOverQx(), nil)
	chk := CheckMixedResidueSum([]MixedFiniteResidue{{one, 3}}, true, res)
	if !chk.Decided || !chk.Zero || chk.ProvesNonElementary {
		t.Fatalf("cube root: %+v, want a decided zero", chk)
	}
	// The same data with the finite degree wrong: a certified nonzero sum is a proof.
	chk = CheckMixedResidueSum([]MixedFiniteResidue{{one, 1}}, true, res)
	if !chk.Decided || chk.Zero || !chk.ProvesNonElementary || !strings.Contains(chk.Reason, "Proposition 2.12") {
		t.Fatalf("nonzero sum: %+v, want a proof", chk)
	}
	// Uncertified finite data decides nothing, even with a nonzero sum.
	chk = CheckMixedResidueSum([]MixedFiniteResidue{{one, 1}}, false, res)
	if chk.Decided || chk.ProvesNonElementary || chk.Zero {
		t.Fatalf("uncertified: %+v, want undecided", chk)
	}
	// Degree-2 place at infinity: y^2 = x − θ^2, f = θ'/θ: finite τ = 1 on the degree-2 place over
	// θ = 0 (y^2 = x irreducible), infinite contribution Tr(−1) = −2.
	ext2 := mirRadical(x.Sub(th.Mul(th)), 2)
	res2 := MixedInfiniteResidues(mirElem(ext2, one.Div(x.Mul(th))), mirBasis(ext2), logOverQx(), nil)
	chk = CheckMixedResidueSum([]MixedFiniteResidue{{one, 2}}, true, res2)
	if !chk.Decided || !chk.Zero {
		t.Fatalf("degree-2 place: %+v, want a decided zero", chk)
	}
	// The moving coefficient ρ/x equals D(2ρ) for ρ²=x. Its
	// contribution now vanishes, so the finite sum survives.
	extD := mirRadical(x.Mul(th).Mul(th).Add(one), 2)
	resD := MixedInfiniteResidues(mirElem(extD, nil, one.Div(x.Mul(th).Mul(th))), mirBasis(extD), logOverQx(), nil)
	if chk = CheckMixedResidueSum([]MixedFiniteResidue{{one, 1}}, true, resD); !chk.Decided || !chk.ProvesNonElementary || !mirEqual(chk.Sum, one) {
		t.Fatalf("moving residue: %+v, want a certified sum of one", chk)
	}
	// Even with a nonzero finite sum, a declined infinite place
	// decides nothing. Exercise the contract independently of which
	// coefficient equations the solver currently supports.
	unknown := &MixedInfiniteResidueResult{N: 2, G: 2, Ramification: 1, ThetaDegree: 2, Places: []MixedInfinitePlace{{Degree: 2, Ramification: 1, Status: InfiniteResidueDeclined}}}
	if chk = CheckMixedResidueSum([]MixedFiniteResidue{{one, 1}}, true, unknown); chk.Decided || chk.ProvesNonElementary {
		t.Fatalf("declined infinity: %+v, want undecided", chk)
	}
}

// ρ² = ±x. The coefficient ρ/x is D(2ρ), whereas ρ/(x+1)
// would require a rational primitive with a simple pole at −1.
func TestMixedInfiniteResiduesMovingField(t *testing.T) {
	one, x, th := sfConst(1, 1), sfVar("x"), sfVar("t1")
	for _, n := range []int{2, 4} {
		ext := mirRadical(powRationalFunc(x, n/2).Mul(powRationalFunc(th, n)).Add(one), n)
		for _, den := range []*polynomial.RationalFunc{x, x.Add(one)} {
			f := mirElem(ext, one.Div(x.Mul(th)), one.Div(den.Mul(th).Mul(th)))
			res := MixedInfiniteResidues(f, mirBasis(ext), logOverQx(), nil)
			if res.Reason != "" || len(res.Places) != n/2 {
				t.Fatalf("n=%d: %+v", n, res)
			}
			for _, place := range res.Places {
				if place.Degree != 2 || place.RhoPower != 2 {
					t.Fatalf("wrong moving place: %+v", place)
				}
				if den == x {
					tau := mirMustTauConst(t, place)
					sum, ok := place.ResidueSumContribution()
					if !mirEqual(tau, one.Neg()) || !ok || !mirEqual(sum, sfConst(-2, 1)) {
						t.Fatalf("τ=%v, sum=%v", tau, sum)
					}
				} else if place.Status != InfiniteResidueUndefined {
					t.Fatalf("expected obstruction: %+v", place)
				}
			}
		}
	}
}

// θ^m/(x(θ−1)) has θ^(-1) coefficient 1/x at arbitrary m.
func TestMixedInfiniteLongExpansion(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	ext := mirRadical(th.Add(x), 2)
	for _, m := range []int{257, 300} {
		f := mirElem(ext, thetaPower("t1", m).Div(x.Mul(th.Sub(sfConst(1, 1)))))
		res := MixedInfiniteResidues(f, mirBasis(ext), logOverQx(), nil)
		if res.Reason != "" || len(res.Places) != 1 || !mirEqual(mirMustTauConst(t, res.Places[0]), sfConst(-2, 1)) {
			t.Fatalf("order %d: %+v", m, res)
		}
	}
}
