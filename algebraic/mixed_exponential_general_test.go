package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// megCurve builds k(θ, y) with k = Q(x), θ = exp(eta) and y^n = radicand(x, θ)
// (Ferratica-p72c5).
func megCurve(t *testing.T, eta, radicand *polynomial.RationalFunc, n int) (*AlgebraicExtension, *polynomial.DifferentialField) {
	t.Helper()
	field := polynomial.NewDifferentialField("x")
	if err := field.AddExpExtension(eta, "theta"); err != nil {
		t.Fatalf("AddExpExtension: %v", err)
	}
	F := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
		Sub(polynomial.NewPolyOverFieldConst(radicand))
	ext := NewAlgebraicExtension(F, "theta", "y")
	if err := field.AddAlgebraicExtension(ext.MinimalPoly, ext.ExtVar); err != nil {
		t.Fatalf("AddAlgebraicExtension: %v", err)
	}
	return ext, field
}

func megConst(a, b int64) *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(a, b))
}

func megDeriv(t *testing.T, g *AlgebraicFunction, D *polynomial.DiffOperator) *AlgebraicFunction {
	t.Helper()
	dg, err := g.Deriv(D)
	if err != nil {
		t.Fatalf("Deriv(%s): %v", g, err)
	}
	return dg
}

func megIsZero(f *AlgebraicFunction) bool {
	return f == nil || f.Rep == nil || f.Rep.IsZero()
}

func megSub(a, b *AlgebraicFunction) *AlgebraicFunction {
	return a.Add(b.Scale(megConst(-1, 1)))
}

// megCheckAntiderivative differentiates the returned answer term by term, independently of the
// driver's own acceptance check: f = (rational part)' + Σ c_i·u_i'/u_i.
func megCheckAntiderivative(t *testing.T, f *AlgebraicFunction, res *IntegrationResult, D *polynomial.DiffOperator) {
	t.Helper()
	rest := f
	if !megIsZero(res.RationalPart) {
		rest = megSub(rest, megDeriv(t, res.RationalPart, D))
	}
	for _, lt := range res.LogTerms {
		if lt.Coeff == nil || lt.Argument == nil {
			t.Fatalf("unexpected non-rational log term %+v", lt)
		}
		inv, err := lt.Argument.Inv()
		if err != nil {
			t.Fatalf("Inv(%s): %v", lt.Argument, err)
		}
		rest = megSub(rest, megDeriv(t, lt.Argument, D).Mul(inv).Scale(lt.Coeff))
	}
	if !megIsZero(rest) {
		t.Fatalf("answer does not differentiate to the integrand; defect %s", rest)
	}
}

// megCase is one curve of megCurves.
type megCase struct {
	ext   *AlgebraicExtension
	field *polynomial.DifferentialField
}

// megCurves returns the curves the tests share, all with θ = exp(x) unless noted:
//
//	"sqrt":   y² = x² + θ      two special places over θ = 0, one ramified place at ∞
//	"cube":   y³ = x + θ       Bronstein 1990 p.158
//	"zero":   y² = θ(θ + x)    θ divides the radicand: one ramified place over θ = 0, two at ∞
//	"gauss":  y² = x² + θ with θ = exp(x²)
//	"g1":     y² = θ³ + xθ + x²   genus 1, ramified at ∞
//	"cusp":   y² = θ³ + x²        ramified at ∞
func megCurves(t *testing.T) map[string]megCase {
	t.Helper()
	x, th := sfVar("x"), sfVar("theta")
	mk := func(eta, a *polynomial.RationalFunc, n int) megCase {
		ext, field := megCurve(t, eta, a, n)
		return megCase{ext, field}
	}
	return map[string]megCase{
		"sqrt":  mk(x, x.Mul(x).Add(th), 2),
		"cube":  mk(x, x.Add(th), 3),
		"zero":  mk(x, th.Mul(th.Add(x)), 2),
		"gauss": mk(x.Mul(x), x.Mul(x).Add(th), 2),
		"g1":    mk(x, th.Mul(th).Mul(th).Add(x.Mul(th)).Add(x.Mul(x)), 2),
		"cusp":  mk(x, th.Mul(th).Mul(th).Add(x.Mul(x)), 2),
	}
}

// TestMixedExponentialSpecialPoleReduction: at a special place ν_p(v') = ν_p(v) (Lemma 1.8(2),
// p.123), so a pole of f over θ = 0 or θ = ∞ is the same pole of the algebraic part, and the
// leading coefficients satisfy a Risch equation over k ((S_exp2), p.151). For f = V' with V a
// combination of γ·θ^j·y^i, the pass at θ = 0 followed by the pass at θ = ∞ must recover V exactly
// and leave nothing. The family varies the pole side, its order, the radical index, η, the
// component, and whether θ divides the radicand (ramified special place).
func TestMixedExponentialSpecialPoleReduction(t *testing.T) {
	x, th := sfVar("x"), sfVar("theta")
	one := polynomial.NewRationalOne()
	th2 := th.Mul(th)
	curves := megCurves(t)
	cases := []struct {
		name, curve string
		coeffs      []*polynomial.RationalFunc // V = Σ coeffs[i]·y^i
	}{
		{"simple pole at zero", "sqrt", []*polynomial.RationalFunc{nil, th.Inv()}},
		{"pole at infinity", "sqrt", []*polynomial.RationalFunc{nil, th}},
		{"both sides, both components", "sqrt", []*polynomial.RationalFunc{th.Inv(), x.Div(th2).Add(th2)}},
		{"rational-function coefficient", "sqrt", []*polynomial.RationalFunc{x.Div(x.Add(one)).Mul(th2), one.Div(x.Mul(th2).Mul(th))}},
		{"cube root, y^2 component", "cube", []*polynomial.RationalFunc{nil, th.Inv(), x.Mul(th).Add(one.Div(th2))}},
		{"theta divides the radicand", "zero", []*polynomial.RationalFunc{nil, one.Div(th2)}},
		{"theta divides the radicand, infinity", "zero", []*polynomial.RationalFunc{x.Mul(th), th}},
		{"eta = x^2", "gauss", []*polynomial.RationalFunc{x.Div(th), th.Add(one.Div(th2))}},
		{"genus one", "g1", []*polynomial.RationalFunc{nil, x.Div(th).Add(th)}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			c := curves[tc.curve]
			D := c.field.DerivOp
			V := mirElem(c.ext, tc.coeffs...)
			f := megDeriv(t, V, D)
			p, why := newMixedExpProblem(f, D, c.field)
			if p == nil {
				t.Fatalf("problem declined: %s", why)
			}
			zero, why := p.reduceSpecialPoles(f, false)
			if zero == nil || zero.Proof != nil {
				t.Fatalf("pass at θ = 0 failed: %s (%+v)", why, zero)
			}
			inf, why := p.reduceSpecialPoles(zero.Rest, true)
			if inf == nil || inf.Proof != nil {
				t.Fatalf("pass at θ = ∞ failed: %s (%+v)", why, inf)
			}
			if zero.Steps+inf.Steps == 0 {
				t.Fatalf("no term was removed")
			}
			if !megIsZero(inf.Rest) {
				t.Fatalf("remainder %s, want 0", inf.Rest)
			}
			// V has no constant-in-θ term over k, so it is recovered exactly, not up to k.
			got := zero.V
			if !megIsZero(inf.V) {
				got = got.Add(inf.V)
			}
			if !megIsZero(megSub(got, V)) {
				t.Fatalf("recovered %s, want %s", got, V)
			}
			// The whole driver must return the same antiderivative.
			res, ok := mixedExponentialGeneralCase(f, mirBasis(c.ext), D, c.field, nil)
			if !ok || !res.IsElementary || len(res.LogTerms) != 0 {
				t.Fatalf("driver: ok=%v res=%+v", ok, res)
			}
			megCheckAntiderivative(t, f, res, D)
		})
	}
}

// TestMixedExponentialSpecialPoleLeavesRegularPart: an integrand with no pole over θ = 0 or θ = ∞
// is returned untouched, and a reduction changes nothing but the poles it removes.
func TestMixedExponentialSpecialPoleLeavesRegularPart(t *testing.T) {
	x, th := sfVar("x"), sfVar("theta")
	c := megCurves(t)["sqrt"]
	D := c.field.DerivOp
	a := x.Mul(x).Add(th)
	regular := mirElem(c.ext, nil, x.Sub(megConst(2, 1)).Div(a)) // (x−2)/y
	p, why := newMixedExpProblem(regular, D, c.field)
	if p == nil {
		t.Fatalf("problem declined: %s", why)
	}
	for _, atInfinity := range []bool{false, true} {
		r, why := p.reduceSpecialPoles(regular, atInfinity)
		if r == nil || r.Proof != nil || r.Steps != 0 || !megIsZero(megSub(r.Rest, regular)) {
			t.Fatalf("atInfinity=%v: want the integrand untouched, got %+v (%s)", atInfinity, r, why)
		}
	}
	V := mirElem(c.ext, nil, th.Inv())
	f := megDeriv(t, V, D).Add(regular)
	r, why := p.reduceSpecialPoles(f, false)
	if r == nil || r.Proof != nil || r.Steps == 0 {
		t.Fatalf("reduction failed: %s", why)
	}
	if !megIsZero(megSub(megSub(f, megDeriv(t, r.V, D)), r.Rest)) {
		t.Fatalf("f ≠ V' + Rest")
	}
	if !megIsZero(megSub(r.V, V)) || !megIsZero(megSub(r.Rest, regular)) {
		t.Fatalf("got V=%s Rest=%s, want V=%s Rest=%s", r.V, r.Rest, V, regular)
	}
}

// TestMixedExponentialSpecialPoleProofs: when the leading-coefficient equation γ' + cγ = b has no
// solution in k, no algebraic part can produce the pole, and a logarithm has none there, so ∫f is
// not elementary. With y² = x² + θ: (γ·y/θ)' leads with (γ' + (1/x − 1)γ)·y/θ at θ = 0, and
// (γ·θ·y)' leads with (γ' + (3/2)γ)·θ·y at θ = ∞; neither equals 1/(x+1) for γ ∈ Q(x), because a
// solution would need a pole at x = −1 that the left side turns into a double pole.
func TestMixedExponentialSpecialPoleProofs(t *testing.T) {
	x, th := sfVar("x"), sfVar("theta")
	one := polynomial.NewRationalOne()
	xp1 := x.Add(one)
	curves := megCurves(t)
	cases := []struct {
		name, curve string
		coeffs      []*polynomial.RationalFunc
		atInfinity  bool
		side        string
	}{
		{"zero", "sqrt", []*polynomial.RationalFunc{nil, one.Div(xp1.Mul(th))}, false, "θ = 0"},
		{"zero, double pole", "sqrt", []*polynomial.RationalFunc{nil, one.Div(xp1.Mul(th).Mul(th))}, false, "θ = 0"},
		{"infinity", "sqrt", []*polynomial.RationalFunc{nil, th.Div(xp1)}, true, "θ = ∞"},
		{"infinity, other pole", "sqrt", []*polynomial.RationalFunc{nil, th.Div(x.Sub(megConst(3, 1)))}, true, "θ = ∞"},
		{"cube root", "cube", []*polynomial.RationalFunc{nil, nil, one.Div(xp1.Mul(th))}, false, "θ = 0"},
		{"eta = x^2", "gauss", []*polynomial.RationalFunc{nil, th.Div(xp1)}, true, "θ = ∞"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			c := curves[tc.curve]
			D := c.field.DerivOp
			f := mirElem(c.ext, tc.coeffs...)
			p, why := newMixedExpProblem(f, D, c.field)
			if p == nil {
				t.Fatalf("problem declined: %s", why)
			}
			r, why := p.reduceSpecialPoles(f, tc.atInfinity)
			if r == nil || r.Proof == nil {
				t.Fatalf("want a proof, got %+v (%s)", r, why)
			}
			if r.Proof.Step != "special pole" || !strings.Contains(r.Proof.Reason, tc.side) ||
				!strings.Contains(r.Proof.Reason, "no solution in Q(x)") {
				t.Fatalf("unexpected certificate: %+v", r.Proof)
			}
			res, ok := mixedExponentialGeneralCase(f, mirBasis(c.ext), D, c.field, nil)
			if !ok || res.IsElementary || res.Certificate == nil || res.Certificate.MixedExponentialCase == nil ||
				!res.Certificate.provesNonElementary() {
				t.Fatalf("driver: ok=%v res=%+v", ok, res)
			}
			if !strings.HasPrefix(res.Certificate.Reason, mixedExponentialProofPrefix) {
				t.Fatalf("reason %q lacks the proof prefix", res.Certificate.Reason)
			}
		})
	}
}

// megRow is one integrand of megReduced on its curve.
type megRow struct {
	c megCase
	f *AlgebraicFunction
}

// megReduced holds integrands with no pole at a special place and only simple normal poles, the
// input of the residue-divisor stage.
func megReduced(t *testing.T, curves map[string]megCase) map[string]megRow {
	t.Helper()
	x, th := sfVar("x"), sfVar("theta")
	one := polynomial.NewRationalOne()
	a := x.Mul(x).Add(th)
	sq, gauss, g1, cusp := curves["sqrt"], curves["gauss"], curves["g1"], curves["cusp"]
	yMinusX := mirElem(sq.ext, x.Neg(), one)
	inv, err := yMinusX.Inv()
	if err != nil {
		t.Fatalf("Inv: %v", err)
	}
	a3 := th.Mul(th).Mul(th).Add(x.Mul(x))
	ag := th.Mul(th).Mul(th).Add(x.Mul(th)).Add(x.Mul(x))
	return map[string]megRow{
		"(x-2)/y":             {sq, mirElem(sq.ext, nil, x.Sub(megConst(2, 1)).Div(a))},
		"(x-2)/y + 3/x":       {sq, mirElem(sq.ext, megConst(3, 1).Div(x), x.Sub(megConst(2, 1)).Div(a))},
		"(x-2)/y + th/(th+1)": {sq, mirElem(sq.ext, th.Div(th.Add(one)), x.Sub(megConst(2, 1)).Div(a))},
		"dlog(y-x)":           {sq, megDeriv(t, yMinusX, sq.field.DerivOp).Mul(inv)},
		"gauss 2(x^2-1)/y":    {gauss, mirElem(gauss.ext, nil, megConst(2, 1).Mul(x.Mul(x).Sub(one)).Div(a))},
		"cusp (x-2/3)/y":      {cusp, mirElem(cusp.ext, nil, x.Sub(megConst(2, 3)).Div(a3))},
		"1/y":                 {sq, mirElem(sq.ext, nil, one.Div(a))},
		"x/y":                 {sq, mirElem(sq.ext, nil, x.Div(a))},
		"x^2/y":               {sq, mirElem(sq.ext, nil, x.Mul(x).Div(a))},
		"gauss x^2/y":         {gauss, mirElem(gauss.ext, nil, x.Mul(x).Div(a))},
		"cusp x/y":            {cusp, mirElem(cusp.ext, nil, x.Div(a3))},
		"g1 x/y":              {g1, mirElem(g1.ext, nil, x.Div(ag))},
	}
}

// TestMixedExponentialResidueDivisorReconstruction: for a reduced integrand the residues τ_p at the
// normal places (Def 2.3, Prop 2.6) and at the special places (Def 2.21) give the divisor
// D = Σ τ_p·p; a principal multiple N·D = div(W) gives the logarithm (1/N)·log W (Prop 2.24), and
// what remains must lie in k. On y² = x² + θ the places over θ = 0 are y = ±x, and
// (x−2)/y takes the values ±(x−2)/x there, whose difference 2 − 4/x = 2η' − 4·x'/x has τ = 2.
// The family adds a term of k, a normal fibre with residues in Q, a direct logarithmic
// derivative, another η, and a curve ramified at infinity.
func TestMixedExponentialResidueDivisorReconstruction(t *testing.T) {
	rows := megReduced(t, megCurves(t))
	for _, name := range []string{
		"(x-2)/y", "(x-2)/y + 3/x", "(x-2)/y + th/(th+1)", "dlog(y-x)", "gauss 2(x^2-1)/y", "cusp (x-2/3)/y",
	} {
		t.Run(name, func(t *testing.T) {
			row := rows[name]
			D := row.c.field.DerivOp
			basis := mirBasis(row.c.ext)
			p, why := newMixedExpProblem(row.f, D, row.c.field)
			if p == nil {
				t.Fatalf("problem declined: %s", why)
			}
			out, ok := p.residueDivisorStage(row.f, basis)
			if !ok || out.Proof != nil || out.Result == nil {
				t.Fatalf("stage: ok=%v out=%+v", ok, out)
			}
			if len(out.Result.LogTerms) == 0 {
				t.Fatalf("want a logarithm from the divisor, got %+v", out.Result)
			}
			megCheckAntiderivative(t, row.f, out.Result, D)

			res, ok := mixedExponentialGeneralCase(row.f, basis, D, row.c.field, nil)
			if !ok || !res.IsElementary || !res.VerifiedExactly {
				t.Fatalf("driver: ok=%v res=%+v", ok, res)
			}
			megCheckAntiderivative(t, row.f, res, D)
		})
	}
}

// TestMixedExponentialResidueDivisorProofs covers each way the stage proves non-integrability:
//
//	"special residue": the values at two special places differ by something that is not
//	    c·η' + Σ c_i·δ_i'/δ_i, so τ_p is undefined (Def 2.21, Prop 2.22). x²/y has the values ±x.
//	"log part": every τ_p is rational but no multiple of D is principal (Prop 2.24).
//	"remainder": the logarithm of D is removed and what is left is not in k, although an
//	    integrand with no residue and no pole has its algebraic part in k (Lemma 1.8).
func TestMixedExponentialResidueDivisorProofs(t *testing.T) {
	rows := megReduced(t, megCurves(t))
	for _, tc := range []struct{ name, step string }{
		{"x^2/y", "special residue"},
		{"gauss x^2/y", "remainder"},
		{"g1 x/y", "log part"},
		{"1/y", "remainder"},
		{"x/y", "remainder"},
		{"cusp x/y", "remainder"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			row := rows[tc.name]
			D := row.c.field.DerivOp
			basis := mirBasis(row.c.ext)
			p, why := newMixedExpProblem(row.f, D, row.c.field)
			if p == nil {
				t.Fatalf("problem declined: %s", why)
			}
			out, ok := p.residueDivisorStage(row.f, basis)
			if !ok || out.Proof == nil || out.Result != nil {
				t.Fatalf("stage: ok=%v out=%+v", ok, out)
			}
			if out.Proof.Step != tc.step {
				t.Fatalf("step %q (%s), want %q", out.Proof.Step, out.Proof.Reason, tc.step)
			}
			res, ok := mixedExponentialGeneralCase(row.f, basis, D, row.c.field, nil)
			if !ok || res.IsElementary || res.Certificate == nil || res.Certificate.MixedExponentialCase == nil ||
				res.Certificate.MixedExponentialCase.Step != tc.step {
				t.Fatalf("driver: ok=%v res=%+v", ok, res)
			}
		})
	}
}

// TestMixedExponentialResidueDivisorDeclines: outside its certified scope the stage says nothing.
// A radicand with a repeated factor has singular fibres the place description does not cover, and
// an integrand with a pole at a special place is not reduced. Neither may become a verdict.
func TestMixedExponentialResidueDivisorDeclines(t *testing.T) {
	x, th := sfVar("x"), sfVar("theta")
	one := polynomial.NewRationalOne()
	t.Run("repeated factor in the radicand", func(t *testing.T) {
		tp1 := th.Add(one)
		a := tp1.Mul(tp1).Mul(th.Add(x))
		ext, field := megCurve(t, x, a, 2)
		f := mirElem(ext, nil, one.Div(a))
		p, _ := newMixedExpProblem(f, field.DerivOp, field)
		if p == nil {
			return // declining earlier is equally acceptable
		}
		if out, ok := p.residueDivisorStage(f, mirBasis(ext)); ok {
			t.Fatalf("want a decline, got %+v", out)
		}
	})
	t.Run("pole at a special place", func(t *testing.T) {
		c := megCurves(t)["sqrt"]
		f := mirElem(c.ext, nil, one.Div(x.Add(one).Mul(th)))
		p, why := newMixedExpProblem(f, c.field.DerivOp, c.field)
		if p == nil {
			t.Fatalf("problem declined: %s", why)
		}
		if out, ok := p.residueDivisorStage(f, mirBasis(c.ext)); ok {
			t.Fatalf("want a decline, got %+v", out)
		}
	})
}

// TestMixedExponentialGeneralCaseCombined runs every stage on one integrand: a double normal pole
// (Hermite), poles over θ = 0 and θ = ∞ (special-place reduction), a special-fibre logarithm and a
// term of k (residue divisor).
func TestMixedExponentialGeneralCaseCombined(t *testing.T) {
	x, th := sfVar("x"), sfVar("theta")
	one := polynomial.NewRationalOne()
	c := megCurves(t)["sqrt"]
	D := c.field.DerivOp
	a := x.Mul(x).Add(th)
	tm1 := th.Sub(one)
	V := mirElem(c.ext, x.Div(th), one.Div(tm1.Mul(tm1)).Add(th.Inv()).Add(th))
	f := megDeriv(t, V, D).Add(mirElem(c.ext, megConst(3, 1).Div(x), x.Sub(megConst(2, 1)).Div(a)))
	res, ok := mixedExponentialGeneralCase(f, mirBasis(c.ext), D, c.field, nil)
	if !ok || !res.IsElementary || !res.VerifiedExactly || len(res.LogTerms) == 0 {
		t.Fatalf("driver: ok=%v res=%+v", ok, res)
	}
	megCheckAntiderivative(t, f, res, D)
}

// TestMixedExponentialPaperExample is the worked example of Bronstein 1990, p.158:
//
//	∫ (3(x+e^x)^(1/3) + (2x²+3x)e^x + 5x²) / (x(x+e^x)^(1/3)) dx = 3x(x+e^x)^(2/3) + 3 log x.
//
// With y³ = x + θ the integrand is 3/x + ((2x²+3x)θ + 5x²)·y²/(x(x+θ)), whose y²-component has a
// pole at θ = ∞.
func TestMixedExponentialPaperExample(t *testing.T) {
	x, th := sfVar("x"), sfVar("theta")
	c := megCurves(t)["cube"]
	D := c.field.DerivOp
	num := megConst(2, 1).Mul(x).Mul(x).Add(megConst(3, 1).Mul(x)).Mul(th).Add(megConst(5, 1).Mul(x).Mul(x))
	f := mirElem(c.ext, megConst(3, 1).Div(x), nil, num.Div(x.Mul(x.Add(th))))
	res, ok := mixedExponentialGeneralCase(f, mirBasis(c.ext), D, c.field, nil)
	if !ok || !res.IsElementary {
		t.Fatalf("driver: ok=%v res=%+v", ok, res)
	}
	megCheckAntiderivative(t, f, res, D)
	want := mirElem(c.ext, nil, nil, megConst(3, 1).Mul(x))
	if !megIsZero(megSub(res.RationalPart, want)) {
		t.Fatalf("algebraic part %s, want %s", res.RationalPart, want)
	}
	if len(res.LogTerms) != 1 || res.LogTerms[0].Coeff.String() != "3" ||
		!megIsZero(megSub(res.LogTerms[0].Argument, mirElem(c.ext, x))) {
		t.Fatalf("log part %+v, want 3·log x", res.LogTerms)
	}

	o := mlcIntegrate(t, "(3*(x+exp(x))^(1/3)+(2*x^2+3*x)*exp(x)+5*x^2)/(x*(x+exp(x))^(1/3))")
	if o.Status != polynomial.IntegrationStatusSuccess || !strings.Contains(o.Formatted, "log(") {
		t.Fatalf("public route: %s/%s: %s", o.Status, o.Semantics, o.Formatted)
	}
}

// TestMixedExponentialGeneralCasePublic: the stages are reachable from the public entry point.
func TestMixedExponentialGeneralCasePublic(t *testing.T) {
	t.Run("special pole removed", func(t *testing.T) {
		// D(sqrt(x²+e^x)/e^x) + (x−2)/sqrt(x²+e^x)
		o := mlcIntegrate(t, "(2*x+exp(x))/(2*exp(x)*sqrt(x^2+exp(x))) - sqrt(x^2+exp(x))/exp(x) + (x-2)/sqrt(x^2+exp(x))")
		if o.Status != polynomial.IntegrationStatusSuccess || !strings.Contains(o.Formatted, "log(") {
			t.Fatalf("got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
		}
	})
	for _, tc := range []struct{ expr, step string }{
		{"sqrt(x^2+exp(x))/((x+1)*exp(x))", "special pole"},
		{"exp(x)*sqrt(x^2+exp(x))/(x+1)", "special pole"},
		{"x^2/sqrt(x^2+exp(x))", "special residue"},
		{"1/sqrt(x^2+exp(x))", "remainder"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.Status != polynomial.IntegrationStatusNonElementary || o.Semantics != polynomial.IntegrationSemanticProvedNonElementary ||
				o.ExactResult == nil || !strings.Contains(o.ExactResult.NonElementaryReason, mixedExponentialProofPrefix) ||
				!strings.Contains(o.ExactResult.NonElementaryReason, tc.step) {
				reason := ""
				if o.ExactResult != nil {
					reason = o.ExactResult.NonElementaryReason
				}
				t.Fatalf("want a proved %q verdict, got %s/%s: %s (%s)", tc.step, o.Status, o.Semantics, o.Formatted, reason)
			}
		})
	}
}
