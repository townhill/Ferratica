package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The closed forms of tryConstructArcsinhLog are antiderivatives for d/dt, t the base variable
// of the curve. Over a tower D(t) != 1, and INT c/y is a constant multiple of the closed form
// only when c/D(t) is a constant (Ferratica-fpqoh: INT dx/sqrt(1-log(x)^2) was answered
// arcsin(log(x)), which made the core return (x-1)*asin(log(x)) for INT asin(log(x)) dx).
func TestQuadraticReciprocalRespectsTowerDerivationFpqoh(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	rf := func(n, d *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(n, d) }
	xV, tV := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("t")
	c := func(n int64) *polynomial.RationalFunc { return polynomial.NewRationalConst(big.NewRat(n, 1)) }
	tRF := rf(tV, one)
	invX := rf(one, xV)

	logTower := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"x": c(1), "t": invX}}
	expTower := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"x": c(1), "t": tRF}}

	curve := func(g *polynomial.RationalFunc) *AlgebraicExtension {
		mp := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
			Add(polynomial.NewPolyOverFieldConst(g.Neg()))
		return NewAlgebraicExtension(mp, "t", "y")
	}
	minus := c(1).Sub(tRF.Mul(tRF)) // 1 - t^2
	plus := tRF.Mul(tRF).Add(c(1))  // t^2 + 1

	cases := []struct {
		name string
		g    *polynomial.RationalFunc
		num  *polynomial.RationalFunc // integrand = num/y
		D    *polynomial.DiffOperator
		want string // "" = decline, else a substring of the term
	}{
		{"1/sqrt(1-log^2): not c*Dt/y", minus, c(1), logTower, ""},
		{"1/sqrt(1+log^2): not c*Dt/y", plus, c(1), logTower, ""},
		{"1/(x^2*sqrt(1-log^2))", minus, invX.Mul(invX), logTower, ""},
		{"t/sqrt(1-log^2)", minus, tRF, logTower, ""},
		{"1/(x*sqrt(1-log^2)) = Dt/y", minus, invX, logTower, "arcsin(t)"},
		{"3/(x*sqrt(1-log^2))", minus, c(3).Mul(invX), logTower, "(3)*arcsin(t)"},
		{"1/(x*sqrt(1+log^2)) = Dt/y", plus, invX, logTower, "log("},
		{"exp/sqrt(1-exp^2) = Dt/y", minus, tRF, expTower, "arcsin(t)"},
		{"1/sqrt(1-exp^2): not c*Dt/y", minus, c(1), expTower, ""},
		{"exp/sqrt(1+exp^2) = Dt/y", plus, tRF, expTower, "log("},
		{"base derivation, 1/sqrt(1-t^2)", minus, c(1), polynomial.CreateBaseDiffOperator("t"), "arcsin(t)"},
		{"no derivation given, 1/sqrt(1-t^2)", minus, c(1), nil, "arcsin(t)"},
	}
	for _, tc := range cases {
		ext := curve(tc.g)
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", tc.num.Div(tc.g), 1), ext)
		lt, err := tryConstructArcsinhLog(f, ext, tc.D)
		if err != nil {
			t.Errorf("%s: unexpected error %v", tc.name, err)
			continue
		}
		if tc.want == "" {
			if lt != nil {
				t.Errorf("%s: got %s, want a decline", tc.name, lt.String())
			}
			continue
		}
		if lt == nil {
			t.Errorf("%s: declined, want a term containing %q", tc.name, tc.want)
			continue
		}
		if got := lt.String(); !strings.Contains(strings.ReplaceAll(got, " ", ""), tc.want) {
			t.Errorf("%s: got %s, want it to contain %q", tc.name, got, tc.want)
		}
	}
}

// End to end: the core must not offer a candidate for these. 1/sqrt(1-log(x)^2) is
// PROVED non-elementary by the logarithmic mixed case (Bronstein 1990): on y² = 1 − θ², θ = log x,
// every τ_p is zero (the finite poles θ = ±1 are ramified and the integrand is y-odd; at infinity
// f = 1/y ~ −i/θ gives a = −i = (−i·x)', so τ = 0), and (S_log2) asks for B ∈ k[θ] with
// B' + θ/(x(θ²−1))·B = −1/(θ²−1), where the leading coefficients force b_(d−1)' = −(d+1)·b_d/x
// unless B = 0, which fails. So ∫ e^u/√(1−u²) du, u = log x, is not elementary.
//
// The inverse sines are proved by the same case. By parts, ∫ asin(log x) dx =
// x·asin(log x) − ∫ dx/√(1 − log(x)²), so asin(log x) has an elementary integral exactly when
// 1/√(1 − log(x)²) has one; acos = π/2 − asin, and asin(2 log x) is the same with the curve
// y² = 1 − 4θ². The core reaches the verdict on the integrand of the radical, through (S_log2).
func TestInverseSineOfLogHasNoWrongCandidateFpqoh(t *testing.T) {
	report, err := polynomial.IntegrateSteps("1/sqrt(1-log(x)^2)", "x", polynomial.AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("1/sqrt(1-log(x)^2): %v", err)
	}
	if text := polynomial.RenderStepsText(report); strings.Contains(text, "ASSEMBLE") {
		t.Errorf("1/sqrt(1-log(x)^2): the core assembled a candidate:\n%s", text)
	}
	if report.ShipText != "Non-elementary integral" {
		t.Errorf("1/sqrt(1-log(x)^2): public answer %q, want the proved verdict", report.ShipText)
	}
	if o, oerr := polynomial.IntegrateExpr("1/sqrt(1-log(x)^2)", "x", nil); oerr != nil || o == nil || o.ExactResult == nil ||
		o.Semantics != polynomial.IntegrationSemanticProvedNonElementary ||
		!strings.Contains(o.ExactResult.NonElementaryReason, "logarithmic mixed case") {
		t.Errorf("1/sqrt(1-log(x)^2): want proved_non_elementary from the logarithmic mixed case, got %+v (err %v)", o, oerr)
	}
	for _, expr := range []string{"asin(log(x))", "acos(log(x))", "asin(2*log(x))"} {
		report, err := polynomial.IntegrateSteps(expr, "x", polynomial.AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Errorf("%s: %v", expr, err)
			continue
		}
		text := polynomial.RenderStepsText(report)
		if strings.Contains(text, "ASSEMBLE") {
			t.Errorf("%s: the core assembled a candidate:\n%s", expr, text)
		}
		if report.ShipText != "Non-elementary integral" {
			t.Errorf("%s: public answer %q, want the proved verdict", expr, report.ShipText)
		}
		if o, oerr := polynomial.IntegrateExpr(expr, "x", nil); oerr != nil || o == nil || o.ExactResult == nil ||
			o.Semantics != polynomial.IntegrationSemanticProvedNonElementary ||
			!strings.Contains(o.ExactResult.NonElementaryReason, "logarithmic mixed case") {
			t.Errorf("%s: want proved_non_elementary from the logarithmic mixed case, got %+v (err %v)", expr, o, oerr)
		}
	}
	// The sibling with the factor D(log x) = 1/x is elementary and must still be answered.
	report, err = polynomial.IntegrateSteps("1/(x*sqrt(1-log(x)^2))", "x", polynomial.AlgebraicLogDisplayExplicit)
	if err != nil || report.Ship.Status != "success" {
		t.Errorf("1/(x*sqrt(1-log(x)^2)): status %v, err %v", report.Ship.Status, err)
	}
}
