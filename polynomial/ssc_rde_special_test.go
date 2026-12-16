package polynomial

import (
	"math/big"
	"testing"
)

// Tests for the exact cancellation test and Bronstein's special-denominator step.
//
// Source: Bronstein/Chapter 7/page_237.png (printed p. 221) for ParamRdeSpecialDenomExp and the
// alpha = s*eta + Dz/z condition; page_245.png (p. 229) for its use in the degree bound. Every
// expected value is computed by hand.

func sscQx(t *testing.T, src string) *RationalFunc {
	t.Helper()
	return sscBuildOver(t, NewFieldBuilder("x"), src)
}

// sscIsLogDerivativeOverQx: r is Dz/z for some z in Qbar(x)* iff r is proper, has a squarefree
// denominator, and every residue is an integer.
func TestSSCIsLogDerivativeOverQx(t *testing.T) {
	cases := []struct {
		src  string
		want bool
		why  string
	}{
		{"0", true, "z = 1"},
		{"1/x", true, "z = x"},
		{"2/x", true, "z = x^2"},
		{"-3/x", true, "z = x^-3"},
		{"2*x/(x^2+1)", true, "z = x^2 + 1: residue 1 at both +i and -i"},
		{"1/x + 1/(x+1)", true, "z = x(x+1)"},
		{"(3*x+1)/(x*(x+1))", true, "= 1/x + 2/(x+1)"},
		{"1/(2*x)", false, "residue 1/2"},
		{"x/(x^2+1)", false, "residue 1/2 at +i and -i"},
		{"1/x^2", false, "double pole"},
		{"1", false, "nonzero polynomial part"},
		{"x + 1/x", false, "nonzero polynomial part"},
		{"1/(x^2+1)", false, "residues -i/2 and i/2 are not integers"},
	}
	for _, tc := range cases {
		t.Run(tc.src, func(t *testing.T) {
			got, err := sscIsLogDerivativeOverQx(sscQx(t, tc.src), "x")
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("sscIsLogDerivativeOverQx(%s) = %v, want %v (%s)", tc.src, got, tc.want, tc.why)
			}
		})
	}
}

// sscLogDerivativeShift over Q(x) with D = d/dx. Log derivatives have zero polynomial part, so
// the polynomial parts force s; the proper remainder is then tested exactly.
func TestSSCLogDerivativeShiftOverQx(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne}}
	cases := []struct {
		alpha, eta string
		s          int
		found      bool
		decided    bool
		why        string
	}{
		{"-1", "1/2", -2, true, true, "the wflm.13 case: -1 = -2*(1/2)"},
		{"3", "1", 3, true, true, "constants"},
		{"1/2", "1", 0, false, true, "1/2 is not an integer multiple"},
		{"2*x + 1/x", "x", 2, true, true, "s = 2 forced; remainder 1/x = D(x)/x"},
		{"2*x + 1/(2*x)", "x", 0, false, true, "s = 2 forced; remainder has residue 1/2"},
		{"x^2", "x", 0, false, true, "polynomial-part ratio x is not constant"},
		{"1", "1/x", 0, false, true, "eta has no polynomial part but alpha does"},
		{"1/x", "1/x^2", 0, true, true, "s = 0 works: 1/x = 0*eta + D(x)/x, found by the verified path"},
		// Both proper, and no s exists (s != 0 leaves a double pole; s = 0 leaves residue 1/2).
		// Proving that needs a residue analysis this implementation does not have, so the only
		// sound answer is UNDECIDED -- never a proven "no".
		{"1/(2*x)", "1/x^2", 0, false, false, "no s exists, but proving it is out of scope"},
		// Outside the [-8, 8] window of the bounded search in IsDerivativeOfLogPlusMultiple. A
		// heuristic that stopped there would report "no s" and under-bound the valuation.
		{"-20*x", "x", -20, true, true, "s = -20, beyond the heuristic's search window"},
		{"37*x + 2/x", "x", 37, true, true, "s = 37 with a log-derivative remainder"},
	}
	for _, tc := range cases {
		t.Run(tc.alpha+" vs "+tc.eta, func(t *testing.T) {
			s, found, decided := sscLogDerivativeShift(sscQx(t, tc.alpha), sscQx(t, tc.eta), D)
			if decided != tc.decided {
				t.Fatalf("decided = %v, want %v (%s)", decided, tc.decided, tc.why)
			}
			if found != tc.found {
				t.Fatalf("found = %v, want %v (%s)", found, tc.found, tc.why)
			}
			if found && s != tc.s {
				t.Fatalf("s = %d, want %d (%s)", s, tc.s, tc.why)
			}
		})
	}
}

// Beyond Q(x) only a verified positive may be accepted. An element that mentions another
// generator must come back undecided rather than as a proven "no".
func TestSSCLogDerivativeShiftUndecidedBeyondQx(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x": rationalOne,
		"s": NewRationalFunc(NewPolyVar("s"), polyOne).Mul(NewRationalConst(big.NewRat(1, 2))).Simplify(),
	}}
	alpha := NewRationalFunc(NewPolyVar("s"), polyOne).Add(NewRationalConst(big.NewRat(1, 3))).Simplify()
	eta := NewRationalConst(big.NewRat(1, 1))
	_, found, decided := sscLogDerivativeShift(alpha, eta, D)
	if found {
		t.Fatal("no s exists that a heuristic could verify here; found must be false")
	}
	if decided {
		t.Fatal("an element involving a non-base generator must be UNDECIDED, not proven absent")
	}
}

// Bronstein ParamRdeSpecialDenomExp, p. 221, on the equation behind wflm.13.
//
// Over K = Q(x)(s), s = exp(x/2) so Ds = s/2 and eta = 1/2, the power equation for
// (1+x)*exp(x + x*exp(x)) is Dq + (1 + (1+x)s^2) q = (1+x), with solution q = 1/s^2.
//
// By hand: n_b = nu_s(b) = 0, n_c = 0, so n = 0 before cancellation; alpha = -b(0)/a(0) = -1 =
// (-2)*eta, so n = -2. N = 0. Hence abar = 1, bbar = b + n*a*eta = (1+x)s^2, gbar = (1+x)s^2,
// h = s^2 -- and abar*Dr + bbar*r = gbar is solved by r = 1, giving q = r/h = 1/s^2.
func TestSSCParamRdeSpecialDenomExpWflm13(t *testing.T) {
	sVar := "s"
	sRF := NewRationalFunc(NewPolyVar(sVar), polyOne).Simplify()
	half := NewRationalConst(big.NewRat(1, 2))
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, sVar: sRF.Mul(half).Simplify()}}
	x := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
	onePlusX := x.Add(NewRationalOne()).Simplify()

	a := NewPolyOverFieldConst(rationalOne)
	b := NewRationalOne().Add(onePlusX.Mul(sRF).Mul(sRF)).Simplify()
	g := []*RationalFunc{onePlusX}

	aBar, bBar, gBar, h, err := sscParamRdeSpecialDenomExp(a, b, g, half, D, sVar)
	if err != nil {
		t.Fatalf("sscParamRdeSpecialDenomExp: %v", err)
	}
	if aBar.Degree() != 0 {
		t.Fatalf("abar has degree %d, want 0 (N = 0)", aBar.Degree())
	}
	hRF, _ := polyOverFieldToRF(h)
	if !hRF.Sub(sRF.Mul(sRF)).Simplify().IsZero() {
		t.Fatalf("h = %s, want s^2 (n = -2)", hRF.String())
	}
	bBarRF, _ := polyOverFieldToRF(bBar)
	if !bBarRF.Sub(onePlusX.Mul(sRF).Mul(sRF)).Simplify().IsZero() {
		t.Fatalf("bbar = %s, want (1+x)s^2", bBarRF.String())
	}
	if !gBar[0].Sub(onePlusX.Mul(sRF).Mul(sRF)).Simplify().IsZero() {
		t.Fatalf("gbar = %s, want (1+x)s^2", gBar[0].String())
	}

	// r = 1 solves abar*Dr + bbar*r = gbar; then q = r/h = 1/s^2 solves the original equation.
	aBarRF, _ := polyOverFieldToRF(aBar)
	r := NewRationalOne()
	if !aBarRF.Mul(D.DerivRationalFunc(r)).Add(bBarRF.Mul(r)).Sub(gBar[0]).Simplify().IsZero() {
		t.Fatal("r = 1 must solve the reduced equation")
	}
	q := r.Div(hRF).Simplify()
	lhs := D.DerivRationalFunc(q).Add(b.Mul(q)).Simplify()
	if !lhs.Sub(onePlusX).Simplify().IsZero() {
		t.Fatalf("q = %s gives Dq + bq = %s, want 1+x", q.String(), lhs.String())
	}
}

// With no cancellation the step must be the identity on a polynomial problem: nu_t(b) > 0 and
// polynomial right-hand sides give n = 0, N = 0, h = 1.
func TestSSCParamRdeSpecialDenomExpNoCancellation(t *testing.T) {
	sVar := "s"
	sRF := NewRationalFunc(NewPolyVar(sVar), polyOne).Simplify()
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, sVar: sRF}}
	a := NewPolyOverFieldConst(rationalOne)
	b := sRF.Mul(sRF).Simplify() // nu_s(b) = 2 > 0: no cancellation check
	g := []*RationalFunc{sRF}
	_, _, _, h, err := sscParamRdeSpecialDenomExp(a, b, g, NewRationalOne(), D, sVar)
	if err != nil {
		t.Fatalf("sscParamRdeSpecialDenomExp: %v", err)
	}
	if normalizePolyOverFieldInput(h).Degree() != 0 {
		t.Fatalf("h = %s, want 1", h.String())
	}
}

// An undecided cancellation test must surface as ErrParametricRischDEUnsupported, never as a
// silently tighter bound.
func TestSSCParamRdeSpecialDenomExpUndecidedIsUnsupported(t *testing.T) {
	sVar, uVar := "s", "u"
	sRF := NewRationalFunc(NewPolyVar(sVar), polyOne).Simplify()
	uRF := NewRationalFunc(NewPolyVar(uVar), polyOne).Simplify()
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, uVar: uRF, sVar: sRF.Mul(uRF)}}
	a := NewPolyOverFieldConst(rationalOne)
	// b(0) = u + 1/3, eta = u: alpha = -u - 1/3 lives beyond Q(x), and no s can be verified.
	b := uRF.Add(NewRationalConst(big.NewRat(1, 3))).Add(sRF).Simplify()
	_, _, _, _, err := sscParamRdeSpecialDenomExp(a, b, []*RationalFunc{NewRationalOne()}, uRF, D, sVar)
	if err == nil {
		t.Fatal("expected an unsupported error for an undecidable cancellation test")
	}
	if _, ok := err.(*ErrParametricRischDEUnsupported); !ok {
		t.Fatalf("expected *ErrParametricRischDEUnsupported, got %T: %v", err, err)
	}
}
