package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"
)

// Regression tests for Ferratica-no1e4 (review finding H3: callers turned an undecided
// Risch DE into a non-elementary verdict) and Ferratica-328du (review finding P3: the
// primitive limited integration accepted a non-constant c and IntegratePrimitivePolynomial cycled).
//
// The rule (CLAUDE.md, "Declining is not a proof"; Bronstein Thm 5.8.1 / 5.9.1): IsElementary =
// false is returned only when the coefficient Risch DE or the limited integration was DECIDED to
// have no solution. An undecided step is an error wrapping ErrRischDEUndecided.

// no1e4UndecidedRDE replaces rischDEGeneralFn by a solver that decides only the trivial equations
// (g = 0) and reports everything else undecided, for the duration of the test.
func no1e4UndecidedRDE(t *testing.T) {
	t.Helper()
	saved := rischDEGeneralFn
	rischDEGeneralFn = func(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string) (*RischDEResultRational, error) {
		if g == nil || g.IsZero() {
			return &RischDEResultRational{Y: rationalZero, HasSolution: true}, nil
		}
		return nil, rdeUndecidedError("test hook: Dy + (%v)*y = %v left undecided", f, g)
	}
	t.Cleanup(func() { rischDEGeneralFn = saved })
}

// no1e4ExpField builds Q(x)(t) with t = exp(arg).
func no1e4ExpField(t *testing.T, arg string) *FieldBuilder {
	t.Helper()
	fb := NewFieldBuilder("x")
	if err := fb.Field.AddExpExtension(pqu2oRF(t, fb, arg), "t"); err != nil {
		t.Fatalf("exp(%s): %v", arg, err)
	}
	return fb
}

// no1e4Integrate integrates src (written in x and the tower variables) over fb's tower.
func no1e4Integrate(t *testing.T, fb *FieldBuilder, src string) (*IntegrationResult, *PolyOverField, *PolyOverField, error) {
	t.Helper()
	return pqu2oIntegrateOver(t, fb, src)
}

// no1e4RequireDecline asserts a decline: an error that wraps ErrRischDEUndecided, never a
// (non-)elementary verdict.
func no1e4RequireDecline(t *testing.T, what string, res *IntegrationResult, err error) {
	t.Helper()
	if err == nil {
		if res != nil && !res.IsElementary {
			t.Fatalf("%s: an undecided Risch DE became a non-elementary verdict", what)
		}
		t.Fatalf("%s: expected a decline, got %+v", what, res)
	}
	if !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("%s: the decline does not wrap ErrRischDEUndecided: %v", what, err)
	}
}

// no1e4RequireDecidedNegative asserts IsElementary = false with no error.
func no1e4RequireDecidedNegative(t *testing.T, what string, res *IntegrationResult, err error) {
	t.Helper()
	if err != nil {
		t.Fatalf("%s: a decided negative became an error: %v", what, err)
	}
	if res == nil || res.IsElementary {
		t.Fatalf("%s: expected a decided non-elementary result, got %+v", what, res)
	}
}

// ---------------------------------------------------------------------------------------------
// H3: hyperexponential callers
// ---------------------------------------------------------------------------------------------

// A naturally undecided coefficient Risch DE: over Q(c)(x)(t1), c = sqrt(2), t1 = exp(c*x),
// t2 = exp(x/2 + t1), the term t2 needs Dy + (1/2 + c*t1)y = 1 in Q(c)(x)(t1), whose special
// denominator test "-1/2 = m*c + Dz/z?" needs arithmetic modulo c^2 - 2 and is not decided
// (TestRjcsr3UndecidedIsAnError). The core used to answer IsElementary = false through
// integrateHyperexpPolyPart -> coupledIntegrateTerm -> fallbackCoupledIntegrate.
func TestNo1e4UndecidedCoefficientRDEInTowerDeclines(t *testing.T) {
	field := NewDifferentialField("x")
	c := NewPolyVar("c")
	if err := field.AddAlgebraicConstant(c.Mul(c).Sub(NewPolyConst(big.NewRat(2, 1))), "c", 0); err != nil {
		t.Fatal(err)
	}
	if err := field.AddExpExtension(NewRationalFunc(c.Mul(NewPolyVar("x")), polyOne), "t1"); err != nil {
		t.Fatal(err)
	}
	half := NewRationalConst(big.NewRat(1, 2))
	arg := NewRationalFunc(NewPolyVar("x"), polyOne).Mul(half).Add(NewRationalFunc(NewPolyVar("t1"), polyOne))
	if err := field.AddExpExtension(arg, "t2"); err != nil {
		t.Fatal(err)
	}
	t2 := NewPolyOverFieldVar("t2")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	for name, num := range map[string]*PolyOverField{
		"t2":          t2,
		"t2 + x":      t2.Add(NewPolyOverFieldConst(xRF)),
		"x*t2":        NewPolyOverFieldMonomial("t2", xRF, 1),
		"t2^2 + t2/2": NewPolyOverFieldMonomial("t2", rationalOne, 2).Add(NewPolyOverFieldMonomial("t2", half, 1)),
	} {
		t.Run(name, func(t *testing.T) {
			res, err := Integrate(num, NewPolyOverFieldConst(rationalOne), field)
			if err == nil && res != nil && res.IsElementary {
				// A positive is acceptable only if it is right.
				if ok, msg := pqu2oExactlyVerified(t, res, num, NewPolyOverFieldConst(rationalOne), field); !ok {
					t.Fatalf("wrong elementary answer: %s", msg)
				}
				return
			}
			no1e4RequireDecline(t, name, res, err)
		})
	}
}

// Each hyperexponential caller with the coefficient Risch DE made undecided by the test hook:
// the outcome is a decline, never IsElementary = false.
func TestNo1e4HyperexpCallersDeclineOnUndecidedRDE(t *testing.T) {
	cases := []struct{ arg, src string }{
		{"x", "t/x"},           // constant eta: the Laurent route (integrateHyperexpLaurentTerm)
		{"x", "t/(x+1) + t^2"}, // constant eta, two exponents
		{"x^2", "t"},           // non-constant eta: IntegrateHyperexponentialPolynomial -> coupled
		{"x^2", "x*t + 1/x"},   // with a coefficient-field part
		{"x^3", "t^2/x"},
	}
	for _, tc := range cases {
		t.Run("exp("+tc.arg+")/"+tc.src, func(t *testing.T) {
			no1e4UndecidedRDE(t)
			fb := no1e4ExpField(t, tc.arg)
			res, _, _, err := no1e4Integrate(t, fb, tc.src)
			no1e4RequireDecline(t, tc.src, res, err)
		})
	}
}

// The same integrands without the hook: every coefficient Risch DE is decided to have no
// solution, so the verdict IS proved (Bronstein Thm 5.9.1) and must stay a verdict.
func TestNo1e4HyperexpDecidedNegativesKeepTheirVerdict(t *testing.T) {
	cases := []struct{ arg, src string }{
		{"x", "t/x"},           // ∫exp(x)/x = Ei(x)
		{"x", "t/(x+1) + t^2"}, // Ei(x+1)/e + exp(2x)/2
		{"x^2", "t"},           // ∫exp(x^2)
		{"x^2", "x*t + 1/x"},   // elementary: exp(x^2)/2 + log(x), checked as a positive below
		{"x^3", "t^2/x"},       // ∫exp(2x^3)/x
	}
	for _, tc := range cases {
		t.Run("exp("+tc.arg+")/"+tc.src, func(t *testing.T) {
			fb := no1e4ExpField(t, tc.arg)
			res, fNum, fDen, err := no1e4Integrate(t, fb, tc.src)
			if tc.src == "x*t + 1/x" {
				// x*exp(x^2) + 1/x = D(exp(x^2)/2 + log x): a decided POSITIVE, verified exactly.
				if err != nil || res == nil || !res.IsElementary {
					t.Fatalf("expected an elementary result, got %+v, %v", res, err)
				}
				if ok, msg := pqu2oExactlyVerified(t, res, fNum, fDen, fb.Field); !ok {
					t.Fatalf("wrong answer: %s", msg)
				}
				return
			}
			no1e4RequireDecidedNegative(t, tc.src, res, err)
		})
	}
}

// rischDEWithObstruction: an undecided Step 1 is never reported as a decided "no solution".
func TestNo1e4RischDEWithObstructionCarriesTheDecision(t *testing.T) {
	fb := no1e4ExpField(t, "x^2")
	D := fb.Field.DerivOp
	eta := pqu2oRF(t, fb, "2*x")
	g := rationalOne

	// Decided: Dy + 2x y = 1 has no solution in Q(x).
	_, err := RischDEWithObstruction(eta, g, D, fb.Field.GetSubField(), "x")
	if err == nil {
		t.Fatalf("expected no solution and no obstruction")
	}
	if !errors.Is(err, errRischDEDecidedNoSolution) || errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("decided negative not reported as one: %v", err)
	}

	// Undecided: the same equation with the solver left undecided.
	no1e4UndecidedRDE(t)
	res, err := RischDEWithObstruction(eta, g, D, fb.Field.GetSubField(), "x")
	if err == nil {
		if res.NoSolutionDecided {
			t.Fatalf("undecided Risch DE reported as decided: %+v", res)
		}
		return
	}
	if errors.Is(err, errRischDEDecidedNoSolution) {
		t.Fatalf("undecided Risch DE reported as decided: %v", err)
	}
	if !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("the undecided cause is not wrapped: %v", err)
	}
}

// coupledIntegrateTerm and fallbackCoupledIntegrate, one exponent at a time.
func TestNo1e4CoupledIntegrateTermVerdicts(t *testing.T) {
	fb := no1e4ExpField(t, "x^2")
	one := rationalOne
	x := pqu2oRF(t, fb, "x")

	// Decided (no hook): ∫exp(x^2) and ∫x^2*exp(x^2) are not elementary.
	for _, c := range []*RationalFunc{one, x.Mul(x)} {
		res, err := CoupledIntegrateTerm(c, 1, fb.Field, "t", 10)
		if err != nil || res == nil || res.IsElementary {
			t.Fatalf("c = %v: expected a decided negative, got %+v, %v", c, res, err)
		}
		res, err = fallbackCoupledIntegrate(c, 1, fb.Field, "t", 10)
		if err != nil || res == nil || res.IsElementary {
			t.Fatalf("fallback, c = %v: expected a decided negative, got %+v, %v", c, res, err)
		}
	}
	// Decided positive: ∫x*exp(x^2) = exp(x^2)/2.
	res, err := CoupledIntegrateTerm(x, 1, fb.Field, "t", 10)
	if err != nil || res == nil || !res.IsElementary {
		t.Fatalf("expected exp(x^2)/2, got %+v, %v", res, err)
	}

	// Undecided: every outcome is a decline.
	no1e4UndecidedRDE(t)
	for _, c := range []*RationalFunc{one, x.Mul(x), x.Inv()} {
		res, err := CoupledIntegrateTerm(c, 1, fb.Field, "t", 10)
		no1e4RequireDeclineCoupled(t, "CoupledIntegrateTerm", c, res, err)
		res, err = fallbackCoupledIntegrate(c, 1, fb.Field, "t", 10)
		no1e4RequireDeclineCoupled(t, "fallbackCoupledIntegrate", c, res, err)
	}
	// n = 0 is ∫c in the coefficient field and never needs the Risch DE: still decided.
	res, err = CoupledIntegrateTerm(x, 0, fb.Field, "t", 10)
	if err != nil || res == nil || !res.IsElementary {
		t.Fatalf("n = 0: expected ∫x = x^2/2, got %+v, %v", res, err)
	}
}

func no1e4RequireDeclineCoupled(t *testing.T, what string, c *RationalFunc, res *CoupledIntegrateResult, err error) {
	t.Helper()
	if err == nil {
		t.Fatalf("%s, c = %v: expected a decline, got %+v", what, c, res)
	}
	if !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("%s, c = %v: the decline does not wrap ErrRischDEUndecided: %v", what, c, err)
	}
}

// The constant-eta Laurent route on its own: an undecided term makes the route decline (false),
// it never consumes the term as non-elementary.
func TestNo1e4LaurentRouteDeclinesOnUndecidedRDE(t *testing.T) {
	fb := no1e4ExpField(t, "x")
	// Denominator x(x^2+1)*t: a Laurent polynomial with terms t^-1/x and t^2/(x^2+1), whose
	// Risch DEs Dy - y = 1/x and Dy + 2y = 1/(x^2+1) have no solution in Q(x).
	f := pqu2oRF(t, fb, "(1/x + t^3/(x^2+1))/t")
	fNum := PolyMVToPolyOverField(f.Num, "t")
	fDen := PolyMVToPolyOverField(f.Den, "t")

	res, ok, err := tryIntegrateHyperexponentialLaurent(fNum, fDen, fb.Field, "t")
	if err != nil || !ok || res == nil || res.IsElementary {
		t.Fatalf("decided: expected the Laurent route to prove non-elementarity, got %+v, %v, %v", res, ok, err)
	}

	no1e4UndecidedRDE(t)
	res, ok, err = tryIntegrateHyperexponentialLaurent(fNum, fDen, fb.Field, "t")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if ok && res != nil && !res.IsElementary {
		t.Fatalf("undecided: the Laurent route reported a non-elementary verdict")
	}
}

// ---------------------------------------------------------------------------------------------
// H3: primitive callers
// ---------------------------------------------------------------------------------------------

// no1e4EllipticLogField is Q(x)(y)(t) with y^2 = x^3 + 1 and t = log(x). Limited integration in
// Q(x)(y) is a search (limitedIntegrateAlgebraic) and the Chapter 7 driver does not treat an
// algebraic coefficient field, so (5.13) is decided there only by the solver of
// rde_algebraic_coefficient_hook.go.
func no1e4EllipticLogField(t *testing.T) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	mp := NewPolyOverFieldMonomial("y", rationalOne, 2).Sub(NewPolyOverFieldConst(x.Mul(x).Mul(x).Add(rationalOne)))
	if err := field.AddAlgebraicExtension(mp, "y"); err != nil {
		t.Fatal(err)
	}
	if err := field.AddLogExtension(x, "t"); err != nil {
		t.Fatal(err)
	}
	return field
}

// IntegratePrimitivePolynomial used to return Elementary = false whenever its limited
// integration search found nothing, e.g. for sqrt(x^3+1)*log(x). Nothing was proved. Over a radical the
// equation is now decided one power of y at a time (param_rde_radical.go), so the curve here is
// y^3 + x*y + 1 = 0, which is not a radical, with the general solver switched off.
func TestNo1e4PrimitiveUndecidedLimitedIntegrationDeclines(t *testing.T) {
	withoutAlgebraicCoefficientSolver(t)
	field := NewDifferentialField("x")
	mp := NewPolyOverFieldMonomial("y", rationalOne, 3).
		Add(NewPolyOverFieldMonomial("y", NewRationalFunc(NewPolyVar("x"), polyOne), 1)).
		Add(NewPolyOverFieldConst(rationalOne))
	if err := field.AddAlgebraicExtension(mp, "y"); err != nil {
		t.Fatal(err)
	}
	if err := field.AddLogExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "t"); err != nil {
		t.Fatal(err)
	}
	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	for _, coeff := range []*RationalFunc{y, y.Mul(x), y.Inv(), x.Div(y)} {
		p := NewPolyOverFieldMonomial("t", coeff, 1)
		r, err := IntegratePrimitivePolynomialWithField(p, field.DerivOp, field, "t")
		if err == nil {
			if !r.Elementary {
				t.Fatalf("%v: an undecided limited integration became a non-elementary verdict", p)
			}
			continue
		}
		if !errors.Is(err, ErrRischDEUndecided) {
			t.Fatalf("%v: the decline does not wrap ErrRischDEUndecided: %v", p, err)
		}
		res, err := Integrate(p, NewPolyOverFieldConst(rationalOne), field)
		no1e4RequireDecline(t, p.String(), res, err)
	}
}

// With the solver the same coefficients are PROVED not to be Db + c/x: b = B*y, B has no pole, and the leading
// degrees or divisibility by x^3+1 exclude a polynomial B.
func TestPrimitiveEllipticCoefficientIsProvedNonElementary(t *testing.T) {
	field := no1e4EllipticLogField(t)
	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	for _, coeff := range []*RationalFunc{y, y.Mul(x), y.Inv(), x.Div(y)} {
		p := NewPolyOverFieldMonomial("t", coeff, 1)
		r, err := IntegratePrimitivePolynomialWithField(p, field.DerivOp, field, "t")
		if err != nil || r.Elementary || r.Certificate == nil {
			t.Errorf("%v: got %+v, %v; want a certified negative", p, r, err)
		}
	}
}

// A coefficient the search does solve keeps its answer: (3x^2/(2y))*t = D(y)*t, whose integral is
// y*t - ∫y/x, so the polynomial reduction succeeds with b = y.
func TestNo1e4PrimitiveAlgebraicCoefficientStillSolved(t *testing.T) {
	field := no1e4EllipticLogField(t)
	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	a := NewRationalConst(big.NewRat(3, 2)).Mul(x).Mul(x).Div(y)
	p := NewPolyOverFieldMonomial("t", a, 1)
	r, err := IntegratePrimitivePolynomialWithField(p, field.DerivOp, field, "t")
	if err != nil || r == nil || !r.Elementary {
		t.Fatalf("expected a reduction, got %+v, %v", r, err)
	}
	// p - Dq must lie in k (degree 0 in t).
	Dq, err := field.DerivOp.DerivPolyOverField(r.Q)
	if err != nil {
		t.Fatal(err)
	}
	rem := normalizePolyOverFieldInput(p.Sub(Dq))
	if rem.Degree() > 0 {
		t.Fatalf("p - Dq = %v is not in k", rem)
	}
}

// A decided negative of (5.13) stays a verdict: for a = log(x)/(log(x)+1) and Dt = 1/(x(log(x)+1)),
// a - c*Dt has the residue x + c at log(x) = -1, never constant, so no b, c exist and
// log(x)*log(log(x)+1)/(log(x)+1) has no elementary integral (Bronstein p.158).
func TestNo1e4PrimitiveDecidedNegativeKeepsItsVerdict(t *testing.T) {
	fb := no1e4LogLogField(t, "1")
	res, _, _, err := no1e4Integrate(t, fb, "t1*t2/(t1+1)")
	no1e4RequireDecidedNegative(t, "log(x)*log(log(x)+1)/(log(x)+1)", res, err)
}

// ---------------------------------------------------------------------------------------------
// P3 (328du)
// ---------------------------------------------------------------------------------------------

// no1e4LogLogField is Q(x)(t1)(t2) with t1 = log(x) and t2 = log(t1 + shift).
func no1e4LogLogField(t *testing.T, shift string) *FieldBuilder {
	t.Helper()
	fb := NewFieldBuilder("x")
	if err := fb.Field.AddLogExtension(pqu2oRF(t, fb, "x"), "t1"); err != nil {
		t.Fatal(err)
	}
	if err := fb.Field.AddLogExtension(pqu2oRF(t, fb, "t1+("+shift+")"), "t2"); err != nil {
		t.Fatal(err)
	}
	return fb
}

// The exact pair the quadratic special case produced for the review's repro: with
// a = (t1+2)/(x(t1+1)) and Dt2 = 1/(x(t1+1)), b = 0 and c = t1 + 2 satisfy a = Db + c*Dt2 but
// Dc = 1/x ≠ 0, so it is NOT a solution of (5.13) (p.158), which needs c ∈ Const(k).
func TestNo1e4P3NonConstantPairIsNotASolution(t *testing.T) {
	fb := no1e4LogLogField(t, "1")
	D := fb.Field.DerivOp
	a := pqu2oRF(t, fb, "(t1+2)/(x*(t1+1))")
	Dt := pqu2oRF(t, fb, "1/(x*(t1+1))")
	if limitedIntegrateSolutionHolds(a, Dt, rationalZero, pqu2oRF(t, fb, "t1+2"), D, fb.Field) {
		t.Fatalf("(b, c) = (0, t1 + 2) accepted although Dc ≠ 0")
	}
	if !limitedIntegrateSolutionHolds(a, Dt, pqu2oRF(t, fb, "t1"), rationalOne, D, fb.Field) {
		t.Fatalf("the solution (b, c) = (t1, 1) was rejected")
	}

	// The historic strategy must not hand back the non-constant pair.
	b, c, ok, err := limitedIntegratePrimitiveLeadingCoeffByRDE(a, Dt, D, fb.Field)
	if err == nil && ok && !limitedIntegrateSolutionHolds(a, Dt, b, c, D, fb.Field) {
		t.Fatalf("limitedIntegratePrimitiveLeadingCoeffByRDE returned (b, c) = (%v, %v), not a solution of (5.13)", b, c)
	}
	b, c, ok, err = limitedIntegratePrimitiveLeadingCoeffWithField(a, Dt, D, "t2", fb.Field)
	if err != nil || !ok || !limitedIntegrateSolutionHolds(a, Dt, b, c, D, fb.Field) {
		t.Fatalf("expected a verified (b, c), got (%v, %v, %v, %v)", b, c, ok, err)
	}

	// solveQuadraticDE reads S, R as polynomials in x; a t1 coefficient is outside its ansatz.
	S := PolyMVToPolyOverField(pqu2oRF(t, fb, "x^2*(t1+1)^2").Num, "x")
	R := PolyMVToPolyOverField(pqu2oRF(t, fb, "t1+2").Num, "x")
	if _, cv, solved := solveQuadraticDE(S, R, D, "x"); solved {
		t.Fatalf("solveQuadraticDE solved with non-constant coefficients, c = %v", cv)
	}
}

// The review's repro and its family through the core, verified by exact differentiation in the
// tower: with u = log(log x + a), ∫(1/x + 1/(x(log x + a))) u = u^2/2 + log(x) u - log x + a u.
func TestNo1e4P3LogLogFamilyIntegrates(t *testing.T) {
	for _, shift := range []string{"1", "2", "3", "-1", "1/2", "-5/3"} {
		t.Run("a="+shift, func(t *testing.T) {
			fb := no1e4LogLogField(t, shift)
			src := "(1/x + 1/(x*(t1+(" + shift + "))))*t2"
			res, fNum, fDen, err := no1e4Integrate(t, fb, src)
			if err != nil || res == nil || !res.IsElementary {
				t.Fatalf("expected an elementary result, got %+v, %v", res, err)
			}
			if ok, msg := pqu2oExactlyVerified(t, res, fNum, fDen, fb.Field); !ok {
				t.Fatalf("wrong answer: %s\n%s", msg, FormatIntegrationResult(res, "t2"))
			}
		})
	}
}

// Derivatives of F = u^(k+1)/(k+1) + (k+1)*log(x)*u^k + s*log(x) with u = log(log x + a): the
// leading coefficient of each is a = Db + (k+1)c*Dt with b ∈ k and c constant (eq. (5.13)), and
// every one must integrate to a verified primitive, never cycle.
func TestNo1e4P3DerivativeFamilyIntegrates(t *testing.T) {
	for _, shift := range []string{"1", "2", "-3"} {
		for k := 1; k <= 3; k++ {
			fb := no1e4LogLogField(t, shift)
			kk := big.NewRat(int64(k), 1).String()
			k1 := big.NewRat(int64(k+1), 1).String()
			F := pqu2oRF(t, fb, "t2^"+k1+"/"+k1+" + "+k1+"*t1*t2^"+kk+" + 2*t1")
			f := fb.Field.DerivOp.DerivRationalFunc(F)
			fNum := PolyMVToPolyOverField(f.Num, "t2")
			fDen := PolyMVToPolyOverField(f.Den, "t2")
			t.Run("a="+shift+"/k="+kk, func(t *testing.T) {
				res, err := Integrate(fNum, fDen, fb.Field)
				if err != nil || res == nil || !res.IsElementary {
					t.Fatalf("expected an elementary result for D(%v), got %+v, %v", F, res, err)
				}
				if ok, msg := pqu2oExactlyVerified(t, res, fNum, fDen, fb.Field); !ok {
					t.Fatalf("wrong answer: %s\n%s", msg, FormatIntegrationResult(res, "t2"))
				}
			})
		}
	}
}

// Leading coefficients for which the quadratic ansatz sees a t1 coefficient and (5.13) has no
// constant-c solution: the core must decide or decline, never cycle and never answer wrongly.
func TestNo1e4P3NonConstantCandidateDeclinesInsteadOfCycling(t *testing.T) {
	for _, src := range []string{
		"t1*t2/(t1+1)",
		"x*t2/(t1+1)",
		"(t1^2+3)*t2/(x*(t1+1))",
		"t2^2/(t1+1)",
	} {
		t.Run(src, func(t *testing.T) {
			fb := no1e4LogLogField(t, "1")
			res, fNum, fDen, err := no1e4Integrate(t, fb, src)
			if err != nil {
				if strings.Contains(err.Error(), "recursive cycle") || strings.Contains(err.Error(), "exceeded max recursive calls") {
					t.Fatalf("the primitive reduction cycled: %v", err)
				}
				return
			}
			if res != nil && res.IsElementary {
				if ok, msg := pqu2oExactlyVerified(t, res, fNum, fDen, fb.Field); !ok {
					t.Fatalf("wrong answer: %s", msg)
				}
			}
		})
	}
}

// The public pipeline on the review's exact input: a verified answer, exit status success.
func TestNo1e4P3ReviewReproThroughService(t *testing.T) {
	for _, src := range []string{
		"(1/x + 1/(x*(log(x)+1)))*log(log(x)+1)",
		"(1/x + 1/(x*(log(x)+2)))*log(log(x)+2)",
	} {
		t.Run(src, func(t *testing.T) {
			out, err := IntegrateExpr(src, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if out.Status != IntegrationStatusSuccess || out.Certificate == nil || !out.Certificate.Verified {
				t.Fatalf("expected a verified answer, got status %s: %s", out.Status, out.Formatted)
			}
		})
	}
}

// The public pipeline on integrands whose exact core is undecided: no hard error and no
// non_elementary verdict. sqrt(x^3+1)*log(x) used to come back from the core as "not elementary"
// on a failed search; exp(x/2+exp(sqrt(2)*x)) on an undecided Risch DE. The core now declines with
// ErrRischDEUndecided, and the request's top-level call maps that to the undecided encoding.
func TestNo1e4UndecidedCoreIsNeverAPublicVerdict(t *testing.T) {
	for _, src := range []string{
		"sqrt(x^3+1)*log(x)",
		"x*sqrt(x^3+1)*log(x)",
		"exp(x/2+exp(sqrt(2)*x))",
	} {
		t.Run(src, func(t *testing.T) {
			out, err := IntegrateExpr(src, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr: hard error on an undecided integral: %v", err)
			}
			if out.Status == IntegrationStatusNonElementary || out.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("undecided integral reported as a proved non-elementary verdict: %s", out.Formatted)
			}
			if out.Status == IntegrationStatusSuccess && (out.Certificate == nil || !out.Certificate.Verified) {
				t.Fatalf("success without a verified certificate: %s", out.Formatted)
			}
			if got := publicIntegrationText(out); got == "Non-elementary integral" {
				t.Fatalf("public text claims non-elementarity: %s", got)
			}
		})
	}
	// The top-level mapping itself.
	if r, ok := undecidedTopLevelResult(rdeUndecidedError("test")); !ok || r == nil || r.IsElementary ||
		r.NonElementaryPart != nil || r.NonElementaryReason != "" || hasIntegratedStructure(r) {
		t.Fatalf("undecided error not mapped to the undecided encoding: %+v, %v", r, ok)
	}
	if _, ok := undecidedTopLevelResult(errors.New("some other failure")); ok {
		t.Fatalf("a non-undecided error was mapped")
	}
	if got := classifyIntegrationOutcome(&IntegrationOutcome{ExactResult: &IntegrationResult{IsElementary: false}, Formatted: "Non-elementary integral"}); got != IntegrationStatusUnsupported {
		t.Fatalf("undecided encoding classified as %s", got)
	}
}
