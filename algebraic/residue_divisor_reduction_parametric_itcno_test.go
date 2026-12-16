package algebraic

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for Ferratica-itcno: the parametric place reduction declines BEFORE its sigma
// search when no sigma passing G2 can have a place-reduction model, and tests the model at each
// sigma right after the radicand degree. Before the fix the RUBI row
// (f+g*x)/((d+e*x)*sqrt(-a+b*x^2+c*x^4)) called specialize 279,936 times (all of {1..6}^7), none of
// them usable: for y^2 = M the only model is the sqrt-cubic one, and G2 keeps deg M = 4.

// itcnoFixture builds  numer / (den * y^(d-1))  on y^d = M, i.e. numer*y/(den*M), through Hermite
// reduction and the residue polynomial exactly as IntegrateWithField does.
func itcnoFixture(t *testing.T, M *polynomial.PolyMV, d int, numer, den *polynomial.PolyMV) *lbk5Fixture {
	t.Helper()
	return lbk5Curve(t, M, d, numer, 1, den.Mul(M))
}

func itcnoInput(fx *lbk5Fixture) parametricResidueInput {
	return parametricResidueInput{A: fx.A, DPrime: fx.DPrime, den: fx.den, Rz: fx.Rz, f: fx.h, basis: fx.basis, D: fx.D, field: fx.field}
}

// itcnoPoly is sum_i coeffs[i] * x^i, each coefficient a polynomial in the parameters.
func itcnoPoly(coeffs ...*polynomial.PolyMV) *polynomial.PolyMV {
	x := i53aV("x")
	out := i53aC(0)
	pow := i53aC(1)
	for _, c := range coeffs {
		if c != nil {
			out = out.Add(c.Mul(pow))
		}
		pow = pow.Mul(x)
	}
	return out
}

// itcnoNoModelLinear is 7a - 6: a linear coefficient that is 1 at a = 1 and vanishes at no integer,
// with terms of both signs, so y^2 = x^3 + (7a-6) x + ... has no model at any sigma while the scan
// still has to search to find that out.
func itcnoNoModelLinear(a *polynomial.PolyMV) *polynomial.PolyMV {
	return i53aC(7).Mul(a).Sub(i53aC(6))
}

// TestParametricPlaceReduction_NoModelShapeDeclinesBeforeSearch: quartic radicands of 1, 3, 5 and 7
// parameters (the last one is the RUBI row), and a cube root of a quartic, decline with no sigma
// examined. The scan records a trial for every specialize call, so no trial means specialize never
// ran. Each fixture is checked to carry the advertised parameters and a parametric residue
// polynomial, so the scan is genuinely the one the log part reaches.
func TestParametricPlaceReduction_NoModelShapeDeclinesBeforeSearch(t *testing.T) {
	a, b, c, dd, e, f, g := i53aV("a"), i53aV("b"), i53aV("c"), i53aV("d"), i53aV("e"), i53aV("f"), i53aV("g")
	one, two, x := i53aC(1), i53aC(2), i53aV("x")
	cases := []struct {
		name     string
		M        *polynomial.PolyMV
		d        int
		numer    *polynomial.PolyMV
		den      *polynomial.PolyMV
		params   string
		wantDecl string
	}{
		{"1/((x+2)*sqrt(1+a*x^4))", itcnoPoly(one, nil, nil, nil, a), 2, one, x.Add(two), "a", "y^2 = M(x) with M squarefree of degree 4"},
		{"1/((x+d)*sqrt(a+c*x^4))", itcnoPoly(a, nil, nil, nil, c), 2, one, x.Add(dd), "a,c,d", "y^2 = M(x) with M squarefree of degree 4"},
		{"1/((d+e*x)*sqrt(a+b*x^2+c*x^4))", itcnoPoly(a, nil, b, nil, c), 2, one, dd.Add(e.Mul(x)), "a,b,c,d,e", "y^2 = M(x) with M squarefree of degree 4"},
		{"(f+g*x)/((d+e*x)*sqrt(-a+b*x^2+c*x^4))", itcnoPoly(a.Neg(), nil, b, nil, c), 2, f.Add(g.Mul(x)), dd.Add(e.Mul(x)), "a,b,c,d,e,f,g", "y^2 = M(x) with M squarefree of degree 4"},
		{"1/((x+d)*(a+b*x^4)^(2/3))", itcnoPoly(a, nil, nil, nil, b), 3, one, x.Add(dd), "a,b,d", "y^3 = M(x) with M squarefree of degree 4"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			fx := itcnoFixture(t, tc.M, tc.d, tc.numer, tc.den)
			in := itcnoInput(fx)
			if got := strings.Join(parametricCollectParams(in, "x", "y"), ","); got != tc.params {
				t.Fatalf("fixture parameters = %s, want %s", got, tc.params)
			}
			if !residuePolynomialHasParameterCoefficients(fx.Rz, fx.field) {
				t.Fatalf("residue polynomial %s is not parametric: the scan would never be reached", fx.Rz)
			}
			scan := scanParametricPlaceReduction(in)
			if scan.Certificate != nil {
				t.Fatalf("certified without a model: %s", scan.Certificate.Description)
			}
			if len(scan.Trials) != 0 {
				t.Fatalf("%d sigma examined, want none:\n%s", len(scan.Trials), i53aTrialsText(scan))
			}
			if !strings.Contains(scan.Decline, "no place-reduction model exists for "+tc.wantDecl) {
				t.Errorf("decline = %q, want the no-model shape decline for %s", scan.Decline, tc.wantDecl)
			}
			// The fallback the log part calls reports the same decline (ok=false, no certificate).
			if cert, ok := parametricPlaceReductionFallback(fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, fx.Rz); ok || cert != nil {
				t.Errorf("parametricPlaceReductionFallback returned ok=%v cert=%v, want a decline", ok, cert)
			}
		})
	}
}

// TestParametricPlaceReduction_TorsionOrderBoundKeepsNoModelSigmas: the torsion order bound reads
// sigmas without a model (quadraticTorsionParametricOrderBound accepts parametricSigmaNoModel), so
// the shape decline and the early model test must not reach it. Without the scan's flag the quartic
// context still builds and specialize still returns the specialization after G1-G4 and G6.
func TestParametricPlaceReduction_TorsionOrderBoundKeepsNoModelSigmas(t *testing.T) {
	a, c, dd, x := i53aV("a"), i53aV("c"), i53aV("d"), i53aV("x")
	fx := itcnoFixture(t, itcnoPoly(a, nil, nil, nil, c), 2, i53aC(1), x.Add(dd))
	in := itcnoInput(fx)
	in.skipInfinityResidues = true // as quadraticTorsionParametricOrderBound sets it
	ctx, why := newParametricReductionContext(in)
	if ctx == nil {
		t.Fatalf("the torsion order bound's context was declined: %s", why)
	}
	found := false
	for T := 1; T <= 3 && !found; T++ {
		parametricForEachShellPoint(len(ctx.gen.params), T, func(pt []int) bool {
			sigma := map[string]int{}
			for i, name := range ctx.gen.params {
				sigma[name] = pt[i]
			}
			spec, status, reason := ctx.specialize(sigma)
			if status != parametricSigmaNoModel {
				return false
			}
			if spec == nil || spec.Rz == nil || spec.Den == nil {
				t.Fatalf("sigma %v: no-model status without the specialization the torsion bound reads", sigma)
			}
			if strings.Contains(reason, "tested before") {
				t.Fatalf("sigma %v: the early model test ran without the scan's flag: %q", sigma, reason)
			}
			found = true
			return true
		})
	}
	if !found {
		t.Fatalf("no sigma in shells 1-3 reached the end-of-specialize model test")
	}
}

// TestParametricPlaceReduction_ModelShapePredicate checks placeReductionModelPossibleForShape against
// placeReductionModelAvailable itself: over every squarefree radicand with small integer
// coefficients, a curve with a model must have a shape the predicate allows (the predicate is a
// necessary condition, never a guess), and every allowed shape must have at least one model.
func TestParametricPlaceReduction_ModelShapePredicate(t *testing.T) {
	type shape struct{ d, deg int }
	models := map[shape]int{}
	tried := map[shape]int{}
	var walk func(deg, lo, hi int, coeffs []int64)
	walk = func(deg, lo, hi int, coeffs []int64) {
		if len(coeffs) == deg+1 {
			if coeffs[deg] == 0 {
				return
			}
			rat := make([]*big.Rat, len(coeffs))
			for i, v := range coeffs {
				rat[i] = big.NewRat(v, 1)
			}
			if !polyOverFieldIsSquarefree(polyOverFieldFromRatCoeffs("x", rat)) {
				return
			}
			M := i53aC(0)
			pow := i53aC(1)
			for _, v := range coeffs {
				M = M.Add(i53aC(v).Mul(pow))
				pow = pow.Mul(i53aV("x"))
			}
			for _, d := range []int{2, 3} {
				s := shape{d, deg}
				tried[s]++
				if !placeReductionModelAvailable(lbk5Extension(M, d)) {
					continue
				}
				models[s]++
				if !placeReductionModelPossibleForShape(d, deg) {
					t.Errorf("y^%d = %v has a model, but the predicate rules degree %d out", d, coeffs, deg)
				}
			}
			return
		}
		for v := lo; v <= hi; v++ {
			walk(deg, lo, hi, append(append([]int64(nil), coeffs...), int64(v)))
		}
	}
	for deg := 1; deg <= 4; deg++ {
		walk(deg, -2, 2, nil)
	}
	for deg := 5; deg <= 6; deg++ {
		walk(deg, -1, 1, nil)
	}
	for _, s := range []shape{{2, 3}, {3, 2}, {3, 3}} {
		if models[s] == 0 {
			t.Errorf("the predicate allows y^%d = M with deg M = %d, but none of %d samples has a model", s.d, s.deg, tried[s])
		}
	}
	for d := 1; d <= 5; d++ {
		for deg := 1; deg <= 8; deg++ {
			allowed := (d == 2 && deg == 3) || (d == 3 && (deg == 2 || deg == 3))
			if got := placeReductionModelPossibleForShape(d, deg); got != allowed {
				t.Errorf("placeReductionModelPossibleForShape(%d, %d) = %v, want %v", d, deg, got, allowed)
			}
		}
	}
	// monicQuadraticSqrt models the cube root of (x^2+1)^2, a radicand G2 rejects as not squarefree:
	// that is why degree 4 is excluded for d = 3.
	sq := itcnoPoly(i53aC(1), nil, i53aC(1))
	if !placeReductionModelAvailable(lbk5Extension(sq.Mul(sq), 3)) {
		t.Errorf("y^3 = (x^2+1)^2 lost its monicQuadraticSqrt model; revisit the d = 3 degree-4 case")
	}
	t.Logf("models found per (d, deg M): %v of %v squarefree radicands", models, tried)
}

// TestParametricPlaceReduction_ModelTestedBeforeCostlyChecks: on y^2 = x^3 + (7a-6) x - b the
// depressed linear term is 7a - 6, nonzero at every integer point, so no sigma has a model; the shape
// itself (deg M = 3) allows one, and the sign test of Ferratica-b0o0q does not decide a
// coefficient with terms of both signs (it proved the earlier fixture x^3 + a x - b model-less
// before the search), so the context builds. With the scan's flag the model is tested
// right after the radicand degree: at (a,b,c) = (1,2,1) the pole x = c = 1 is a root of M, which
// G3 rejects without the flag, and the flag reports the missing model first. The whole scan then
// tries no sigma and ends in the search-budget decline.
func TestParametricPlaceReduction_ModelTestedBeforeCostlyChecks(t *testing.T) {
	a, b, c, x := i53aV("a"), i53aV("b"), i53aV("c"), i53aV("x")
	fx := itcnoFixture(t, itcnoPoly(b.Neg(), itcnoNoModelLinear(a), nil, i53aC(1)), 2, i53aC(1), x.Sub(c))
	if !fx.infinityIsZero {
		t.Fatalf("the fixture must have provably zero residues at infinity")
	}
	sigma := map[string]int{"a": 1, "b": 2, "c": 1}

	plain, why := newParametricReductionContext(itcnoInput(fx))
	if plain == nil {
		t.Fatalf("context without the flag: %s", why)
	}
	if _, status, reason := plain.specialize(sigma); status != parametricSigmaBad || !strings.Contains(reason, "G3") {
		t.Fatalf("without the flag, sigma %v: status %v %q, want bad at G3", sigma, status, reason)
	}

	in := itcnoInput(fx)
	in.requirePlaceReductionModel = true
	ctx, why := newParametricReductionContext(in)
	if ctx == nil {
		t.Fatalf("a degree-3 radicand must pass the shape test: %s", why)
	}
	spec, status, reason := ctx.specialize(sigma)
	if status != parametricSigmaNoModel || spec != nil || !strings.Contains(reason, "tested before G2-G6") {
		t.Fatalf("with the flag, sigma %v: status %v spec %v %q, want the early no-model status", sigma, status, spec != nil, reason)
	}

	scan := scanParametricPlaceReduction(itcnoInput(fx))
	if scan.Certificate != nil {
		t.Fatalf("certified without a model: %s", scan.Certificate.Description)
	}
	if len(scan.Trials) == 0 || !strings.Contains(scan.Decline, "search budget") {
		t.Fatalf("want a full search ending in the budget decline; got %d trials, decline %q", len(scan.Trials), scan.Decline)
	}
	for _, tr := range scan.Trials {
		if tr.Status == parametricSigmaGood || len(tr.Orders) > 0 {
			t.Fatalf("sigma (%s) was tried without a model", tr.Rendered)
		}
		if tr.Status == parametricSigmaNoModel && !strings.Contains(tr.Reason, "tested before G2-G6") {
			t.Errorf("sigma (%s): no-model status from the late test: %q", tr.Rendered, tr.Reason)
		}
	}
}

// TestParametricPlaceReduction_ExaminedBudget: every examined sigma counts against the examined
// budget, whatever its status, and exhausting it is a decline. The default budget leaves every
// search with n <= 5 parameters whole (6^5 points) and covers the shells T <= 4 at n = 7.
func TestParametricPlaceReduction_ExaminedBudget(t *testing.T) {
	pow := func(b, e int) int {
		out := 1
		for i := 0; i < e; i++ {
			out *= b
		}
		return out
	}
	if pow(parametricReductionMaxShell, 5) > parametricReductionExaminedBudget || pow(4, 7) > parametricReductionExaminedBudget {
		t.Fatalf("examined budget %d no longer covers {1..%d}^5 and {1..4}^7", parametricReductionExaminedBudget, parametricReductionMaxShell)
	}
	a, b, c, x := i53aV("a"), i53aV("b"), i53aV("c"), i53aV("x")
	fx := itcnoFixture(t, itcnoPoly(b.Neg(), itcnoNoModelLinear(a), nil, i53aC(1)), 2, i53aC(1), x.Sub(c))

	capped := scanParametricPlaceReductionWithBudget(itcnoInput(fx), 50)
	if capped.Certificate != nil || len(capped.Trials) != 50 {
		t.Fatalf("budget 50: %d trials, certificate %v; want exactly 50 trials and a decline", len(capped.Trials), capped.Certificate != nil)
	}
	if !strings.Contains(capped.Decline, "50 sigma examined (examined budget 50)") || !strings.Contains(capped.Decline, "not a verdict") {
		t.Errorf("budget 50: decline = %q, want the examined-budget decline", capped.Decline)
	}

	full := scanParametricPlaceReduction(itcnoInput(fx))
	if want := pow(parametricReductionMaxShell, 3); len(full.Trials) != want {
		t.Fatalf("default budget, 3 parameters: %d trials, want all %d points", len(full.Trials), want)
	}
	if !strings.Contains(full.Decline, "shells up to T=") {
		t.Errorf("default budget, 3 parameters: decline = %q, want the shell decline", full.Decline)
	}
}

// TestParametricPlaceReduction_ExaminedBudgetBoundary: a certificate found on the k-th examined sigma
// survives an examined budget of exactly k, and a budget of k-1 declines on the examined budget
// without one. The i53a general family certifies at its first good sigma.
func TestParametricPlaceReduction_ExaminedBudgetBoundary(t *testing.T) {
	in := i53aGeneral(t, false).input()
	full := scanParametricPlaceReduction(in)
	k := len(full.Trials)
	if full.Certificate == nil || k < 2 {
		t.Fatalf("full scan: %d trials, certificate %v; want a certificate after at least 2 trials", k, full.Certificate != nil)
	}
	atK := scanParametricPlaceReductionWithBudget(in, k)
	if atK.Certificate == nil || len(atK.Trials) != k {
		t.Fatalf("budget %d: %d trials, certificate %v; want the certificate on the last examined sigma", k, len(atK.Trials), atK.Certificate != nil)
	}
	if atK.Decline != "" {
		t.Errorf("budget %d: a certified scan carries a decline %q", k, atK.Decline)
	}
	below := scanParametricPlaceReductionWithBudget(in, k-1)
	if below.Certificate != nil || len(below.Trials) != k-1 {
		t.Fatalf("budget %d: %d trials, certificate %v; want %d trials and no certificate", k-1, len(below.Trials), below.Certificate != nil, k-1)
	}
	if !strings.Contains(below.Decline, fmt.Sprintf("(examined budget %d)", k-1)) || !strings.Contains(below.Decline, "not a verdict") {
		t.Errorf("budget %d: decline = %q, want the examined-budget decline", k-1, below.Decline)
	}
}

// TestParametricPlaceReduction_ModelShapesStillSearch: the shapes with a possible model keep their
// search. y^2 = x^3 + a (sqrt-cubic model at every sigma), y^3 = x^2 + a (weierstrassDeg2Model) and
// the cubic family of i53a (y^3 = a + b x^3) all build the scan's context, and at a sigma whose
// curve has a model, none is turned away for a missing one.
func TestParametricPlaceReduction_ModelShapesStillSearch(t *testing.T) {
	a, c, x := i53aV("a"), i53aV("c"), i53aV("x")
	fixtures := []struct {
		name  string
		in    parametricResidueInput
		sigma map[string]int // a point whose specialized curve has a model
		curve string
	}{
		{"1/((x-c)*sqrt(x^3+a))", itcnoInput(itcnoFixture(t, itcnoPoly(a, nil, nil, i53aC(1)), 2, i53aC(1), x.Sub(c))),
			map[string]int{"a": 1, "c": 1}, "y^2 = x^3 + 1 (sqrt-cubic model)"},
		{"1/((x-c)*(x^2+a)^(2/3))", itcnoInput(itcnoFixture(t, itcnoPoly(a, nil, i53aC(1)), 3, i53aC(1), x.Sub(c))),
			map[string]int{"a": 1, "c": 1}, "y^3 = x^2 + 1 (weierstrassDeg2Model)"},
		{"(a+b*x^3)^(1/3)/(c+d*x^3)^2", i53aGeneral(t, false).input(),
			map[string]int{"a": 1, "b": 2, "c": 2, "d": 1}, "y^3 = 1 + 2x^3 (the certifying sigma of CertifiesCubicFamily)"},
	}
	for _, fxc := range fixtures {
		in := fxc.in
		in.requirePlaceReductionModel = true
		ctx, why := newParametricReductionContext(in)
		if ctx == nil {
			t.Errorf("%s: the scan's context declined although a model is possible: %s", fxc.name, why)
			continue
		}
		_, status, reason := ctx.specialize(fxc.sigma)
		if status == parametricSigmaNoModel {
			t.Errorf("%s: %s has a model, but sigma %v was turned away: %q", fxc.name, fxc.curve, fxc.sigma, reason)
		}
	}
}
