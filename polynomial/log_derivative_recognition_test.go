package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

// ─── timeout-guarded wrappers ──────────────────────────────────────────────
//
// baseFieldRothsteinTragerResidues exists specifically to avoid calling into
// integrateBaseCase's non-terminating symbolic-root GCD path (see its doc
// comment). Every call in this file that previously could reach that path is
// wrapped with parallelLoadTimeout so a regression shows up as a test failure
// instead of a wedged shard.

func isDerivativeOfLogWithTimeout(t *testing.T, f *RationalFunc, D *DiffOperator, d time.Duration) (*RationalFunc, bool) {
	t.Helper()
	type result struct {
		u  *RationalFunc
		ok bool
	}
	ch := make(chan result, 1)
	go func() {
		u, ok := IsDerivativeOfLog(f, D)
		ch <- result{u, ok}
	}()
	eff := parallelLoadTimeout(d)
	select {
	case r := <-ch:
		return r.u, r.ok
	case <-time.After(eff):
		t.Fatalf("TIMEOUT (%v) in IsDerivativeOfLog(%v)", eff, f)
		return nil, false
	}
}

func baseFieldResiduesWithTimeout(t *testing.T, f *RationalFunc, D *DiffOperator, baseVar string, d time.Duration) (*PolyOverField, *PolyOverField, []*big.Rat, rtResidueDecision) {
	t.Helper()
	type result struct {
		a, den   *PolyOverField
		roots    []*big.Rat
		decision rtResidueDecision
	}
	ch := make(chan result, 1)
	go func() {
		a, den, roots, decision := baseFieldRothsteinTragerResidues(f, D, baseVar)
		ch <- result{a, den, roots, decision}
	}()
	eff := parallelLoadTimeout(d)
	select {
	case r := <-ch:
		return r.a, r.den, r.roots, r.decision
	case <-time.After(eff):
		t.Fatalf("TIMEOUT (%v) in baseFieldRothsteinTragerResidues(%v)", eff, f)
		return nil, nil, nil, rtResiduesUndecided
	}
}

func findExactScaleWithTimeout(t *testing.T, f *RationalFunc, D *DiffOperator, d time.Duration) (int, *RationalFunc, radicalLogDerivativeDecision) {
	t.Helper()
	type result struct {
		q        int
		u        *RationalFunc
		decision radicalLogDerivativeDecision
	}
	ch := make(chan result, 1)
	go func() {
		q, u, decision := findExactPositiveIntegerScaleLogDerivative(f, D)
		ch <- result{q, u, decision}
	}()
	eff := parallelLoadTimeout(d)
	select {
	case r := <-ch:
		return r.q, r.u, r.decision
	case <-time.After(eff):
		t.Fatalf("TIMEOUT (%v) in findExactPositiveIntegerScaleLogDerivative(%v)", eff, f)
		return 0, nil, radicalLogDerivativeInconclusive
	}
}

func requireVerifiedLogDerivative(t *testing.T, f, u *RationalFunc, D *DiffOperator) {
	t.Helper()
	if u == nil || u.IsZero() {
		t.Fatalf("expected a nonzero witness u")
	}
	got := D.DerivRationalFunc(u).Div(u).Simplify()
	want := f.Simplify()
	if !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("D(u)/u != f: got=%v want=%v (u=%v)", got, want, u)
	}
}

// ─── regression: the hang itself ───────────────────────────────────────────

// TestBaseFieldRothsteinTragerResidues_ParametricRegressionHang is the exact
// hang reproducer from the bug report: integrateBaseCase's LRT residue
// reduction performs symbolic-root GCDs over K(z) that do not terminate for
// this input (Ferratica-ue6m). The resultant r(z) = res_x(d, a-z*d')
// normalizes to (z-q)^2*(z+p)^2, whose coefficients are non-constant in the
// parameters p, q -- a cheap, terminating proof that f is not Dv/v.
func TestBaseFieldRothsteinTragerResidues_ParametricRegressionHang(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	f := mustParseRational(t, "2*q*d*x/(c+d*x^2) - 2*p*b*x/(a+b*x^2)")

	_, _, _, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
	if decision != rtResiduesNotRational {
		t.Fatalf("expected rtResiduesNotRational, got %v", decision)
	}

	if _, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second); ok {
		t.Fatalf("expected IsDerivativeOfLog to reject the hanging parametric input")
	}
}

// ─── same family, variations that must also come back false ───────────────

func TestIsDerivativeOfLog_ParametricRegressionVariations(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	cases := []struct {
		name string
		expr string
	}{
		{"single_parametric_residue_q_over_linear", "q/(x-a)"},
		{"single_parametric_residue_quadratic", "2*q*d*x/(c+d*x^2)"},
		{"one_integer_one_parametric_residue", "2*q*d*x/(c+d*x^2) - 2*b*x/(a+b*x^2)"},
		{"two_parametric_residues", "2*q*d*x/(c+d*x^2) - 4*p*b*x/(a+b*x^2)"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f := mustParseRational(t, tc.expr)

			_, _, _, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
			if decision != rtResiduesNotRational {
				t.Fatalf("%s: expected rtResiduesNotRational, got %v", tc.expr, decision)
			}

			if _, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second); ok {
				t.Fatalf("%s: expected IsDerivativeOfLog to return false", tc.expr)
			}
		})
	}
}

// ─── positive parametric cases: all residues integers, u must verify exactly ─

func TestIsDerivativeOfLog_ParametricPositiveCases(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	cases := []string{
		"2*d*x/(c+d*x^2) - 4*b*x/(a+b*x^2)",
		"3/(x-a) - 2/(x+b)",
		"2*x/(x^2+c)",
		"2/x",
	}

	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			f := mustParseRational(t, expr)

			_, _, _, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
			if decision != rtResiduesRational {
				t.Fatalf("%s: expected rtResiduesRational, got %v", expr, decision)
			}

			u, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second)
			if !ok {
				t.Fatalf("%s: expected IsDerivativeOfLog to succeed", expr)
			}
			requireVerifiedLogDerivative(t, f, u, D)
		})
	}
}

// ─── non-integer rational residue: false at scale 1, Solved at the LCM scale ─

func TestFindExactPositiveIntegerScaleLogDerivative_NonIntegerResidue(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	cases := []string{
		"1/(2*x)",
		"d*x/(c+d*x^2)",
	}

	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			f := mustParseRational(t, expr)

			if _, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second); ok {
				t.Fatalf("%s: expected IsDerivativeOfLog to return false (non-integer residue)", expr)
			}

			q, u, decision := findExactScaleWithTimeout(t, f, D, 30*time.Second)
			if decision != radicalLogDerivativeSolved {
				t.Fatalf("%s: expected radicalLogDerivativeSolved, got %v", expr, decision)
			}
			if q != 2 {
				t.Fatalf("%s: expected q=2, got %d", expr, q)
			}
			scaled := NewRationalConst(big.NewRat(int64(q), 1)).Mul(f).Simplify()
			requireVerifiedLogDerivative(t, scaled, u, D)
		})
	}
}

// ─── radical parametric: no rational scale exists ──────────────────────────

func TestFindExactPositiveIntegerScaleLogDerivative_RadicalNoSolution(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	f := mustParseRational(t, "p/(x+a)")

	_, _, decision := findExactScaleWithTimeout(t, f, D, 30*time.Second)
	if decision != radicalLogDerivativeNoSolution {
		t.Fatalf("expected radicalLogDerivativeNoSolution, got %v", decision)
	}
}

// ─── not simple / nonzero polynomial part ──────────────────────────────────

func TestIsDerivativeOfLog_NotSimpleAndPolynomialPart(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	t.Run("not_simple_double_pole", func(t *testing.T) {
		f := mustParseRational(t, "1/x^2")

		_, _, _, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
		if decision != rtResiduesNotRational {
			t.Fatalf("expected rtResiduesNotRational, got %v", decision)
		}
		if _, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second); ok {
			t.Fatalf("expected IsDerivativeOfLog to return false for 1/x^2")
		}
	})

	t.Run("nonzero_polynomial_part", func(t *testing.T) {
		f := mustParseRational(t, "1 + 1/x")

		_, _, _, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
		if decision != rtResiduesNotRational {
			t.Fatalf("expected rtResiduesNotRational, got %v", decision)
		}
		if _, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second); ok {
			t.Fatalf("expected IsDerivativeOfLog to return false for 1 + 1/x")
		}
	})
}

// ─── Undecided precondition: a variable other than baseVar is not D-constant ─

func TestBaseFieldRothsteinTragerResidues_UndecidedPrecondition(t *testing.T) {
	// D(x) = 1, D(s) = 1/x: s is not a constant of this derivation, so the
	// helper's preconditions are not met and it must decline rather than
	// silently mishandle a tower it wasn't built for. IsDerivativeOfLog's
	// result on this input is deliberately not asserted here: only the
	// helper's own Undecided contract is under test.
	//
	// (Note: mustParseRational uses "t" internally as BuildPolyOverField's
	// scaffold main variable, so the extra tower variable here is named "s"
	// to avoid colliding with that machinery.)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"s": NewRationalFunc(polyOne, NewPolyVar("x")),
		},
	}
	f := mustParseRational(t, "1/(x+s)")

	_, _, _, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
	if decision != rtResiduesUndecided {
		t.Fatalf("expected rtResiduesUndecided, got %v", decision)
	}
}

// ─── round 2: specialization + exact certificate ───────────────────────────

// requireRatSetEqual compares got against want as SETS of *big.Rat (roots come
// back from a Go map, so order is not meaningful).
func requireRatSetEqual(t *testing.T, got []*big.Rat, want ...*big.Rat) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("expected %d distinct roots %v, got %d: %v", len(want), want, len(got), got)
	}
	remaining := append([]*big.Rat{}, want...)
	for _, g := range got {
		found := -1
		for i, w := range remaining {
			if w != nil && g.Cmp(w) == 0 {
				found = i
				break
			}
		}
		if found == -1 {
			t.Fatalf("unexpected root %v not in expected set %v (got=%v)", g, want, got)
		}
		remaining = append(remaining[:found], remaining[found+1:]...)
	}
}

// TestBaseFieldRothsteinTragerResidues_DegreeFiveParametric is the degree-5,
// 6-parameter case measured by the coordinator: computing the resultant
// res_x(den, a-z*d') directly over Q(a,b,c,d,p,q)[z] took 6.35s, and this
// helper is called dozens of times per integral of
// (a+b*x^2)^p*(c+d*x^2)^q -- the specialization-based test must reject it
// fast. The residues are q (a free parameter, from 2*q*d*x/(c+d*x^2)), -2*p
// (from -4*p*b*x/(a+b*x^2)) and -1 (from -1/x): two of the three are honest
// free parameters, not rational numbers.
func TestBaseFieldRothsteinTragerResidues_DegreeFiveParametric(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	f := mustParseRational(t, "2*q*d*x/(c+d*x^2) - 4*p*b*x/(a+b*x^2) - 1/x")

	_, _, _, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
	if decision != rtResiduesNotRational {
		t.Fatalf("expected rtResiduesNotRational, got %v", decision)
	}
	if _, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second); ok {
		t.Fatalf("expected IsDerivativeOfLog to reject the degree-5 parametric input")
	}
}

// TestBaseFieldRothsteinTragerResidues_CertificatePathIntegerResidues exercises
// the exact certificate (step A5) on a genuinely parametric denominator whose
// residues (1, -2, 3) are nonetheless parameter-independent integers: "a" does
// double duty as both a coefficient of (a+b*x^2) and the pole location of
// 3/(x-a), which is a legitimate reuse, not a degeneracy.
func TestBaseFieldRothsteinTragerResidues_CertificatePathIntegerResidues(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	f := mustParseRational(t, "2*d*x/(c+d*x^2) - 4*b*x/(a+b*x^2) + 3/(x-a)")

	_, _, roots, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
	if decision != rtResiduesRational {
		t.Fatalf("expected rtResiduesRational, got %v", decision)
	}
	requireRatSetEqual(t, roots, big.NewRat(1, 1), big.NewRat(-2, 1), big.NewRat(3, 1))

	u, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second)
	if !ok {
		t.Fatalf("expected IsDerivativeOfLog to succeed")
	}
	requireVerifiedLogDerivative(t, f, u, D)
}

// TestBaseFieldRothsteinTragerResidues_CertificatePathNonIntegerResidues has
// residues {1/2, 1}: rational but not integer, so IsDerivativeOfLog must
// reject f itself while findExactPositiveIntegerScaleLogDerivative solves the
// scaled (n=2) problem via the certificate-derived roots.
func TestBaseFieldRothsteinTragerResidues_CertificatePathNonIntegerResidues(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	f := mustParseRational(t, "d*x/(c+d*x^2) + 1/(x-a)")

	_, _, roots, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
	if decision != rtResiduesRational {
		t.Fatalf("expected rtResiduesRational, got %v", decision)
	}
	requireRatSetEqual(t, roots, big.NewRat(1, 2), big.NewRat(1, 1))

	if _, ok := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second); ok {
		t.Fatalf("expected IsDerivativeOfLog to return false (non-integer residue)")
	}

	q, u, scaleDecision := findExactScaleWithTimeout(t, f, D, 30*time.Second)
	if scaleDecision != radicalLogDerivativeSolved {
		t.Fatalf("expected radicalLogDerivativeSolved, got %v", scaleDecision)
	}
	if q != 2 {
		t.Fatalf("expected q=2, got %d", q)
	}
	scaled := NewRationalConst(big.NewRat(int64(q), 1)).Mul(f).Simplify()
	requireVerifiedLogDerivative(t, scaled, u, D)
}

// TestBaseFieldRothsteinTragerResidues_CertificateDirectCases exercises the
// certificate machinery directly: a repeated-but-rational residue, an
// irrational (in the parameter) residue, and a parameter that only moves a
// pole without affecting any residue.
func TestBaseFieldRothsteinTragerResidues_CertificateDirectCases(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	t.Run("repeated_residue_one_parameter", func(t *testing.T) {
		// 2*x/(x^2-c) = D(x^2-c)/(x^2-c): residue 1 at both roots of x^2-c.
		f := mustParseRational(t, "2*x/(x^2-c)")
		_, _, roots, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
		if decision != rtResiduesRational {
			t.Fatalf("expected rtResiduesRational, got %v", decision)
		}
		requireRatSetEqual(t, roots, big.NewRat(1, 1))
	})

	t.Run("irrational_residue_in_parameter", func(t *testing.T) {
		// (2*x+c)/(x^2-c) has residues 1 +/- sqrt(c)/2 at the roots +/-sqrt(c) of
		// x^2-c: genuinely irrational functions of the parameter c, not rational
		// numbers -- two specializations of c must give different chi.
		f := mustParseRational(t, "(2*x+c)/(x^2-c)")
		_, _, _, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
		if decision != rtResiduesNotRational {
			t.Fatalf("expected rtResiduesNotRational, got %v", decision)
		}
	})

	t.Run("parameter_only_moves_pole_not_residue", func(t *testing.T) {
		// x/(x^2-2) has fixed (parameter-free) residue 1/2 at +/-sqrt(2);
		// 1/(x-a) has residue 1 at x=a for ANY a. The parameter a changes where
		// the third pole sits but never what any residue equals.
		f := mustParseRational(t, "x/(x^2-2) + 1/(x-a)")
		_, _, roots, decision := baseFieldResiduesWithTimeout(t, f, D, "x", 30*time.Second)
		if decision != rtResiduesRational {
			t.Fatalf("expected rtResiduesRational, got %v", decision)
		}
		requireRatSetEqual(t, roots, big.NewRat(1, 2), big.NewRat(1, 1))
	})
}

// TestIsDerivativeOfLog_Memoization checks that the memoizing wrapper returns
// identical results across repeated calls on the same (f, D), including after
// an explicit cache reset (which must simply force a recompute, not change the
// answer -- IsDerivativeOfLog is a pure function of its arguments).
func TestIsDerivativeOfLog_Memoization(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	f := mustParseRational(t, "2*q*d*x/(c+d*x^2) - 2*p*b*x/(a+b*x^2)")

	requireSameLogDerivativeResult := func(u1 *RationalFunc, ok1 bool, u2 *RationalFunc, ok2 bool) {
		t.Helper()
		if ok1 != ok2 {
			t.Fatalf("expected identical ok across calls, got %v then %v", ok1, ok2)
		}
		if (u1 == nil) != (u2 == nil) {
			t.Fatalf("expected identical nilness of u across calls: %v vs %v", u1, u2)
		}
		if u1 != nil && u2 != nil && !u1.Sub(u2).Simplify().IsZero() {
			t.Fatalf("expected identical u across calls, got %v then %v", u1, u2)
		}
	}

	u1, ok1 := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second)
	u2, ok2 := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second)
	requireSameLogDerivativeResult(u1, ok1, u2, ok2)

	resetLogDerivativeCacheForTest()

	u3, ok3 := isDerivativeOfLogWithTimeout(t, f, D, 30*time.Second)
	requireSameLogDerivativeResult(u1, ok1, u3, ok3)
}

// integrateStringWithParamsWithTimeout calls IntegrateStringWithParams with a
// hard timeout, failing the test on either an error or a timeout.
func integrateStringWithParamsWithTimeout(t *testing.T, expr, variable string, params []string, d time.Duration) string {
	t.Helper()
	type result struct {
		s   string
		err error
	}
	ch := make(chan result, 1)
	go func() {
		s, err := IntegrateStringWithParams(expr, variable, params)
		ch <- result{s, err}
	}()
	eff := parallelLoadTimeout(d)
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateStringWithParams(%q) error: %v", expr, r.err)
		}
		return r.s
	case <-time.After(eff):
		t.Fatalf("TIMEOUT (%v) integrating %s", eff, expr)
		return ""
	}
}

// TestAppellHang_NonElementaryWithinBudget is the end-to-end regression for
// Ferratica-ue6m: integrating (a+b*x^2)^p*(c+d*x^2)^q never finished
// (RUBI case 340, ~700 MB/s allocation for 30+ minutes) because
// IsDerivativeOfLog ran residue reduction with symbolic roots before
// Bronstein's integer-residue test. The correct answer is non-elementary
// (RUBI's own answer is an AppellF1):
//
// With t2 = (a+b*x^2)^p and t4 = (c+d*x^2)^q transcendental monomials (p, q
// are not integers), the integral of t2*t4 is elementary iff
//
//	Dy + (2*d*q*x/(c+d*x^2)) * y = t2
//
// has a solution y in K(x, t2) (Bronstein Sect. 5.9). The degree bound gives
// y = s*t2 with s in K(x), and then
//
//	Ds + (2*b*p*x/(a+b*x^2) + 2*d*q*x/(c+d*x^2)) * s = 1.
//
// A pole of s of order m at a root of a+b*x^2 would need m = p, and at a root
// of c+d*x^2 would need m = q, so s is a polynomial. The coefficient has
// simple poles at those four roots that the right-hand side 1 does not, so s
// vanishes at all of them and deg(s) >= 4; but at infinity the left side has
// degree deg(s) - 1 with leading coefficient (deg(s) + 2p + 2q)*lc(s) != 0,
// forcing deg(s) = 1. No s exists, so the integral is provably non-elementary.
func TestAppellHang_NonElementaryWithinBudget(t *testing.T) {
	result := integrateStringWithParamsWithTimeout(
		t, "(a+b*x^2)^p*(c+d*x^2)^q", "x",
		[]string{"a", "b", "c", "d", "p", "q"},
		120*time.Second,
	)
	assertNonElementaryOrCertifiedAppellF1(t, "(a+b*x^2)^p*(c+d*x^2)^q", result)
}

// assertNonElementaryOrCertifiedAppellF1 accepts the non-elementary verdict these tests were
// written for, or the Appell F1 antiderivative the post-failure fallback emits for symbolic
// exponents since Ferratica-cgs9b (a special-function answer, not an elementary one),
// provided the branch-aware complex-AD certificate holds for it.
func assertNonElementaryOrCertifiedAppellF1(t *testing.T, expr, result string) {
	t.Helper()
	if IsNoElementaryAnswerOutput(result) {
		return
	}
	if !strings.Contains(result, "AppellF1(") {
		t.Fatalf("%s: expected a Non-elementary result or an Appell F1 antiderivative, got %q", expr, result)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(expr, result, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Fatalf("%s: Appell F1 answer %q is not certified: %+v", expr, result, ver)
	}
}

// TestAppellHang_FamilyVariationsNonElementary covers the same obstruction in
// the two related shapes the coordinator flagged: dividing by (c+d*x^2) or
// (c+d*x^2)^2 instead of multiplying by (c+d*x^2)^q does not change the
// underlying non-integer-order-pole obstruction.
func TestAppellHang_FamilyVariationsNonElementary(t *testing.T) {
	cases := []struct {
		name string
		expr string
	}{
		{"quotient_single", "(a+b*x^2)^p/(c+d*x^2)"},
		{"quotient_squared", "(a+b*x^2)^p/(c+d*x^2)^2"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			result := integrateStringWithParamsWithTimeout(
				t, tc.expr, "x", []string{"a", "b", "c", "d", "p"}, 60*time.Second,
			)
			assertNonElementaryOrCertifiedAppellF1(t, tc.expr, result)
		})
	}
}

// TestAppellHang_ElementaryFamilyMemberStillIntegrates guards the other side of the
// ue6m change: the same RDE machinery, now deciding log-derivative questions by the
// resultant test, must still find the antiderivative when the exponents make the
// integral elementary (RUBI case 348, answer x*(c+d*x^2)^(a*d/(2*b*c-2*a*d)) /
// (a*c*(a+b*x^2)^(b*c/(2*b*c-2*a*d)))). The rendered primitive is checked by complex
// forward-mode differentiation at two parameter points where both exponents are
// non-integers, with samples off the real axis (Im x = 0.1) so no branch cut is hit.
func TestAppellHang_ElementaryFamilyMemberStillIntegrates(t *testing.T) {
	const integrand = "(a+b*x^2)^(-1-b*c/(2*b*c-2*a*d))*(c+d*x^2)^(-1+a*d/(2*b*c-2*a*d))"
	result := integrateStringWithParamsWithTimeout(
		t, integrand, "x", []string{"a", "b", "c", "d"}, 60*time.Second,
	)
	if IsNoElementaryAnswerOutput(result) {
		t.Fatalf("expected an elementary primitive, got %q", result)
	}
	samples := []complex128{complex(0.3, 0.1), complex(0.8, 0.1), complex(1.7, 0.1), complex(-0.6, 0.1)}
	for _, params := range []map[string]complex128{
		{"a": 2, "b": 3, "c": 5, "d": 11}, // exponents 1/14 and -18/7
		{"a": 3, "b": 1, "c": 2, "d": 5},  // exponents -12/13 and -41/26
	} {
		v, err := verifyByComplexADAt(result, integrand, "x", params, samples)
		if err != nil {
			t.Fatalf("complex AD could not evaluate %q: %v", result, err)
		}
		if v.checked < 3 || v.worst > 1e-8 {
			t.Fatalf("primitive failed complex-AD check at %v: checked=%d worst=%g excluded=%v\nprimitive=%s",
				params, v.checked, v.worst, v.excluded, result)
		}
	}
}
