package polynomial

// Tests for parametric_infinity_nontorsion.go (beads Ferratica-cqd6, 5fzl): the complete
// decision of the torsion of [inf+ - inf-] over K = Q(params)(x).
//
// Package algebraic is linked into this test binary through several existing external
// (package polynomial_test) test files that import it (e.g. mixed_extensions_test.go), so
// algebraic's init() — which calls polynomial.RegisterInfinityDivisorOrderModP — has already
// run by the time these tests execute; getInfinityDivisorOrderModP() must be non-nil.

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"
	"testing"
	"time"
)

func TestParametricInfinityDivisorNonTorsion_OrderRegistered(t *testing.T) {
	if getInfinityDivisorOrderModP() == nil {
		t.Fatal("getInfinityDivisorOrderModP() is nil: package algebraic's init (which registers " +
			"the mod-p order via RegisterInfinityDivisorOrderModP) did not run in this test binary")
	}
}

// TestParametricInfinityDivisorNonTorsion_ParametricTorsionNeverCertifies: y^2 = x^6+a and
// y^2 = x^4+a each carry the identity A^2 - q = -a with A = x^3 (resp. x^2) IDENTICALLY in the
// parameter a, so [inf+ - inf-] is torsion at every specialization of a. No specialization may
// ever turn up two primes with incompatible orders, so the certifier must return false.
func TestParametricInfinityDivisorNonTorsion_ParametricTorsionNeverCertifies(t *testing.T) {
	params := []string{"a"}
	cases := []string{"x^6 + a", "x^4 + a"}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			Q := brownTestPoly(t, expr, params)
			if desc, ok := parametricInfinityDivisorNonTorsion(Q); ok {
				t.Fatalf("parametricInfinityDivisorNonTorsion(%s) must not certify a parametrically torsion class; got desc=%q", expr, desc)
			}
		})
	}
}

// TestParametricInfinityDivisorNonTorsion_GenericGenus2 exercises the positive case: a generic
// genus-2 sextic with six independent parameters should certify non-torsion at some
// specialization.
func TestParametricInfinityDivisorNonTorsion_GenericGenus2(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	Q := brownTestPoly(t, "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)", params)
	desc, ok := parametricInfinityDivisorNonTorsion(Q)
	if !ok {
		t.Fatal("expected a non-torsion certificate for the generic genus-2 sextic (a+b*x^2)*(c+d*x^2)*(e+f*x^2)")
	}
	t.Logf("certificate: %s", desc)
}

// TestParametricInfinityDivisorNonTorsion_EndToEnd: the descended compositum terms for these
// three integrands have zero finite residues and a nonzero residue at infinity (established
// elsewhere), so once the infinity-divisor certificate is wired into the compositum routes
// (integrate_sqrt_compositum_isotypic.go / integrate_radical_compositum_isotypic.go) these
// should resolve to a PROVED non-elementary verdict instead of the old typed decline. Follows
// TestAs7dFamilyPublicVerdicts's harness (same IntegrateExpr options, sqrtCompositumWithTimeout,
// publicIntegrationText).
func TestParametricInfinityDivisorNonTorsion_EndToEnd(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	exprs := []string{
		"(a+b*x^2)^(3/2)/(sqrt(c+d*x^2)*sqrt(e+f*x^2))",
		"(a+b*x^2)^(3/2)*sqrt(c+d*x^2)/sqrt(e+f*x^2)",
		"(a+b*x^2)^(3/2)*sqrt(c+d*x^2)/(e+f*x^2)^(3/2)",
	}
	for _, expr := range exprs {
		t.Run(expr, func(t *testing.T) {
			type out struct {
				text string
				err  error
			}
			r := sqrtCompositumWithTimeout(t, 180*time.Second, func() out {
				o, err := IntegrateExpr(expr, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
				if err != nil {
					return out{"", err}
				}
				return out{publicIntegrationText(o), nil}
			})
			if r.err != nil {
				t.Fatalf("IntegrateExpr: %v", r.err)
			}
			// RUBI batch 20 (Ferratica-khymv): the even three-quadratic-radical integrands are genus 1 in u = x^2 and now get a
			// certified Legendre elliptic answer; that satisfies the pin as a non-elementary verdict does
			// (special_answer_pin_helpers_test.go). An elementary or uncertified answer still fails.
			if r.text != "Non-elementary integral" && !specialAnswerCertifies(expr, r.text) {
				t.Fatalf("public text %q, want %q", r.text, "Non-elementary integral")
			}
		})
	}
}

// requirePellCertificate re-verifies the torsion certificate of d exactly: A^2 - (Q/lc Q)*B^2 is
// the nonzero constant pellC, and deg A is the reported order.
func requirePellCertificate(t *testing.T, Q *PolyOverField, d infinityTorsionDecision) {
	t.Helper()
	if d.pellA == nil || d.pellB == nil || d.pellC == nil {
		t.Fatalf("torsion decision carries no Pell certificate: %+v", d)
	}
	Qt, ok := monicTwistOverField(Q)
	if !ok {
		t.Fatal("monic twist failed")
	}
	lhs := simplifyPolyOverFieldCoeffs(d.pellA.Mul(d.pellA).Sub(Qt.Mul(d.pellB.Mul(d.pellB))))
	lhs = normalizePolyOverFieldInput(lhs)
	if lhs.IsZero() || lhs.Degree() != 0 {
		t.Fatalf("A^2 - (Q/lc)*B^2 is not a nonzero constant: %s", lhs.String())
	}
	if diff := lhs.Const.Sub(d.pellC).Simplify(); !diff.IsZero() {
		t.Fatalf("A^2 - (Q/lc)*B^2 = %s differs from pellC = %s", lhs.Const.String(), d.pellC.String())
	}
	if d.pellC.IsZero() {
		t.Fatal("pellC is zero")
	}
	if d.pellA.Degree() != d.order {
		t.Fatalf("deg A = %d, want order %d", d.pellA.Degree(), d.order)
	}
}

// TestDecideParametricInfinityTorsion_Verdicts: the complete decision on torsion and non-torsion
// families, parametric and not. The torsion cases carry an exact Pell certificate.
func TestDecideParametricInfinityTorsion_Verdicts(t *testing.T) {
	cases := []struct {
		name    string
		expr    string
		params  []string
		torsion bool
		order   int
	}{
		{"x^6+a", "x^6 + a", []string{"a"}, true, 3},
		{"x^4+a", "x^4 + a", []string{"a"}, true, 2},
		{"x^8+a", "x^8 + a", []string{"a"}, true, 4},
		{"trager shifted by a", "(x+a)^4+10*(x+a)^2-96*(x+a)-71", []string{"a"}, true, 8},
		{"trager scaled by b (twist)", "(b*x)^4+10*(b*x)^2-96*(b*x)-71", []string{"b"}, true, 8},
		{"trager, no params", "x^4+10*x^2-96*x-71", nil, true, 8},
		{"as7d sextic", "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)", []string{"a", "b", "c", "d", "e", "f"}, false, 0},
		{"x^6+x+1, no params", "x^6+x+1", nil, false, 0},
		{"x^6+a*x+1", "x^6+a*x+1", []string{"a"}, false, 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			Q := brownTestPoly(t, tc.expr, tc.params)
			start := time.Now()
			d := decideParametricInfinityTorsion(Q)
			t.Logf("decided=%v torsion=%v order=%d (%s)\ncertificate: %s", d.decided, d.torsion, d.order,
				time.Since(start).Round(time.Millisecond), d.description)
			if !d.decided {
				t.Fatalf("resource decline, want a verdict: %s", d.description)
			}
			if d.torsion != tc.torsion {
				t.Fatalf("torsion = %v, want %v", d.torsion, tc.torsion)
			}
			if tc.torsion {
				if d.order != tc.order {
					t.Fatalf("order = %d, want %d", d.order, tc.order)
				}
				requirePellCertificate(t, Q, d)
			}
			if d.description == "" {
				t.Fatal("empty certificate description")
			}
		})
	}
}

// TestSearchPellOverField_DegreeBound: for x^6+a the fundamental Pell solution is A = x^3, so a
// search bounded by deg A <= 2 proves no solution exists at that bound and a search bounded by 3
// finds it (with A^2 - Qt*B^2 = -a).
func TestSearchPellOverField_DegreeBound(t *testing.T) {
	Q := brownTestPoly(t, "x^6 + a", []string{"a"})
	Qt, ok := monicTwistOverField(Q)
	if !ok {
		t.Fatal("twist failed")
	}
	below := searchPellOverField(Qt, 2)
	if below.status != pellSearchBeyondBound {
		t.Fatalf("bound 2: status %v (%s), want pellSearchBeyondBound", below.status, below.note)
	}
	at := searchPellOverField(Qt, 3)
	if at.status != pellSearchFound {
		t.Fatalf("bound 3: status %v (%s), want pellSearchFound", at.status, at.note)
	}
	if at.A.Degree() != 3 {
		t.Fatalf("deg A = %d, want 3", at.A.Degree())
	}
	want := brownTestPoly(t, "x^3", nil)
	requireSameUpToUnit(t, at.A, want)
	aPoly := brownTestPoly(t, "a", []string{"a"})
	if diff := at.C.Add(aPoly.Const).Simplify(); !diff.IsZero() {
		t.Fatalf("c = %s, want -a", at.C.String())
	}
}

// TestSearchPellOverField_NonTorsionRunsPastBound: x^6+x+1 over Q has no Pell solution at any
// degree; a modest bound must report pellSearchBeyondBound, never Found.
func TestSearchPellOverField_NonTorsionRunsPastBound(t *testing.T) {
	Q := brownTestPoly(t, "x^6+x+1", nil)
	Qt, _ := monicTwistOverField(Q)
	for _, bound := range []int{3, 6, 12} {
		if r := searchPellOverField(Qt, bound); r.status == pellSearchFound {
			t.Fatalf("bound %d: found a Pell solution of degree %d for the non-torsion x^6+x+1", bound, r.A.Degree())
		}
	}
}

// TestDecideParametricInfinityTorsion_Declines: the decision must never invent a verdict for
// inputs outside its scope.
func TestDecideParametricInfinityTorsion_Declines(t *testing.T) {
	for _, tc := range []struct {
		name, expr string
		params     []string
	}{
		{"not squarefree", "(x^2+a)^2*(x^2+1)", []string{"a"}},
		{"odd degree", "x^5+a*x+1", []string{"a"}},
		{"genus 1 quadratic", "x^2+a", []string{"a"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			Q := brownTestPoly(t, tc.expr, tc.params)
			if d := decideParametricInfinityTorsion(Q); d.decided {
				t.Fatalf("expected no verdict, got torsion=%v: %s", d.torsion, d.description)
			}
		})
	}
}

// TestInfinityTorsionOrderCompatibleWithN pins the compatibility predicate: ord divides N and N/ord is a
// power of the prime (including the zeroth power).
func TestInfinityTorsionOrderCompatibleWithN(t *testing.T) {
	for _, tc := range []struct {
		ord, r, N int64
		want      bool
	}{
		{8, 5, 8, true},
		{4, 5, 8, false},  // 8/4 = 2 is not a power of 5
		{4, 2, 8, true},   // 8/4 = 2
		{5, 5, 20, false}, // 20/5 = 4 not a power of 5
		{4, 5, 20, true},  // 20/4 = 5
		{3, 5, 8, false},  // does not divide
		{16, 5, 8, false}, // larger than N
	} {
		if got := infinityOrderCompatibleWithN(tc.ord, tc.r, tc.N); got != tc.want {
			t.Errorf("compatible(ord=%d, r=%d, N=%d) = %v, want %v", tc.ord, tc.r, tc.N, got, tc.want)
		}
	}
}

func TestInfinityTorsionShellEnumeration(t *testing.T) {
	var seen [][]int
	for T := 1; T <= 2; T++ {
		infinityTorsionForEachShellPoint(2, T, func(pt []int) bool {
			seen = append(seen, append([]int(nil), pt...))
			return false
		})
	}
	want := [][]int{{1, 1}, {1, 2}, {2, 1}, {2, 2}}
	if len(seen) != len(want) {
		t.Fatalf("got %v, want %v", seen, want)
	}
	for i := range want {
		if seen[i][0] != want[i][0] || seen[i][1] != want[i][1] {
			t.Fatalf("got %v, want %v", seen, want)
		}
	}
}

// TestDecideParametricInfinityTorsion_PellBranchesWithChosenOrders drives the Pell-over-K stage
// with chosen candidate orders (the mod-p order function is replaced by a constant one), so that
// both Pell verdicts are reached even when the mod-p orders alone are compatible.
func TestDecideParametricInfinityTorsion_PellBranchesWithChosenOrders(t *testing.T) {
	constant := func(ord int64) InfinityDivisorOrderModP {
		return func(q []*big.Rat, p int64) (int64, bool) { return ord, true }
	}
	// x^6+a is torsion of order 3: a candidate order N = 3 finds A = x^3.
	Q := brownTestPoly(t, "x^6 + a", []string{"a"})
	d := decideParametricInfinityTorsionWith(Q, constant(3))
	if !d.decided || !d.torsion || d.order != 3 {
		t.Fatalf("x^6+a with N=3: %+v", d)
	}
	requirePellCertificate(t, Q, d)

	// The same curve with the (wrong) candidate N = 2: no solution has deg A <= 2, so the Pell
	// stage alone proves NON-torsion at that bound (mod-p orders compatible with N = 2 by fiat).
	d = decideParametricInfinityTorsionWith(Q, constant(2))
	if !d.decided || d.torsion {
		t.Fatalf("x^6+a with N=2 must be decided non-torsion at the bound by the Pell stage: %+v", d)
	}
	t.Logf("certificate: %s", d.description)

	// x^6+x+1 with compatible fake orders N = 4: the continued fraction passes degree 4 without
	// a Pell solution, a genuine Pell-stage non-torsion verdict.
	Q = brownTestPoly(t, "x^6+x+1", nil)
	d = decideParametricInfinityTorsionWith(Q, constant(4))
	if !d.decided || d.torsion {
		t.Fatalf("x^6+x+1 with N=4: %+v", d)
	}
	t.Logf("certificate: %s", d.description)
}

// torsionInfinityParamSets samples the single parameter c at positive and NEGATIVE values (a
// parameter root has no sign: an answer right for c > 0 can be wrong for c < 0).
var torsionInfinityParamSets = []map[string]complex128{
	{"c": complex(2.3, 0)},
	{"c": complex(-1.3, 0)},
	{"c": complex(0.7, 0)},
	{"c": complex(-0.4, 0)},
}

// requireTorsionAnswerVerifies differentiates the printed answer in complex arithmetic (samples
// off the real axis, positive and negative c) and compares it with the integrand.
func requireTorsionAnswerVerifies(t *testing.T, answer, integrand string) {
	t.Helper()
	for _, params := range torsionInfinityParamSets {
		v, err := verifyByComplexADAtRootSumAware(answer, integrand, "x", params, sqrtCompositumSampleXs)
		if err != nil {
			t.Fatalf("verification error for params=%v: %v", params, err)
		}
		if v.checked == 0 {
			t.Fatalf("no sample points checked for params=%v (excluded: %v)", params, v.excluded)
		}
		if v.worst >= 1e-8 {
			t.Fatalf("answer does not differentiate to the integrand for params=%v: worst=%v answer=%q integrand=%q excluded=%v",
				params, v.worst, answer, integrand, v.excluded)
		}
	}
}

type torsionE2E struct {
	text string
	res  *IntegrationOutcome
	err  error
}

func integrateTorsionE2E(t *testing.T, expr string) torsionE2E {
	t.Helper()
	return sqrtCompositumWithTimeout(t, 180*time.Second, func() torsionE2E {
		o, err := IntegrateExpr(expr, "x", &IntegrateOptions{Params: []string{"c"}, AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil {
			return torsionE2E{err: err}
		}
		return torsionE2E{text: publicIntegrationText(o), res: o}
	})
}

// torsionTermFixture builds, for the torsion radicand Q(x), the certificate and the logarithmic
// derivative numerator E = (A*B' - A'*B + A*B*Q'/(2Q))/c of f = A + (B/s)*y, recomputed here
// independently of integrateTorsionInfinityTerm with plain RationalFunc arithmetic.
func torsionTermE(t *testing.T, Q *PolyOverField, d infinityTorsionDecision) *RationalFunc {
	t.Helper()
	Ap, _ := d.pellA.Differentiate()
	Bp, _ := d.pellB.Differentiate()
	Qp, _ := Q.Differentiate()
	rf := func(p *PolyOverField) *RationalFunc {
		r, err := polyOverFieldToRationalFuncMultivariate(p)
		if err != nil {
			t.Fatal(err)
		}
		return r
	}
	A, B := rf(d.pellA), rf(d.pellB)
	num := A.Mul(rf(Bp)).Sub(rf(Ap).Mul(B)).Add(A.Mul(B).Mul(rf(Qp)).Div(rf(Q).Mul(NewRationalConst(big.NewRat(2, 1)))))
	return num.Div(d.pellC).Simplify()
}

// torsionTermAnswer renders the descended answer Brde*name + sum kappa*log(arg) as a parseable
// string in x and the parameters, with name replaced by sqrt(Q).
func torsionTermAnswer(t *testing.T, res *IntegrationResult, name string, Q *PolyOverField) string {
	t.Helper()
	qrf, err := polyOverFieldToRationalFuncMultivariate(Q)
	if err != nil {
		t.Fatal(err)
	}
	root := "sqrt(" + qrf.String() + ")"
	var parts []string
	if res.RationalPartNum != nil && !res.RationalPartNum.IsZero() {
		num, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
		if err != nil {
			t.Fatal(err)
		}
		parts = append(parts, "("+num.String()+")")
	}
	for _, lt := range res.RealLogParts {
		parts = append(parts, "("+lt.Coeff.String()+")*log("+lt.Arg.String()+")")
	}
	if len(parts) == 0 {
		t.Fatal("empty answer")
	}
	return strings.ReplaceAll(strings.Join(parts, " + "), name, root)
}

// TestIntegrateTorsionInfinityTerm_ElementaryFamily builds omega = (rho*E + d(x*y))/dx over several
// torsion radicands, including a leading coefficient that is a nonconstant square (b^4) and a
// constant square (4), and checks that integrateTorsionInfinityTerm recovers B_rde = x and
// kappa = rho*s EXACTLY, and that the rendered answer differentiates back to the integrand in
// complex arithmetic at positive and negative parameters.
func TestIntegrateTorsionInfinityTerm_ElementaryFamily(t *testing.T) {
	cases := []struct {
		name   string
		expr   string
		params []string
		sExpr  string // s = sqrt(lc Q), as a polynomial in the parameters
		order  int
	}{
		{"x^6+c^3", "x^6 + c^3", []string{"c"}, "1", 3},
		{"x^4-c^2", "x^4 - c^2", []string{"c"}, "1", 2},
		{"x^8+c^4", "x^8 + c^4", []string{"c"}, "1", 4},
		{"4*(x^6+c^3)", "4*x^6 + 4*c^3", []string{"c"}, "2", 3},
		{"trager shifted", "(x+c)^4+10*(x+c)^2-96*(x+c)-71", []string{"c"}, "1", 8},
		{"trager scaled by c", "(c*x)^4+10*(c*x)^2-96*(c*x)-71", []string{"c"}, "c^2", 8},
	}
	for _, tc := range cases {
		for _, rho := range []int64{1, -3} {
			t.Run(fmt.Sprintf("%s/rho=%d", tc.name, rho), func(t *testing.T) {
				Q := brownTestPoly(t, tc.expr, tc.params)
				d := decideParametricInfinityTorsion(Q)
				if !d.decided || !d.torsion || d.order != tc.order {
					t.Fatalf("decision: %+v", d)
				}
				requirePellCertificate(t, Q, d)
				E := torsionTermE(t, Q, d)
				x := NewRationalFunc(NewPolyVar("x"), polyOne)
				qrf, _ := polyOverFieldToRationalFuncMultivariate(Q)
				Qp, _ := Q.Differentiate()
				qprf, _ := polyOverFieldToRationalFuncMultivariate(Qp)
				two := NewRationalConst(big.NewRat(2, 1))
				exact := rationalOne.Add(x.Mul(qprf).Div(qrf.Mul(two))) // d(x*y) = (1 + x*Q'/(2Q)) y dx
				C := E.Mul(NewRationalConst(big.NewRat(rho, 1))).Add(exact).Simplify()

				res, decided, why := integrateTorsionInfinityTerm(C, Q, "x", "w9", nil, d)
				if !decided || res == nil || !res.IsElementary {
					t.Fatalf("decided=%v res=%v why=%s", decided, res, why)
				}
				t.Logf("%s", why)
				// B_rde = x exactly.
				if res.RationalPartNum == nil || res.RationalPartNum.Degree() != 1 ||
					!res.RationalPartNum.LeadingCoeff().Sub(x).Simplify().IsZero() {
					t.Fatalf("unexpected rational part: %s", res.RationalPartNum.String())
				}
				if len(res.RealLogParts) != 1 {
					t.Fatalf("want exactly one log term, got %d", len(res.RealLogParts))
				}
				sPoly := brownTestPoly(t, tc.sExpr, tc.params)
				sRF := sPoly.Const
				if sPoly.Degree() > 0 {
					t.Fatalf("bad sExpr %s", tc.sExpr)
				}
				wantKappa := NewRationalConst(big.NewRat(rho, 1)).Mul(sRF).Simplify()
				if got := res.RealLogParts[0].Coeff; !got.Sub(wantKappa).Simplify().IsZero() {
					t.Fatalf("kappa = %s, want rho*s = %s", got.String(), wantKappa.String())
				}
				answer := torsionTermAnswer(t, res, "w9", Q)
				integrand := "(" + C.String() + ")*sqrt(" + qrf.String() + ")"
				requireTorsionAnswerVerifies(t, answer, integrand)
			})
		}
	}
}

// TestIntegrateTorsionInfinityTerm_NonElementary: omega = (rho*E + 1/Q) y dx. After the
// residue-matched subtraction what is left is dx/y, a first-kind differential (nonexact for
// genus >= 1), so the term is CERTIFIED non-elementary although [inf+ - inf-] is torsion.
func TestIntegrateTorsionInfinityTerm_NonElementary(t *testing.T) {
	for _, tc := range []struct {
		name, expr string
		order      int
	}{
		{"x^6+c^3", "x^6 + c^3", 3},
		{"x^4-c^2", "x^4 - c^2", 2},
		{"trager shifted", "(x+c)^4+10*(x+c)^2-96*(x+c)-71", 8},
	} {
		t.Run(tc.name, func(t *testing.T) {
			Q := brownTestPoly(t, tc.expr, []string{"c"})
			d := decideParametricInfinityTorsion(Q)
			if !d.decided || !d.torsion || d.order != tc.order {
				t.Fatalf("decision: %+v", d)
			}
			E := torsionTermE(t, Q, d)
			qrf, _ := polyOverFieldToRationalFuncMultivariate(Q)
			C := E.Mul(NewRationalConst(big.NewRat(2, 1))).Add(rationalOne.Div(qrf)).Simplify()
			res, decided, why := integrateTorsionInfinityTerm(C, Q, "x", "w9", C, d)
			if !decided || res == nil {
				t.Fatalf("undecided: %s", why)
			}
			if res.IsElementary {
				t.Fatalf("a first-kind remainder must not be elementary")
			}
			if !strings.Contains(res.NonElementaryReason, "TORSION") {
				t.Fatalf("reason does not record the torsion: %s", res.NonElementaryReason)
			}
			t.Logf("%s", res.NonElementaryReason)
		})
	}
}

// TestIntegrateTorsionInfinityTerm_NonSquareLeadingCoefficient: the log term needs sqrt(lc Q). When
// lc Q is not a square in K it is not constructed and the term is undecided (documented decline),
// never a verdict and never an answer.
func TestIntegrateTorsionInfinityTerm_NonSquareLeadingCoefficient(t *testing.T) {
	for _, expr := range []string{"2*x^6 + 2*c^3", "c*x^6 + c^4", "-x^6 - c^3"} {
		t.Run(expr, func(t *testing.T) {
			Q := brownTestPoly(t, expr, []string{"c"})
			d := decideParametricInfinityTorsion(Q)
			if !d.decided || !d.torsion {
				t.Fatalf("decision: %+v", d)
			}
			E := torsionTermE(t, Q, d)
			res, decided, why := integrateTorsionInfinityTerm(E, Q, "x", "w9", nil, d)
			if decided || res != nil {
				t.Fatalf("expected the documented decline, got decided=%v res=%v", decided, res)
			}
			if !strings.Contains(why, "sqrt(lc)") {
				t.Fatalf("reason %q does not name the missing sqrt(lc)", why)
			}
		})
	}
}

// TestIntegrateTorsionInfinityTerm_RejectsBadInput pins the guards: no certificate, a
// non-torsion decision, and a zero integrand never produce a result.
func TestIntegrateTorsionInfinityTerm_RejectsBadInput(t *testing.T) {
	Q := brownTestPoly(t, "x^6 + c^3", []string{"c"})
	C := NewRationalFunc(NewPolyVar("x"), polyOne)
	if res, decided, _ := integrateTorsionInfinityTerm(C, Q, "x", "w9", nil, infinityTorsionDecision{}); decided || res != nil {
		t.Fatal("an empty decision must not produce a result")
	}
	if res, decided, _ := integrateTorsionInfinityTerm(C, Q, "x", "w9", nil, infinityTorsionDecision{decided: true, torsion: false}); decided || res != nil {
		t.Fatal("a non-torsion decision must not produce a result")
	}
	d := decideParametricInfinityTorsion(Q)
	if res, decided, _ := integrateTorsionInfinityTerm(rationalZero, Q, "x", "w9", nil, d); decided || res != nil {
		t.Fatal("a zero integrand must not produce a result")
	}
}

// TestParametricInfinityTorsion_RouteDirect calls the compositum routes themselves (not the public
// pipeline, which merges sqrt(A)*sqrt(B) into sqrt(A*B) before choosing a route) on integrands
// whose descended radicand y1*y2 is torsion, and logs whether the route produced the answer. The
// elementary answers are rendered and differentiated in complex arithmetic at positive and
// negative c.
func TestParametricInfinityTorsion_RouteDirect(t *testing.T) {
	type outcome struct {
		res     *IntegrationResult
		handled bool
	}
	cases := []struct {
		integrand string
		want      string // "elementary", "nonelementary" or "decline"
	}{
		// y1*y2 = sqrt(x^6+c^3): torsion of order 3; the integral is (1/3)log(x^3 + y1*y2).
		{"x^2/(sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2))", "elementary"},
		{"3*x^2/(sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2))", "elementary"},
		// lc = 4, a square: s = 2.
		{"x^2/(sqrt(4*x^2+4*c)*sqrt(x^4-c*x^2+c^2))", "elementary"},
		// y1*y2 = sqrt(x^4-c^2): genus 1, torsion of order 2.
		{"x/(sqrt(x^2+c)*sqrt(x^2-c))", "elementary"},
		// y1*y2 = sqrt(x^6-c^2), y1 = sqrt(x^3+c), y2 = sqrt(x^3-c).
		{"x^2/(sqrt(x^3+c)*sqrt(x^3-c))", "elementary"},
		// Same torsion class, but the residue-matched remainder dx/y is of the first kind.
		{"(x^2+1)/(sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2))", "nonelementary"},
		// lc = 2 is not a square in K: the log term needs sqrt(2), documented decline.
		{"x^2/(sqrt(2*x^2+2*c)*sqrt(x^4-c*x^2+c^2))", "decline"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			fNum, fDen, field := buildIsotypicTestTower(t, tc.integrand, []string{"c"})
			out := sqrtCompositumWithTimeout(t, 120*time.Second, func() outcome {
				r, h, _ := integrateSqrtCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
				return outcome{r, h}
			})
			t.Logf("square-root compositum route handled=%v", out.handled)
			switch tc.want {
			case "elementary":
				if !out.handled || out.res == nil || !out.res.IsElementary {
					t.Fatalf("the route did not produce an elementary result for %s (handled=%v)", tc.integrand, out.handled)
				}
				// The route's result is in the tower's generators y_i; give them their radicals.
				answer := FormatIntegrationResult(out.res, "x")
				t.Logf("route answer (tower generators): %s", answer)
				for _, ext := range field.Extensions {
					if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.Const == nil {
						continue
					}
					R := ext.MinimalPoly.Const.Neg().Simplify()
					answer = regexp.MustCompile(`\b`+ext.Var+`\b`).ReplaceAllString(answer, "sqrt("+R.String()+")")
				}
				t.Logf("route answer: %s", answer)
				requireTorsionAnswerVerifies(t, answer, tc.integrand)
			case "nonelementary":
				if !out.handled || out.res == nil || out.res.IsElementary || out.res.NonElementaryReason == "" {
					t.Fatalf("expected a certified non-elementary result for %s (handled=%v)", tc.integrand, out.handled)
				}
				t.Logf("route reason: %s", out.res.NonElementaryReason)
			default:
				if out.handled || out.res != nil {
					t.Fatalf("expected the route to decline %s, got handled=%v res=%v", tc.integrand, out.handled, out.res != nil)
				}
			}
		})
	}
}

// TestParametricInfinityTorsion_PublicPipeline runs IntegrateExpr on integrands that reach the
// compositum route un-merged (a rational cofactor in the denominator keeps the radicals apart).
// An elementary answer must differentiate back to the integrand; the non-elementary verdict must
// print as "Non-elementary integral" (certified); a variant whose descended leading coefficient is
// not a square must be neither reported non-elementary nor answered unverified.
func TestParametricInfinityTorsion_PublicPipeline(t *testing.T) {
	cases := []struct {
		integrand string
		want      string // "elementary", "nonelementary" or "noverdict"
	}{
		{"x^2*sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2)/(x^6+c^3)", "elementary"},
		{"3*x^2*sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2)/(x^6+c^3)", "elementary"},
		{"(x^2+1)*sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2)/(x^6+c^3)", "nonelementary"},
		{"x^2*sqrt(2*x^2+2*c)*sqrt(x^4-c*x^2+c^2)/(x^6+c^3)", "noverdict"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			r := integrateTorsionE2E(t, tc.integrand)
			text := ""
			if r.err != nil {
				t.Logf("IntegrateExpr returned an error (no verdict): %.200v", r.err)
			} else {
				text = r.text
				t.Logf("public text: %s", text)
			}
			switch tc.want {
			case "elementary":
				if r.err != nil || text == "" || strings.Contains(text, "Non-elementary") || text == UndecidedIntegralText {
					t.Fatalf("expected an elementary answer, got %q (err %v)", text, r.err)
				}
				requireTorsionAnswerVerifies(t, text, tc.integrand)
			case "nonelementary":
				if r.err != nil || text != "Non-elementary integral" {
					t.Fatalf("public text %q (err %v), want %q", text, r.err, "Non-elementary integral")
				}
			default:
				if text == "Non-elementary integral" {
					t.Fatalf("a torsion term with a non-square leading coefficient must not be reported non-elementary")
				}
				if r.err == nil && text != "" && text != UndecidedIntegralText {
					requireTorsionAnswerVerifies(t, text, tc.integrand)
				}
			}
		})
	}
}

// TestParametricInfinityTorsion_MergedRadicalsNeverWrong: the public pipeline merges
// sqrt(A)*sqrt(B) into sqrt(A*B) before choosing a route, so these torsion integrands reach the
// single-radical algebraic route. Since bead qjoq that route constructs the infinity-divisor
// logarithm over Q(params) (algebraic/hyperelliptic_infinity_torsion.go), so the merged form of a
// torsion term with a square leading coefficient must now be ANSWERED, and the answer verified. The
// integrand whose leading coefficient is 2 needs sqrt(2) in the logarithm argument on this route:
// whatever it returns must not be a false non-elementary verdict nor an unverified answer.
func TestParametricInfinityTorsion_MergedRadicalsNeverWrong(t *testing.T) {
	for _, tc := range []struct {
		integrand  string
		mustAnswer bool
	}{
		{"x^2/(sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2))", true},
		{"x^2/(sqrt(2*x^2+2*c)*sqrt(x^4-c*x^2+c^2))", false},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			r := integrateTorsionE2E(t, tc.integrand)
			if r.err != nil {
				if tc.mustAnswer {
					t.Fatalf("%s is elementary and must be answered, got error: %.200v", tc.integrand, r.err)
				}
				t.Logf("error (no verdict): %.200v", r.err)
				return
			}
			t.Logf("public text: %s", r.text)
			if r.text == "Non-elementary integral" {
				t.Fatalf("%s is elementary; a non-elementary verdict is false", tc.integrand)
			}
			if tc.mustAnswer && (r.text == "" || r.text == UndecidedIntegralText) {
				t.Fatalf("%s is elementary, (1/3)*log(x^3 + sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2)); got %q", tc.integrand, r.text)
			}
			if r.text != "" && r.text != UndecidedIntegralText {
				requireTorsionAnswerVerifies(t, r.text, tc.integrand)
			}
		})
	}
}

// TestParametricInfinityTorsion_RadicalRouteDirect: the mixed-index radical compositum route
// (integrate_radical_compositum_isotypic.go, L = 2 case) shares the same torsion branch. The
// monomial term for sqrt(x^6+c^3) has [inf+ - inf-] torsion of order 3, and the cube-root term is
// elementary, so the sum is elementary. The answer is rendered with the tower generators replaced
// by their radicals and differentiated in complex arithmetic at positive and negative c.
func TestParametricInfinityTorsion_RadicalRouteDirect(t *testing.T) {
	type outcome struct {
		res     *IntegrationResult
		handled bool
	}
	for _, integrand := range []string{
		"x^2/sqrt(x^6+c^3)+x^(1/3)",
		"x^2/(sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2)) + x^(1/3)",
		"5*x^2/sqrt(x^6+c^3)+x^(1/3)",
	} {
		t.Run(integrand, func(t *testing.T) {
			fNum, fDen, field := buildIsotypicTestTower(t, integrand, []string{"c"})
			tr := &stepCollectTracer{}
			out := sqrtCompositumWithTimeout(t, 120*time.Second, func() outcome {
				r, h, _ := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, tr)
				return outcome{r, h}
			})
			usedTorsion := false
			for _, s := range tr.steps {
				if strings.HasPrefix(s, "Infinity-divisor torsion|") {
					usedTorsion = true
				}
			}
			t.Logf("radical compositum route handled=%v, took the torsion branch=%v", out.handled, usedTorsion)
			if !out.handled || out.res == nil || !out.res.IsElementary || !usedTorsion {
				t.Fatalf("the radical route did not produce an elementary answer through the torsion branch (handled=%v torsion=%v)", out.handled, usedTorsion)
			}
			answer := FormatIntegrationResult(out.res, "x")
			for _, ext := range field.Extensions {
				if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.Const == nil {
					continue
				}
				R := ext.MinimalPoly.Const.Neg().Simplify()
				root := fmt.Sprintf("(%s)^(1/%d)", R.String(), ext.MinimalPoly.Degree())
				answer = regexp.MustCompile(`\b`+ext.Var+`\b`).ReplaceAllString(answer, root)
			}
			t.Logf("route answer: %s", answer)
			requireTorsionAnswerVerifies(t, answer, integrand)
		})
	}
}
