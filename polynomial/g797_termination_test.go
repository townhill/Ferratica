package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

// Tests for Ferratica-g797: (a+b*x^2)^p*(c+d*x^2)^q/x^n did not terminate.
//
// Three separate mechanisms made it non-terminating in practice. Each has a hand-computed test
// here, and the family itself runs under a subprocess hang bound (the original four in
// risch_de_base_bound_regression_test.go, the variations below).
//
//  1. IsDerivativeOfLog's legacy fallback integrated f over K'(x), with the tower generator
//     t1 = log(a+b*x^2) treated as a constant, whenever f mentioned t1. That meant a full
//     residue reduction over seven symbols, costing seconds per call.
//  2. RdeBoundDegreeExp could not decide the cancellation index over a parametric constant
//     field. It returned an infinite bound, and RischDEPoly then re-solved the whole equation at
//     eight growing bounds.
//  3. In the constant base case with 0 < n < deg(d), SPDE inverted a modulo a dense quintic
//     over six parameters for the shifted pole.
//
// Plus three exact deduplications: CoupledIntegrateTerm re-solving an RDE its caller had just
// proved unsolvable; RischDEGeneral re-solving with a full denominator that differs from the
// predicted one only by a unit of k[t]; and the log-power substitution route being attempted
// twice per request.

func init() {
	BLRegisterSubprocCase("quadratic-power-origin-pole-variations", func(t *testing.T) {
		for _, expr := range []string{
			"(a+b*x^2)^p*(c+d*x^2)^q/x^5",
			"(a+b*(x-1)^2)^p*(c+d*(x-1)^2)^q/(x-1)^3",
			"(a+b*(x+2)^2)^p*(c+d*(x+2)^2)^q/(x+2)^2",
		} {
			got, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "c", "d", "p", "q"})
			if err != nil {
				t.Fatalf("%s: got %q, err %v", expr, got, err)
			}
			// Termination is the point, as in TestQuadraticPowerOriginPoleTerminates. Since
			// Ferratica-cetwy the image of u = x^2 for /x^5, (a+b*u)^p*(c+d*u)^q/u^3, has
			// the three-linear Appell F1 antiderivative, so that member comes back as a certified
			// F1 answer; the shifted bases still decline. Never an uncertified formula.
			assertNonElementaryOrCertifiedAppellF1(t, expr, got)
		}
	})
}

// The family's variations, x^5 and shifted poles, under the same hang bound as the originals.
func TestQuadraticPowerOriginPoleVariationsTerminate(t *testing.T) {
	BLRunBounded(t, "quadratic-power-origin-pole-variations", 60*time.Second)
}

// (1) The ∂/∂x refutation must fire exactly when the legacy path could not accept.
func TestLogDerivativeLegacyPathRefuted(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  rationalOne,
		"t1": mustParseRational(t, "2*x*b/(a+x^2*b)"), // t1 = log(a+b*x^2)
	}}
	cases := []struct {
		src     string
		refuted bool
		why     string
	}{
		// With t1 held constant, the residues are 1 (at x = 0) and 1/t1 (at a+b*x^2 = 0):
		// 1/t1 is not an integer, so no candidate of the legacy path can exist.
		{"1/x + 2*x*b/((a+x^2*b)*t1)", true, "residue 1/t1"},
		// f - Dt1/t1 for a symbolic-residue f: the shape that stalled g797.
		{"2*x*q*d/(c+x^2*d) - 2*x*b/((a+x^2*b)*t1)", true, "residues q and -1/t1"},
		// The only residue is 1 (at x = -t1). The legacy path CAN produce a candidate here
		// (u = x + t1), so it must be left to run, even though that candidate fails the
		// true-D check.
		{"1/(x+t1)", false, "integer residue: legacy path must run"},
		// No tower generator in f: not this function's business (the main RT test decides).
		{"2*x*q*d/(c+x^2*d)", false, "no tower generator"},
	}
	for _, tc := range cases {
		t.Run(tc.src, func(t *testing.T) {
			if got := logDerivativeLegacyPathRefuted(mustParseRational(t, tc.src), D, "x"); got != tc.refuted {
				t.Fatalf("logDerivativeLegacyPathRefuted = %v, want %v (%s)", got, tc.refuted, tc.why)
			}
		})
	}
	// Whatever the route, 1/(x+t1) is not Du/u: D(x+t1)/(x+t1) = (1+Dt1)/(x+t1).
	if _, ok := IsDerivativeOfLog(mustParseRational(t, "1/(x+t1)"), D); ok {
		t.Fatal("1/(x+t1) is not a logarithmic derivative in Q(a,b,x,t1)")
	}
}

// (2) Refute alpha = m*eta + Dz/z by specialization only when no m >= 0 exists.
func TestHyperexpCancellationRefutedBySpecialization(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  rationalOne,
		"t1": mustParseRational(t, "2*x*b/(a+x^2*b)"),
		"t3": mustParseRational(t, "2*x*d/(c+x^2*d)"),
		"t2": mustParseRational(t, "2*x*p*b*t2/(a+x^2*b)"), // t2 = exp(p*t1), eta = 2*p*b*x/(a+b*x^2)
	}}
	eta := mustParseRational(t, "2*x*p*b/(a+x^2*b)")
	cases := []struct {
		alpha   string
		refuted bool
		why     string
	}{
		// Residue -q at the roots of c+d*x^2, where eta has no pole: never an integer.
		{"-2*x*q*d/(c+x^2*d)", true, "the g797 index: residue -q"},
		{"-2*x*q*d/(c+x^2*d) + 1/x", true, "residues -q and 1"},
		// alpha = 3*eta + D(x)/x: m = 3 exists, so there is nothing to refute.
		{"6*x*p*b/(a+x^2*b) + 1/x", false, "m = 3 exists"},
		// alpha = eta: m = 1, z = 1.
		{"2*x*p*b/(a+x^2*b)", false, "m = 1 exists"},
	}
	for _, tc := range cases {
		t.Run(tc.alpha, func(t *testing.T) {
			got := hyperexpCancellationRefutedBySpecialization(mustParseRational(t, tc.alpha), eta, D, "t2")
			if got != tc.refuted {
				t.Fatalf("refuted = %v, want %v (%s)", got, tc.refuted, tc.why)
			}
		})
	}

	// Another hyperexponential generator in k takes the question outside the proven scope
	// (z = theta^j*w would contribute j*Dtheta/theta), so it must not refute.
	Dexp := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  rationalOne,
		"s":  mustParseRational(t, "q*s/x"), // s = x^q, a second hyperexponential
		"t2": mustParseRational(t, "2*x*p*b*t2/(a+x^2*b)"),
	}}
	if hyperexpCancellationRefutedBySpecialization(mustParseRational(t, "-2*x*q*d/(c+x^2*d)"), eta, Dexp, "t2") {
		t.Fatal("a second hyperexponential generator in k is out of scope; the refutation must not fire")
	}

	// And the bound it feeds: RdeBoundDegreeExp is now FINITE for the g797 equation, and equal
	// to Bronstein's n = max(0, d_c - max(d_a, d_b)) with d_a = d_b = 0, d_c = 1.
	one := NewPolyOverFieldConst(rationalOne)
	b := NewPolyOverFieldConst(mustParseRational(t, "2*x*q*d/(c+x^2*d)"))
	c := NewPolyOverFieldMonomial("t2", mustParseRational(t, "1/x^2"), 1)
	res, err := RdeBoundDegreeExp(one, b, c, D, "t2")
	if err != nil {
		t.Fatalf("RdeBoundDegreeExp: %v", err)
	}
	if res.IsInfinite || res.Bound != 1 {
		t.Fatalf("bound = %+v, want the finite bound 1", res)
	}
}

// (3) d*y' + a*y = b by undetermined coefficients, with hand-computed instances.
func TestSolveConstantBaseRDEByCoefficients(t *testing.T) {
	poly := func(src string) *PolyOverField {
		t.Helper()
		r := mustParseRational(t, src)
		return convertPolyMVToPolyOverField(r.Num, "x")
	}
	cases := []struct {
		name    string
		d, a, b string
		n       int
		hasSol  bool
		wantY   string
	}{
		// y = 2x+3, d = x^3+1, a = x^2: b = 2(x^3+1) + x^2(2x+3) = 4x^3 + 3x^2 + 2.
		{"y = 2x+3", "x^3+1", "x^2", "4*x^3 + 3*x^2 + 2", 1, true, "2*x + 3"},
		// Parametric: y = x+p, d = x^3+p, a = q*x^2: b = x^3 + p + q*x^3 + p*q*x^2.
		{"parametric y = x+p", "x^3+p", "q*x^2", "(1+q)*x^3 + p*q*x^2 + p", 1, true, "x + p"},
		// d*y' + a*y has degree <= 3 for deg y <= 1, so b = x^5 is unreachable.
		{"inconsistent", "x^3+1", "x^2", "x^5", 1, false, ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			y, hasSol, decided := solveConstantBaseRDEByCoefficients(poly(tc.d), poly(tc.a), poly(tc.b), "x", tc.n)
			if !decided {
				t.Fatal("the coefficient system must decide this instance")
			}
			if hasSol != tc.hasSol {
				t.Fatalf("hasSolution = %v, want %v", hasSol, tc.hasSol)
			}
			if !tc.hasSol {
				return
			}
			got, err := PolyOverFieldToRationalFuncMultivariate(y)
			if err != nil {
				t.Fatal(err)
			}
			if !got.Sub(mustParseRational(t, tc.wantY)).Simplify().IsZero() {
				t.Fatalf("y = %s, want %s", got.String(), tc.wantY)
			}
		})
	}

	// Through RischDERational: Dy + y/(x^2+1) = (x^2+x+2)/(x^2+1) has y = x+1. There d = x^2+1,
	// so deg d = 2, and the exact base bound is n = max(0, 2 - max(0, 1)) = 1 < 2, which is the
	// branch that now bypasses SPDE.
	f := mustParseRational(t, "1/(x^2+1)")
	g := mustParseRational(t, "(x^2+x+2)/(x^2+1)")
	D := CreateBaseDiffOperator("x")
	res, err := RischDERational(convertPolyMVToPolyOverField(f.Num, "x"), convertPolyMVToPolyOverField(f.Den, "x"),
		convertPolyMVToPolyOverField(g.Num, "x"), convertPolyMVToPolyOverField(g.Den, "x"), D, "x")
	if err != nil || res == nil || !res.HasSolution {
		t.Fatalf("RischDERational: %+v, %v", res, err)
	}
	y, err := PolyOverFieldToRationalFuncMultivariate(res.Y)
	if err != nil || !D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify().IsZero() {
		t.Fatalf("RischDERational solution %v does not verify", y)
	}
}

// (4) The CoupledIntegrateTerm deduplication must not change the outcome: skipping an RDE the
// caller already proved unsolvable reaches the same result as running it again.
func TestCoupledIntegrateTermKnownNoSolutionMatches(t *testing.T) {
	builder := NewFieldBuilder("x")
	expr, errs := parser.Parse("exp(x^2)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	if _, err := builder.Build(expr); err != nil {
		t.Fatalf("build: %v", err)
	}
	field := builder.Field
	top := field.GetTopVariable()

	// int exp(x^2) dx: Dy + 2x*y = 1 has no solution in Q(x) (it is an erf).
	p := NewPolyOverFieldMonomial(top, rationalOne, 1)
	poly, err := IntegrateHyperexponentialPolynomial(p, field, top)
	if err != nil {
		t.Fatalf("IntegrateHyperexponentialPolynomial: %v", err)
	}
	if !poly.rdeNoSolution[1] {
		t.Fatal("the exponent-1 RDE was solved without error and has no solution; it must be recorded")
	}
	full, errFull := CoupledIntegrateTerm(rationalOne, 1, field, top, 10)
	skip, errSkip := coupledIntegrateTerm(rationalOne, 1, field, top, 10, true)
	if (errFull == nil) != (errSkip == nil) {
		t.Fatalf("error mismatch: full %v, skip %v", errFull, errSkip)
	}
	if errFull != nil {
		return
	}
	if full.IsElementary != skip.IsElementary || len(full.LogParts) != len(skip.LogParts) ||
		len(full.ExpLogParts) != len(skip.ExpLogParts) {
		t.Fatalf("results differ: full %+v, skip %+v", full, skip)
	}
}

// (5) The request-local memo returns exactly what the route returns, and runs it once.
func TestLogPowerRationalSubstitutionMemo(t *testing.T) {
	for _, src := range []string{"1/(x*(x^2+1))", "1/(x*(x^3+2))", "x^2+1"} {
		t.Run(src, func(t *testing.T) {
			expr, errs := parser.Parse(src)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			wantRes, wantOK := tryIntegrateLogPowerRationalSubstitution(expr, "x")
			w := newIntegrationRouteWork()
			for i := 0; i < 2; i++ {
				gotRes, gotOK := w.logPowerRationalSubstitution(expr, "x")
				if gotRes != wantRes || gotOK != wantOK {
					t.Fatalf("call %d: memo gave (%q, %v), route gives (%q, %v)", i+1, gotRes, gotOK, wantRes, wantOK)
				}
			}
			if len(w.logPowerSubstitution) != 1 {
				t.Fatalf("expected exactly one memo entry, got %d", len(w.logPowerSubstitution))
			}
		})
	}
}

// The Q(x)-level refutation must stay cheap and exact even when specialization produces large
// residues. The Appell-family exponents are rational in the parameters, and one specialization
// gave eta residue 172029/2886. The general index routine then tried to raise a candidate to
// that denominator and never returned: TestAppellHang_ElementaryFamilyMemberStillIntegrates
// timed out in the gate.
func TestCancellationRefutedOverQx(t *testing.T) {
	cases := []struct {
		sa, se  string
		refuted bool
		why     string
	}{
		// The Appell specialization: disjoint poles, alpha residue 611268/9842 is not an integer.
		{"611268*x/(4921*x^2+4255)", "172029*x/(1443*x^2+1258)", true, "non-integer residue at a pole eta lacks"},
		// Residue 1 at both roots of x^2+1, where eta has no pole: no obstruction from there.
		{"2*x/(x^2+1)", "3*x/(x^2+2)", false, "integer residue: nothing to refute"},
		// Shared pole: the residue there depends on m, so no conclusion from it.
		{"x/(x^2+1)", "2*x/(x^2+1)", false, "eta shares the pole"},
		// A double pole eta cannot cancel.
		{"1/(x^2+1)^2", "2*x/(x^2+2)", true, "pole of order 2"},
		// A polynomial part eta cannot cancel.
		{"x + 1/x", "2*x/(x^2+2)", true, "nonzero polynomial part"},
	}
	for _, tc := range cases {
		t.Run(tc.sa+" vs "+tc.se, func(t *testing.T) {
			// Parsed here, not in the worker: t.Fatal must not be called from another goroutine.
			sa := mustParseRational(t, tc.sa)
			se := mustParseRational(t, tc.se)
			done := make(chan bool, 1)
			go func() {
				done <- cancellationRefutedOverQx(sa, se, "x")
			}()
			select {
			case got := <-done:
				if got != tc.refuted {
					t.Fatalf("refuted = %v, want %v (%s)", got, tc.refuted, tc.why)
				}
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatal("cancellationRefutedOverQx did not return: it must never do radical recognition")
			}
		})
	}
}
