package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-525l: repeated OFF-CURVE (unramified) poles in R(x,√Q) declined
// with "Non-elementary integral" because sqrtQuadPolePartialFractionTerms requires a
// SQUAREFREE denominator, and sqrtQuadRamifiedHermiteReduction only strips powers of Q
// -- it says nothing about the multiplicity of the coprime remainder. The fix runs
// hermiteReduceCoprimeRepeatedPoles (Trager, Integration of Algebraic Functions, §4.2
// pp. 266-268, the decoupled eq. (11) case) on that remainder first.
//
// Ferratica-x8rb: Step B's rational part fell back to
// integrateRationalMapPreferLinearSplit's unparseable "Σ_{z: P(z)=0} ..." root-sum
// whenever its own linear-split partial-fraction basis failed (e.g. a denominator that
// is a single irreducible quadratic). The fix adds explicitRationalIntegral as a
// fallback: an exact radical closed form whenever every irreducible factor of the
// denominator has degree ≤ 2.
//
// verifySqrtQuadReproducer below checks every case the same way: IntegrateString must
// return a non-empty, non-"Non-elementary", non-root-sum answer, and that answer must
// differentiate back to the ORIGINAL integrand under forward-mode complex AD
// (verifyByComplexADAt) at eight points OFF the real axis (Im x = +-0.1). The chain rule
// never evaluates a logarithm, so branch cuts of the log/atan terms cannot matter, and
// sampling off the axis keeps sqrt(Q) away from its cut; a real-axis sample can sit on a
// cut and report a correct answer as sign-flipped. Correct answers land at ~1e-14; an
// answer scaled by 1.001 is rejected at every point.
var sqrtQuadOffAxisSamples = []complex128{
	complex(-1.1, 0.1), complex(-0.4, 0.1), complex(0.3, 0.1), complex(0.9, 0.1),
	complex(1.3, -0.1), complex(2.7, 0.1), complex(-3.5, -0.1), complex(0.05, -0.1),
}

func verifySqrtQuadReproducer(t *testing.T, expr string) string {
	t.Helper()
	done := make(chan struct {
		r string
		e error
	}, 1)
	go func() {
		r, e := IntegrateString(expr, "x", NoOpTracer{})
		done <- struct {
			r string
			e error
		}{r, e}
	}()
	var got string
	select {
	case res := <-done:
		if res.e != nil {
			t.Fatalf("%s: IntegrateString error: %v", expr, res.e)
		}
		got = res.r
	case <-time.After(parallelLoadTimeout(30 * time.Second)):
		t.Fatalf("%s: did not terminate within 30s", expr)
	}
	if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) || strings.Contains(got, "Σ") {
		t.Fatalf("%s: expected an elementary closed form, got %q", expr, got)
	}

	integrandAST, ierrs := parser.Parse(expr)
	if len(ierrs) > 0 || integrandAST == nil {
		t.Fatalf("%s: failed to parse integrand: %v", expr, ierrs)
	}
	answerAST, aerrs := parser.Parse(got)
	if len(aerrs) > 0 || answerAST == nil {
		t.Fatalf("%s -> %q: failed to parse answer: %v", expr, got, aerrs)
	}

	_ = integrandAST
	_ = answerAST
	v, err := verifyByComplexADAt(got, expr, "x", nil, sqrtQuadOffAxisSamples)
	if err != nil {
		t.Fatalf("%s -> %q: complex-AD verification error: %v", expr, got, err)
	}
	t.Logf("%s -> %q (complex AD worst=%.2e over %d points)", expr, got, v.worst, v.checked)
	if v.checked < 6 || v.worst > 1e-9 {
		t.Fatalf("%s -> %q: D(answer) != integrand off the real axis: worst=%.3e checked=%d excluded=%v", expr, got, v.worst, v.checked, v.excluded)
	}
	return got
}

// TestSqrtQuadUnramifiedHermite_525l covers the repeated-off-curve-pole reproducers
// and generalizing variations (higher multiplicity, two distinct repeated poles, a
// numerator, a 1/sqrt form, an unbounded radicand, and a shifted-linear radicand).
func TestSqrtQuadUnramifiedHermite_525l(t *testing.T) {
	cases := []string{
		"sqrt(2-x^2)/(x+2)^2",           // Ferratica-525l primary reproducer
		"sqrt(2-x^2)/(x-2)^2",           // pole on the other side
		"sqrt(3-x^2)/(x+2)^2",           // different radicand constant
		"sqrt(2-x^2)/(x+3)^2",           // different pole location
		"sqrt(2-x^2)/(x+2)^3",           // higher multiplicity (two Hermite steps)
		"sqrt(2-x^2)/((x+2)^2*(x-3)^2)", // two distinct repeated poles
		"x*sqrt(3-x^2)/(x+2)^2",         // nonzero numerator
		"1/((x+2)^2*sqrt(2-x^2))",       // 1/sqrt form (Snum has no explicit Q factor)
		"sqrt(x^2+2)/(x-3)^2",           // unbounded radicand: regression pin (already worked pre-fix)
		"sqrt(5-x^2-x)/(x+4)^2",         // b != 0 radicand
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			verifySqrtQuadReproducer(t, expr)
		})
	}
}

// TestSqrtQuadUnramifiedHermite_x8rb covers the Step-B root-sum-fallback reproducers,
// coefficient variations, and the nearby already-working case as a pin.
func TestSqrtQuadUnramifiedHermite_x8rb(t *testing.T) {
	cases := []string{
		"1/(sqrt(3-x-10*x^2)+x)",   // Ferratica-x8rb primary reproducer
		"1/(sqrt(3-x-10*x^2)+1+x)", // shifted denominator
		"1/(sqrt(2-3*x^2)+x)",      // different radicand coefficients
		"1/(sqrt(5-x-7*x^2)+2+x)",  // another shifted, different coefficients
		"1/(sqrt(3-x-10*x^2)+2*x)", // PIN: already worked before this fix; must be unchanged
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			verifySqrtQuadReproducer(t, expr)
		})
	}
}

// TestSqrtQuadUnramifiedHermite_PinUnchanged locks the exact output for the
// already-working x8rb-family case, so a future change cannot silently alter a
// previously-verified answer.
func TestSqrtQuadUnramifiedHermite_PinUnchanged(t *testing.T) {
	const expr = "1/(sqrt(3-x-10*x^2)+2*x)"
	const want = "(1/13)*log(x + 1/2) + (6/91)*log(x - (3/7)) + (5/7)/sqrt(10)*arcsin((20*x + 1)/sqrt(121)) + (-1/13)/sqrt(1)*log((2 + 9*(x - (-1/2)) + 2*sqrt(1)*sqrt((-10)*x^2 + (-1)*x + 3))/(x - (-1/2))) + (36/637)/sqrt(36/49)*log((72/49 + (-67/7)*(x - (3/7)) + 2*sqrt(36/49)*sqrt((-10)*x^2 + (-1)*x + 3))/(x - (3/7)))"
	got, err := IntegrateString(expr, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("error: %v", err)
	}
	if got != want {
		t.Fatalf("output changed for already-working case %s:\n got:  %q\n want: %q", expr, got, want)
	}
}

// rq is a small local constructor for rational literals (kept separate from the rqg
// helper in integrate_sqrt_quadratic_general_test.go so this file has no ordering
// dependency on it).
func rq(n int64) *big.Rat { return big.NewRat(n, 1) }

// TestHermiteReduceCoprimeRepeatedPoles_RationalCase hand-verifies the Q=1
// specialization against the well-known closed form of ∫1/(x+1)^3 dx = -1/(2(x+1)^2).
func TestHermiteReduceCoprimeRepeatedPoles_RationalCase(t *testing.T) {
	N := uPoly{rq(1)}                      // N = 1
	D := uPoly{rq(1), rq(3), rq(3), rq(1)} // D = (x+1)^3 = 1+3x+3x^2+x^3
	Q := uOne()

	terms, Nout, Dout, ok := hermiteReduceCoprimeRepeatedPoles(N, D, Q)
	if !ok {
		t.Fatalf("hermiteReduceCoprimeRepeatedPoles declined")
	}
	if !uIsZero(Nout) {
		t.Fatalf("expected the FULL antiderivative to be a pure Hermite term (Nout=0), got Nout=%s over Dout=%s",
			uToString(Nout, "x"), uToString(Dout, "x"))
	}
	// Exactly one nonzero term is expected: B/(x+1)^2 with B = -1/2.
	var found *hermiteRepeatedPoleTerm
	for i := range terms {
		if uDeg(terms[i].V) == 1 && terms[i].K == 2 {
			found = &terms[i]
		}
	}
	if found == nil {
		t.Fatalf("expected a term with V=(x+1), K=2 among %d terms", len(terms))
	}
	if uDeg(found.B) > 0 || uAt(found.B, 0).Cmp(big.NewRat(-1, 2)) != 0 {
		t.Fatalf("expected B=-1/2, got B=%s", uToString(found.B, "x"))
	}
}

// TestHermiteReduceCoprimeRepeatedPoles_ConicInvariant certifies the conic-case
// (Q != 1) reduction step directly against its defining algebraic identity, without
// trusting the function's own internal exact-division check: for a SINGLE reduction
// step (D = V^2, multiplicity 2, so exactly one term is produced),
//
//	N - W*(B'QV - k*B*V'*Q + B*Q'*V/2) == V*Nout   (as uPoly, exactly)
//	Dout == V^k * W
//
// which is precisely the cross-multiplied form of
// N/D dx/y - D(G) == Nout/Dout dx/y (Trager §4.2 pp. 266-268, eq. (11)).
func TestHermiteReduceCoprimeRepeatedPoles_ConicInvariant(t *testing.T) {
	Q := uPoly{rq(1), rq(0), rq(-1)} // Q = 1 - x^2  (a=-1,b=0,c=1)
	V := uPoly{rq(-3), rq(1)}        // V = x - 3
	W := uOne()                      // D = V^2 * W, W=1 (coprime to V and Q)
	D := uMul(V, V)
	N := uPoly{rq(0), rq(1)} // N = x  (deg 1 < deg D = 2: proper)

	terms, Nout, Dout, ok := hermiteReduceCoprimeRepeatedPoles(N, D, Q)
	if !ok {
		t.Fatalf("hermiteReduceCoprimeRepeatedPoles declined")
	}
	if len(terms) != 1 {
		t.Fatalf("expected exactly one Hermite term for a single multiplicity-2 factor, got %d", len(terms))
	}
	term := terms[0]
	if uDeg(term.V) != 1 || term.K != 1 {
		t.Fatalf("unexpected term shape: V=%s K=%d", uToString(term.V, "x"), term.K)
	}
	B := term.B

	k := big.NewRat(int64(term.K), 1)
	Vprime := uDeriv(V)
	Qprime := uDeriv(Q)
	bracket := uSub(
		uAdd(uMul(uMul(uDeriv(B), Q), V), uScale(uMul(uMul(B, Qprime), V), big.NewRat(1, 2))),
		uScale(uMul(uMul(B, Vprime), Q), k),
	)
	lhs := uSub(N, uMul(W, bracket))
	rhs := uMul(V, Nout)
	if !uEqual(lhs, rhs) {
		t.Fatalf("Hermite reduction identity failed:\n N - W*bracket = %s\n V*Nout        = %s",
			uToString(lhs, "x"), uToString(rhs, "x"))
	}
	wantDout := uMul(uPowExact(V, term.K), W)
	if !uEqual(Dout, wantDout) {
		t.Fatalf("Dout mismatch: got %s want %s", uToString(Dout, "x"), uToString(wantDout, "x"))
	}
}

// TestExplicitRationalIntegral_ComplexAD exercises the Bug-x8rb fallback integrator
// directly (bypassing the sqrt-quadratic decomposition) on cases spanning: a single
// irreducible quadratic denominator with no linear factors (the exact x8rb trigger
// shape), a bare irreducible quadratic, a mixed linear+irreducible-quadratic
// denominator, and a repeated irreducible quadratic (exercising
// hermiteReduceCoprimeRepeatedPoles with Q=1 AND the atan pole term together).
func TestExplicitRationalIntegral_ComplexAD(t *testing.T) {
	cases := []struct {
		name      string
		N, D      uPoly
		integrand string
	}{
		{
			name:      "x/(11x^2+x-3)",
			N:         uPoly{rq(0), rq(1)},
			D:         uPoly{rq(-3), rq(1), rq(11)},
			integrand: "x/(11*x^2+x-3)",
		},
		{
			name:      "1/(x^2+x+1)",
			N:         uPoly{rq(1)},
			D:         uPoly{rq(1), rq(1), rq(1)},
			integrand: "1/(x^2+x+1)",
		},
		{
			name:      "(3x+1)/((x-1)(x^2-2))",
			N:         uPoly{rq(1), rq(3)},
			D:         uMul(uPoly{rq(-1), rq(1)}, uPoly{rq(-2), rq(0), rq(1)}),
			integrand: "(3*x+1)/((x-1)*(x^2-2))",
		},
		{
			name:      "1/(x^2+1)^2",
			N:         uPoly{rq(1)},
			D:         uMul(uPoly{rq(1), rq(0), rq(1)}, uPoly{rq(1), rq(0), rq(1)}),
			integrand: "1/(x^2+1)^2",
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, ok := explicitRationalIntegral(tc.N, tc.D, "x")
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("explicitRationalIntegral declined for %s", tc.name)
			}
			v, err := verifyByComplexADAt(got, tc.integrand, "x", nil, sqrtQuadOffAxisSamples)
			if err != nil || v.checked < 6 || v.worst > 1e-9 {
				t.Fatalf("%s -> %q: D(answer) != integrand: worst=%.3e checked=%d err=%v", tc.name, got, v.worst, v.checked, err)
			}
		})
	}
}
