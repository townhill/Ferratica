package algebraic

// The exact-proof capability: verifiedLogPart.
//
// The routing gate in integrateWithFieldTracedRouted may skip its derivative verification only
// when it holds a capability proving that exact obligation is already discharged. These tests
// pin the two properties that makes safe:
//
//	1. a capability exists ONLY after the real proof succeeded;
//	2. it applies ONLY to the exact target and the exact differentiated terms it owns.
//
// Everything else — a different target, a rebuilt term, a different VerifyAs, no capability at
// all — must fall through to the unchanged verifier.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// verifiedFixture builds a genuinely verified log part: div(y-1) on y³ = 1-x³, whose dlog is
// computed exactly and then used as the verification target.
func verifiedFixture(t *testing.T) (*AlgebraicFunction, []LogTerm, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	ext := cubicFermatExt(t)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	terms := []LogTerm{{
		Coeff:    polynomial.NewRationalConst(big.NewRat(1, 2)),
		Argument: algFuncYMinusOne(ext),
	}}
	D := polynomial.CreateBaseDiffOperator("x")
	h, ok, err := logTermDerivative(terms[0], basis, D)
	if err != nil || !ok || h == nil {
		t.Fatalf("fixture dlog: ok=%v err=%v", ok, err)
	}
	return h, terms, basis, D
}

func TestVerifiedLogPart_MintedOnlyOnSuccess(t *testing.T) {
	h, terms, basis, D := verifiedFixture(t)

	proof, verified, mismatch, err := certifyLogPartDerivative(h, terms, basis, D)
	if err != nil || !verified || mismatch {
		t.Fatalf("fixture did not verify: verified=%v mismatch=%v err=%v", verified, mismatch, err)
	}
	if proof == nil {
		t.Fatal("successful proof produced no capability")
	}
	if !proof.covers(h, terms) {
		t.Fatal("capability does not cover the obligation it was minted from")
	}

	// A FAILED proof must never mint one. Doubling the target breaks the identity.
	twoH := h.Scale(polynomial.NewRationalConst(big.NewRat(2, 1)))
	bad, verified, _, err := certifyLogPartDerivative(twoH, terms, basis, D)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if verified {
		t.Fatal("doubled target verified; fixture is not discriminating")
	}
	if bad != nil {
		t.Fatal("a failed proof produced a capability")
	}
}

func TestVerifiedLogPart_DoesNotCoverADifferentTarget(t *testing.T) {
	h, terms, basis, D := verifiedFixture(t)
	proof, verified, _, err := certifyLogPartDerivative(h, terms, basis, D)
	if err != nil || !verified || proof == nil {
		t.Fatalf("fixture setup failed: %v", err)
	}
	other := h.Scale(polynomial.NewRationalConst(big.NewRat(3, 1)))
	if proof.covers(other, terms) {
		t.Fatal("capability for h claimed to cover a different target")
	}
	// The gate must therefore still run the real proof for that target.
	if v, _, _ := verifyLogPartDerivativeUnlessProven(proof.covers(other, terms), other, terms, basis, D); v {
		t.Fatal("gate accepted a different target without proving it")
	}
}

func TestVerifiedLogPart_DoesNotCoverRebuiltOrChangedTerms(t *testing.T) {
	h, terms, basis, D := verifiedFixture(t)
	proof, verified, _, err := certifyLogPartDerivative(h, terms, basis, D)
	if err != nil || !verified || proof == nil {
		t.Fatalf("fixture setup failed: %v", err)
	}
	ext := basis.Extension

	// A term rebuilt to be structurally equal is NOT the object that was differentiated.
	rebuilt := []LogTerm{{
		Coeff:    polynomial.NewRationalConst(big.NewRat(1, 2)),
		Argument: algFuncYMinusOne(ext),
	}}
	if proof.covers(h, rebuilt) {
		t.Error("capability covered a rebuilt term; identity is not being enforced")
	}

	// A changed coefficient must not be covered.
	changed := append([]LogTerm(nil), terms...)
	changed[0].Coeff = changed[0].Coeff.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))
	if proof.covers(h, changed) {
		t.Error("capability covered a term with a changed coefficient")
	}

	// A different VerifyAs must not be covered: VerifyAs is what the verifier actually
	// differentiates when present, so certifying the display alone would be unsound.
	withVerifyAs := append([]LogTerm(nil), terms...)
	withVerifyAs[0].VerifyAs = []LogTerm{{
		Coeff:    polynomial.NewRationalConst(big.NewRat(1, 2)),
		Argument: algFuncYMinusOne(ext),
	}}
	if proof.covers(h, withVerifyAs) {
		t.Error("capability covered a term carrying a different VerifyAs representation")
	}

	// Appending to the caller's slice must not extend what the capability claims.
	extended := append(append([]LogTerm(nil), terms...), terms[0])
	if proof.covers(h, extended) {
		t.Error("capability covered a longer term list")
	}
}

func TestVerifiedLogPart_NoCapabilityMeansTheGateRuns(t *testing.T) {
	h, terms, basis, D := verifiedFixture(t)

	// nil capability: covers must be false, and the gate must do the real proof.
	var none *verifiedLogPart
	if none.covers(h, terms) {
		t.Fatal("nil capability claimed coverage")
	}
	verified, mismatch, err := verifyLogPartDerivativeUnlessProven(none.covers(h, terms), h, terms, basis, D)
	if err != nil {
		t.Fatalf("gate errored: %v", err)
	}
	if !verified || mismatch {
		t.Fatalf("gate did not run the real proof for an uncertified result: verified=%v mismatch=%v", verified, mismatch)
	}

	// An empty sink behaves the same way — this is every log-part route other than the
	// mixed-lattice one.
	var sink proofSink
	if sink.get().covers(h, terms) {
		t.Fatal("empty sink claimed coverage")
	}
}

// TestVerifiedLogPart_OwnsItsTerms proves the capability is insulated from later mutation of
// the caller's slice: it copies at the proof boundary.
func TestVerifiedLogPart_OwnsItsTerms(t *testing.T) {
	h, terms, basis, D := verifiedFixture(t)
	proof, verified, _, err := certifyLogPartDerivative(h, terms, basis, D)
	if err != nil || !verified || proof == nil {
		t.Fatalf("fixture setup failed: %v", err)
	}
	// Mutate the caller's slice in place after the proof.
	terms[0].Coeff = terms[0].Coeff.Mul(polynomial.NewRationalConst(big.NewRat(5, 1)))
	if proof.covers(h, terms) {
		t.Fatal("capability still covered terms after they were mutated in place")
	}
}

// --- per-verification dlog memo ---
//
// dlog(f) = f'/f is independent of how often f occurs, so a factor repeated across VerifyAs
// lists must cost one exact derivative-and-inversion. These tests pin that the memo reuses ONLY
// on exact algebraic identity: a different factor, a different coefficient, or a different curve
// context must each force a fresh computation.

func TestLogVerifyContext_RepeatedFactorComputedOnce(t *testing.T) {
	_, terms, basis, D := verifiedFixture(t)
	ctx := newLogVerifyContext()

	first, ok, err := ctx.dlogOf(terms[0], basis, D)
	if err != nil || !ok || first == nil {
		t.Fatalf("first dlog failed: ok=%v err=%v", ok, err)
	}
	if ctx.misses != 1 || ctx.hits != 0 {
		t.Fatalf("after one distinct factor: hits=%d misses=%d, want 0/1", ctx.hits, ctx.misses)
	}

	// The same factor again — and also a structurally identical REBUILD, which must still hit
	// because reuse is decided by exact algebraic equality, not object identity.
	if _, _, err := ctx.dlogOf(terms[0], basis, D); err != nil {
		t.Fatalf("repeat dlog errored: %v", err)
	}
	rebuilt := LogTerm{
		Coeff:    polynomial.NewRationalConst(big.NewRat(1, 2)),
		Argument: algFuncYMinusOne(basis.Extension),
	}
	second, ok, err := ctx.dlogOf(rebuilt, basis, D)
	if err != nil || !ok {
		t.Fatalf("rebuilt dlog failed: ok=%v err=%v", ok, err)
	}
	if ctx.misses != 1 {
		t.Errorf("a repeated factor was recomputed: hits=%d misses=%d, want misses=1", ctx.hits, ctx.misses)
	}
	if ctx.hits != 2 {
		t.Errorf("hits=%d, want 2", ctx.hits)
	}
	// The reused value must be the same exact differential.
	if !second.Add(first.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))).Rep.IsZero() {
		t.Error("reused dlog differs from the freshly computed one")
	}
}

func TestLogVerifyContext_DistinctFactorsDoNotCollide(t *testing.T) {
	_, terms, basis, D := verifiedFixture(t)
	ctx := newLogVerifyContext()
	if _, _, err := ctx.dlogOf(terms[0], basis, D); err != nil {
		t.Fatalf("dlog: %v", err)
	}
	// Same log argument, different coefficient: a different contribution, so it must recompute.
	other := terms[0]
	other.Coeff = polynomial.NewRationalConst(big.NewRat(1, 3))
	if _, _, err := ctx.dlogOf(other, basis, D); err != nil {
		t.Fatalf("dlog: %v", err)
	}
	if ctx.misses != 2 {
		t.Errorf("a distinct factor was served from the memo: hits=%d misses=%d", ctx.hits, ctx.misses)
	}
}

func TestLogVerifyContext_DifferentCurveContextNeverShares(t *testing.T) {
	_, terms, basis, D := verifiedFixture(t)
	// A second, independently built extension for the same curve: structurally equal, but a
	// different context. Sharing arithmetic across it must not happen.
	otherExt := cubicFermatExt(t)
	ctx := newLogVerifyContext()
	if _, _, err := ctx.dlogOf(terms[0], basis, D); err != nil {
		t.Fatalf("dlog: %v", err)
	}
	foreign := LogTerm{
		Coeff:    polynomial.NewRationalConst(big.NewRat(1, 2)),
		Argument: algFuncYMinusOne(otherExt),
	}
	if _, _, err := ctx.dlogOf(foreign, basis, D); err != nil {
		t.Fatalf("dlog: %v", err)
	}
	if ctx.hits != 0 {
		t.Errorf("memo shared arithmetic across curve contexts: hits=%d", ctx.hits)
	}
}
