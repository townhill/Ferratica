package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"
)

// The pattern route (tryErfPhase4FallbackFromHyperexpResidual) still runs FIRST, ahead of the
// Theorem 4.2 decision procedure, so that every integrand it already answered keeps its existing
// answer. Keeping it first is only safe if the two never CONTRADICT each other.
//
// THE PATTERN ROUTE IS NOT A SUBSET OF THE PROCEDURE AS IMPLEMENTED. Mathematically it is: it
// handles u affine in x, and Theorem 4.2 with C algebraically closed covers that. But this
// implementation works over Q, and the pattern route freely writes sqrt(a) for a non-square a --
// int exp(-2x^2+3x-1) dx needs erf((4x-3)/(2 sqrt 2)). There the procedure comes back UNDECIDED,
// citing ErrNeedsAlgebraicConstant, while the pattern route answers. That is not a contradiction,
// and it is exactly why the pattern route must stay first until algebraic constants are minted.
//
// So the invariants asserted here are:
//
//  1. NO CONTRADICTION. The procedure never decides NEGATIVELY where the pattern route answers.
//  2. AGREEMENT. Where the procedure decides positively, both answers differentiate to the
//     integrand and agree on whether an erf term is present.
//  3. COVERAGE WHERE NO ALGEBRAIC CONSTANT IS NEEDED. If u involves only rational coefficients,
//     the procedure MUST decide. This is the assertion that exposed the per-power solving bug:
//     exp(-4x^2) came back undecided even though u = 2x needs no new constant.
//  4. THE ONLY PERMITTED REASON FOR UNDECIDED IS THE DOCUMENTED GAP. Every recorded reason must be
//     ErrNeedsAlgebraicConstant or the ErrErfSearchNotExhaustive summary. Anything else is a bug
//     hiding behind "undecided".
func TestErfPatternRouteAgreesWithDecisionProcedure(t *testing.T) {
	cases := []struct {
		src string
		// needsAlgebraicConstant marks integrands whose erf argument requires sqrt of a
		// non-square rational, which this implementation does not mint.
		needsAlgebraicConstant bool
	}{
		{"exp(-x^2)", false},
		{"x^2*exp(-x^2)", false},
		{"x^4*exp(-x^2)", false},
		{"exp(-x^2+x)", false},
		{"x*exp(-x^2)", false},
		{"x^3*exp(-x^2)", false},
		{"exp(-2*x^2+3*x-1)", true},
		{"exp(-x^2/2)", true},
	}
	for _, tc := range cases {
		t.Run(tc.src, func(t *testing.T) {
			viaPipeline, err := IntegrateString(tc.src, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", tc.src, err)
			}
			if isNonElementaryOutputString(viaPipeline) {
				t.Fatalf("IntegrateString(%q) = %q; the pattern route should answer this", tc.src, viaPipeline)
			}
			// A decisive refutation fails the test. This used to be `== nil`, which can never fail (Ferratica-m3xp8).
			if VerifyByDifferentiation(tc.src, viaPipeline, "x").Refuted() {
				t.Fatalf("pattern route answer %q does not differentiate to %q", viaPipeline, tc.src)
			}

			builder, gamma := sscBuildGamma(t, tc.src)
			dec, err := DecideErfElementary(gamma, builder.Field)
			if err != nil {
				t.Fatalf("DecideErfElementary(%q): %v", tc.src, err)
			}

			// (1) No contradiction.
			if dec.Decided && !dec.HasAntiderivative {
				t.Fatalf("CONTRADICTION: the procedure decided %q has no erf-elementary antiderivative, "+
					"but the pattern route answers it with %q", tc.src, viaPipeline)
			}

			if tc.needsAlgebraicConstant {
				// (4) Undecided, and only for the documented reason.
				if dec.Decided {
					// Deciding positively would also be fine -- it would mean the gap was closed.
					// Check agreement and stop.
					sscAssertRoutesAgree(t, tc.src, viaPipeline, dec.Answer)
					return
				}
				sscAssertOnlyAlgebraicConstantGap(t, tc.src, dec)
				return
			}

			// (3) Coverage.
			if !dec.Decided || !dec.HasAntiderivative {
				t.Fatalf("%q needs no algebraic constant, so the procedure must decide it; got %+v", tc.src, dec)
			}
			// (2) Agreement.
			sscAssertRoutesAgree(t, tc.src, viaPipeline, dec.Answer)
		})
	}
}

func sscAssertRoutesAgree(t *testing.T, src, viaPipeline, decided string) {
	t.Helper()
	// A decisive refutation fails the test. This used to be `== nil`, which can never fail (Ferratica-m3xp8).
	if VerifyByDifferentiation(src, decided, "x").Refuted() {
		t.Fatalf("decision procedure answer %q does not differentiate to %q", decided, src)
	}
	if strings.Contains(viaPipeline, "erf") != strings.Contains(decided, "erf") {
		t.Fatalf("routes disagree on erf for %q: pattern %q vs decided %q", src, viaPipeline, decided)
	}
}

func sscAssertOnlyAlgebraicConstantGap(t *testing.T, src string, dec *ErfDecision) {
	t.Helper()
	if len(dec.Undecided) == 0 {
		t.Fatalf("%q is undecided but carries no reason", src)
	}
	sawGap := false
	for _, reason := range dec.Undecided {
		var gap *ErrNeedsAlgebraicConstant
		switch {
		case errors.As(reason, &gap):
			sawGap = true
		case errors.Is(reason, ErrErfSearchNotExhaustive):
		default:
			t.Fatalf("%q is undecided for a reason other than the documented algebraic-constant gap: %v",
				src, reason)
		}
	}
	if !sawGap {
		t.Fatalf("%q is undecided but no ErrNeedsAlgebraicConstant was recorded", src)
	}
}

// Regression for the per-power solving bug. The section 7 power equations share their d_i, but a
// d_i whose candidate has no term at power j is UNCONSTRAINED by that equation. Solving each power
// separately with a particular-solution solver sets such a d_i to zero, so two powers then
// "disagree" about a constant only one of them determines, and the decomposition is reported
// missing. With an exhaustive candidate search that becomes a false negative.
//
// The builder writes exp(-4x^2) as a negative power of exp(x^2/2)^2, which puts its two
// candidates u = 2x and u = x at DIFFERENT powers of the top monomial -- exactly the shape that
// exposed it. Variations cover other dilations and polynomial prefactors.
func TestDecideErfElementaryJointPowersFamily(t *testing.T) {
	cases := []struct {
		src      string
		wantErf  bool
		wantUArg string // a fragment the erf argument must contain
	}{
		{"exp(-4*x^2)", true, "erf(2*x)"},
		{"x^2*exp(-4*x^2)", true, "erf(2*x)"},
		{"exp(-9*x^2)", true, "erf(3*x)"},
		{"exp(-x^2/4)", true, "erf((1/2)*x)"},
		{"exp(-9*x^2+x)", true, "erf(3*x"},
		{"x*exp(-4*x^2)", false, ""},
		{"x^3*exp(-4*x^2)", false, ""},
	}
	for _, tc := range cases {
		t.Run(tc.src, func(t *testing.T) {
			builder, gamma := sscBuildGamma(t, tc.src)
			dec, err := DecideErfElementary(gamma, builder.Field)
			if err != nil {
				t.Fatalf("DecideErfElementary: %v", err)
			}
			if !dec.Decided || !dec.HasAntiderivative {
				t.Fatalf("%q must be decided positively; got %+v", tc.src, dec)
			}
			// A decisive refutation fails the test. This used to be `== nil`, which can never fail (Ferratica-m3xp8).
			if VerifyByDifferentiation(tc.src, dec.Answer, "x").Refuted() {
				t.Fatalf("answer %q does not differentiate to %q", dec.Answer, tc.src)
			}
			if got := strings.Contains(dec.Answer, "erf"); got != tc.wantErf {
				t.Fatalf("answer %q: erf present = %v, want %v", dec.Answer, got, tc.wantErf)
			}
			if tc.wantUArg != "" && !strings.Contains(dec.Answer, tc.wantUArg) {
				t.Fatalf("answer %q should contain %q", dec.Answer, tc.wantUArg)
			}
		})
	}
}

// The same bug, pinned one level down: two candidates at different powers of theta must yield a
// JOINT decomposition, with each d_i taken from the equation that actually constrains it.
func TestSolveErfDecompositionCandidatesAtDifferentPowers(t *testing.T) {
	builder, gamma := sscBuildGamma(t, "exp(-4*x^2)")
	star, err := AdjoinSquareRootsOfGenerators(builder.Field)
	if err != nil {
		t.Fatalf("AdjoinSquareRootsOfGenerators: %v", err)
	}
	gammaStar, err := star.Transport(gamma)
	if err != nil {
		t.Fatalf("Transport: %v", err)
	}
	mr, err := MakeMinimalRank(star.Star)
	if err != nil {
		t.Fatalf("MakeMinimalRank: %v", err)
	}
	gammaE, err := mr.Transport(gammaStar)
	if err != nil {
		t.Fatalf("Transport: %v", err)
	}
	set, err := EnumerateErfCandidates(mr.Tower, gammaE)
	if err != nil {
		t.Fatalf("EnumerateErfCandidates: %v", err)
	}

	theta := mr.Result.GetTopExtension().Var
	powersSeen := map[int]bool{}
	for _, c := range set.Candidates {
		coeffs, err := laurentInTheta(c.UPrimeV, theta)
		if err != nil {
			t.Fatalf("laurentInTheta: %v", err)
		}
		for j := range coeffs {
			powersSeen[j] = true
		}
	}
	if len(set.Candidates) < 2 || len(powersSeen) < 2 {
		t.Fatalf("this regression needs at least two candidates at different powers; got %d candidates "+
			"over powers %v", len(set.Candidates), powersSeen)
	}

	d, w, residual, ok, err := solveErfDecomposition(mr.Tower, gammaE, set.Candidates)
	if err != nil {
		t.Fatalf("solveErfDecomposition: %v", err)
	}
	if !ok {
		t.Fatal("a joint decomposition exists (u = 2x, d = 1/2) but none was reported: " +
			"this is the per-power solving bug")
	}

	// Reconstruct gamma = w' + sum d_i u_i' v_i + residual, independently of the solver.
	D := mr.Tower.Field.DerivOp
	recon := D.DerivRationalFunc(w).Add(residual)
	for i, c := range set.Candidates {
		recon = recon.Add(c.UPrimeV.Mul(d[i]))
	}
	if !recon.Simplify().Sub(gammaE).Simplify().IsZero() {
		t.Fatalf("decomposition does not reconstruct gamma: got %s, want %s",
			recon.Simplify().String(), gammaE.String())
	}

	// The u = 2x candidate must carry d = 1/2, since gamma = (1/2) * (2x)' * exp(-(2x)^2).
	found := false
	for i, c := range set.Candidates {
		if c.U.String() == "2*x" || c.U.String() == "-2*x" {
			found = true
			want := NewRationalConst(big.NewRat(1, 2))
			if c.U.String() == "-2*x" {
				want = NewRationalConst(big.NewRat(-1, 2))
			}
			if !d[i].Sub(want).Simplify().IsZero() {
				t.Fatalf("d for u = %s is %s, want %s", c.U.String(), d[i].String(), want.String())
			}
		}
	}
	if !found {
		t.Fatal("expected a candidate with u = +/- 2x")
	}
}
