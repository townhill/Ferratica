package algebraic

import (
	"errors"
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

// TestBranchBlindNormGcdLogTermDeclines is the Ferratica-ywmd regression: for an
// extension-dependent integrand whose residue polynomial has an irreducible factor of degree
// > 1 over a NON-linearly-split denominator, the norm-gcd fallback used to emit a FALSE
// elementary primitive Σ_{P(z)=0} z·log(v(x,z)) with v depending on x only (its derivative is
// rational in x; the integrand is not — structurally wrong). The fallback must now decline
// with the typed NonElementaryLogPartError instead, for every in-budget R1 corpus piece.
// branchBlindCorpus is the filtered R1 corpus this regression covers. Both the parent and the
// process-isolated child resolve cases from it, so the case key alone identifies the work.
func branchBlindCorpus() []polynomial.R1CorpusPiece {
	var out []polynomial.R1CorpusPiece
	for _, piece := range polynomial.R1PieceCorpusEntries() {
		if piece.Gate != "single_radical_cert_budget" || !piece.FitsBudget || piece.MPoly == nil {
			continue
		}
		out = append(out, piece)
	}
	return out
}

func init() {
	for _, piece := range branchBlindCorpus() {
		piece := piece
		BLRegisterSubprocCase(blSubprocKey("branchblind", piece.Case), func(t *testing.T) {
			assertBranchBlindPieceDeclines(t, piece)
		})
	}
}

// assertBranchBlindPieceDeclines is the actual assertion. It runs SYNCHRONOUSLY inside the
// process-isolated child, so there is no goroutine to leak and no wall clock in the assertion.
func assertBranchBlindPieceDeclines(t *testing.T, piece polynomial.R1CorpusPiece) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	mRF := polynomial.NewRationalFunc(piece.MPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, piece.D).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	rep := polynomial.NewPolyOverFieldMonomial("y", piece.Coeff, 1)
	f := NewAlgebraicFunction(rep, ext)
	res, err := Integrate(f, nil, nil)

	if err != nil {
		var nonElem *NonElementaryLogPartError
		if errors.As(err, &nonElem) {
			return // typed decline: the expected sound outcome
		}
		t.Fatalf("unexpected hard error: %v", err)
	}
	if res == nil {
		t.Fatal("nil result")
	}
	if !res.IsElementary {
		return // sound: no false primitive emitted
	}
	// If a future change makes these genuinely integrate, every log term must be branch-aware:
	// an algebraic argument that involves the extension variable.
	for _, lt := range res.LogTerms {
		if lt.CoeffPoly != nil && lt.AlgArgument != nil &&
			lt.AlgArgument.Var != ext_ExtVarForTest() &&
			lt.AlgArgument.Degree() >= 0 && !algArgumentInvolvesExtVar(lt.AlgArgument) {
			t.Fatalf("branch-blind x-only log argument resurfaced (ywmd): %v", lt.AlgArgument)
		}
	}
}

// TestBranchBlindNormGcdLogTermDeclines runs each corpus piece under the process-isolated hang
// bound. algebraic.Integrate takes no deadline and is not completely bounded, so a genuine
// non-termination must be caught by killing a child rather than by abandoning a goroutine (which
// the previous time.After pattern did) or by relying on a package timeout (the gate runs
// -timeout 0). See bounded_subprocess_test.go. Ferratica-3xyw.
func TestBranchBlindNormGcdLogTermDeclines(t *testing.T) {
	corpus := branchBlindCorpus()
	// A vacuous pass here would silently retire the ywmd soundness regression: the filter depends
	// on corpus Gate/FitsBudget fields that live in another package and could change without this
	// test failing. It also guarantees the positive control's corpus[0] access cannot panic.
	if len(corpus) == 0 {
		t.Fatal("branch-blind corpus is empty: the R1 filter (Gate == single_radical_cert_budget, " +
			"FitsBudget, MPoly != nil) matched nothing, so this regression would pass vacuously")
	}
	for _, piece := range corpus {
		piece := piece
		t.Run(piece.Case, func(t *testing.T) {
			BLRunBounded(t, blSubprocKey("branchblind", piece.Case), 300*time.Second)
		})
	}
}

func ext_ExtVarForTest() string { return "y" }

func algArgumentInvolvesExtVar(p *polynomial.PolyOverField) bool {
	if p == nil {
		return false
	}
	if p.Var == "y" && p.Degree() >= 1 {
		return true
	}
	return false
}
