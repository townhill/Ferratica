package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Mixed residues: finite poles AND the places over x = infinity (Ferratica-hoqq).
//
// Trager Ch.5 §5.2 (printed p.276, Trager/images/Chapter 5/page_275.png) computes the logarithmic part
// from "a basis for the vector space spanned by the roots of R over the rationals", obtained by
// applying "gaussian elimination to this collection of vectors ... to find a minimal basis over
// Q". §5.3 on the same page then makes each basis element one log term: "the basis for the
// residues over Q become our candidates for coefficients of the log terms ... For each candidate
// we next proceed to compute an associated divisor. The minimum multiple of this divisor that is
// principal will provide us with the appropriate scaling of the candidate coefficient."
//
// The roots of R are the residues at ALL places -- p.275 (page_274.png): "a Q-basis for the roots
// of R provides us with a Q-basis for the residues" -- and when the integrand has poles at
// x = infinity the places over infinity carry residues of their own, which the finite residue
// polynomial does not see. With residues in both sets no construction over the finite orbits
// alone can be the whole logarithmic part, and every exact single-term gate on that path is
// unsatisfiable for exactly that reason.
//
// WHEN THE TWO SETS SEPARATE. Fix any Q-basis a_1..a_r of the whole residue span and write
// res_P = sum_j n_Pj * a_j. Trager's divisor for a_j is D_j = sum_P n_Pj * P over ALL places;
// split it as D_j = D_j^finite + D_j^infinity. Each half is a divisor with the SAME coefficient
// a_j, so using both in place of D_j reproduces every residue exactly -- it is the same log part
// written with more divisors than basis elements, which §5.3 nowhere forbids. What it needs is
// that each half have DEGREE ZERO, since only degree-zero divisors can be principal, and
//
//	deg D_j^finite = sum over finite P of n_Pj,
//
// so all of them vanish exactly when the residues at the finite places SUM TO ZERO. By the
// residue theorem that is the same as the residues at infinity summing to zero.
//
// So the condition is a balance condition, not an independence condition: the two sets of
// residues may share values, or span the same Q-space, and the split is still legitimate. What it
// cannot survive is a nonzero net residue on one side, where a divisor genuinely has to reach
// across from the finite places to infinity to close up to degree zero. The infinity construction
// checks the balance itself, exactly, and declines otherwise (see
// cubicInfinityResidueLogTermCandidate).
//
// The assembled sum is exact-verified against the integrand before it is returned, so a half that
// comes back wrong -- the balance permits the split but does not promise either half is
// realizable on this curve -- declines instead of becoming an answer.
//
// A SUFFICIENT CONSTRUCTION, NOT TRAGER'S NECESSARY-AND-SUFFICIENT ONE (Ferratica-nxwwc).
// Trager asks that a multiple of D_j be principal; the split asks that a multiple of each HALF be,
// and a half can need a larger multiple than the whole. For (-1+x)/((1+x)*(2+x^3)^(1/3)) on
// y^3 = x^3 + 2, with the pole x = -1, D_j is (up to sign) the divisor of a quotient of two
// tangent lines at places over x = -1, so it is principal outright, while its finite half is only
// torsion of order 3 (the infinity half has the same order, in the opposite class). A finite half
// of order 3 is not found as one finite-only generator by the machinery behind the inner call
// below: the per-orbit generators it builds (kReducedOrbitLogPart) are the tangent lines
// themselves, with poles at infinity, and it finishes the finite half with the infinity block of
// ITS OWN remainder (kCompleteOrbitCandidateAtInfinity, k_divisor_sum_order.go). That block comes
// back through the inner integrateLogPartCore call as one more term over the same residue
// polynomial and the same log argument as the infinity block built here, and
// mergeEqualRootSumBlocks adds the two by linearity, so the answer prints one block over the
// logarithm instead of two -- and for the integrand above the two cancel exactly and none is
// printed.

// splitFiniteInfinityResidueLogPart builds the whole logarithmic part when the residues at the
// places over x = infinity form a balanced block of their own: the infinity divisors supply one
// set of Trager §5.3 divisors, the ordinary finite machinery supplies the rest, and the two are
// assembled and verified together.
//
// HOW THE FINITE HALF IS OBTAINED. The infinity block's derivative is subtracted from h and the
// remainder is handed back to the log-part machinery, which then sees a differential with no
// residues at infinity at all -- exactly the situation every finite construction here was written
// for. Its own exact gates then ask the right question, "does this account for everything the
// infinity block does not", instead of the unsatisfiable "does this account for the whole
// integrand" that made these integrands fail outright. Doing it this way rather than
// re-implementing a finite assembler means the split inherits EVERY finite route -- the rational
// residue divisors, Trager's §5.3 argument, the divisor sum, the order ladder and the residue
// lattice -- instead of the two or three a hand-written one would remember.
//
// h - dlog is a function on the same curve with the same finite poles, because a dlog has only
// simple poles and the infinity block's residue at every finite place is zero.
func splitFiniteInfinityResidueLogPart(
	h *AlgebraicFunction,
	RzInf *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]LogTerm, bool) {
	if h == nil || basis == nil || basis.Extension == nil || D == nil ||
		RzInf == nil || RzInf.Var == "" {
		return nil, false
	}
	// AlgebraicFunction.Add panics on a pointer mismatch, and this route is the only place that
	// adds a function built from the BASIS to the integrand. They are the same object on every
	// path that reaches here, so the guard is a decline rather than a repair.
	if h.Extension != basis.Extension {
		return nil, false
	}
	// The construction checks the balance condition itself: it declines unless the residues at
	// the three places over infinity sum to zero.
	infTerm, okInf := cubicInfinityResidueLogTermCandidate(h, basis, RzInf.Var)
	if !okInf || infTerm == nil {
		mrlDebugf("infinity split: no infinity-divisor candidate for R_inf=%s", RzInf.String())
		return nil, false
	}
	dInf, okD, derr := logTermDerivativeVia(*infTerm, basis, D, field)
	if derr != nil || !okD || dInf == nil {
		mrlDebugf("infinity split: infinity term not differentiable (ok=%v err=%v)", okD, derr)
		return nil, false
	}
	hFinite := h.Add(dInf.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if hFinite == nil || hFinite.Rep == nil {
		return nil, false
	}

	// The ordinary machinery first, and its block is CHECKED against hFinite before it is used.
	// hFinite has no residues at infinity by construction, so its logarithmic part must stand on
	// its own; a block that does not is the ordinary loop having committed to one construction
	// per orbit with no way to revisit a wrong one. The multi-orbit retry can revisit it, so an
	// unverified block is a reason to ask for that rather than to give up.
	finiteTerms, ferr := integrateLogPartCore(
		hFinite, basis, D, field, polynomial.NoOpTracer{}, nil, false)
	finiteOK := false
	if ferr == nil {
		if ok, _, verr := verifyLogPartDerivative(hFinite, finiteTerms, basis, D, field); verr == nil && ok {
			finiteOK = true
		}
	}
	if !finiteOK {
		var rebuilt bool
		finiteTerms, rebuilt = rebuildMultiOrbitLogPart(hFinite, basis, D, field)
		if !rebuilt {
			mrlDebugf("infinity split: finite block declined: %v", ferr)
			return nil, false
		}
	}

	// The finite block can itself END in an infinity block over the same residue polynomial and the
	// same log argument as infTerm (kCompleteOrbitCandidateAtInfinity, reached through the inner
	// integrateLogPartCore call above). Printing both would give two sums over one logarithm, so
	// equal blocks are added first (Ferratica-nxwwc); the sum is exact, and the verification
	// that follows is of the MERGED list, so it also proves the merge.
	all := mergeEqualRootSumBlocks(append(append([]LogTerm(nil), finiteTerms...), *infTerm))
	if len(all) == 0 {
		mrlDebugf("infinity split: every block cancelled; nothing to verify")
		return nil, false
	}
	verified, _, verr := verifyLogPartDerivative(h, all, basis, D, field)
	if verr != nil || !verified {
		mrlDebugf("infinity split: assembled sum failed verification (%d finite + 1 infinity)",
			len(finiteTerms))
		return nil, false
	}
	mrlDebugf("infinity split: assembled %d finite + 1 infinity term(s) as %d after merging equal blocks, verified",
		len(finiteTerms), len(all))
	return all, true
}

// mergeEqualRootSumBlocks adds the plain RootSum blocks of terms that sum the same logarithm over
// the roots of the same polynomial, and drops a block whose coefficients cancel
// (Ferratica-nxwwc).
//
// THE IDENTITY, which makes the merge exact and not a display simplification. For two blocks over
// the same P with the same log argument v(z),
//
//	Σ_{P(z)=0} c1(z)·log v(z) + Σ_{P(z)=0} c2(z)·log v(z) = Σ_{P(z)=0} (c1 + c2)(z)·log v(z),
//
// termwise in the roots, and a coefficient only matters at the roots of P, so the merged
// coefficient is (c1 + c2) reduced modulo P (the remainder of polynomial.PolyDivide). A zero
// remainder is the zero sum and the block disappears. Merging changes no derivative, no residue and
// no divisor; it only stops one logarithm from being printed under two sums.
//
// WHICH TERMS MERGE. Only a PLAIN RootSum block: CoeffPoly and AlgArgument set, no rational
// Coeff/Argument, no VerifyAs, not arcsin/arctan, ResidueScale <= 1 (a scale above 1 says the
// coefficient is not the residue itself, and consumers rebuild divisors from it). Everything else
// is passed through untouched, in place. Two plain blocks are equal-keyed when their CoeffPoly are
// exactly equal and their AlgArgument are exactly equal, decided by exact subtraction on the
// polynomials and never by comparing strings; the variable names are compared too, because the
// dense arithmetic is keyed by exponent alone and would call z^3 - 1 and w^3 - 1 equal.
//
// A later equal-keyed block is merged into the FIRST one, which keeps its position; the merged
// block is a NEW LogTerm, and RootCoeffPoly is nil (Trager's bare z) whenever the reduced
// coefficient is exactly z. Surviving terms keep the order of their first occurrence. If the
// division fails, or a coefficient is not in the variable of CoeffPoly, those two terms are not
// merged. The input slice and the polynomials it points to are never mutated.
func mergeEqualRootSumBlocks(terms []LogTerm) []LogTerm {
	out := make([]LogTerm, 0, len(terms))
	for _, t := range terms {
		if !isPlainRootSumBlock(t) {
			out = append(out, t)
			continue
		}
		merged := false
		for i := range out {
			if !isPlainRootSumBlock(out[i]) ||
				!polyOverFieldExactlyEqual(out[i].CoeffPoly, t.CoeffPoly) ||
				!polyOverFieldExactlyEqual(out[i].AlgArgument, t.AlgArgument) {
				continue
			}
			rem, ok := addRootSumCoefficients(out[i], t)
			if !ok {
				continue
			}
			if rem.IsZero() {
				out = append(out[:i], out[i+1:]...)
			} else {
				block := LogTerm{CoeffPoly: out[i].CoeffPoly, AlgArgument: out[i].AlgArgument, RootCoeffPoly: rem}
				bareZ := polynomial.NewPolyOverFieldMonomial(out[i].CoeffPoly.Var, polynomial.NewRationalOne(), 1)
				if polyOverFieldExactlyEqual(rem, bareZ) {
					block.RootCoeffPoly = nil
				}
				out[i] = block
			}
			merged = true
			break
		}
		if !merged {
			out = append(out, t)
		}
	}
	return out
}

// isPlainRootSumBlock reports whether t is exactly Σ_{CoeffPoly(z)=0} c(z)·log(AlgArgument(z)) with
// nothing else attached: the only shape mergeEqualRootSumBlocks may add. A CoeffPoly of degree 0
// has no roots, and one without a variable name has no z to write the bare coefficient in; both
// are left alone.
func isPlainRootSumBlock(t LogTerm) bool {
	return t.CoeffPoly != nil && t.CoeffPoly.Degree() >= 1 && t.CoeffPoly.Var != "" &&
		t.AlgArgument != nil && t.Coeff == nil && t.Argument == nil && len(t.VerifyAs) == 0 &&
		!t.IsArcsin && !t.IsArctan && t.ResidueScale <= 1
}

// rootSumCoefficient is the coefficient polynomial c(z) of a plain RootSum block: RootCoeffPoly,
// or the monomial z in the variable of CoeffPoly when it is nil (nil means bare z).
func rootSumCoefficient(t LogTerm) *polynomial.PolyOverField {
	if t.RootCoeffPoly != nil {
		return t.RootCoeffPoly
	}
	return polynomial.NewPolyOverFieldMonomial(t.CoeffPoly.Var, polynomial.NewRationalOne(), 1)
}

// addRootSumCoefficients returns (c_a + c_b) reduced modulo the common CoeffPoly of two plain
// blocks, ok=false when the sum cannot be formed exactly: a coefficient in another variable than the
// roots' (Add would silently resolve the clash) or a failed division.
func addRootSumCoefficients(a, b LogTerm) (*polynomial.PolyOverField, bool) {
	P := a.CoeffPoly
	ca, cb := rootSumCoefficient(a), rootSumCoefficient(b)
	for _, c := range []*polynomial.PolyOverField{ca, cb} {
		if c.Degree() >= 1 && c.Var != P.Var {
			return nil, false
		}
	}
	_, rem, err := polynomial.PolyDivide(ca.Add(cb), P)
	if err != nil || rem == nil {
		return nil, false
	}
	return rem, true
}

// polyOverFieldExactlyEqual decides a == b by exact subtraction, nil meaning zero. The variable
// names must agree for a positive degree: Sub keys its dense form by exponent alone and falls back
// to the first non-empty variable on a clash, so on its own it would call z^3 - 1 and w^3 - 1 equal.
func polyOverFieldExactlyEqual(a, b *polynomial.PolyOverField) bool {
	aZero, bZero := a == nil || a.IsZero(), b == nil || b.IsZero()
	if aZero || bZero {
		return aZero && bZero
	}
	if a.Degree() != b.Degree() || (a.Degree() >= 1 && a.Var != b.Var) {
		return false
	}
	return a.Sub(b).IsZero()
}
