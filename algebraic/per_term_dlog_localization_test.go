package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"testing"

	"ferratica/polynomial"
)

// algebraicFunctionPoleSupport returns the distinct denominators appearing among the coefficients
// of an algebraic function's representation, as strings, sorted for stable output.
//
// An AlgebraicFunction is a polynomial in y whose coefficients are RationalFuncs in x (and, over
// K, in the constant generator). Its poles as a function on the curve therefore lie over the zero
// sets of those denominators. Comparing that support term by term against h's localizes a
// value-level error to a place, which the degree-8 aggregate sum cannot do.
//
// REDUCTION MODULO THE CONSTANT IS MANDATORY HERE, NOT COSMETIC. Simplify() cancels a gcd over
// Q[x, c1], but the coefficients live in K[x] = Q[x, c1]/(c1^2 - 3). A denominator that has been
// RATIONALIZED — multiplied through by the constant's conjugate, exactly the canonicalization
// described at log_part.go:129 — acquires a conjugate factor that a Q-gcd can never cancel, so an
// unreduced reading reports conjugate poles that do not exist over K. Reducing modulo the field
// first is what separates a genuine conjugate pole from that artifact.
func algebraicFunctionPoleSupport(a *AlgebraicFunction, field *polynomial.DifferentialField) []string {
	if a == nil || a.Rep == nil {
		return nil
	}
	seen := map[string]bool{}
	add := func(rf *polynomial.RationalFunc) {
		if rf == nil || rf.Den == nil {
			return
		}
		if field != nil {
			if red, err := polynomial.ReduceRationalFuncModuloField(rf, field); err == nil && red != nil {
				rf = red
			}
		}
		s := rf.Simplify()
		if s == nil || s.Den == nil || s.Den.IsConstant() {
			return
		}
		seen[s.Den.String()] = true
	}
	add(a.Rep.Const)
	for t := a.Rep.Head; t != nil; t = t.Next {
		add(t.Coeff)
	}
	out := make([]string, 0, len(seen))
	for k := range seen {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// termShape summarizes a LogTerm's parameterization for the diagnostic log.
func termShape(term LogTerm) string {
	switch {
	case term.CoeffPoly != nil:
		rc := "nil (bare z)"
		if term.RootCoeffPoly != nil {
			rc = fmt.Sprintf("deg %d", term.RootCoeffPoly.Degree())
		}
		argDeg := -1
		if term.AlgArgument != nil {
			argDeg = term.AlgArgument.Degree()
		}
		return fmt.Sprintf("RootSum[CoeffPoly deg %d, c(z)=%s, arg deg %d]",
			term.CoeffPoly.Degree(), rc, argDeg)
	case term.Coeff != nil:
		return "rational-coefficient log"
	default:
		return "unknown shape"
	}
}

// TestWelzPerTermDlogLocalization is step 2 of the "Next" list in
// implementation_plan_relative_residue_field_emission_and_verification.md: with G1 fixed (the
// emitted derivative is now K-valued) and G4 answered (both embedding branches exhausted), the
// residual error is in the VALUES — the coefficients c(z) or the pulled-back arguments.
//
// Inspecting the degree-8 aggregate Sigma dlog - h does not say WHICH term is wrong. This test
// compares each term's dlog against h individually, by pole support, so the error localizes to a
// place and therefore to a specific generator.
//
// WHAT THE OUTCOMES MEAN.
//   - A term whose poles are NOT among h's poles carries a spurious factor. Trager Ch.5 p.277
//     warns exactly this: a quotient h1/h2 "may acquire extraneous poles", to be removed by
//     rationalizing the denominator and dropping factors coprime to A1/A2. That would place the
//     defect in generator construction, not in the coefficients.
//   - If every term's support lies inside h's, the arguments are structurally right and the error
//     is in the weights c(z) — a coefficient problem, not a divisor problem.
//
// Require every current term to differentiate exactly and the aggregate
// to reproduce the Hermite remainder. Log the pole supports on failure.
func TestWelzPerTermDlogLocalization(t *testing.T) {
	if !relativeEmissionEnabled() {
		t.Skip("relative emission is disabled (BL_RELATIVE_EMISSION=0); on the absolute path the mismatch is G1, already diagnosed")
	}
	_, h, basis, D, field, constVar := welzTargetLogPartInputs(t)

	hSupport := algebraicFunctionPoleSupport(h, field)
	t.Logf("h pole support (%d distinct denominators, reduced mod the constant):", len(hSupport))
	for _, s := range hSupport {
		t.Logf("    %s", s)
	}

	tracer := &recordingTracer{}
	terms, logErr := IntegrateLogPart(h, basis, D, field, tracer)
	if logErr != nil || len(terms) == 0 {
		t.Fatalf("expected relative log terms: %v", logErr)
	}

	ext := basis.Extension
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for i, term := range terms {
		d, ok, derr := logTermDerivative(term, basis, D, field)
		if derr != nil || !ok || d == nil {
			t.Fatalf("term %d: %s has no exact derivative (ok=%v err=%v)", i, termShape(term), ok, derr)
		}
		sum = sum.Add(d)

		// Report the reduced denominators verbatim. Deliberately NOT classified as
		// "extraneous" here: a term's denominator legitimately contains h's own factors, so
		// set containment on whole-denominator strings would mis-flag almost every term.
		// The aggregate difference below is the sound comparison.
		support := algebraicFunctionPoleSupport(d, field)
		t.Logf("term %2d: %s  mentions %s: %v", i, termShape(term), constVar,
			algebraicFunctionDependsOnConst(d, constVar))
		for _, s := range support {
			t.Logf("           den: %s", s)
		}
	}

	diff := sum.Add(h.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if algebraicFunctionIsZeroInField(diff, field) {
		return
	}
	t.Errorf("sum of log derivatives fails to reproduce h over the constant field")
	t.Logf("=== AGGREGATE ===")
	t.Logf("terms=%d", len(terms))
	t.Logf("Sigma dlog is zero: %v", algebraicFunctionIsZero(sum))
	t.Logf("Sigma dlog - h is zero: %v", algebraicFunctionIsZero(diff))

	// THE SOUND COMPARISON. Reduced modulo the constant, the difference's denominators are the
	// loci where Sigma dlog fails to reproduce h. A factor here that is coprime to h's own
	// denominator is a pole the emitted terms invented, which per Trager Ch.6 p.281 disqualifies
	// the generator outright: a principal generator has orders EXACTLY those of D.
	diffSupport := algebraicFunctionPoleSupport(diff, field)
	t.Logf("(Sigma dlog - h) pole support (%d, reduced mod the constant):", len(diffSupport))
	for _, s := range diffSupport {
		t.Logf("    %s", s)
	}
	t.Logf("h pole support, for comparison:")
	for _, s := range hSupport {
		t.Logf("    %s", s)
	}

	// An EMPTY difference support with a NONZERO difference is the informative outcome: every
	// pole and residue of h is reproduced exactly, and what remains is a differential with no
	// finite poles. Print it, since its shape decides whether this is a genuine missing term or a
	// holomorphic remainder the log part was never responsible for.
	if len(diffSupport) == 0 && !algebraicFunctionIsZero(diff) {
		t.Logf("=== RESIDUAL IS POLE-FREE; printing it coefficient-wise (y-degree : coefficient) ===")
		if diff.Rep != nil {
			if diff.Rep.Const != nil {
				if red, err := polynomial.ReduceRationalFuncModuloField(diff.Rep.Const, field); err == nil && red != nil {
					t.Logf("    y^0 : %s", red.Simplify())
				}
			}
			for tm := diff.Rep.Head; tm != nil; tm = tm.Next {
				if red, err := polynomial.ReduceRationalFuncModuloField(tm.Coeff, field); err == nil && red != nil {
					t.Logf("    y^%d : %s", tm.Exp, red.Simplify())
				}
			}
		}
	}
}
