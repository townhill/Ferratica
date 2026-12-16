package algebraic

import (
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// TestResidueWeightedDivisorLogPart is the regression for the genus-1 third-kind logarithmic
// construction (plan R1.2, Ferratica-xclo).
//
// int((1+x)/((-2+x)*sqrt(1+x^3))) is elementary — RUBI (Welz Problems.mac, 14 Feb 2018) gives
// -2/3*atanh(1/3*(1+x)^2/sqrt(1+x^3)) — but the log part used to be built one divisor per
// residue VALUE. For a conjugate residue pair those divisors are
//
//	residue +1 -> 1*Place(x=2, branch 0)      degree 1
//	residue -1 -> 1*Place(x=2, branch 1)      degree 1
//
// and a principal divisor has degree 0, so the principality search could only ever decline;
// the norm-gcd fallback then handed BOTH residues the same argument 3x-6, whose weighted sum
// is identically zero. The construction now uses the residue-WEIGHTED divisor
// sum_P res_P*P = P+ - P-, which is degree 0 by the residue theorem.
//
// The expected order is 3: on y^2 = x^3+1 the places over x=2 are (2,+-3), and (2,3) generates
// E(Q)_tors = Z/6, so P+ - P- ~ 2*(2,3) has order 3. res_P = a*ord_P(g) then forces
// |a| = 1/3, matching RUBI's -2/3*atanh = ∓1/3*log exactly.
func TestResidueWeightedDivisorLogPart(t *testing.T) {
	f, basis, field := buildAlgebraicIntegrand(t, "(1+x)/((-2+x)*sqrt(1+x^3))")

	terms, err := IntegrateLogPart(f, basis, field.DerivOp, field, &recordingTracer{})
	if err != nil {
		t.Fatalf("log part failed: %v", err)
	}
	if len(terms) != 1 {
		t.Fatalf("expected exactly one log term for the conjugate residue pair, got %d", len(terms))
	}

	// |coefficient| must be 1/3 (order 3, residue denominators 1).
	got := terms[0].Coeff
	if got == nil || got.Den == nil || !got.Den.IsOne() || got.Num == nil || got.Num.Const == nil {
		t.Fatalf("expected a rational constant coefficient, got %v", got)
	}
	abs := new(big.Rat).Abs(got.Num.Const)
	if abs.Cmp(big.NewRat(1, 3)) != 0 {
		t.Fatalf("expected |coefficient| = 1/3 (torsion order 3), got %v", got)
	}

	// The log argument must be a genuine FUNCTION-field element: the old branch-blind
	// norm-gcd argument was a polynomial in x only, which is exactly what made the two
	// residues cancel.
	if terms[0].Argument == nil || terms[0].Argument.Rep == nil ||
		terms[0].Argument.Rep.Degree() < 1 {
		t.Fatalf("expected a log argument involving the curve variable, got %v", terms[0].Argument)
	}

	// Exact derivative identity: sum_i a_i * v_i'/v_i must equal the reduced remainder.
	if _, mismatch, verr := verifyLogPartDerivative(f, terms, basis, field.DerivOp); verr != nil {
		t.Fatalf("derivative verification errored: %v", verr)
	} else if mismatch {
		t.Fatal("constructed log part does not satisfy the exact derivative identity")
	}
}

// TestResidueWeightedDivisorDeclinesNonTorsion pins that the construction is not over-eager.
// The weighted divisor is only principal after scaling when its class is TORSION; these
// siblings share the shape but have a non-torsion residue divisor (e.g. (3,sqrt(28)) is not a
// torsion point on y^2 = x^3+1), so they are genuinely non-elementary.
//
// The assertion is at the INTEGRATION level, not the log-part level, deliberately: the
// pre-existing branch-blind norm-gcd fallback still emits identity-violating terms for these
// (that is the documented contract — "the caller re-verifies the assembled log part against
// h"), and downstream verification is what rejects them. What must hold is that no wrong
// ELEMENTARY answer escapes.
func TestResidueWeightedDivisorDeclinesNonTorsion(t *testing.T) {
	for _, expr := range []string{
		"(1+x)/((-3+x)*sqrt(1+x^3))",
		"x/((-2+x)*sqrt(1+x^3))",
		"1/((-2+x)*sqrt(1+x^3))",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			// Core level (no special-function routes): a verdict or a decline, never an elementary answer.
			opts := polynomial.DefaultIntegrateOptions()
			opts.AllowHeuristics = false
			if out, err := polynomial.IntegrateExpr(expr, "x", opts); err == nil && out != nil &&
				!polynomial.IsNoElementaryAnswerOutput(out.Formatted) {
				t.Fatalf("core level: expected a non-elementary verdict for the non-torsion sibling %q, got %q",
					expr, out.Formatted)
			}
			// Full pipeline: the same, or (RUBI batch 21) a certified special-function antiderivative.
			got, err := polynomial.IntegrateString(expr, "x")
			if err != nil {
				return // an error is an acceptable decline
			}
			if !polynomial.IsNoElementaryAnswerOutput(got) && !certifiedSpecialAnswer(expr, got) {
				t.Fatalf("expected a non-elementary verdict or a certified special-function antiderivative for the non-torsion sibling %q, got %q",
					expr, got)
			}
		})
	}
}

func buildAlgebraicIntegrand(t *testing.T, expr string) (*AlgebraicFunction, *IntegralBasis, *polynomial.DifferentialField) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", expr, err)
	}
	top := builder.Field.GetTopExtension()
	if top == nil || top.MinimalPoly == nil {
		t.Fatalf("expected an algebraic extension for %q", expr)
	}
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis for %q: %v", expr, err)
	}
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("convert %q: %v", expr, err)
	}
	return f, basis, builder.Field
}
