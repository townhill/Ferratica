package algebraic

import (
	"errors"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// welzTargetLogPartInputs builds the 0e20 target's log-part inputs: the integrand f, its Hermite
// remainder h (the differential the log part must reproduce), the integral basis, the derivation,
// the differential field, and the name of the algebraic constant generating K = Q(sqrt3).
func welzTargetLogPartInputs(t *testing.T) (
	f, h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	constVar string,
) {
	t.Helper()
	parsed, errs := parser.Parse("x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("field build failed: %v", err)
	}
	field = builder.Field
	top := field.GetTopExtension()
	if top == nil || top.MinimalPoly == nil {
		t.Fatal("expected an algebraic function-field extension")
	}
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err = ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis failed: %v", err)
	}
	f, err = rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("algebraic conversion failed: %v", err)
	}
	D = field.DerivOp
	if field.ConstField == nil || len(field.ConstField.AlgebraicConstants) != 1 {
		t.Fatalf("expected exactly one algebraic constant, got %+v", field.ConstField)
	}
	constVar = field.ConstField.AlgebraicConstants[0].MinimalPoly.Var
	if constVar == "" {
		t.Fatal("algebraic constant has no minimal-polynomial variable")
	}
	_, h, err = HermiteReduceWithField(f, basis, D, field)
	if err != nil {
		t.Fatalf("Hermite reduction failed: %v", err)
	}
	return f, h, basis, D, field, constVar
}

// algebraicFunctionDependsOnConst reports whether any coefficient of an algebraic function
// mentions the coefficient-field generator. Over K = Q(alpha) the fixed field of Gal(K/Q) acting
// on K(x,y) while fixing x and y is exactly Q(x,y), so "does not mention alpha" is precisely
// "is invariant under alpha -> -alpha" for a quadratic K.
func algebraicFunctionDependsOnConst(a *AlgebraicFunction, constVar string) bool {
	if a == nil || a.Rep == nil || constVar == "" {
		return false
	}
	return polyOverFieldDependsOnVarName(a.Rep, constVar)
}

// TestEmittedDerivativeIsAbsoluteTraceInvariant is Phase 0.5 of
// implementation_plan_relative_residue_field_emission_and_verification.md: the falsification
// test for gap G1 (the emitter takes an ABSOLUTE trace to Q instead of a relative trace to K).
//
// THE ARGUMENT. Bronstein Theorem 3.2.4 (S4) sums over embeddings that FIX the base field. An
// absolute trace Tr_{L/Q} is therefore fixed by every Q-automorphism of L, so its value lies in
// the fixed field Q(x,y). The differential the log part must reproduce, h, genuinely involves
// sqrt3 and does NOT lie in Q(x,y). An object in Q(x,y) cannot equal one outside it, so if the
// emitted derivative is Q-invariant while h is not, the exact-derivative mismatch observed on
// this target is EXPLAINED by G1 rather than by the pullback or the coefficient encoding.
//
// For quadratic K = Q(alpha) the invariance test is exact and syntactic: an element of K(x,y) is
// Gal(K/Q)-invariant iff its representation does not mention alpha at all.
//
// The relative emitter now succeeds. Require exact reconstruction in K.
// Keep the absolute-trace diagnosis for the explicit opt-out configuration.
func TestEmittedDerivativeIsAbsoluteTraceInvariant(t *testing.T) {
	_, h, basis, D, field, constVar := welzTargetLogPartInputs(t)

	// The problem is genuinely over K: if h were Q-invariant the whole diagnosis would be moot.
	if !algebraicFunctionDependsOnConst(h, constVar) {
		t.Fatalf("Hermite remainder h does not mention %s, so the target is not genuinely over K "+
			"and the G1 argument does not apply: h=%v", constVar, h.Rep)
	}

	tracer := &recordingTracer{}
	terms, logErr := IntegrateLogPart(h, basis, D, field, tracer)
	if relativeEmissionEnabled() {
		if logErr != nil || len(terms) == 0 {
			t.Fatalf("expected relative log terms: %v", logErr)
		}
	} else {
		var unsupported *ElementaryGeneratorUnsupportedError
		if !errors.As(logErr, &unsupported) || len(unsupported.CandidateTerms) == 0 {
			t.Fatalf("expected the absolute trace mismatch with candidate terms, got %v", logErr)
		}
		terms = unsupported.CandidateTerms
	}

	// Sigma dlog(terms), computed with the same exact routine the verifier uses.
	ext := basis.Extension
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for i, term := range terms {
		d, ok, derr := logTermDerivative(term, basis, D, field)
		if derr != nil {
			t.Fatalf("term %d: logTermDerivative: %v", i, derr)
		}
		if !ok || d == nil {
			t.Fatalf("term %d has a shape the exact differentiator does not support; "+
				"the diagnosis needs every term", i)
		}
		sum = sum.Add(d)
	}

	sumDependsOnConst := algebraicFunctionDependsOnConst(sum, constVar)
	t.Logf("terms=%d  h mentions %s: true  Sigma dlog mentions %s: %v",
		len(terms), constVar, constVar, sumDependsOnConst)

	if relativeEmissionEnabled() {
		if !sumDependsOnConst {
			t.Fatalf("relative trace lost the coefficient-field generator %s", constVar)
		}
		diff := sum.Add(h.Scale(polynomial.NewRationalFuncFromInt(-1)))
		if !algebraicFunctionIsZeroInField(diff, field) {
			t.Fatalf("relative trace does not reproduce h: %v", diff.Rep)
		}
		return
	}

	// DEFAULT (absolute) PATH. Q-invariant emitted derivative + non-invariant target => they can
	// never be equal. That is exactly the observed mismatch, and it is independent of the
	// embedding branch, which is why trying the other branch did not help.
	if sumDependsOnConst {
		t.Fatalf("G1 IS INCOMPLETE: with the RELATIVE emitter disabled, Sigma dlog(terms) still "+
			"mentions %s, so the default path is not an absolute trace to Q and the plan's "+
			"Phase 4/5 premise must be re-derived. Sigma dlog=%v", constVar, sum.Rep)
	}
	t.Logf("G1 CORROBORATED on the default path: Sigma dlog(terms) lies in Q(x,y) (no %s) while h "+
		"does not, so the emitted object cannot equal h for any choice of embedding branch.", constVar)
}
