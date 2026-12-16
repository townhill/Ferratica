package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

func TestHermiteReduceOverQuadraticAlgebraicConstantField(t *testing.T) {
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
	top := builder.Field.GetTopExtension()
	if top == nil || top.MinimalPoly == nil {
		t.Fatal("expected algebraic function-field extension")
	}
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis failed: %v", err)
	}
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("algebraic conversion failed: %v", err)
	}
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		t.Fatalf("coordinate conversion failed: %v", err)
	}
	initialDenom, _, err := prepareHermiteData(coords, "x", builder.Field)
	if err != nil {
		t.Fatalf("Hermite data preparation failed: %v", err)
	}
	initialFactors, err := polynomial.Squarefree(initialDenom)
	if err != nil {
		t.Fatalf("initial squarefree factorization failed: %v", err)
	}
	if measure := multiplicityMeasureFromSquarefreeFactors(initialFactors); measure != 0 {
		t.Fatalf("coefficient-field cancellation left a spurious repeated denominator (measure=%d, denominator=%v)", measure, initialDenom)
	}
	if _, _, err := HermiteReduceWithField(f, basis, builder.Field.DerivOp, builder.Field); err != nil {
		t.Fatalf("Hermite reduction over the algebraic constant field failed: %v", err)
	}
}

func TestIntegrateOverQuadraticAlgebraicConstantField(t *testing.T) {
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
	top := builder.Field.GetTopExtension()
	if top == nil || top.MinimalPoly == nil {
		t.Fatal("expected algebraic function-field extension")
	}
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis failed: %v", err)
	}
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("algebraic conversion failed: %v", err)
	}
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		t.Fatalf("coordinate conversion failed: %v", err)
	}
	coords, err = normalizeCoordinatesOverField(coords, "x", builder.Field)
	if err != nil {
		t.Fatalf("coordinate normalization failed: %v", err)
	}
	// The pole denominator must be the exact K[x] one. The power-basis canonical form
	// rationalizes the denominator, re-multiplying in the conjugate factor
	// (x^3+10-6*sqrt(3)) that exact K[x] cancellation removes: degree 9 instead of 6. Those
	// extra places carry zero residue so results stay correct, but the Trager norm degree
	// doubles and the spurious places made the degree-4 orbit's residue place search
	// non-terminating (>9 min).
	var denoms []*polynomial.PolyOverField
	for _, coord := range coords {
		if coord != nil && coord.Den != nil && !coord.Den.IsOne() {
			denom, ok, derr := polynomial.CancelledDenominatorModuloField(coord, "x", builder.Field)
			if derr != nil || !ok || denom == nil {
				t.Fatalf("exact K[x] pole denominator unavailable: ok=%v err=%v", ok, derr)
			}
			denoms = append(denoms, denom)
		}
	}
	poleDenom, err := polynomial.PolyLCMList(denoms)
	if err != nil {
		t.Fatalf("pole denominator failed: %v", err)
	}
	if got := poleDenom.Degree(); got != 6 {
		t.Fatalf("expected the degree-6 K[x] pole denominator (x^3+1)(x^3+10+6*sqrt(3)), got degree %d: %v",
			got, poleDenom)
	}
	scaled, err := scaledIntegralBasisNumerator(coords, basis, poleDenom, builder.Field)
	if err != nil {
		t.Fatalf("Trager numerator reconstruction failed: %v", err)
	}
	dPrime, err := builder.Field.DerivOp.DerivPolyOverField(poleDenom)
	if err != nil {
		t.Fatalf("pole denominator derivative failed: %v", err)
	}
	sample := scaled.Add(NewAlgebraicFunction(dPrime, ext).Scale(polynomial.NewRationalConst(big.NewRat(-3, 1))))
	sampleNorm, err := sample.Norm()
	if err != nil {
		t.Fatalf("sample norm failed: %v", err)
	}
	sampleNormPoly, err := polyMVToPolyOverField(sampleNorm.Num, "x")
	if err != nil {
		t.Fatalf("sample norm conversion failed: %v", err)
	}
	sampleNormPoly, err = polynomial.ReducePolyOverFieldModuloField(sampleNormPoly, builder.Field)
	if err != nil {
		t.Fatalf("sample norm coefficient-field reduction failed: %v", err)
	}
	sampleGCD, err := polynomial.PolyGCDModuloField(sampleNormPoly, poleDenom, builder.Field)
	if err != nil {
		t.Fatalf("sample norm/denominator gcd failed: %v", err)
	}
	sampleResultant, err := polynomial.ResultantWithField(sampleNormPoly, poleDenom, builder.Field)
	if err != nil {
		t.Fatalf("sample resultant failed: %v", err)
	}
	t.Logf("sample norm=%v gcd=%v resultant=%v", sampleNormPoly, sampleGCD, sampleResultant)
	_, residuePoly, err := computeResiduePolynomialFromNormInterpolation(
		scaled, poleDenom, basis, builder.Field.DerivOp, builder.Field,
	)
	if err != nil {
		t.Fatalf("residue polynomial failed: %v", err)
	}
	t.Logf("residue polynomial: %v", residuePoly)
	constant := builder.Field.ConstField.AlgebraicConstants[0]
	constVar := constant.MinimalPoly.Var
	minPoly, err := polynomial.PolyMVToPolyOverFieldByVar(constant.MinimalPoly, constVar)
	if err != nil {
		t.Fatalf("constant minimal polynomial conversion failed: %v", err)
	}
	relativeFactors, err := polynomial.FactorOverNumberField(residuePoly, minPoly, constVar, residuePoly.Var)
	if err != nil {
		t.Fatalf("relative residue factorization failed: %v", err)
	}
	t.Logf("relative residue factors: %v", relativeFactors)

	// The residues themselves are the verified content of this test. Hand-computing the
	// residue of f·dx at the place over x = -(1+sqrt(3)) — where 10+6*sqrt(3) = (1+sqrt(3))^3,
	// so x^3+10+6*sqrt(3) = (x+c)(x^2-c*x+c^2) with c = 1+sqrt(3) — gives
	// res = -1/(3*c*y0) with y0^2 = 1-c^3 = -9-6*sqrt(3), hence
	// res^2 = 1/(9*(1+sqrt(3))^2*(-9-6*sqrt(3))) = (12-7*sqrt(3))/162.
	// So a degree-2 orbit factor z^2 + (7/162)*alpha - 2/27 must appear, and its root
	// matches RUBI's (2-sqrt(3))/(3*3^(3/4)*sqrt(2)) exactly (Welz Problems.mac, 21 Feb 2018).
	wantOrbit := "z^2 + (7/162)*" + constVar + " - 2/27"
	foundOrbit := false
	for _, factor := range relativeFactors {
		if factor != nil && factor.String() == wantOrbit {
			foundOrbit = true
			break
		}
	}
	if !foundOrbit {
		t.Fatalf("expected the degree-2 residue orbit %q among %v", wantOrbit, relativeFactors)
	}

	// WHAT CHANGED (Ferratica-0e20). This assertion used to require a
	// NonElementaryLogPartError, on the stated premise that "the Schultz residue-lattice
	// pipeline factors R(z) over Q via FactorUnivariateQ and emits only when the common residue
	// field is Q". That premise no longer holds: the pipeline now dispatches to the K entry
	// points, so for this integrand it certifies the common residue lattice, the combination
	// divisors, and the elementary generators (div(g_j) = n_j*C_j, self-verified by
	// MillerGeneratorOverK). Torsion generators exist ⇒ the integral is CERTIFIED ELEMENTARY.
	//
	// A non-elementary verdict is therefore now a FALSE verdict — for an integrand RUBI
	// integrates in closed form (Welz Problems.mac line 173) and that our own chain certifies
	// elementary — so this test must reject it rather than require it.
	//
	// EMISSION HAS LANDED (2026-08-04). Relative emission is now on by default, so the terms are
	// constructed AND returned. Per the instruction this test carried while emission was missing
	// ("when emission lands ... this should become a verified primitive check"), the assertion is
	// now that the log part succeeds and its terms satisfy the exact derivative identity
	// Sigma dlog(terms) = h in the function field -- the certificate emission itself must pass.
	//
	// That gate is the in-pipeline certificate, so on its own it would be checking emission
	// against the same condition emission was required to meet. The INDEPENDENT check lives in
	// algebraic/gpe6_rendered_answer_verification_test.go, which re-parses the PRINTED answer for
	// this same integrand with a verifier sharing no code with the integrator and differentiates
	// it against the integrand at 24 points over four parameter values. Both are needed: this one
	// pins that emission happens at all, that one pins that what it emits is right.
	tracer := &recordingTracer{}
	terms, logErr := IntegrateLogPart(f, basis, builder.Field.DerivOp, builder.Field, tracer)
	if logErr != nil {
		var nonElem *NonElementaryLogPartError
		if errors.As(logErr, &nonElem) {
			t.Fatalf("FALSE non-elementary verdict for a certified-elementary integral: %v", nonElem)
		}
		t.Fatalf("log part failed for a certified-elementary integrand; emission regressed: %v", logErr)
	}
	if len(terms) == 0 {
		t.Fatal("log part returned no terms for a certified-elementary integrand")
	}
	verified, mismatch, verr := verifyLogPartDerivative(f, terms, basis, builder.Field.DerivOp, builder.Field)
	if verr != nil {
		t.Fatalf("exact derivative verification errored: %v", verr)
	}
	if mismatch {
		t.Fatalf("EMITTED %d log terms whose derivative does NOT equal h: Sigma dlog(terms) != h. "+
			"This is an unsound emission, not a decline.", len(terms))
	}
	if !verified {
		t.Fatalf("emitted %d log terms that could not be verified either way; emission must not "+
			"return terms it cannot certify", len(terms))
	}
	t.Logf("emitted %d log terms, exact derivative identity verified in the function field", len(terms))
}
