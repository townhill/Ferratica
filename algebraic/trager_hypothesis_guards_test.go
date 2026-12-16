package algebraic

// Ferratica-27ri / Ferratica-hr3o: defence-in-depth guards for the Trager
// hypothesis that the coefficient field K consists of CONSTANTS (Trager's thesis Ch.1, printed
// p.237: "not dependent on x").
//
// For int(1/((a+b/x)^(3/2)*x^(3/2)), x) the builder makes the tower Q(a,b)(x)(y1)(y2),
// y1^2=(x*a+b)/x, y2^2=x, with a,b symbolic parameters (D(a)=D(b)=0, absent from
// DiffOperator.VarDeriv). The algebraic integrator then runs on the top radical y2^2=x alone,
// with y1 -- non-constant, D(y1) = -b/(2*y1*x^2) -- left in the coefficients. That violates
// Trager's setting and produced two concrete failures: kResiduePlaces ran Bareiss over
// Q(a,b,x) and never terminated (Guard 1), and integrateViaRationalParameterization silently
// treated the leftover y1 as a constant and shipped a wrong answer, h = y2/(y1*x) ->
// 2*y2/y1, whose derivative differs from h by b*y2/(y1^3*x^2) != 0 (Guard 2).
//
// These are guards, not the fix -- the real fix is an isotypic-decomposition route landing
// separately. Tests here only prove the two guards fire on the shapes that broke, and stay
// silent on the shapes that must keep working (bare rational parameters, no non-constant
// leftover generator).

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
	"ferratica/polynomial"
)

// ---------------------------------------------------------------------------------------------
// Guard 1: residuePolynomialNonConstantVar (algebraic/log_part.go)
// ---------------------------------------------------------------------------------------------

func TestResiduePolynomialNonConstantVar_FlagsBaseVariable(t *testing.T) {
	// R(z) = x*z + 1: the base variable x itself leaks into a coefficient.
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	Rz := polynomial.NewPolyOverFieldMonomial("z", xRF, 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}

	v, bad := residuePolynomialNonConstantVar(Rz, "x", D, nil)
	if !bad {
		t.Fatalf("expected the base variable x to be flagged, got not-flagged")
	}
	if v != "x" {
		t.Fatalf("expected flagged variable %q, got %q", "x", v)
	}
}

func TestResiduePolynomialNonConstantVar_ParametersAloneAreNotFlagged(t *testing.T) {
	// R(z) = a*z + b: coefficients only in symbolic parameters a, b (D(a)=D(b)=0, absent from
	// VarDeriv) and rationals. Trager's K may legitimately contain these.
	aRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	bRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("b"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	Rz := polynomial.NewPolyOverFieldMonomial("z", aRF, 1).
		Add(polynomial.NewPolyOverFieldConst(bRF))

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}

	v, bad := residuePolynomialNonConstantVar(Rz, "x", D, nil)
	if bad {
		t.Fatalf("expected parameters a,b to be treated as constants, but flagged %q", v)
	}
}

func TestResiduePolynomialNonConstantVar_FlagsNonConstantGenerator(t *testing.T) {
	// R(z) = y1*z + 1, with D(y1) != 0: a leftover non-constant tower generator (the 27ri y1).
	y1RF := polynomial.NewRationalFunc(polynomial.NewPolyVar("y1"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	Rz := polynomial.NewPolyOverFieldMonomial("z", y1RF, 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	y1Deriv := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("b").Neg(),
		polynomial.NewPolyConst(big.NewRat(2, 1)).Mul(polynomial.NewPolyVar("y1")).Mul(polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x"))),
	)
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x":  polynomial.NewRationalOne(),
		"y1": y1Deriv,
	}}

	v, bad := residuePolynomialNonConstantVar(Rz, "x", D, nil)
	if !bad {
		t.Fatalf("expected the non-constant generator y1 to be flagged, got not-flagged")
	}
	if v != "y1" {
		t.Fatalf("expected flagged variable %q, got %q", "y1", v)
	}
}

func TestResiduePolynomialNonConstantVar_NotAppliedOffTranscendentalBase(t *testing.T) {
	// D.VarDeriv[baseVar] != 1 (a transcendental base, D(t) = t): the guard is scoped to the
	// unambiguous D(baseVar) = 1 case and must not fire here even though x appears in R(z).
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	Rz := polynomial.NewPolyOverFieldMonomial("z", xRF, 1)

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"t": polynomial.NewRationalFunc(polynomial.NewPolyVar("t"), polynomial.NewPolyConst(big.NewRat(1, 1))),
	}}

	v, bad := residuePolynomialNonConstantVar(Rz, "t", D, nil)
	if bad {
		t.Fatalf("expected guard not to apply when D(baseVar) != 1, but flagged %q", v)
	}
}

// ---------------------------------------------------------------------------------------------
// Guard 2: integrateViaRationalParameterization (algebraic/integrate.go)
// ---------------------------------------------------------------------------------------------

// buildY2SquaredXExtensionAndD builds the extension y2^2 = x plus a DiffOperator carrying a
// leftover non-constant generator y1 (any nonzero RationalFunc derivative), matching the 27ri
// shape: base x, extension variable y2, and y1 present in coefficients but NOT part of this
// extension's own tower.
func buildY2SquaredXExtensionAndD(t *testing.T) (*AlgebraicExtension, *polynomial.DiffOperator) {
	t.Helper()
	xVar := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(xVar.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y2")

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
		// D(y1) = -b/(2*y1*x^2): any nonzero RationalFunc marks y1 as non-constant.
		"y1": polynomial.NewRationalFunc(
			polynomial.NewPolyVar("b").Neg(),
			polynomial.NewPolyConst(big.NewRat(2, 1)).Mul(polynomial.NewPolyVar("y1")).Mul(polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x"))),
		),
		// D(y2) = 1/(2*y2).
		"y2": polynomial.NewRationalFunc(
			polynomial.NewPolyConst(big.NewRat(1, 1)),
			polynomial.NewPolyConst(big.NewRat(2, 1)).Mul(polynomial.NewPolyVar("y2")),
		),
	}}
	return ext, D
}

func TestIntegrateViaRationalParameterization_RejectsLeftoverNonConstantGenerator(t *testing.T) {
	ext, D := buildY2SquaredXExtensionAndD(t)

	params, ok := tryRationalParameterization(ext, D)
	if !ok {
		t.Fatalf("expected y2^2 = x to be rationally parameterizable")
	}
	if params.extraSubs != nil && len(params.extraSubs) > 0 {
		t.Fatalf("test setup assumes the parameterization has no extraSubs for y1, got %v", params.extraSubs)
	}

	// f = y2/(y1*x): the coefficient of y2 carries the leftover non-constant generator y1.
	y1x := polynomial.NewPolyVar("y1").Mul(polynomial.NewPolyVar("x"))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), y1x)
	fRep := polynomial.NewPolyOverFieldMonomial("y2", coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	res, err := integrateViaRationalParameterization(f, params, D)
	if err == nil {
		t.Fatalf("expected an error for the leftover non-constant generator y1, got res=%+v", res)
	}
	if !strings.Contains(err.Error(), "y1") {
		t.Fatalf("expected the error to mention y1, got %v", err)
	}
}

func TestIntegrateViaRationalParameterization_ControlWithoutY1Succeeds(t *testing.T) {
	ext, D := buildY2SquaredXExtensionAndD(t)

	params, ok := tryRationalParameterization(ext, D)
	if !ok {
		t.Fatalf("expected y2^2 = x to be rationally parameterizable")
	}

	// f = y2/x: no y1 anywhere -- must succeed and its derivative must reproduce f exactly.
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x"))
	fRep := polynomial.NewPolyOverFieldMonomial("y2", coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	res, err := integrateViaRationalParameterization(f, params, D)
	if err != nil {
		t.Fatalf("control case (no y1) should succeed, got error: %v", err)
	}
	if res == nil || res.RationalPart == nil {
		t.Fatalf("expected a non-nil rational-part result, got %+v", res)
	}

	deriv, derr := res.RationalPart.Deriv(D)
	if derr != nil {
		t.Fatalf("D(result): %v", derr)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	diff := deriv.Add(f.Scale(minusOne))
	if !algebraicFunctionIsZero(diff) {
		t.Fatalf("D(result) != f: D(result) = %v, f = %v", deriv.Rep, f.Rep)
	}
}

// ---------------------------------------------------------------------------------------------
// End-to-end: the actual 27ri integrand must terminate (decline or produce a verified result),
// never hang. In this worktree the isotypic-decomposition route does not exist yet, so this
// exercises exactly the guarded legacy path.
// ---------------------------------------------------------------------------------------------

type e2e27riOutcome struct {
	fNum, fDen *polynomial.PolyOverField
	field      *polynomial.DifferentialField
	result     *polynomial.IntegrationResult
	err        error
}

func TestAlgebraicIntegrator_27riIntegrandTerminates(t *testing.T) {
	// Generous, load-scaled deadline: this must merely NOT HANG, not run fast.
	deadline := loadbudget.Scale(30 * time.Second)

	done := make(chan e2e27riOutcome, 1)
	go func() {
		expr, perrs := parser.Parse("1/((a+b/x)^(3/2)*x^(3/2))")
		if len(perrs) > 0 {
			done <- e2e27riOutcome{err: fmt.Errorf("parse failed: %v", perrs)}
			return
		}
		fb := polynomial.NewFieldBuilderWithParams("x", []string{"a", "b"})
		rf, err := fb.BuildNormalized(expr)
		if err != nil {
			done <- e2e27riOutcome{err: fmt.Errorf("BuildNormalized failed: %w", err)}
			return
		}
		topVar := fb.Field.GetTopVariable()
		fNum, numErr := polynomial.PolyMVToPolyOverFieldSafe(rf.Num, topVar)
		if numErr != nil {
			done <- e2e27riOutcome{err: fmt.Errorf("numerator conversion failed: %w", numErr)}
			return
		}
		fDen, denErr := polynomial.PolyMVToPolyOverFieldSafe(rf.Den, topVar)
		if denErr != nil {
			done <- e2e27riOutcome{err: fmt.Errorf("denominator conversion failed: %w", denErr)}
			return
		}
		res, ierr := polynomial.Integrate(fNum, fDen, fb.Field)
		done <- e2e27riOutcome{fNum: fNum, fDen: fDen, field: fb.Field, result: res, err: ierr}
	}()

	start := time.Now()
	select {
	case o := <-done:
		elapsed := time.Since(start)
		if o.err != nil {
			t.Logf("27ri integrand declined (guard fired or otherwise errored) after %s: %v", elapsed, o.err)
			return
		}
		if o.result == nil || !o.result.IsElementary {
			t.Logf("27ri integrand returned a non-elementary/nil verdict after %s: %+v", elapsed, o.result)
			return
		}
		// Claims elementary: it must actually VERIFY (SkipAlgebraic=false), not merely have been
		// rubber-stamped by a skipped in-field check (the failure mode this bead exists for).
		ver := polynomial.VerifyIntegrationResult(o.result, o.fNum, o.fDen, o.field, &polynomial.VerificationOptions{
			SkipNonElementary: true,
			SkipAlgebraic:     false,
		})
		if ver == nil || ver.IsSkipped() {
			t.Fatalf("27ri integrand returned IsElementary=true but the exact-field verification was skipped (should not happen with SkipAlgebraic=false): %+v", ver)
		}
		if !ver.Valid {
			t.Fatalf("27ri integrand returned an ELEMENTARY result after %s that does NOT verify (a wrong answer): %s", elapsed, ver.Details)
		}
		t.Logf("27ri integrand returned a VERIFIED elementary result after %s", elapsed)
	case <-time.After(deadline):
		t.Fatalf("27ri integrand did not terminate within %s -- the guards did not prevent the hang", deadline)
	}
}

// ---------------------------------------------------------------------------------------------
// Guard 1 on an ALGEBRAIC base (Ferratica-4lhz4)
// ---------------------------------------------------------------------------------------------
//
// For 1/(b*x^(1/2)+a*x)^(1/2) the builder makes Q(a,b)(x)(y1)(y2), y1^2 = x, y2^2 = a*x + b*y1 and
// the polynomial wrapper hands the algebraic integrator baseVar = y1 (getMinimalPolyCoefficientVar).
// D(y1) = 1/(2*y1) != 1, so the D(baseVar) = 1 scope of the guard did not apply and x -- algebraic
// over K(y1), hence never a constant -- rode along in R(z), after which the log part hung in
// kResiduePlaces / PolyGCDInNumberFieldFull / InvertInK (Bareiss over Q(a,b,x)).

// algebraicBaseFieldY1SquaredX builds Q(x)(y1), y1^2 = x, with D(x) = 1 and D(y1) = 1/(2*y1).
func algebraicBaseFieldY1SquaredX(t *testing.T) *polynomial.DifferentialField {
	t.Helper()
	field := polynomial.NewDifferentialField("x")
	minPoly := polynomial.NewPolyOverFieldMonomial("y1", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			polynomial.NewPolyVar("x").Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	if err := field.AddAlgebraicExtension(minPoly, "y1"); err != nil {
		t.Fatalf("AddAlgebraicExtension(y1^2 - x): %v", err)
	}
	return field
}

func residueXZPlusOne() *polynomial.PolyOverField {
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	return polynomial.NewPolyOverFieldMonomial("z", xRF, 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
}

func TestResiduePolynomialNonConstantVar_FlagsBaseVariableOnAlgebraicBase(t *testing.T) {
	field := algebraicBaseFieldY1SquaredX(t)
	D := field.DerivOp
	if d, ok := D.VarDeriv["y1"]; !ok || d == nil || d.IsOne() {
		t.Fatalf("test setup: D(y1) must be 1/(2*y1), got %v", d)
	}
	// R(z) = x*z + 1 with baseVar = y1: x is algebraic over K(y1), never a constant.
	v, bad := residuePolynomialNonConstantVar(residueXZPlusOne(), "y1", D, field)
	if !bad || v != "x" {
		t.Fatalf("expected x to be flagged on the algebraic base y1, got (%q, %v)", v, bad)
	}
	// R(z) = y1*z + 1: the base generator itself is flagged too (v == baseVar).
	y1RF := polynomial.NewRationalFunc(polynomial.NewPolyVar("y1"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	Rz := polynomial.NewPolyOverFieldMonomial("z", y1RF, 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	if v, bad := residuePolynomialNonConstantVar(Rz, "y1", D, field); !bad || v != "y1" {
		t.Fatalf("expected y1 to be flagged on the algebraic base y1, got (%q, %v)", v, bad)
	}
}

func TestResiduePolynomialNonConstantVar_AlgebraicBaseControls(t *testing.T) {
	field := algebraicBaseFieldY1SquaredX(t)
	D := field.DerivOp
	// Parameters a, b (D = 0, absent from VarDeriv) stay legitimate coefficients on an algebraic base.
	aRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	bRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("b"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	Rz := polynomial.NewPolyOverFieldMonomial("z", aRF, 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", bRF, 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	if v, bad := residuePolynomialNonConstantVar(Rz, "y1", D, field); bad {
		t.Fatalf("parameters alone must not be flagged on an algebraic base, got %q", v)
	}
	// Without the field the guard keeps its original D(baseVar) = 1 scope: the same R(z) = x*z + 1 is
	// not examined at baseVar = y1.
	if v, bad := residuePolynomialNonConstantVar(residueXZPlusOne(), "y1", D, nil); bad {
		t.Fatalf("a nil field must keep the D(baseVar) = 1 scope, got %q flagged", v)
	}
	// An unknown base name is not an algebraic generator.
	if v, bad := residuePolynomialNonConstantVar(residueXZPlusOne(), "w", D, field); bad {
		t.Fatalf("an unknown base must not be flagged, got %q", v)
	}
}

func TestResiduePolynomialNonConstantVar_TranscendentalBaseKeepsOldBehaviour(t *testing.T) {
	// t = exp(x) is a TRANSCENDENTAL generator with D(t) = t != 1: even with the field supplied the
	// guard must not fire, whatever appears in R(z) (the pre-4lhz4 behaviour).
	field := polynomial.NewDifferentialField("x")
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	if err := field.AddExpExtension(xRF, "t"); err != nil {
		t.Fatalf("AddExpExtension: %v", err)
	}
	if ext := field.GetExtension("t"); ext == nil || ext.Type != polynomial.ExtensionExp {
		t.Fatalf("test setup: t must be an exponential generator, got %+v", ext)
	}
	if v, bad := residuePolynomialNonConstantVar(residueXZPlusOne(), "t", field.DerivOp, field); bad {
		t.Fatalf("a transcendental base must keep the old behaviour, got %q flagged", v)
	}
}

// halfRewrittenTowerNestedRadical is the integrand whose exact-core tower is the half-rewritten one.
const halfRewrittenTowerNestedRadical = "1/(b*x^(1/2)+a*x)^(1/2)"

func init() {
	BLRegisterSubprocCase("trager-hypothesis/half-rewritten-tower-terminates", func(t *testing.T) {
		expr, perrs := parser.Parse(halfRewrittenTowerNestedRadical)
		if len(perrs) > 0 {
			t.Fatalf("parse failed: %v", perrs)
		}
		fb := polynomial.NewFieldBuilderWithParams("x", []string{"a", "b"})
		rf, err := fb.BuildNormalized(expr)
		if err != nil {
			t.Fatalf("BuildNormalized: %v", err)
		}
		// The shape this test exists for: baseVar of the top algebraic generator is itself an
		// algebraic generator, and x occurs in its minimal polynomial.
		topVar := fb.Field.GetTopVariable()
		top := fb.Field.GetExtension(topVar)
		if top == nil || top.Type != polynomial.ExtensionAlgebraic || len(fb.Field.Extensions) != 2 {
			t.Fatalf("test setup: expected the two-radical tower Q(a,b)(x)(y1)(y2), got %s", fb.Field.String())
		}
		fNum, nerr := polynomial.PolyMVToPolyOverFieldSafe(rf.Num, topVar)
		fDen, derr := polynomial.PolyMVToPolyOverFieldSafe(rf.Den, topVar)
		if nerr != nil || derr != nil {
			t.Fatalf("conversion failed: %v %v", nerr, derr)
		}
		res, ierr := polynomial.Integrate(fNum, fDen, fb.Field)
		if ierr != nil {
			t.Logf("declined with an error (accepted): %v", ierr)
			return
		}
		if res == nil {
			t.Fatalf("nil result without an error")
		}
		if !res.IsElementary {
			// A decline must never carry a NON-ELEMENTARY proof: declining is not a verdict.
			if res.NonElementaryReason != "" {
				t.Fatalf("the half-rewritten tower must decline without a non-elementary verdict, got reason %q", res.NonElementaryReason)
			}
			return
		}
		ver := polynomial.VerifyIntegrationResult(res, fNum, fDen, fb.Field, &polynomial.VerificationOptions{
			SkipNonElementary: true,
			SkipAlgebraic:     false,
		})
		if ver == nil || ver.IsSkipped() || !ver.Valid {
			t.Fatalf("an elementary result on the half-rewritten tower must verify exactly: %+v", ver)
		}
	})
}

// TestAlgebraicIntegrator_HalfRewrittenNestedRadicalTowerTerminates: the exact core handed the
// two-radical tower must decline (or verify) in bounded time and never hang (Ferratica-4lhz4).
// Process-isolated: a hang here is exactly the failure this guard prevents.
func TestAlgebraicIntegrator_HalfRewrittenNestedRadicalTowerTerminates(t *testing.T) {
	BLRunBounded(t, "trager-hypothesis/half-rewritten-tower-terminates", loadbudget.Scale(60*time.Second))
}
