package polynomial

import (
	"errors"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-0y53q.2 (review finding C2): a tangent whose argument is a Q-linear
// combination of existing tangent and arctangent angles plus a constant (Bronstein Theorem
// 9.3.2(ii), printed p.288; Corollary 9.3.2(iv) eq. (9.15), p.290; algorithm p.292) is ALGEBRAIC
// over the field and must never be adjoined as a hypertangent monomial. It is rewritten through
// the multiple-angle and addition formulas -- re-basing an existing tangent on the smaller angle
// when needed -- or refused with ErrTangentNotRepresentable.
//
// On origin/main tan(3*atan(x)), tan(x)*tan(x/2), tan(x)*tan(3*x) and tan(3*x)*tan(x) were
// Undecided with two "independent" tan generators in the tower, while tan(x/2)*tan(x) succeeded.

// dependentTangentComplexSamples sit off the real axis on both sides (see verifyByComplexADAt),
// away from the poles of the tangents involved.
var dependentTangentComplexSamples = []complex128{
	complex(0.3, 0.2), complex(-0.4, 0.15), complex(0.7, -0.25), complex(-1.1, -0.3),
	complex(1.9, 0.35), complex(-2.3, 0.4), complex(0.15, -0.6),
}

func requireVerifiedDependentTangentAnswer(t *testing.T, integrand string) string {
	t.Helper()
	outcome, err := IntegrateExpr(integrand, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("∫ %s dx: error %v", integrand, err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		status := IntegrationStatus("")
		formatted := ""
		if outcome != nil {
			status, formatted = outcome.Status, outcome.Formatted
		}
		t.Fatalf("∫ %s dx: status %q, answer %q; want a verified success", integrand, status, formatted)
	}
	answer := strings.TrimSpace(outcome.Formatted)
	if answer == "" || isNonElementaryOutputString(answer) {
		t.Fatalf("∫ %s dx: no antiderivative, got %q", integrand, answer)
	}
	// Exact differentiation: the string-level verifier skips some tangent/constant mixtures
	// ("requires dependent trig reduction"); then the outcome must carry the core's own exact
	// in-field certificate.
	if ver := VerifyByDifferentiation(integrand, answer, "x"); !ver.Certifies() {
		if outcome.Certificate == nil || !outcome.Certificate.Verified || outcome.Semantics != IntegrationSemanticProvedElementary {
			t.Fatalf("∫ %s dx = %s: not certified by exact differentiation (%s) nor by the outcome certificate (semantics %q)",
				integrand, answer, ver.Details, outcome.Semantics)
		}
	}
	verdict, err := verifyByComplexADAt(answer, integrand, "x", nil, dependentTangentComplexSamples)
	if err != nil {
		t.Fatalf("∫ %s dx = %s: complex AD failed: %v", integrand, answer, err)
	}
	if verdict.checked != len(dependentTangentComplexSamples) || verdict.worst > 1e-8 {
		t.Fatalf("∫ %s dx = %s: complex AD checked %d/%d points, worst relative error %.3g (excluded %v)",
			integrand, answer, verdict.checked, len(dependentTangentComplexSamples), verdict.worst, verdict.excluded)
	}
	return answer
}

// TestDependentTangentsVerified covers the C2 repros and their family: integer and fractional
// multiples in both build orders, sums, three commensurable angles (two re-basings), and integer
// multiples of an arctangent.
func TestDependentTangentsVerified(t *testing.T) {
	cases := []string{
		// C2 repros
		"tan(3*atan(x))",
		"tan(x)*tan(x/2)",
		"tan(x)*tan(3*x)",
		"tan(3*x)*tan(x)",
		// variations
		"tan(x/2)*tan(x)",
		"tan(2*x)*tan(x)",
		"tan(x)*tan(2*x)",
		"tan(x/3)*tan(x)",
		"tan(x)*tan(x/3)",
		"tan(x)+tan(2*x)",
		"tan(2*x)+tan(x)",
		"tan(x)+tan(x/2)",
		"tan(3*x)*tan(2*x)",
		"tan(x/2)*tan(x/3)",
		"tan(2*x)*tan(x)^2",
		"tan(x)/(1+tan(x/2))",
		"tan(2*atan(x))",
		"tan(-2*atan(x))",
		"tan(atan(x))",
	}
	for _, integrand := range cases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			requireVerifiedDependentTangentAnswer(t, integrand)
		})
	}
}

// TestDependentTangentConstantOffsets: tan(x + c) over tan(x) by the addition formula, with tan(c)
// a symbolic constant, or exact for c a multiple of π/4. (Products tan(x + c)*tan(x) are answered
// before the tower is built by the affine-tangent pre-exact route, so sums are used here.) All of
// these were Undecided on origin/main.
func TestDependentTangentConstantOffsets(t *testing.T) {
	for _, integrand := range []string{
		"tan(x)+tan(x+1)",
		"tan(x)+tan(x+pi/4)",
		"tan(x)+tan(x-3*pi/4)",
		"tan(x)^2*tan(x+pi/2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			requireVerifiedDependentTangentAnswer(t, integrand)
		})
	}
}

// TestDependentTangentPiOffsetsAreExact: tan(x + m·π) for m ∈ Z/4 is rational in tan(x) with no
// new constant (period π, tan(π/4) = 1, tan(x + π/2) = −1/tan(x)); other multiples of π decline.
func TestDependentTangentPiOffsetsAreExact(t *testing.T) {
	for _, expr := range []string{
		"tan(x)*tan(x+pi/2)",
		"tan(x)+tan(x+pi/4)",
		"tan(x)+tan(x-3*pi/4)",
		"tan(x)*tan(x+pi)",
		"tan(2*x)+tan(x+5*pi/4)",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			_, res, tans, err := buildForTangentTest(t, expr)
			if err != nil {
				t.Fatalf("build %s: %v", expr, err)
			}
			if len(tans) != 1 {
				t.Fatalf("build %s: want one tangent generator, got %d", expr, len(tans))
			}
			checkBuiltTangentValueNumerically(t, expr, res, tans[0])
		})
	}
	// An offset that is not affine in π (here 1/π, whose π sits in a denominator) is one
	// symbolic constant tan(1/π); it used to divide by zero while splitting off the π part.
	for _, expr := range []string{"tan(x)+tan(x+1/pi)", "tan(x)*tan(x+pi^2)"} {
		_, _, tans, err := buildForTangentTest(t, expr)
		if err != nil || len(tans) != 1 {
			t.Fatalf("build %s: want one tangent generator, got %d (err %v)", expr, len(tans), err)
		}
	}
	_, _, _, err := buildForTangentTest(t, "tan(x)+tan(x+pi/3)")
	if !errors.Is(err, ErrTangentNotRepresentable) {
		t.Fatalf("tan(x+pi/3) over tan(x): want ErrTangentNotRepresentable (tan(pi/3) is irrational), got %v", err)
	}
}

// buildForTangentTest builds expr in a fresh FieldBuilder and returns the tangent extensions.
func buildForTangentTest(t *testing.T, expr string) (*FieldBuilder, *RationalFunc, []*Extension, error) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %s: %v", expr, errs)
	}
	fb := NewFieldBuilder("x")
	res, err := fb.BuildNormalized(parsed)
	var tans []*Extension
	for _, ext := range fb.Field.Extensions {
		if ext != nil && ext.Type == ExtensionTan {
			tans = append(tans, ext)
		}
	}
	return fb, res, tans, err
}

// TestDependentTangentTowerHasOneGenerator checks the tower itself: the commensurable tangents
// share ONE hypertangent generator, on the smallest angle, whatever the build order.
func TestDependentTangentTowerHasOneGenerator(t *testing.T) {
	cases := []struct {
		expr      string
		wantAngle string // operand of the single tangent generator, as a rational multiple of x
	}{
		{"tan(x)*tan(x/2)", "1/2"},
		{"tan(x/2)*tan(x)", "1/2"},
		{"tan(x)*tan(3*x)", "1"},
		{"tan(3*x)*tan(x)", "1"},
		{"tan(3*x)*tan(2*x)", "1"},
		{"tan(x/2)*tan(x/3)", "1/6"},
		{"tan(2*x)+tan(x/3)+tan(x/2)", "1/6"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			fb, res, tans, err := buildForTangentTest(t, tc.expr)
			if err != nil {
				t.Fatalf("build %s: %v", tc.expr, err)
			}
			if len(tans) != 1 {
				t.Fatalf("build %s: want one tangent generator, got %d", tc.expr, len(tans))
			}
			k, ok := extractRationalCoeffTimesBaseVar(tans[0].Operand, "x")
			if !ok || k.RatString() != tc.wantAngle {
				t.Fatalf("build %s: generator tan(%s), want tan(%s*x)", tc.expr, tans[0].Operand, tc.wantAngle)
			}
			// No stale generator may survive in the built value.
			for _, v := range []string{"u1", "u2", "u3", "u4", "u5"} {
				if v != tans[0].Var && rationalFuncDependsOnVar(res, v) && !fb.Field.Contains(v) {
					t.Fatalf("build %s: value %s still uses the replaced generator %s", tc.expr, res, v)
				}
			}
			checkBuiltTangentValueNumerically(t, tc.expr, res, tans[0])
		})
	}
}

// checkBuiltTangentValueNumerically evaluates the built element at complex points, with the
// generator replaced by tan of its operand, and compares with the original expression.
func checkBuiltTangentValueNumerically(t *testing.T, expr string, res *RationalFunc, gen *Extension) {
	t.Helper()
	k, ok := extractRationalCoeffTimesBaseVar(gen.Operand, "x")
	if !ok {
		t.Fatalf("generator operand %s is not k*x", gen.Operand)
	}
	kf, _ := k.Float64()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", expr, errs)
	}
	for _, x := range dependentTangentComplexSamples {
		want, err := cdEval(parsed, "x", map[string]complex128{"x": x})
		if err != nil {
			t.Fatalf("evaluate %s at %v: %v", expr, x, err)
		}
		env := map[string]complex128{"x": x, gen.Var: cmplx.Tan(complex(kf, 0) * x)}
		got, err := evalRationalFuncComplex(res, env)
		if err != nil {
			t.Fatalf("evaluate built %s at %v: %v", res, x, err)
		}
		if cmplx.Abs(got-want.v) > 1e-9*(1+cmplx.Abs(want.v)) {
			t.Fatalf("%s at x=%v: built value %v, want %v", expr, x, got, want.v)
		}
	}
}

// evalRationalFuncComplex evaluates r with every variable taken from env.
func evalRationalFuncComplex(r *RationalFunc, env map[string]complex128) (complex128, error) {
	num, err := evalPolyMVComplex(r.Num, env)
	if err != nil {
		return 0, err
	}
	den, err := evalPolyMVComplex(r.Den, env)
	if err != nil {
		return 0, err
	}
	if den == 0 {
		return 0, errors.New("zero denominator")
	}
	return num / den, nil
}

func evalPolyMVComplex(p *PolyMV, env map[string]complex128) (complex128, error) {
	if p == nil {
		return 0, nil
	}
	if p.Var == "" {
		if p.Const == nil {
			return 0, nil
		}
		f, _ := p.Const.Float64()
		return complex(f, 0), nil
	}
	v, ok := env[p.Var]
	if !ok {
		return 0, errors.New("unbound variable " + p.Var)
	}
	var sum complex128
	if p.Const != nil {
		f, _ := p.Const.Float64()
		sum = complex(f, 0)
	}
	for term := p.Head; term != nil; term = term.Next {
		c, err := evalPolyMVComplex(term.Coeff, env)
		if err != nil {
			return 0, err
		}
		sum += c * cmplx.Pow(v, complex(float64(term.Exp), 0))
	}
	return sum, nil
}

// TestIndependentTangentsStayTwoMonomials: tan(x^2) is not a Q-combination of tan(x)'s angle
// (D(x^2) = 2x is not a rational multiple of D(x) = 1), so both are monomials.
func TestIndependentTangentsStayTwoMonomials(t *testing.T) {
	for _, expr := range []string{"tan(x)*tan(x^2)", "tan(x^2)*tan(x)", "tan(x)*tan(atan(x))*tan(x^2)"} {
		_, _, tans, err := buildForTangentTest(t, expr)
		if err != nil {
			t.Fatalf("build %s: %v", expr, err)
		}
		if len(tans) != 2 {
			t.Fatalf("build %s: want two tangent monomials, got %d", expr, len(tans))
		}
	}
	// And the integral is never claimed non-elementary by a dependent-tower artifact.
	outcome, err := IntegrateExpr("tan(x)*tan(x^2)", "x", DefaultIntegrateOptions())
	if err == nil && outcome != nil && outcome.Status == IntegrationStatusSuccess {
		if ver := VerifyByDifferentiation("tan(x)*tan(x^2)", outcome.Formatted, "x"); !ver.Certifies() {
			t.Fatalf("unverified success %q", outcome.Formatted)
		}
	}
}

// TestDependentTangentAlgebraicDeclines: tan(arctan(x)/2) = (sqrt(1+x^2)-1)/x is algebraic of
// degree 2 over Q(x)(arctan x), and tan(x/2) over the algebraic sqrt(tan x) would change that
// extension's minimal polynomial. Both are refused with the typed error -- never adjoined, never
// a verdict.
func TestDependentTangentAlgebraicDeclines(t *testing.T) {
	for _, expr := range []string{"tan(atan(x)/2)", "tan(atan(x)/3)*x", "sqrt(tan(x))*tan(x/2)"} {
		_, _, tans, err := buildForTangentTest(t, expr)
		if err == nil {
			t.Fatalf("build %s: want ErrTangentNotRepresentable, got tower with %d tangents", expr, len(tans))
		}
		if !errors.Is(err, ErrTangentNotRepresentable) {
			t.Fatalf("build %s: want ErrTangentNotRepresentable, got %v", expr, err)
		}
		outcome, ierr := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
		if ierr == nil && outcome != nil {
			if outcome.Status == IntegrationStatusNonElementary || outcome.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("∫ %s dx: declined dependency turned into a non-elementary verdict: %+v", expr, outcome)
			}
			if outcome.Status == IntegrationStatusSuccess {
				// The builder refuses the integrand (asserted above), so exact differentiation cannot
				// build it. The post-failure inverse-trig substitution answers tan(atan(x)/2) through
				// theta = atan(x) and tan(theta/2) = sin/(1+cos) (Ferratica-egnyy), and the
				// branch-aware complex-AD certificate is the evidence that counts for such an integrand,
				// as in the RUBI harness. A tampered copy must not pass it.
				if ver := VerifyByDifferentiation(expr, outcome.Formatted, "x"); !ver.Certifies() {
					if !verifyHypergeometricAnswerByComplexAD(expr, outcome.Formatted, "x").Certifies() {
						t.Fatalf("∫ %s dx: unverified success %q", expr, outcome.Formatted)
					}
					if verifyHypergeometricAnswerByComplexAD(expr, "("+outcome.Formatted+")*11/10", "x").Certifies() {
						t.Fatalf("∫ %s dx: the complex-AD certificate accepts a tampered answer", expr)
					}
				}
			}
		}
	}
}

// TestAddTanExtensionNeverAdjoinsDependentTangent is the field-level API: integer multiples are
// substituted, a fractional multiple of a tangent (re-basing is a builder operation) and a
// fractional multiple of an arctangent are refused, and the tower does not grow.
func TestAddTanExtensionNeverAdjoinsDependentTangent(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	field := NewDifferentialField("x")
	if _, v, err := field.AddTanExtension(x, "t1"); err != nil || v != "t1" {
		t.Fatalf("tan(x): %v %q", err, v)
	}
	subst, v, err := field.AddTanExtension(x.Mul(NewRationalConst(big.NewRat(3, 1))), "t2")
	if err != nil || v != "" || subst == nil {
		t.Fatalf("tan(3x): subst=%v var=%q err=%v", subst, v, err)
	}
	tt := NewRationalFunc(NewPolyVar("t1"), polyOne)
	three := NewRationalConst(big.NewRat(3, 1))
	want := tt.Mul(three).Sub(tt.Mul(tt).Mul(tt)).Div(rationalOne.Sub(three.Mul(tt).Mul(tt)))
	if !subst.Sub(want).Simplify().IsZero() {
		t.Fatalf("tan(3x) = %s, want %s", subst, want)
	}
	if _, _, err := field.AddTanExtension(x.Mul(NewRationalConst(big.NewRat(1, 2))), "t3"); !errors.Is(err, ErrTangentNotRepresentable) {
		t.Fatalf("tan(x/2) over tan(x): want ErrTangentNotRepresentable, got %v", err)
	}
	if len(field.Extensions) != 1 {
		t.Fatalf("tower grew to %d extensions", len(field.Extensions))
	}

	af := NewDifferentialField("x")
	if err := af.AddArctanExtension(x, "a1"); err != nil {
		t.Fatalf("arctan(x): %v", err)
	}
	a1 := NewRationalFunc(NewPolyVar("a1"), polyOne)
	subst, _, err = af.AddTanExtension(a1.Mul(NewRationalConst(big.NewRat(2, 1))), "t1")
	if err != nil || subst == nil {
		t.Fatalf("tan(2 arctan x): %v %v", subst, err)
	}
	want2 := x.Mul(NewRationalConst(big.NewRat(2, 1))).Div(rationalOne.Sub(x.Mul(x)))
	if !subst.Sub(want2).Simplify().IsZero() {
		t.Fatalf("tan(2 arctan x) = %s, want %s", subst, want2)
	}
	if _, _, err := af.AddTanExtension(a1.Mul(NewRationalConst(big.NewRat(1, 2))), "t2"); !errors.Is(err, ErrTangentNotRepresentable) {
		t.Fatalf("tan(arctan(x)/2): want ErrTangentNotRepresentable, got %v", err)
	}
	// tan(x + arctan x) over K = Q(x)(arctan x)(tan x): (t + x)/(1 - t x), a T ∪ A combination.
	if _, _, err := af.AddTanExtension(x, "t3"); err != nil {
		t.Fatalf("tan(x) over arctan: %v", err)
	}
	subst, _, err = af.AddTanExtension(x.Add(a1), "t4")
	if err != nil || subst == nil {
		t.Fatalf("tan(x + arctan x): %v %v", subst, err)
	}
	t3 := NewRationalFunc(NewPolyVar("t3"), polyOne)
	want3 := t3.Add(x).Div(rationalOne.Sub(t3.Mul(x)))
	if !subst.Sub(want3).Simplify().IsZero() {
		t.Fatalf("tan(x + arctan x) = %s, want %s", subst, want3)
	}
}

// TestComputeTanMultipleAngleMatchesTangent checks the de Moivre expansion numerically for every
// integer multiple in [-7, 7].
func TestComputeTanMultipleAngleMatchesTangent(t *testing.T) {
	for n := int64(-7); n <= 7; n++ {
		r := ComputeTanMultipleAngle(big.NewRat(n, 1), "t")
		if r == nil {
			t.Fatalf("n=%d: nil", n)
		}
		for _, th := range []complex128{complex(0.31, 0.2), complex(-0.47, 0.11), complex(1.2, -0.3)} {
			got, err := evalRationalFuncComplex(r, map[string]complex128{"t": cmplx.Tan(th)})
			if err != nil {
				t.Fatalf("n=%d: %v", n, err)
			}
			want := cmplx.Tan(complex(float64(n), 0) * th)
			if cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
				t.Fatalf("tan(%d·θ) at θ=%v: got %v want %v", n, th, got, want)
			}
		}
	}
	if ComputeTanMultipleAngle(big.NewRat(1, 2), "t") != nil {
		t.Fatalf("tan(θ/2) is not rational in tan θ")
	}
}

// TestDependentTangentVerifierRejectsCorruptedAnswers is the negative control for the complex-AD
// check above: the witness for ∫tan x·tan 3x passes, and each corruption of it fails.
func TestDependentTangentVerifierRejectsCorruptedAnswers(t *testing.T) {
	integrand := "tan(x)*tan(3*x)"
	good := "tan(x)/3 + log((1+sqrt(3)*tan(x))/(1-sqrt(3)*tan(x)))/(3*sqrt(3)) - x"
	v, err := verifyByComplexADAt(good, integrand, "x", nil, dependentTangentComplexSamples)
	if err != nil || v.checked != len(dependentTangentComplexSamples) || v.worst > 1e-8 {
		t.Fatalf("witness did not verify: %+v %v", v, err)
	}
	for _, bad := range []string{
		"log((1+sqrt(3)*tan(x))/(1-sqrt(3)*tan(x)))/(3*sqrt(3)) - x",
		"tan(x)/3 + log((1+sqrt(3)*tan(x))/(1-sqrt(3)*tan(x)))/(6*sqrt(3)) - x",
		"tan(x)/3 + log((1+sqrt(3)*tan(x))/(1-sqrt(3)*tan(x)))/(3*sqrt(3)) + x",
		"tan(x)/3 + log((1+sqrt(2)*tan(x))/(1-sqrt(2)*tan(x)))/(3*sqrt(3)) - x",
	} {
		v, err := verifyByComplexADAt(bad, integrand, "x", nil, dependentTangentComplexSamples)
		if err != nil {
			t.Fatalf("%s: %v", bad, err)
		}
		if v.worst < 1e-3 {
			t.Fatalf("corrupted answer %s verified (worst %.3g)", bad, v.worst)
		}
	}
}

// TestDependentTangentDeclineIsUndecidedNotError pins that a typed field-builder refusal (a
// tangent that is algebraic but not rational over the generators) reaches the public API as an
// unsupported outcome, printed Undecided, never as a hard error and never as a verdict. origin/main
// printed Undecided for these inputs (Ferratica-0y53q.2).
func TestDependentTangentDeclineIsUndecidedNotError(t *testing.T) {
	for _, expr := range []string{"tan(atan(x)/2)", "sqrt(tan(x))*tan(x/2)"} {
		out, err := IntegrateExpr(expr, "x", nil)
		if err != nil {
			t.Fatalf("%s: expected an unsupported outcome, got error %v", expr, err)
		}
		// A certified answer is no verdict either: the post-failure inverse-trig substitution answers
		// tan(atan(x)/2) through theta = atan(x) (Ferratica-egnyy), and the branch-aware complex-AD
		// certificate is the evidence for an integrand the builder refuses; a tampered copy must fail it.
		if out.Status == IntegrationStatusSuccess {
			if !verifyHypergeometricAnswerByComplexAD(expr, out.Formatted, "x").Certifies() {
				t.Fatalf("%s: uncertified success %q", expr, out.Formatted)
			}
			if verifyHypergeometricAnswerByComplexAD(expr, "("+out.Formatted+")*11/10", "x").Certifies() {
				t.Fatalf("%s: the complex-AD certificate accepts a tampered answer", expr)
			}
			continue
		}
		if out.Status != IntegrationStatusUnsupported || out.Semantics != IntegrationSemanticUnsupported {
			t.Fatalf("%s: status=%s semantics=%s, want unsupported", expr, out.Status, out.Semantics)
		}
		if got, _ := IntegrateString(expr, "x", NoOpTracer{}); IsNoElementaryAnswerOutput(got) && !strings.Contains(got, "Undecided") {
			t.Fatalf("%s: string API reported %q", expr, got)
		}
	}
}
