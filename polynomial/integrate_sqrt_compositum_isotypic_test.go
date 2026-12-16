package polynomial

// Tests for integrate_sqrt_compositum_isotypic.go: the Trager App. A.1 isotypic-
// component split for a compositum of independent square-root extensions.
//
// bd Ferratica-27ri: int(1/((a+b/x)^(3/2)*x^(3/2)), x) used to hang.
// bd Ferratica-hr3o: int(1/((a+b/x)^(1/2)*x^(1/2)), x) used to ship the wrong
// answer 2x/sqrt(ax+b); the correct answer is 2*sqrt(a+b/x)*sqrt(x)/a.

import (
	"fmt"
	"math"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// sqrtCompositumWithTimeout runs fn in a goroutine and fails the test if it does not
// return within the (load-scaled) deadline, so a hang FAILS the test instead of
// blocking the suite.
func sqrtCompositumWithTimeout[T any](t *testing.T, d time.Duration, fn func() T) T {
	t.Helper()
	ch := make(chan T, 1)
	go func() {
		ch <- fn()
	}()
	eff := parallelLoadTimeout(d)
	select {
	case v := <-ch:
		return v
	case <-time.After(eff):
		t.Fatalf("TIMEOUT (%v)", eff)
		var zero T
		return zero
	}
}

// sqrtCompositumIntegrateOrFail calls IntegrateString under a wall-clock guard and
// fails the test on error or timeout.
func sqrtCompositumIntegrateOrFail(t *testing.T, expr, variable string, d time.Duration) string {
	t.Helper()
	type outcome struct {
		value string
		err   error
	}
	out := sqrtCompositumWithTimeout(t, d, func() outcome {
		v, err := IntegrateString(expr, variable)
		return outcome{v, err}
	})
	if out.err != nil {
		t.Fatalf("IntegrateString(%q, %q) error: %v", expr, variable, out.err)
	}
	return out.value
}

// sqrtCompositumParamSets are the required parameter samples, including negative
// values, for verifying answers that carry symbolic a, b.
var sqrtCompositumParamSets = []map[string]complex128{
	{"a": complex(2.3, 0), "b": complex(1.7, 0)},
	{"a": complex(-1.3, 0), "b": complex(2.9, 0)},
	{"a": complex(0.7, 0), "b": complex(-0.4, 0)},
}

// sqrtCompositumSampleXs are sample points off the branch cuts (nonzero imaginary
// part), per the complex-AD verifier's own guidance.
var sqrtCompositumSampleXs = []complex128{
	complex(0.7, 0.1), complex(1.9, 0.1), complex(3.1, 0.1), complex(-0.6, 0.1),
}

// The exact core's Trager residue computation on a genuine 2-generator compositum can
// legitimately produce a log coefficient that is a root of a degree-2 polynomial in the
// PARAMETERS (e.g. z^2 - b), which renders as "Σ_{z: z^2 - b = 0} z*log(...)" -- Trager
// Rothstein-Trager RootSum notation, not an error. The general parser (and so
// verifyByComplexADAt, which is built on it) cannot read that syntax; this is a
// PRE-EXISTING, documented gap in the rendering/verification layer (see
// polynomial/rootsum_numeric_eval.go's own doc comment, and this repo's "RootSum output is
// unparseable" note), reproducible on the single-radical legacy route too
// (Σ_{z: z^2-1/11=0} ... in rootsum_numeric_eval_test.go). It is unrelated to whether the
// UNDERLYING antiderivative is correct: this file's own hook already runs an exact,
// reduction-based VerifyIntegrationResult self-check (SkipAlgebraic:false) before ever
// returning such a result, and rootsum_numeric_eval.go's real-only evaluator independently
// confirms known-correct RootSum answers differentiate correctly.
//
// verifyByComplexADAtRootSumAware below extends that same reasoning to full complex,
// off-branch-cut, arbitrary-parameter verification: when the parser can read the answer
// (the common case) it defers to verifyByComplexADAt unchanged; when the answer carries
// "Σ_{...}" syntax, it evaluates each block by solving its residue polynomial over C and
// summing coeff*log(arg) in full complex arithmetic (mirroring evalComplexAST's own log
// convention), then differentiates by a complex central difference at the same
// off-branch-cut sample points this file already uses.
type rootSumAwareVerdict struct {
	worst    float64
	checked  int
	excluded []string
}

func verifyByComplexADAtRootSumAware(answer, integrand, variable string, params map[string]complex128, xs []complex128) (rootSumAwareVerdict, error) {
	if !answerHasRootSum(answer) {
		v, err := verifyByComplexADAt(answer, integrand, variable, params, xs)
		return rootSumAwareVerdict{worst: v.worst, checked: v.checked, excluded: v.excluded}, err
	}

	iast, errs := parser.Parse(integrand)
	if len(errs) > 0 || iast == nil {
		return rootSumAwareVerdict{}, fmt.Errorf("integrand did not parse: %v", errs)
	}

	const h = 1e-6
	out := rootSumAwareVerdict{}
	for _, x0 := range xs {
		env := map[string]complex128{}
		for k, v := range params {
			env[strings.ToLower(k)] = v
		}
		env[strings.ToLower(variable)] = x0

		envAt := func(xv complex128) map[string]complex128 {
			e := make(map[string]complex128, len(env))
			for k, v := range env {
				e[k] = v
			}
			e[strings.ToLower(variable)] = xv
			return e
		}

		fp, ok1 := evalAnswerComplexRootSumAware(answer, envAt(x0+complex(h, 0)))
		fm, ok2 := evalAnswerComplexRootSumAware(answer, envAt(x0-complex(h, 0)))
		if !ok1 || !ok2 {
			out.excluded = append(out.excluded, fmt.Sprintf("x=%v: root-sum answer undefined near sample", x0))
			continue
		}
		deriv := (fp - fm) / complex(2*h, 0)

		want, ok3 := evalComplexAST(iast, env)
		if !ok3 {
			out.excluded = append(out.excluded, fmt.Sprintf("x=%v: integrand undefined", x0))
			continue
		}
		den := cmplx.Abs(want)
		if den < 1e-12 {
			den = 1
		}
		relErr := cmplx.Abs(deriv-want) / den
		if relErr > out.worst {
			out.worst = relErr
		}
		out.checked++
	}
	return out, nil
}

// evalAnswerComplexRootSumAware evaluates expr (which may contain root-sum syntax) as a
// complex128 at env, reusing this package's own root-sum block extractor
// (polynomial/rootsum_numeric_eval.go) but evaluating each block in full complex
// arithmetic instead of collapsing it to a real value.
func evalAnswerComplexRootSumAware(expr string, env map[string]complex128) (complex128, bool) {
	if !answerHasRootSum(expr) {
		e, errs := parser.Parse(expr)
		if len(errs) > 0 || e == nil {
			return 0, false
		}
		return evalComplexAST(e, env)
	}
	tmpl, blocks, err := extractNumericRootSums(expr)
	if err != nil || len(blocks) == 0 {
		return 0, false
	}
	fullEnv := make(map[string]complex128, len(env)+len(blocks))
	for k, v := range env {
		fullEnv[strings.ToLower(k)] = v
	}
	placeholders := make([]interface{}, len(blocks))
	for i, b := range blocks {
		v, ok := evalOneRootSumBlockComplex(b, env)
		if !ok {
			return 0, false
		}
		name := fmt.Sprintf("__rootsum%d__", i)
		placeholders[i] = name
		fullEnv[name] = v
	}
	substituted := fmt.Sprintf(tmpl, placeholders...)
	e, errs := parser.Parse(substituted)
	if len(errs) > 0 || e == nil {
		return 0, false
	}
	return evalComplexAST(e, fullEnv)
}

// evalOneRootSumBlockComplex evaluates one "Σ_{z: P(z)=0} c(z)*log(v)" block in full
// complex arithmetic: it solves P over C at env's bindings and sums c(z)*log(v) (principal
// complex log) over its roots. Unlike evalOneRootSumBlock (rootsum_numeric_eval.go) it does
// not assume or require the total to be real.
func evalOneRootSumBlockComplex(b numericRootSumBlock, env map[string]complex128) (complex128, bool) {
	deg := rootSumDegreeIn(b.rootPoly, b.zVar)
	if deg < 1 || deg > 12 {
		return 0, false
	}
	cenv := map[string]complex128{}
	for k, v := range env {
		cenv[strings.ToLower(k)] = v
	}
	n := deg + 1
	nodes := make([]complex128, n)
	vals := make([]complex128, n)
	for i := 0; i < n; i++ {
		th := 2 * math.Pi * float64(i) / float64(n)
		nodes[i] = complex(1.7*math.Cos(th), 1.7*math.Sin(th))
		cenv[strings.ToLower(b.zVar)] = nodes[i]
		v, ok := evalComplexAST(b.rootPoly, cenv)
		if !ok {
			return 0, false
		}
		vals[i] = v
	}
	coeffs, ok := interpolateComplexCoeffs(nodes, vals)
	if !ok {
		return 0, false
	}
	roots, ok := rootSumRootsComplex(coeffs)
	if !ok {
		return 0, false
	}
	total := complex(0, 0)
	for _, z := range roots {
		cenv[strings.ToLower(b.zVar)] = z
		c, ok1 := evalComplexAST(b.coeff, cenv)
		v, ok2 := evalComplexAST(b.arg, cenv)
		if !ok1 || !ok2 || cmplx.Abs(v) < 1e-9 {
			return 0, false
		}
		total += c * cmplx.Log(v)
	}
	return total, true
}

func sqrtCompositumRequireVerifies(t *testing.T, answer, integrand string) {
	t.Helper()
	for _, params := range sqrtCompositumParamSets {
		v, err := verifyByComplexADAtRootSumAware(answer, integrand, "x", params, sqrtCompositumSampleXs)
		if err != nil {
			t.Fatalf("verification error for params=%v: %v", params, err)
		}
		if v.checked == 0 {
			t.Fatalf("no sample points checked for params=%v (excluded: %v)", params, v.excluded)
		}
		tol := 1e-8
		if answerHasRootSum(answer) {
			// Root-sum blocks are checked by complex central difference (not exact AD);
			// see verifyByComplexADAtRootSumAware's doc comment.
			tol = 1e-6
		}
		if v.worst >= tol {
			t.Fatalf("verification failed for params=%v: worst=%v (tol=%v) answer=%q integrand=%q excluded=%v",
				params, v.worst, tol, answer, integrand, v.excluded)
		}
	}
}

func sqrtCompositumRequireVerifiesNoParams(t *testing.T, answer, integrand string) {
	t.Helper()
	v, err := verifyByComplexADAtRootSumAware(answer, integrand, "x", nil, sqrtCompositumSampleXs)
	if err != nil {
		t.Fatalf("verification error: %v", err)
	}
	if v.checked == 0 {
		t.Fatalf("no sample points checked (excluded: %v)", v.excluded)
	}
	tol := 1e-8
	if answerHasRootSum(answer) {
		tol = 1e-6
	}
	if v.worst >= tol {
		t.Fatalf("verification failed: worst=%v (tol=%v) answer=%q integrand=%q excluded=%v", v.worst, tol, answer, integrand, v.excluded)
	}
}

// buildIsotypicTestTower parses expr over baseVar "x" with declared params, builds the
// normalized field, and returns fNum/fDen (over the tower's top variable) plus a fresh
// clone of the resulting DifferentialField.
func buildIsotypicTestTower(t *testing.T, expr string, params []string) (fNum, fDen *PolyOverField, field *DifferentialField) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse error for %q: %v", expr, errs)
	}
	var builder *FieldBuilder
	if len(params) > 0 {
		builder = NewFieldBuilderWithParams("x", params)
	} else {
		builder = NewFieldBuilder("x")
	}
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized(%q) error: %v", expr, err)
	}
	field = cloneDifferentialField(builder.Field)
	top := field.GetTopVariable()
	fNum, e1 := PolyMVToPolyOverFieldSafe(rf.Num, top)
	fDen, e2 := PolyMVToPolyOverFieldSafe(rf.Den, top)
	if e1 != nil || e2 != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(%q) errors: num=%v den=%v", expr, e1, e2)
	}
	return fNum, fDen, field
}

// ─── T1: the hang ──────────────────────────────────────────────────────────

func TestIsotypic_T1_CubicHalfIntegerHang(t *testing.T) {
	res := sqrtCompositumIntegrateOrFail(t, "1/((a+b/x)^(3/2)*x^(3/2))", "x", 60*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary answer, got: %q", res)
	}
	sqrtCompositumRequireVerifies(t, res, "1/((a+b/x)^(3/2)*x^(3/2))")
}

// ─── T2: the wrong answer, plus a negative control on the OLD answer ──────

func TestIsotypic_T2_HalfIntegerWrongAnswer(t *testing.T) {
	integrand := "1/((a+b/x)^(1/2)*x^(1/2))"
	res := sqrtCompositumIntegrateOrFail(t, integrand, "x", 60*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary answer, got: %q", res)
	}
	sqrtCompositumRequireVerifies(t, res, integrand)

	// Negative control: the OLD wrong answer (2x/sqrt(ax+b)) must be REJECTED.
	wrongAnswer := "2*sqrt(x)/sqrt((x*a+b)/x)"
	worstSeen := 0.0
	for _, params := range sqrtCompositumParamSets {
		v, err := verifyByComplexADAt(wrongAnswer, integrand, "x", params, sqrtCompositumSampleXs)
		if err != nil {
			t.Fatalf("verifyByComplexADAt error for wrong answer, params=%v: %v", params, err)
		}
		if v.worst > worstSeen {
			worstSeen = v.worst
		}
	}
	if worstSeen <= 1e-3 {
		t.Fatalf("expected the old wrong answer to be rejected (worst > 1e-3), got worst=%v", worstSeen)
	}
}

// ─── T3: the RUBI 1.1.1.3.2 family, plus numeric-specialization parity ────

func TestIsotypic_T3_RubiFamily(t *testing.T) {
	integrands := []string{
		"(a+b/x)^(1/2)*x^(1/2)",
		"(a+b/x)^(3/2)*x^(3/2)",
		"(a+b/x)^(5/2)*x^(3/2)",
		"(a+b/x)^(1/2)/x^(1/2)",
		"(a+b/x)^(3/2)/x^(3/2)",
		"x^(1/2)/(a+b/x)^(1/2)",
		"x^(3/2)/(a+b/x)^(5/2)",
		"1/((a+b/x)^(3/2)*x^(1/2))",
		"1/((a+b/x)^(1/2)*x^(3/2))",
		"1/((a+b/x)^(3/2)*x^(5/2))",
	}
	for _, expr := range integrands {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			res := sqrtCompositumIntegrateOrFail(t, expr, "x", 90*time.Second)
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("expected an elementary answer for %s, got: %q", expr, res)
			}
			sqrtCompositumRequireVerifies(t, res, expr)

			// Numeric-specialization parity: a -> 2, b -> 3, textually substituted. Safe
			// as a blind character replace here because these integrands contain no
			// identifier other than a, b, x.
			numeric := strings.NewReplacer("a", "2", "b", "3").Replace(expr)
			resNumeric := sqrtCompositumIntegrateOrFail(t, numeric, "x", 90*time.Second)
			if resNumeric == "" || IsNoElementaryAnswerOutput(resNumeric) {
				t.Fatalf("expected an elementary answer for numeric specialization %s, got: %q", numeric, resNumeric)
			}
			sqrtCompositumRequireVerifiesNoParams(t, resNumeric, numeric)
		})
	}
}

// ─── T4: normal-form unit test ─────────────────────────────────────────────

func TestIsotypic_T4_NormalForm(t *testing.T) {
	expr := "1/((a+b/x)^(3/2)*x^(3/2))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse error: %v", errs)
	}
	builder := NewFieldBuilderWithParams("x", []string{"a", "b"})
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized error: %v", err)
	}
	field := cloneDifferentialField(builder.Field)

	gens, _, ok := sqrtCompositumApplicableGens(field)
	if !ok {
		t.Fatalf("expected the tower for %s to be applicable", expr)
	}
	if len(gens) != 2 {
		t.Fatalf("expected 2 generators, got %d", len(gens))
	}

	isotypic, nfErr := isotypicNormalForm(rf.Num, rf.Den, gens)
	if nfErr != nil {
		t.Fatalf("isotypicNormalForm error: %v", nfErr)
	}

	bothMask := uint(1)<<uint(len(gens)) - 1
	support := make([]uint, 0, len(isotypic))
	for mask, g := range isotypic {
		if g != nil && !g.IsZero() {
			support = append(support, mask)
		}
	}
	if len(support) != 1 || support[0] != bothMask {
		t.Fatalf("expected support == {0x%x}, got %v", bothMask, support)
	}

	// Expected g_e = 1/(a*x+b)^2: 1/(y1*y2)^3 = u/(ax+b)^2 with u = y1*y2.
	expectedExpr, eerrs := parser.Parse("1/(a*x+b)^2")
	if len(eerrs) > 0 || expectedExpr == nil {
		t.Fatalf("parse error for expected value: %v", eerrs)
	}
	expectedBuilder := NewFieldBuilderWithParams("x", []string{"a", "b"})
	expected, eErr := expectedBuilder.BuildNormalized(expectedExpr)
	if eErr != nil {
		t.Fatalf("BuildNormalized error for expected value: %v", eErr)
	}

	got := isotypic[bothMask]
	diff := got.Sub(expected).Simplify()
	if diff == nil || !diff.IsZero() {
		t.Fatalf("g_e mismatch for mask 0x%x: got %s, want %s (diff=%s)",
			bothMask, got.String(), expected.String(), diff.String())
	}
}

// ─── T5: multi-term at the Integrate() level ───────────────────────────────

func TestIsotypic_T5_MultiTerm(t *testing.T) {
	exprs := []string{"sqrt(x)+sqrt(x)*sqrt(1+x)", "(1+sqrt(1+x))*sqrt(x)"}
	for _, expr := range exprs {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			fNum, fDen, field := buildIsotypicTestTower(t, expr, nil)

			type directOutcome struct {
				res     *IntegrationResult
				handled bool
				err     error
			}
			direct := sqrtCompositumWithTimeout(t, 60*time.Second, func() directOutcome {
				r, h, e := integrateSqrtCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
				return directOutcome{r, h, e}
			})
			if !direct.handled {
				t.Fatalf("expected handled==true for %s", expr)
			}
			if direct.err != nil {
				t.Fatalf("unexpected error for %s: %v", expr, direct.err)
			}
			ver := VerifyIntegrationResult(direct.res, fNum, fDen, field, &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
			if ver == nil || !ver.Valid || ver.IsSkipped() {
				details := ""
				if ver != nil {
					details = ver.Details
				}
				t.Fatalf("verification failed for %s: %s", expr, details)
			}

			// Cross-check the wired-in hook via the public Integrate() entry point too
			// (string-level pre-routing can split sums before the exact core runs, so
			// this exercises the route the same way Integrate() would dispatch to it).
			type integrateOutcome struct {
				res *IntegrationResult
				err error
			}
			full := sqrtCompositumWithTimeout(t, 60*time.Second, func() integrateOutcome {
				r, e := Integrate(fNum, fDen, field, NoOpTracer{})
				return integrateOutcome{r, e}
			})
			if full.err != nil {
				t.Fatalf("Integrate error for %s: %v", expr, full.err)
			}
			if full.res == nil || !full.res.IsElementary {
				t.Fatalf("expected Integrate() to report an elementary result for %s", expr)
			}
		})
	}
}

// ─── T6: degenerate radicand (constant-field extension) ──────────────────

func TestIsotypic_T6_Degenerate(t *testing.T) {
	expr := "sqrt(2*x)*sqrt(x)/(1+x)"
	fNum, fDen, field := buildIsotypicTestTower(t, expr, nil)

	type directOutcome struct {
		handled bool
	}
	direct := sqrtCompositumWithTimeout(t, 60*time.Second, func() directOutcome {
		_, h, _ := integrateSqrtCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
		return directOutcome{h}
	})
	if direct.handled {
		t.Fatalf("expected handled==false for degenerate radicand %s", expr)
	}

	// The general-index route integrates it as a constant-field term (Trager App. A.1;
	// bd Ferratica-feyj), so the pipeline must now answer, and correctly.
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 60*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary answer for %s, got %q", expr, res)
	}
	sqrtCompositumRequireVerifiesNoParams(t, res, expr)
}

// ─── T7: not applicable (single radical) ──────────────────────────────────

func TestIsotypic_T7_NotApplicable(t *testing.T) {
	fNum, fDen, field := buildIsotypicTestTower(t, "1/sqrt(a*x+b)", []string{"a", "b"})

	_, handled, _ := integrateSqrtCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
	if handled {
		t.Fatalf("expected handled==false for a single radical")
	}
}
