package algebraic

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// Tests for the y-degree split of Trager App. A.1 (y_degree_component_split.go,
// Ferratica-hdq3o): on y² = F(x) a PROOF that the y¹ component g₁·y is non-elementary is a
// proof for g₀ + g₁·y, because σ: y ↦ −y commutes with D. The rows put a y⁰ part next to a y¹
// part that the finite-place orbit certificate proves (Ferratica-xffvm); the y⁰ part moves
// the residues from ±r to c ± r, so the certificate's oddness gate (its SOUNDNESS (b)) declines on
// the whole integrand.

// splitIntegrand builds the integrand the way integrateFromPolynomial does: numeric radicals
// promoted to the constant field, the top radical as the extension.
func splitIntegrand(t *testing.T, expr string) (*AlgebraicFunction, *polynomial.DifferentialField) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", expr, err)
	}
	top := builder.Field.GetTopExtension()
	if top == nil || top.MinimalPoly == nil {
		t.Fatalf("%q: no algebraic top extension", expr)
	}
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("convert %q: %v", expr, err)
	}
	return f, builder.Field
}

// yComponents returns the y⁰ and y¹ coefficients of an element on a quadratic extension.
func yComponents(t *testing.T, g *AlgebraicFunction) (g0, g1 *polynomial.RationalFunc) {
	t.Helper()
	g0, g1 = polynomial.NewRationalZero(), polynomial.NewRationalZero()
	if g.Rep.Const != nil {
		g0 = g.Rep.Const.Simplify()
	}
	for term := g.Rep.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.Simplify().IsZero() {
			continue
		}
		if term.Exp != 1 {
			t.Fatalf("%s: unexpected y^%d term", g.Rep, term.Exp)
		}
		g1 = term.Coeff.Simplify()
	}
	return g0, g1
}

func TestYDegreeSplitTransfersTheComponentProof(t *testing.T) {
	cases := []struct {
		name, expr string
		// checkWhole also runs the pipeline without the split and requires it NOT to prove the
		// row, which pins the split as what decides it. Two rows suffice; it costs a second run.
		checkWhole bool
	}{
		{"reported row, K = Q(√2)", "x/((x+sqrt(2))*sqrt(1+x^4)) + 1/(x+sqrt(2))", true},
		{"one fraction, K = Q(√2)", "(x+sqrt(1+x^4))/((x+sqrt(2))*sqrt(1+x^4))", false},
		{"polynomial y⁰ part, K = Q(√3)", "x/((x+sqrt(3))*sqrt(1+x^4)) + x^2", false},
		{"radicand x⁴+2", "x/((x+sqrt(2))*sqrt(x^4+2)) + 1/x", false},
		{"K = Q", "x/((x+2)*sqrt(1+x^4)) + 1/(x+2)", true},
		{"K = Q, y⁰ pole elsewhere", "1/((x+2)*sqrt(1+x^4)) + 3/(x-5)", false},
		{"K = Q, arctangent y⁰ part", "x/((x+2)*sqrt(1+x^4)) + 1/(x^2+1)", false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			f, field := splitIntegrand(t, tc.expr)
			f0, f1 := yComponents(t, f)
			if f0.IsZero() || f1.IsZero() {
				t.Fatalf("%s: expected nonzero y⁰ and y¹ parts, got %s and %s", tc.expr, f0, f1)
			}
			if tc.checkWhole {
				whole, err := integrateWithFieldTracedWhole(f, nil, field.DerivOp, field, nil)
				if err == nil && whole != nil && (whole.IsElementary || whole.Certificate.provesNonElementary()) {
					t.Fatalf("%s: the whole-integrand pipeline decided the row on its own (elementary=%v); the test no longer pins the split",
						tc.expr, whole.IsElementary)
				}
			}

			res, err := IntegrateWithFieldTraced(f, nil, field.DerivOp, field, nil)
			if err != nil || res == nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if res.IsElementary || !res.Certificate.provesNonElementary() {
				t.Fatalf("%s: expected a proved non-elementary verdict, got elementary=%v reason=%q",
					tc.expr, res.IsElementary, res.Certificate.Reason)
			}
			comp := res.Certificate.YDegreeComponent
			if !comp.proves() || comp.YDegree != 1 {
				t.Fatalf("%s: the verdict does not come from the y-degree split: %+v", tc.expr, comp)
			}
			if comp.Certificate.FinitePlaceOrbitNonTorsion == nil {
				t.Fatalf("%s: the component proof is not the finite-place orbit certificate: %q", tc.expr, comp.Certificate.Reason)
			}
			// The component is exactly T₁(f) = f₁·y: no y⁰ part, and f − component = f₀.
			c0, c1 := yComponents(t, comp.Component)
			if !c0.IsZero() || !c1.Sub(f1).Simplify().IsZero() {
				t.Fatalf("%s: component %s is not the y¹ part %s·y", tc.expr, comp.Component.Rep, f1)
			}
			rest := f.Add(comp.Component.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
			r0, r1 := yComponents(t, rest)
			if !r1.IsZero() || !r0.Sub(f0).Simplify().IsZero() {
				t.Fatalf("%s: f − component = %s, want the y⁰ part %s", tc.expr, rest.Rep, f0)
			}
			for _, want := range []string{"Trager App. A.1", "Hensel witness"} {
				if !strings.Contains(res.Certificate.Reason, want) {
					t.Fatalf("%s: reason lacks %q: %s", tc.expr, want, res.Certificate.Reason)
				}
			}
			if got := certifiedNonElementarySemantics(res); got != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: bridge semantics %q, want %q", tc.expr, got, polynomial.IntegrationSemanticProvedNonElementary)
			}
		})
	}
}

// TestYDegreeSplitNeverProvesAnElementaryOrUndecidedRow: on elementary mixed integrands, whether
// the core integrates them whole or through the split's assembled sum (x/√(1+x⁴) + 1/(x+1), see
// TestYDegreeSplitAssemblesTheElementarySum), the core must never return a proof or attach a
// component. The x+1 row that used to stand here for an undecided y¹ component is now decided by the
// torsion log part (TestYDegreeSplitTransfersTheTorsionLogPartProof).
func TestYDegreeSplitNeverProvesAnElementaryOrUndecidedRow(t *testing.T) {
	for _, tc := range []struct {
		expr       string
		elementary bool // the core integrates it, whole or through the split
	}{
		{"x/sqrt(1+x^4) + 1/(x+1)", true},
		{"(x+sqrt(1+x^4))/sqrt(1+x^4)", true},
		{"x^3/sqrt(1+x^4) + 1/x", true},
	} {
		f, field := splitIntegrand(t, tc.expr)
		res, err := IntegrateWithFieldTraced(f, nil, field.DerivOp, field, nil)
		if err != nil {
			if tc.elementary {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			continue
		}
		if res == nil {
			t.Fatalf("%s: nil result", tc.expr)
		}
		if res.IsElementary != tc.elementary {
			t.Fatalf("%s: elementary = %v, want %v", tc.expr, res.IsElementary, tc.elementary)
		}
		if res.Certificate.provesNonElementary() {
			t.Fatalf("%s: proved non-elementary: %q", tc.expr, res.Certificate.Reason)
		}
		if res.Certificate != nil && res.Certificate.YDegreeComponent != nil {
			t.Fatalf("%s: a component was attached: %+v", tc.expr, res.Certificate.YDegreeComponent)
		}
	}
}

// TestYDegreeSplitTransfersTheTorsionLogPartProof: x/((x+1)·√(1+x⁴)) has compatible finite-place
// orders (its residue divisors are torsion), so the finite-place certificate declines, but the torsion
// log part (quadratic_torsion_log_part.go) proves the y¹ component non-elementary: the remainder after
// the log part built from the torsion generators is holomorphic and nonzero. The split transfers that
// proof to the mixed integrand (Trager App. A.1: σ: y ↦ −y commutes with D).
func TestYDegreeSplitTransfersTheTorsionLogPartProof(t *testing.T) {
	for _, expr := range []string{
		"x/((x+1)*sqrt(1+x^4)) + 1/(x+1)",
		// variation: a different y⁰ part
		"x/((x+1)*sqrt(1+x^4)) + x^2/(x^2+3)",
	} {
		f, field := splitIntegrand(t, expr)
		res, err := IntegrateWithFieldTraced(f, nil, field.DerivOp, field, nil)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if res == nil || res.IsElementary || !res.Certificate.provesNonElementary() {
			t.Fatalf("%s: want a proved non-elementary result, got %+v", expr, res)
		}
		comp := res.Certificate.YDegreeComponent
		if comp == nil || !comp.proves() {
			t.Fatalf("%s: the proof did not come through the y¹ component: %+v", expr, res.Certificate)
		}
		for _, want := range []string{"Trager App. A.1", "torsion log part"} {
			if !strings.Contains(res.Certificate.Reason, want) {
				t.Fatalf("%s: reason lacks %q: %s", expr, want, res.Certificate.Reason)
			}
		}
	}
}

// TestYDegreeSplitUsesTheFieldDerivation pins the Codex finding on PR #238: with D = nil the split must
// use field.DerivOp, as the whole-integrand pass does, not d/dx. Under D(x) = 1/(x+2) on y² = x⁴+1,
// 1/(x+2) + x/((x+2)·y) = D(x + ½·log(x²+y)) is elementary, while its y¹ component under d/dx,
// x/((x+2)·√(1+x⁴)), is provably not; deciding the wrong integral returned a false proof.
func TestYDegreeSplitUsesTheFieldDerivation(t *testing.T) {
	for _, expr := range []string{
		"1/(x+2) + x/((x+2)*sqrt(1+x^4))",
		// variation: a second y⁰ term
		"1/(x+2) + x^2/(x+2) + x/((x+2)*sqrt(1+x^4))",
	} {
		f, field := splitIntegrand(t, expr)
		D := polynomial.CreateBaseDiffOperator("x")
		xp2 := polynomial.NewPolyVar("x").Add(polynomial.NewPolyConst(big.NewRat(2, 1)))
		D.VarDeriv["x"] = polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xp2)
		custom := *field
		custom.DerivOp = D
		out, ok := yDegreeComponentSplit(f, nil, nil, &custom, nil, nil, errors.New("whole pass undecided"))
		if ok && out != nil && out.Certificate.provesNonElementary() {
			t.Fatalf("%s: proved non-elementary under D(x) = 1/(x+2): %s", expr, out.Certificate.Reason)
		}
		t.Logf("%s: ok=%v elementary=%v", expr, ok, ok && out != nil && out.IsElementary)
	}
}

// TestYDegreeBaseFieldKeepsTheConstantPolicy pins the Codex finding on PR #246: the base field for the
// y⁰ part carries the input field's constant field AND its CanonicalConstantArithmetic policy (and the
// parameters D declares constant), as GetSubField and base_derivation_rewrite.go do.
func TestYDegreeBaseFieldKeepsTheConstantPolicy(t *testing.T) {
	_, field := splitIntegrand(t, "1/(x+sqrt(2)) + x/sqrt(1+x^4)")
	for _, policy := range []bool{true, false} {
		in := *field
		in.CanonicalConstantArithmetic = policy
		D := polynomial.CreateBaseDiffOperator("x")
		D.ConstantVars = map[string]bool{"a": true}
		k := yDegreeBaseField("x", D, &in)
		if k.CanonicalConstantArithmetic != policy {
			t.Fatalf("policy %v: base field has CanonicalConstantArithmetic = %v", policy, k.CanonicalConstantArithmetic)
		}
		if k.ConstField != in.ConstField {
			t.Fatalf("policy %v: base field lost the constant field", policy)
		}
		if !k.DerivOp.ConstantVars["a"] {
			t.Fatalf("policy %v: base field lost the declared constant a", policy)
		}
	}
	if k := yDegreeBaseField("x", nil, nil); k == nil || k.CanonicalConstantArithmetic {
		t.Fatalf("nil inputs: want a plain K(x), got %+v", k)
	}
}

// TestYDegreeSplitRunsOnlyAfterAnUndecidedOutcome: an elementary or already proved whole outcome,
// and a coefficient-work budget overrun, are returned as they are, without integrating the
// component.
func TestYDegreeSplitRunsOnlyAfterAnUndecidedOutcome(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "x^4+1")
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rrmRat(t, "1/(x+2)")), ext).
		Add(rrmMonomial(ext, rrmRat(t, "x/(x+2)"), 1))
	D := polynomial.CreateBaseDiffOperator("x")
	if _, ok := quadraticOddComponent(f, D, nil); !ok {
		t.Fatal("precondition: the integrand is splittable")
	}
	tr := &ySplitTitleTracer{}
	for name, outcome := range map[string]struct {
		res *IntegrationResult
		err error
	}{
		"elementary": {&IntegrationResult{IsElementary: true}, nil},
		"proved":     {nonElementaryResult(&NonElementaryCertificate{FinitePlaceOrbitNonTorsion: testFinitePlaceOrbitCertificate()}), nil},
		"budget":     {nil, fmt.Errorf("residue resultant: %w", polynomial.ErrCoefficientWorkBudget)},
	} {
		if out, ok := yDegreeComponentSplit(f, nil, D, nil, tr, outcome.res, outcome.err); ok || out != nil {
			t.Errorf("%s: the split ran or replaced the outcome: %+v", name, out)
		}
	}
	if len(tr.titles) != 0 {
		t.Fatalf("the component was integrated: %v", tr.titles)
	}
}

// TestQuadraticOddComponentSoundnessGates pins conditions (a)-(c) of y_degree_component_split.go and
// the genus-0 cost guard. Each decline row changes one thing in an accepted row.
func TestQuadraticOddComponentSoundnessGates(t *testing.T) {
	quartic := rrmRadicalExt(t, 2, "x^4+1")
	mixed := func(ext *AlgebraicExtension, g0, g1 string) *AlgebraicFunction {
		out := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		if g0 != "" {
			out = NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rrmRat(t, g0)), ext)
		}
		if g1 != "" {
			out = out.Add(rrmMonomial(ext, rrmRat(t, g1), 1))
		}
		return out
	}
	base := func() *polynomial.DiffOperator { return polynomial.CreateBaseDiffOperator("x") }
	withT := func(constant bool) *polynomial.DiffOperator {
		D := base()
		if constant {
			D.ConstantVars = map[string]bool{"t": true}
		} else {
			D.VarDeriv["t"] = rrmRat(t, "2*x*t") // t = exp(x²)
		}
		return D
	}
	// y² + x·y − (x⁴ + 1): σ(y) = −y is not the other root.
	yy := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	withLinear := NewAlgebraicExtension(yy.Add(polynomial.NewPolyOverFieldMonomial("y", rrmRat(t, "x"), 1)).
		Add(polynomial.NewPolyOverFieldConst(rrmRat(t, "-(x^4+1)"))), "x", "y")

	sqrt5 := sqrt5ConstantField(t)
	c := sqrt5.ConstField.AlgebraicConstants[0].MinimalPoly.Var

	cases := []struct {
		name  string
		f     *AlgebraicFunction
		D     *polynomial.DiffOperator
		field *polynomial.DifferentialField
		want  bool
	}{
		{"accepted: y² = x⁴ + 1", mixed(quartic, "1/(x+2)", "x/(x+2)"), base(), nil, true},
		{"accepted: non-squarefree model y² = x²(x³+1)", mixed(rrmRadicalExt(t, 2, "x^2*(x^3+1)"), "1/(x+2)", "1/(x+2)"), base(), nil, true},
		{"accepted: algebraic constant in the coefficients", mixed(quartic, "1/(x+"+c+")", "x/(x+"+c+")"), base(), sqrt5, true},
		{"accepted: parameter t in a coefficient", mixed(quartic, "t/(x+2)", "x/(x+2)"), withT(true), nil, true},
		{"no y⁰ part", mixed(quartic, "", "x/(x+2)"), base(), nil, false},
		{"no y¹ part", mixed(quartic, "1/(x+2)", ""), base(), nil, false},
		{"(a) y¹ term in the model", mixed(withLinear, "1/(x+2)", "x/(x+2)"), base(), nil, false},
		{"(b) constant times a square", mixed(rrmRadicalExt(t, 2, "3*x^4"), "1/(x+2)", "x/(x+2)"), base(), nil, false},
		{"(b) algebraic constant in the radicand", mixed(rrmRadicalExt(t, 2, "x^4+"+c), "1/(x+2)", "x/(x+2)"), base(), sqrt5, false},
		{"(b) undeclared symbol in the radicand, no field", mixed(rrmRadicalExt(t, 2, "x^4+a"), "1/(x+2)", "x/(x+2)"), base(), nil, false},
		{"(c) tower generator in the y⁰ part", mixed(quartic, "t/(x+2)", "x/(x+2)"), withT(false), nil, false},
		{"(c) tower generator in the y¹ part", mixed(quartic, "1/(x+2)", "t*x/(x+2)"), withT(false), nil, false},
		{"genus 0: y² = x² + 1", mixed(rrmRadicalExt(t, 2, "x^2+1"), "1/(x+2)", "x/(x+2)"), base(), nil, false},
		{"genus 0: y² = x³(x+1)", mixed(rrmRadicalExt(t, 2, "x^3*(x+1)"), "1/(x+2)", "x/(x+2)"), base(), nil, false},
	}
	for _, tc := range cases {
		odd, ok := quadraticOddComponent(tc.f, tc.D, tc.field)
		if ok != tc.want {
			t.Errorf("%s: ok = %v, want %v", tc.name, ok, tc.want)
			continue
		}
		if !ok {
			continue
		}
		_, f1 := yComponents(t, tc.f)
		c0, c1 := yComponents(t, odd)
		if !c0.IsZero() || !c1.Sub(f1).Simplify().IsZero() {
			t.Errorf("%s: component %s is not the y¹ part", tc.name, odd.Rep)
		}
	}

	// A declared parameter in the radicand is accepted without a field.
	D := base()
	D.ConstantVars = map[string]bool{"a": true}
	if _, ok := quadraticOddComponent(mixed(rrmRadicalExt(t, 2, "x^4+a"), "1/(x+2)", "x/(x+2)"), D, nil); !ok {
		t.Error("a declared parameter in the radicand must be accepted")
	}
}

// TestYDegreeComponentProofCrossesTheBridge: the transferred verdict is a proof exactly when the
// component's own certificate is one.
func TestYDegreeComponentProofCrossesTheBridge(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "x^4+1")
	component := rrmMonomial(ext, rrmRat(t, "x/(x+2)"), 1)
	proved := &NonElementaryCertificate{
		Reason: "proof: y-degree component",
		YDegreeComponent: &YDegreeComponentCertificate{
			YDegree:     1,
			Component:   component,
			Certificate: &NonElementaryCertificate{FinitePlaceOrbitNonTorsion: testFinitePlaceOrbitCertificate()},
		},
	}
	if got := certifiedNonElementarySemantics(nonElementaryResult(proved)); got != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("semantics %q, want %q", got, polynomial.IntegrationSemanticProvedNonElementary)
	}
	for name, comp := range map[string]*YDegreeComponentCertificate{
		"declined component": {YDegree: 1, Component: component, Certificate: &NonElementaryCertificate{Reason: declineReason}},
		"no component":       {YDegree: 1, Certificate: &NonElementaryCertificate{FinitePlaceOrbitNonTorsion: testFinitePlaceOrbitCertificate()}},
		"y⁰ component":       {YDegree: 0, Component: component, Certificate: &NonElementaryCertificate{FinitePlaceOrbitNonTorsion: testFinitePlaceOrbitCertificate()}},
	} {
		res := nonElementaryResult(&NonElementaryCertificate{Reason: "not a proof", YDegreeComponent: comp})
		if got := certifiedNonElementaryReason(res); got != "" {
			t.Errorf("%s: crossed the bridge as proved reason %q", name, got)
		}
	}
}

// ySplitTitleTracer records step and section titles.
type ySplitTitleTracer struct{ titles []string }

func (r *ySplitTitleTracer) AddStep(title, description, formula string) {
	r.titles = append(r.titles, title)
}
func (r *ySplitTitleTracer) PushSection(title string)  { r.titles = append(r.titles, title) }
func (r *ySplitTitleTracer) PopSection()               {}
func (r *ySplitTitleTracer) SetIntegrationVar(string)  {}
func (r *ySplitTitleTracer) GetIntegrationVar() string { return "x" }
func (r *ySplitTitleTracer) Progress(string)           {}

// The elementary half of the split (yDegreeComponentSum): when the y¹ component is elementary on
// its own, ∫g = ∫g₁·y + ∫g₀ with g₀ ∈ K(x) integrated as a rational function (Bronstein Ch.2,
// Thm 2.4.1, printed p.47), and the sum is returned only after exact differentiation reproduces g.

// ySplitHasTitle reports whether the recorded trace has a step with that title.
func ySplitHasTitle(tr *ySplitTitleTracer, title string) bool {
	for _, got := range tr.titles {
		if got == title {
			return true
		}
	}
	return false
}

// TestYDegreeSplitAssemblesTheElementarySum: each row ends undecided in the whole-integrand pipeline
// and is integrated through the assembled sum. The first two rows also pin that the whole run does
// not decide them; the rest vary the y⁰ part (arctangent, a root sum over a cubic, an algebraic
// constant, two poles, a rational part, a parameter), the radicand and the genus.
func TestYDegreeSplitAssemblesTheElementarySum(t *testing.T) {
	cases := []struct {
		name, expr string
		checkWhole bool
	}{
		{"reported target, one fraction", "(x^2 + x + sqrt(1+x^4))/((x+1)*sqrt(1+x^4))", true},
		{"reported target, sum form", "x/sqrt(1+x^4) + 1/(x+1)", true},
		{"arctangent y⁰ part", "(x^3 + x + sqrt(1+x^4))/((x^2+1)*sqrt(1+x^4))", false},
		{"root sum over a cubic in the y⁰ part", "(x^4 + 2*x + sqrt(1+x^4))/((x^3+2)*sqrt(1+x^4))", false},
		{"algebraic constant in the y⁰ part, K = Q(√2)", "(x^2 + x*sqrt(2) + sqrt(1+x^4))/((x+sqrt(2))*sqrt(1+x^4))", false},
		{"two poles in the y⁰ part", "x/sqrt(1+x^4) + 1/(x*(x+1))", false},
		{"rational part in the y⁰ integral", "x/sqrt(1+x^4) + 1/(x+1) + x^2", false},
		{"parameter in the y⁰ part", "(x^2 + x + a*sqrt(1+x^4))/((x+1)*sqrt(1+x^4))", false},
		{"radicand x⁴ − 1", "(x^2 + x + sqrt(x^4-1))/((x+1)*sqrt(x^4-1))", false},
		{"genus 2, y² = x⁶ + 1", "(x^3 + x^2 + sqrt(1+x^6))/((x+1)*sqrt(1+x^6))", false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			f, field := splitIntegrand(t, tc.expr)
			f0, f1 := yComponents(t, f)
			if f0.IsZero() || f1.IsZero() {
				t.Fatalf("%s: expected nonzero y⁰ and y¹ parts, got %s and %s", tc.expr, f0, f1)
			}
			if tc.checkWhole {
				whole, err := integrateWithFieldTracedWhole(f, nil, field.DerivOp, field, nil)
				if err == nil && whole != nil && (whole.IsElementary || whole.Certificate.provesNonElementary()) {
					t.Fatalf("%s: the whole-integrand pipeline decided the row on its own (elementary=%v); the test no longer pins the split",
						tc.expr, whole.IsElementary)
				}
			}

			tr := &ySplitTitleTracer{}
			res, err := IntegrateWithFieldTraced(f, nil, field.DerivOp, field, tr)
			if err != nil || res == nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if !res.IsElementary || !res.VerifiedExactly {
				t.Fatalf("%s: elementary=%v verifiedExactly=%v, want an exactly verified elementary result", tc.expr, res.IsElementary, res.VerifiedExactly)
			}
			if !ySplitHasTitle(tr, "y-degree sum") {
				t.Fatalf("%s: the result does not come from the split's sum: %v", tc.expr, tr.titles)
			}
			if res.Certificate != nil {
				t.Fatalf("%s: an elementary result carries a certificate: %q", tc.expr, res.Certificate.Reason)
			}
			// Re-check independently of the flag: D(result) = f exactly in the function field.
			basis, err := ComputeIntegralBasis(f.Extension)
			if err != nil {
				t.Fatalf("%s: basis: %v", tc.expr, err)
			}
			if !verifyIntegrationResultExactly(f, res, basis, field.DerivOp, field) {
				t.Fatalf("%s: the returned sum does not differentiate to the integrand", tc.expr)
			}
			if _, err := algebraicResultToPolynomial(res, f.Extension.BaseVar); err != nil {
				t.Fatalf("%s: the sum does not cross the bridge: %v", tc.expr, err)
			}
		})
	}
}

// TestYDegreeSumAcceptsOnlyAnExactSum is the tamper control of the exact gate: the genuine
// component result is accepted, and the same result with its log coefficient scaled by 11/10, or
// with x added to its rational part, is declined (nil, false), never returned.
func TestYDegreeSumAcceptsOnlyAnExactSum(t *testing.T) {
	f, field := splitIntegrand(t, "x/sqrt(1+x^4) + 1/(x+1)")
	D := field.DerivOp
	odd, ok := quadraticOddComponent(f, D, field)
	if !ok {
		t.Fatal("precondition: the integrand is splittable")
	}
	oddRes, err := integrateWithFieldTracedWhole(odd, nil, D, field, nil)
	if err != nil || oddRes == nil || !oddRes.IsElementary || len(oddRes.LogTerms) == 0 {
		t.Fatalf("precondition: the y¹ component x/y is elementary with a log term: %+v, %v", oddRes, err)
	}
	if out, ok := yDegreeComponentSum(f, oddRes, nil, D, field, &ySplitTitleTracer{}); !ok || out == nil || !out.VerifiedExactly {
		t.Fatalf("the genuine sum was not accepted: %+v", out)
	}

	scaled := *oddRes
	scaled.LogTerms = append([]LogTerm(nil), oddRes.LogTerms...)
	for i := range scaled.LogTerms {
		if scaled.LogTerms[i].Coeff != nil {
			scaled.LogTerms[i].Coeff = scaled.LogTerms[i].Coeff.Mul(polynomial.NewRationalConst(big.NewRat(11, 10)))
		}
	}
	shifted := *oddRes
	shifted.RationalPart = NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rrmRat(t, "x")), f.Extension)
	if oddRes.RationalPart != nil {
		shifted.RationalPart = shifted.RationalPart.Add(oddRes.RationalPart)
	}
	for name, tampered := range map[string]*IntegrationResult{"log coefficient × 11/10": &scaled, "rational part + x": &shifted} {
		tr := &ySplitTitleTracer{}
		if out, ok := yDegreeComponentSum(f, tampered, nil, D, field, tr); ok || out != nil {
			t.Errorf("%s: an inexact sum was returned: %+v", name, out)
		}
		if !ySplitHasTitle(tr, "y-degree sum") {
			t.Errorf("%s: the decline is not traced: %v", name, tr.titles)
		}
	}
}

// TestYDegreeSumWithANonUnitDerivation: D(x) = x (x = exp(s)). The y¹ component x²·y/(x⁴+1) has
// the integral (1/2)·log(x² + y), since D(x² + y) = 2x²(x² + y)/y, and the y⁰ part 1/(x+1)
// integrates as ∫ dx/(x·(x+1)) = log(x) − log(x+1) with the standard derivation. The sum must
// divide by D(x): log(x+1) alone, the integral for d/dx, is not exact for this D.
func TestYDegreeSumWithANonUnitDerivation(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "x^4+1")
	D := polynomial.CreateBaseDiffOperator("x")
	D.VarDeriv["x"] = rrmRat(t, "x")
	odd := rrmMonomial(ext, rrmRat(t, "x^2/(x^4+1)"), 1)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rrmRat(t, "1/(x+1)")), ext).Add(odd)
	if got, ok := quadraticOddComponent(f, D, nil); !ok || !got.Add(odd.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))).Rep.IsZero() {
		t.Fatalf("precondition: the component is x²·y/(x⁴+1): %v, %v", got, ok)
	}
	onExt := func(src string) *AlgebraicFunction {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rrmRat(t, src)), ext)
	}
	oddRes := &IntegrationResult{
		RationalPart: NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext),
		LogTerms: []LogTerm{{Coeff: polynomial.NewRationalConst(big.NewRat(1, 2)),
			Argument: onExt("x^2").Add(rrmMonomial(ext, polynomial.NewRationalOne(), 1))}},
		IsElementary: true,
	}
	out, ok := yDegreeComponentSum(f, oddRes, nil, D, nil, &ySplitTitleTracer{})
	if !ok || out == nil || !out.VerifiedExactly {
		t.Fatalf("the sum with D(x) = x was not accepted: %+v", out)
	}
	wrong := &IntegrationResult{
		RationalPart: oddRes.RationalPart,
		LogTerms: append(append([]LogTerm(nil), oddRes.LogTerms...),
			LogTerm{Coeff: polynomial.NewRationalOne(), Argument: onExt("x+1")}),
		IsElementary: true,
	}
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	if verifyIntegrationResultExactly(f, wrong, basis, D, nil) {
		t.Fatal("control: log(x+1) must not verify for D(x) = x")
	}
}

// TestYDegreeSumWithoutAFieldNeedsDeclaredParameters: with no field there is no record of which
// symbols are algebraic constants, so a symbol c in the y⁰ part declines unless D declares it a
// parameter. The sum (1/2)·log(x² + y) + log(x + c) is exact in both runs; only the evidence about
// c differs.
func TestYDegreeSumWithoutAFieldNeedsDeclaredParameters(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "x^4+1")
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rrmRat(t, "1/(x+c)")), ext).
		Add(rrmMonomial(ext, rrmRat(t, "x/(x^4+1)"), 1))
	oddRes := &IntegrationResult{
		RationalPart: NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext),
		LogTerms: []LogTerm{{Coeff: polynomial.NewRationalConst(big.NewRat(1, 2)),
			Argument: NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rrmRat(t, "x^2")), ext).
				Add(rrmMonomial(ext, polynomial.NewRationalOne(), 1))}},
		IsElementary: true,
	}
	undeclared := polynomial.CreateBaseDiffOperator("x")
	tr := &ySplitTitleTracer{}
	if out, ok := yDegreeComponentSum(f, oddRes, nil, undeclared, nil, tr); ok || out != nil {
		t.Fatalf("an undeclared symbol without a field was accepted: %+v", out)
	}
	if !ySplitHasTitle(tr, "y-degree sum") {
		t.Fatalf("the decline is not traced: %v", tr.titles)
	}
	declared := polynomial.CreateBaseDiffOperator("x")
	declared.ConstantVars = map[string]bool{"c": true}
	if out, ok := yDegreeComponentSum(f, oddRes, nil, declared, nil, &ySplitTitleTracer{}); !ok || out == nil || !out.VerifiedExactly {
		t.Fatalf("a declared parameter was declined: %+v", out)
	}
}

// TestIntegrateRationalComponentIsExact: the y⁰ integral alone differentiates back to g₀ exactly,
// for each shape of the base-field result (rational part, plain logs, a linear root sum read as a
// plain log, arctangents, a root sum over an irreducible cubic), over K = Q(√2) and with a
// parameter. Root-sum terms carry BaseFieldArgument, and the bridge hands their argument to the
// polynomial layer as a polynomial in x, the shape its real-form renderer reads.
func TestIntegrateRationalComponentIsExact(t *testing.T) {
	quartic := rrmRadicalExt(t, 2, "x^4+1")
	sqrt5 := sqrt5ConstantField(t)
	c := sqrt5.ConstField.AlgebraicConstants[0].MinimalPoly.Var
	withA := polynomial.CreateBaseDiffOperator("x")
	withA.ConstantVars = map[string]bool{"a": true}
	cases := []struct {
		name     string
		g0       string
		D        *polynomial.DiffOperator
		field    *polynomial.DifferentialField
		rootSums int // root-sum terms expected in the result
	}{
		{"plain log", "1/(x+1)", polynomial.CreateBaseDiffOperator("x"), nil, 0},
		{"rational part and log", "x^2 + 1/(x+1)^2 + 1/(x+1)", polynomial.CreateBaseDiffOperator("x"), nil, 0},
		{"arctangent", "1/(x^2+1)", polynomial.CreateBaseDiffOperator("x"), nil, 0},
		{"root sum over a cubic", "1/(x^3+2)", polynomial.CreateBaseDiffOperator("x"), nil, 1},
		{"algebraic constant", "1/(x+" + c + ")", polynomial.CreateBaseDiffOperator("x"), sqrt5, 0},
		{"parameter", "1/(x+a)", withA, nil, 0},
	}
	for _, tc := range cases {
		g0 := rrmRat(t, tc.g0)
		res, why := integrateRationalComponent(g0, quartic, tc.D, tc.field)
		if res == nil {
			t.Errorf("%s: declined: %s", tc.name, why)
			continue
		}
		basis, err := ComputeIntegralBasis(quartic)
		if err != nil {
			t.Fatal(err)
		}
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(g0), quartic)
		if !verifyIntegrationResultExactly(f, res, basis, tc.D, tc.field) {
			t.Errorf("%s: the y⁰ integral does not differentiate to %s", tc.name, tc.g0)
			continue
		}
		rootSums := 0
		for _, lt := range res.LogTerms {
			if lt.CoeffPoly == nil {
				continue
			}
			rootSums++
			if !lt.BaseFieldArgument {
				t.Errorf("%s: root-sum term without BaseFieldArgument", tc.name)
			}
			p, ok := baseFieldLogArgPoly(lt.Argument, "x")
			if !ok || p.Var != "x" {
				t.Errorf("%s: root-sum argument %v is not a polynomial in x", tc.name, lt.Argument)
			}
		}
		if rootSums != tc.rootSums {
			t.Errorf("%s: %d root-sum terms, want %d", tc.name, rootSums, tc.rootSums)
		}
		if tc.rootSums > 0 {
			conv, err := algebraicResultToPolynomial(res, "x")
			if err != nil {
				t.Fatalf("%s: bridge: %v", tc.name, err)
			}
			for _, lp := range conv.LogParts {
				if lp.CoeffPoly != nil && lp.CoeffPoly.Degree() > 1 && lp.ArgPoly.Var != "x" {
					t.Errorf("%s: the bridge passed the root-sum argument in %q, want a polynomial in x", tc.name, lp.ArgPoly.Var)
				}
			}
		}
	}
}
