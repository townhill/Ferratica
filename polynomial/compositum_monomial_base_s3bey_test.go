package polynomial

import (
	"os"
	"strings"
	"testing"
)

// Ferratica-s3bey: a radical compositum K(u)(y_1..y_k), k >= 2, over a transcendental
// monomial u (tan, exp) with D(u) = h(u) != 1, as in
//
//	cos(c+d*x)^p * (A + B*cos(c+d*x) + C*cos(c+d*x)^2) * sqrt(a + a*cos(c+d*x))
//
// whose tower is x, u1 = tan((c+d*x)/2), y2 = sqrt(cos), y3 = sqrt(a+a*cos). The two Trager
// App. A.1 isotypic splits require D(baseVar) = 1 and every extension algebraic, so they declined,
// the algebraic core received only y3 over K(u1) with the non-constant y2 in its coefficients,
// and the Hermite step (whose factor 1+u1^2 of D(u1) is special, D V = 0 mod V) failed with
// "inconsistent linear system mod V": a hard integration ERROR. The route
// integrateRadicalCompositumOverMonomialBase (integrate_compositum_monomial_base.go) rebuilds the
// tower over K(u) with d/du and integrates f/h with the App. A.1 splits, valid over any
// differential field (Trager App. A.1, printed pp.289-290).

// monomialBaseTraceSections returns the titles of every trace section entered, in order.
func monomialBaseTraceSections(out *IntegrationOutcome) []string {
	var titles []string
	for _, e := range out.Trace {
		if e.Type == IntegrationTraceSectionStart {
			titles = append(titles, e.Title)
		}
	}
	return titles
}

func monomialBaseHasSection(out *IntegrationOutcome, prefix string) bool {
	for _, title := range monomialBaseTraceSections(out) {
		if strings.HasPrefix(title, prefix) {
			return true
		}
	}
	return false
}

// monomialBaseCoreStage switches off the parametric trig substitution routes of the pre-exact walk
// (Ferratica-mdz9k) for the duration of a test: they now answer this family first, with a
// certified substitution, and these tests exist to exercise the exact core's compositum split.
// monomialBaseRequireSubstitutionAnswer checks the pipeline's answer with the routes ON.
func monomialBaseCoreStage(t *testing.T) {
	t.Helper()
	saved := disabledSubstitutionRoutes
	disabledSubstitutionRoutes = map[string]bool{
		"constant-ratio-square-radicand":     true,
		"trig-half-angle-radical-rational":   true,
		"trig-odd-parity-chain-substitution": true,
		"half-angle-square-radicand":         true,
		"trig-power-sici-fresnel":            true,
		"monomial-cofactor-ibp":              true,
		// Since f3afbf6bd the half-angle chart also merges a PRODUCT of polynomial trig radicals
		// (cos^(k/2)*sqrt(a+a*cos), sin^(1/2)*sqrt(a+a*sin)) into one radical in t = tan(theta/2),
		// so it answers this whole family before the core.
		"trig-half-angle-merged-chart": true,
	}
	t.Cleanup(func() { disabledSubstitutionRoutes = saved })
}

func monomialBaseRequireSubstitutionAnswer(t *testing.T, expr string, params []string) {
	t.Helper()
	out := monomialBaseIntegrate(t, expr, params)
	if out.Status != IntegrationStatusSuccess {
		t.Fatalf("with the substitution routes on, %q is not answered: status %v %q", expr, out.Status, out.Formatted)
	}
	if v := verifyRenderedAnswerNumeric(expr, out.Formatted, "x"); v != renderedMatch {
		t.Fatalf("with the substitution routes on, the answer to %q is not verified (%s): %q", expr, v, out.Formatted)
	}
}

func monomialBaseIntegrate(t *testing.T, expr string, params []string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", &IntegrateOptions{
		Params: params, AllowSplit: true, AllowHeuristics: true, CollectTrace: true, Verify: true,
		DisplayMode: AlgebraicLogDisplayExplicit,
	})
	if err != nil {
		t.Fatalf("IntegrateExpr(%q) must not fail hard: %v", expr, err)
	}
	if out == nil {
		t.Fatalf("IntegrateExpr(%q) returned nil", expr)
	}
	return out
}

// monomialBaseRequireNoFalseVerdict is the contract for rows whose parametric log part is a
// separate, open gap: no error, and the outcome is an answer or an honest "unsupported", never a
// non-elementary verdict (declining is not a proof).
func monomialBaseRequireNoFalseVerdict(t *testing.T, expr string, out *IntegrationOutcome) {
	t.Helper()
	if out.Status != IntegrationStatusSuccess && out.Status != IntegrationStatusUnsupported {
		t.Fatalf("%q: status %v (want success or unsupported); formatted %q", expr, out.Status, out.Formatted)
	}
	if out.Semantics == IntegrationSemanticProvedNonElementary || out.Semantics == IntegrationSemanticCertifiedAbelianIntegral {
		t.Fatalf("%q: semantics %v claims non-elementary", expr, out.Semantics)
	}
}

// monomialBaseRequireVerifiedNumerically checks the PRINTED answer against the integrand by
// forward-mode complex AD at points OFF the real axis (so no radicand sits on its cut), and a
// rendered root-sum by the repo's rendered-root-sum verifier (both signs of every parameter).
func monomialBaseRequireVerifiedNumerically(t *testing.T, expr string, params []string, out *IntegrationOutcome) {
	t.Helper()
	if answerHasRootSum(out.Formatted) {
		if got := verifyRenderedRootSumNumeric(expr, out.Formatted, "x"); got != renderedMatch {
			t.Fatalf("%q: rendered root-sum verdict %v; answer %q", expr, got, out.Formatted)
		}
		return
	}
	if len(params) != 0 {
		t.Fatalf("%q: parametric answer without a root sum cannot be sampled here: %q", expr, out.Formatted)
	}
	pts := []complex128{complex(0.3, 0.2), complex(0.7, -0.1), complex(1.1, 0.3), complex(-0.5, -0.2)}
	checked := 0
	for _, p := range pts {
		v, err := verifyByComplexADAt(out.Formatted, expr, "x", nil, []complex128{p})
		if err != nil {
			t.Fatalf("%q: answer did not evaluate: %v", expr, err)
		}
		if v.checked == 0 {
			continue
		}
		if v.worst > 1e-8 {
			t.Fatalf("%q: complex AD disagrees at x=%v (relative error %.3g); answer %q", expr, p, v.worst, out.Formatted)
		}
		checked += v.checked
	}
	if checked < 2 {
		t.Fatalf("%q: only %d sample points were usable", expr, checked)
	}
}

// ─── the RUBI family (cos^p with sqrt(a + a cos)) ──────────────────────────

// The three RUBI rows named in the bead (4.2.4.2 rows 475-477). Before: a hard error
// ("HermiteReduce failed: ... inconsistent linear system mod V"). Now the base change reaches
// the App. A.1 split over K(u1), and the parametric orbit at the K-irreducible pole u1^2+1 gets
// its log argument from the secant block (algebraic/quadratic_secant_branch.go). Each answer must
// be elementary, match numerically for both signs of every parameter, and be accepted by the RUBI
// comparison against RUBI's own arcsin form (whose Σ answer the trig-carrier shortcut used to
// decide "not equal" unseen). About 7 s per row, so they are opt-in; the cheap analogues below
// run always.
func TestCosineSqrtRUBIRowsAnswerVerified(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: each RUBI row takes about 7 s")
	}
	params := []string{"A", "B", "C", "a", "c", "d"}
	for _, row := range []struct{ expr, rubi string }{
		{"cos(c+d*x)^(3/2)*(A+B*cos(c+d*x)+C*cos(c+d*x)^2)*sqrt(a+a*cos(c+d*x))",
			"1/64*(48*A+40*B+35*C)*arcsin(sin(c+d*x)*sqrt(a)/sqrt(a+a*cos(c+d*x)))*sqrt(a)/d+1/96*a*(48*A+40*B+35*C)*cos(c+d*x)^(3/2)*sin(c+d*x)/(d*sqrt(a+a*cos(c+d*x)))+1/24*a*(8*B+C)*cos(c+d*x)^(5/2)*sin(c+d*x)/(d*sqrt(a+a*cos(c+d*x)))+1/64*a*(48*A+40*B+35*C)*sin(c+d*x)*sqrt(cos(c+d*x))/(d*sqrt(a+a*cos(c+d*x)))+1/4*C*cos(c+d*x)^(5/2)*sin(c+d*x)*sqrt(a+a*cos(c+d*x))/d"},
		{"cos(c+d*x)^(1/2)*(A+B*cos(c+d*x)+C*cos(c+d*x)^2)*sqrt(a+a*cos(c+d*x))",
			"1/8*(8*A+6*B+5*C)*arcsin(sin(c+d*x)*sqrt(a)/sqrt(a+a*cos(c+d*x)))*sqrt(a)/d+1/12*a*(6*B+C)*cos(c+d*x)^(3/2)*sin(c+d*x)/(d*sqrt(a+a*cos(c+d*x)))+1/8*a*(8*A+6*B+5*C)*sin(c+d*x)*sqrt(cos(c+d*x))/(d*sqrt(a+a*cos(c+d*x)))+1/3*C*cos(c+d*x)^(3/2)*sin(c+d*x)*sqrt(a+a*cos(c+d*x))/d"},
		{"(A+B*cos(c+d*x)+C*cos(c+d*x)^2)*sqrt(a+a*cos(c+d*x))/cos(c+d*x)^(1/2)",
			"1/4*(8*A+4*B+3*C)*arcsin(sin(c+d*x)*sqrt(a)/sqrt(a+a*cos(c+d*x)))*sqrt(a)/d+1/4*a*(4*B+C)*sin(c+d*x)*sqrt(cos(c+d*x))/(d*sqrt(a+a*cos(c+d*x)))+1/2*C*sin(c+d*x)*sqrt(cos(c+d*x))*sqrt(a+a*cos(c+d*x))/d"},
	} {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			out := monomialBaseIntegrate(t, row.expr, params)
			monomialBaseRequireNoFalseVerdict(t, row.expr, out)
			if !monomialBaseHasSection(out, "Radical compositum over a monomial base") ||
				!monomialBaseHasSection(out, "Radical compositum split (Trager App. A.1)") {
				t.Fatalf("route/split did not run; sections %v", monomialBaseTraceSections(out))
			}
			if out.ExactResult == nil || !out.ExactResult.IsElementary || len(out.ExactResult.LogParts) == 0 {
				t.Fatalf("no elementary exact result with a log part: status %v, %q", out.Status, out.Formatted)
			}
			monomialBaseRequireVerifiedNumerically(t, row.expr, params, out)
			if !RubiResultEquivalent(row.expr, "x", out.Formatted, row.rubi) {
				t.Fatalf("RUBI comparison refused a numerically verified answer: %q", out.Formatted)
			}
		})
	}
}

// Cheap analogues of the same family with fewer parameters: before the change each failed with
// the hard error. Now each runs the split over K(u1) and is ANSWERED (elementary, verified for
// both signs of every parameter), and the RUBI comparison accepts the Σ answer while still
// rejecting the same answer with its log coefficient doubled.
func TestCosineSqrtFamilyAnswersAfterBaseChange(t *testing.T) {
	rows := []struct {
		expr   string
		params []string
	}{
		{"cos(x)^(1/2)*(A+B*cos(x))*sqrt(a+a*cos(x))", []string{"A", "B", "a"}},
		{"cos(x)^(3/2)*sqrt(a+a*cos(x))", []string{"a"}},
		{"cos(x)^(3/2)*(A+B*cos(x))*sqrt(a+a*cos(x))", []string{"A", "B", "a"}},
		{"(A+B*cos(x))*sqrt(a+a*cos(x))/cos(x)^(1/2)", []string{"A", "B", "a"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			monomialBaseRequireSubstitutionAnswer(t, row.expr, row.params)
			monomialBaseCoreStage(t)
			out := monomialBaseIntegrate(t, row.expr, row.params)
			monomialBaseRequireNoFalseVerdict(t, row.expr, out)
			if !monomialBaseHasSection(out, "Radical compositum over a monomial base") ||
				!monomialBaseHasSection(out, "Radical compositum split (Trager App. A.1)") {
				t.Fatalf("route/split did not run; sections %v", monomialBaseTraceSections(out))
			}
			if out.ExactResult == nil || !out.ExactResult.IsElementary || len(out.ExactResult.LogParts) == 0 {
				t.Fatalf("no elementary exact result with a log part: status %v, %q", out.Status, out.Formatted)
			}
			monomialBaseRequireVerifiedNumerically(t, row.expr, row.params, out)
			if !RubiResultEquivalent(row.expr, "x", out.Formatted, "") {
				t.Fatalf("RUBI comparison refused a numerically verified Σ answer: %q", out.Formatted)
			}
			if !strings.Contains(out.Formatted, " z*log(") {
				t.Fatalf("expected a Σ ... z*log(...) answer to tamper with: %q", out.Formatted)
			}
			wrong := strings.Replace(out.Formatted, " z*log(", " 2*z*log(", 1)
			if RubiResultEquivalent(row.expr, "x", wrong, "") {
				t.Fatalf("RUBI comparison accepted a wrong answer (log coefficient doubled): %q", wrong)
			}
		})
	}
}

// Numeric parameters let the core's log part complete, so the base change alone answers. The
// answers are verified independently by complex AD off the real axis. Each takes about 10 s
// (most of it before the exact core is reached; the baseline spends the same time and then fails).
func TestCosineSineNumericRowsAnswerAndVerify(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: each row takes about 10 s")
	}
	for _, expr := range []string{
		"cos(x)^(3/2)*sqrt(3+3*cos(x))",
		"sin(x)^(3/2)*sqrt(3+3*sin(x))",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			out := monomialBaseIntegrate(t, expr, nil)
			if out.Status != IntegrationStatusSuccess {
				t.Fatalf("status %v (%q); certificate %+v", out.Status, out.Formatted, out.Certificate)
			}
			monomialBaseRequireVerifiedNumerically(t, expr, nil, out)
		})
	}
}

// ─── the sine analogue (Weierstrass gives a genus-0 radicand) ──────────────

// sqrt(a+a*sin) and sin^(1/2) over u1 = tan(x/2): the exact core now answers with a root sum.
// The public status stays "unsupported" because the rendered root-sum answer skips secondary
// string verification (Ferratica-xxwqk, a status defect and not a verdict), so the
// contract is: no error, no non-elementary verdict, an ELEMENTARY exact result, and a rendered
// answer that the root-sum verifier matches numerically for both signs of every parameter.
func TestSineSqrtOverMonomialBaseAnswersByRootSum(t *testing.T) {
	rows := []struct {
		expr   string
		params []string
	}{
		{"sin(x)^(1/2)*sqrt(a+a*sin(x))", []string{"a"}},
		{"sin(c+d*x)^(1/2)*(A+B*sin(c+d*x))*sqrt(a+a*sin(c+d*x))", []string{"A", "B", "a", "c", "d"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			monomialBaseRequireSubstitutionAnswer(t, row.expr, row.params)
			monomialBaseCoreStage(t)
			out := monomialBaseIntegrate(t, row.expr, row.params)
			monomialBaseRequireNoFalseVerdict(t, row.expr, out)
			if out.ExactResult == nil || !out.ExactResult.IsElementary || len(out.ExactResult.LogParts) == 0 {
				t.Fatalf("no elementary exact result with a log part: status %v, %q", out.Status, out.Formatted)
			}
			if !monomialBaseHasSection(out, "Radical compositum split (Trager App. A.1)") {
				t.Fatalf("App. A.1 split did not run; sections %v", monomialBaseTraceSections(out))
			}
			monomialBaseRequireVerifiedNumerically(t, row.expr, row.params, out)
		})
	}
}

// ─── the exponential base (u = exp(x), D(u) = u) ───────────────────────────

// sqrt(exp(x)+1)*sqrt(exp(x)-1) = sqrt(exp(2x)-1): ∫ = S - arctan(S) with S = sqrt(exp(2x)-1).
// The tower is x, u1 = exp(x), y2 = sqrt(u1+1), y3 = sqrt(u1-1); D(u1) = u1 makes the factor u1
// of D(u1) special. The base change answers it with a root sum that the rendered verifier matches.
func TestExpBaseRadicalCompositumAnswersByRootSum(t *testing.T) {
	expr := "sqrt(exp(x)+1)*sqrt(exp(x)-1)"
	out := monomialBaseIntegrate(t, expr, nil)
	monomialBaseRequireNoFalseVerdict(t, expr, out)
	if out.ExactResult == nil || !out.ExactResult.IsElementary {
		t.Fatalf("no elementary exact result: status %v, %q", out.Status, out.Formatted)
	}
	monomialBaseRequireVerifiedNumerically(t, expr, nil, out)
}

// ─── the route itself, on fresh-builder towers ─────────────────────────────

// monomialBaseDirect runs the route on a tower built straight from the integrand.
func monomialBaseDirect(t *testing.T, expr string, params []string) (fNum, fDen *PolyOverField, field *DifferentialField, res *IntegrationResult, handled bool) {
	t.Helper()
	fNum, fDen, field = buildIsotypicTestTower(t, expr, params)
	var err error
	res, handled, err = integrateRadicalCompositumOverMonomialBase(fNum, fDen, field, NoOpTracer{})
	if err != nil {
		t.Fatalf("%q: unexpected error %v", expr, err)
	}
	return
}

// Integrands in K(u)(y2, y3) over u = tan(x) (D u = 1+u^2) and u = exp(x) (D u = u). At HEAD the
// core returned an uncertified non-elementary-shaped decline for every one of them; the route
// answers, and the answer passes the EXACT check in the original tower (differentiate with D,
// reduce modulo y_i^2 = R_i).
func TestMonomialBaseRouteAnswersAndVerifiesExactly(t *testing.T) {
	for _, expr := range []string{
		"sqrt(tan(x))*sqrt(1+tan(x))",
		"sqrt(tan(x))/sqrt(1+tan(x))",
		"sqrt(exp(x)+1)*sqrt(exp(x)-1)",
		"sqrt(exp(x)+1)*sqrt(exp(x)+2)/exp(x)",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			fNum, fDen, field, res, handled := monomialBaseDirect(t, expr, nil)
			if !handled || res == nil || !res.IsElementary {
				t.Fatalf("route did not answer: handled=%v res=%+v", handled, res)
			}
			ver := VerifyIntegrationResult(res, fNum, fDen, field, &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
			if !ver.AcceptsUnskipped() {
				t.Fatalf("exact verification in the original tower failed: %+v", ver)
			}
			// The same through Integrate, the production dispatcher.
			full, err := Integrate(fNum, fDen, field, NoOpTracer{})
			if err != nil || full == nil || !full.IsElementary {
				t.Fatalf("Integrate did not answer: %v %+v", err, full)
			}
		})
	}
}

// The route decides nothing outside its scope: each of these returns (nil, false, nil), so the
// caller continues exactly as before.
func TestMonomialBaseRouteDeclinesOutsideScope(t *testing.T) {
	cases := []struct {
		name, expr string
	}{
		// all-algebraic over x: the existing splits own this shape.
		{"all algebraic over x", "sqrt(x)*sqrt(1+x)"},
		// one radical over a monomial: the core's own rewrite (47d15) owns this shape.
		{"single radical over tan", "sqrt(tan(x))/(1+tan(x))"},
		{"single radical over exp", "sqrt(exp(x)+1)/exp(x)"},
		// D(u) mentions x (exp(x^2): D u = 2x u; log(x): D u = 1/x), so D is not h(u) d/du on K(u).
		{"exp(x^2) base", "sqrt(exp(x^2)+1)*sqrt(exp(x^2)-1)"},
		{"log base", "sqrt(log(x))*sqrt(1+log(x))"},
		// the integrand mentions x as well as u.
		{"x and tan", "x*sqrt(tan(x))*sqrt(1+tan(x))"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			fNum, fDen, field := buildIsotypicTestTower(t, c.expr, nil)
			res, handled, err := integrateRadicalCompositumOverMonomialBase(fNum, fDen, field, NoOpTracer{})
			if handled || res != nil || err != nil {
				t.Fatalf("%q: want (nil, false, nil), got (%+v, %v, %v)", c.expr, res, handled, err)
			}
		})
	}
}

// The route compares the tower's D(y) with h times the d/du-derivative it rebuilds from the
// minimal polynomial. A tower whose D(y2) disagrees (here: negated) is not the one Bronstein
// Thm 3.2.3 determines, and the route declines instead of integrating a different problem.
func TestMonomialBaseRouteDeclinesOnDerivationMismatch(t *testing.T) {
	expr := "sqrt(tan(x))*sqrt(1+tan(x))"
	fNum, fDen, field := buildIsotypicTestTower(t, expr, nil)
	if _, handled, _ := integrateRadicalCompositumOverMonomialBase(fNum, fDen, field, NoOpTracer{}); !handled {
		t.Fatalf("control: the untampered tower must be handled")
	}
	bad := cloneDifferentialField(field)
	d := bad.DerivOp.VarDeriv["y2"]
	if d == nil {
		t.Fatalf("no D(y2) in the tower")
	}
	bad.DerivOp.VarDeriv["y2"] = d.Neg()
	if res, handled, err := integrateRadicalCompositumOverMonomialBase(fNum, fDen, bad, NoOpTracer{}); handled || res != nil || err != nil {
		t.Fatalf("tampered D(y2): want a decline, got (%+v, %v, %v)", res, handled, err)
	}
}

// A non-elementary REMAINDER is an integrand with respect to d/du; with respect to D it is h
// times that, while antiderivative-valued fields are not scaled.
func TestScaleMonomialBaseRemainder(t *testing.T) {
	u := NewPolyVar("u")
	h := NewRationalFunc(u.Mul(u).Add(polyOne), polyOne) // 1 + u^2
	rem := NewRationalFunc(polyOne, u)                   // 1/u
	r := &IntegrationResult{IsElementary: false, NonElementaryPart: rem, NonElementaryReason: "kept"}
	got := scaleMonomialBaseRemainder(r, h)
	want := NewRationalFunc(u.Mul(u).Add(polyOne), u)
	if got.NonElementaryPart == nil || !got.NonElementaryPart.Sub(want).Simplify().IsZero() {
		t.Fatalf("remainder %v, want (1+u^2)/u", got.NonElementaryPart)
	}
	if got.NonElementaryReason != "kept" {
		t.Fatalf("reason must pass through unchanged, got %q", got.NonElementaryReason)
	}
	// An elementary result carries no remainder and is returned unchanged.
	el := &IntegrationResult{IsElementary: true, RationalPartNum: NewPolyOverFieldVar("u"), RationalPartDen: NewPolyOverFieldConst(rationalOne)}
	if scaleMonomialBaseRemainder(el, h) != el || el.NonElementaryPart != nil {
		t.Fatalf("elementary result must be untouched")
	}
}

// ─── generator-name reservation ────────────────────────────────────────────

// nextIsotypicGeneratorName must never mint the name of a generator of the field. Over the
// monomial base u1 the generators are y2 and y3 (k = 2), and the first candidate y_{k+1} = y3 is
// the existing top generator. In an ordinary tower y1..yk nothing changes.
func TestIsotypicMintedGeneratorNameAvoidsFieldGenerators(t *testing.T) {
	build := func(names [2]string) *DifferentialField {
		field := NewDifferentialField("x")
		x := NewPolyOverFieldVar("x")
		for i, name := range names {
			radicand := x
			if i == 1 {
				radicand = x.Add(NewPolyOverFieldConst(rationalOne))
			}
			mp := constructMinimalPolyNthRoot(name, radicand, 2)
			if mp == nil {
				t.Fatalf("no minimal polynomial for %s", name)
			}
			if err := field.AddAlgebraicExtension(mp, name); err != nil {
				t.Fatalf("AddAlgebraicExtension(%s): %v", name, err)
			}
		}
		return field
	}
	cases := []struct {
		names [2]string
		want  string
	}{
		{[2]string{"y1", "y2"}, "y3"}, // ordinary tower: unchanged
		{[2]string{"y2", "y3"}, "y4"}, // tower over a monomial base
		{[2]string{"y3", "y4"}, "y5"},
		{[2]string{"y4", "y2"}, "y3"}, // y3 is free here
		{[2]string{"y3", "y2"}, "y4"},
	}
	for _, c := range cases {
		field := build(c.names)

		gens, occupied, ok := sqrtCompositumApplicableGens(field)
		if !ok {
			t.Fatalf("%v: sqrt gates declined", c.names)
		}
		if got := nextIsotypicGeneratorName(len(gens), occupied); got != c.want || field.Contains(got) {
			t.Errorf("sqrt split, towers %v: minted %q, want %q (field contains it: %v)", c.names, got, c.want, field.Contains(got))
		}

		rgens, roccupied, rok := radicalCompositumApplicableGens(field)
		if !rok {
			t.Fatalf("%v: radical gates declined", c.names)
		}
		if got := nextIsotypicGeneratorName(len(rgens), roccupied); got != c.want || field.Contains(got) {
			t.Errorf("radical split, towers %v: minted %q, want %q (field contains it: %v)", c.names, got, c.want, field.Contains(got))
		}
	}
}

// End to end with non-1-numbered generators: ∫ sqrt(x)*sqrt(x+1) dx over generators named y2, y3.
// The split mints its descended generator, pushes the answer back and verifies it exactly in the
// original tower; with the old naming the descended generator was literally the tower's y3.
func TestIsotypicSplitWithNonStandardGeneratorNames(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyOverFieldVar("x")
	if err := field.AddAlgebraicExtension(constructMinimalPolyNthRoot("y2", x, 2), "y2"); err != nil {
		t.Fatal(err)
	}
	if err := field.AddAlgebraicExtension(constructMinimalPolyNthRoot("y3", x.Add(NewPolyOverFieldConst(rationalOne)), 2), "y3"); err != nil {
		t.Fatal(err)
	}
	num := NewPolyVar("y2").Mul(NewPolyVar("y3"))
	fNum, e1 := PolyMVToPolyOverFieldSafe(num, "y3")
	fDen, e2 := PolyMVToPolyOverFieldSafe(polyOne, "y3")
	if e1 != nil || e2 != nil {
		t.Fatalf("integrand conversion: %v %v", e1, e2)
	}
	res, handled, err := integrateSqrtCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
	if err != nil || !handled || res == nil || !res.IsElementary {
		t.Fatalf("split did not answer: handled=%v err=%v res=%+v", handled, err, res)
	}
	ver := VerifyIntegrationResult(res, fNum, fDen, field, &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
	if !ver.AcceptsUnskipped() {
		t.Fatalf("exact verification failed: %+v", ver)
	}
}
