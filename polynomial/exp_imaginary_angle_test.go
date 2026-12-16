package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-j41ys: with √−1 a constant, an arctangent is a logarithm and a tangent is an
// exponential (Bronstein Lemma 9.3.3 cases 1c-1d, printed p.287), so exp(r*i*arctan(u)) and
// exp(2*i*a) over tan(a) are algebraic over the tower. The builder adjoined exp(i*arctan(a*x)) as a
// hyperexponential MONOMIAL over Q(i)(x)(arctan(a*x)), and the core then attached a false
// Theorem 5.9.1 certificate (printed p.160) to elementary integrals such as
// ∫exp(i*arctan(a*x))*x dx = (2 + i*a*x)*sqrt(1+a^2*x^2)/(2*a^2) - i*asinh(a*x)/(2*a^2).

func j41ysCore(t *testing.T, expr string, params []string) (*integrationExactCore, error) {
	t.Helper()
	opts := &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true, Params: params}
	return integrateExprExactCore(expr, "x", opts, nil)
}

// j41ysExtensionTypes lists the tower's extension types, e.g. "arctan,exp".
func j41ysExtensionTypes(core *integrationExactCore) string {
	var types []string
	for _, e := range core.Extensions {
		types = append(types, string(e.Type))
	}
	return strings.Join(types, ",")
}

// The reported shape and its family: n*i*arctan(u) for n = 1, 2, 3, -1, u = a*x, a+b*x, x, with
// and without the parameter e (e^(...) is the Euler exponential either way). The exact core must
// never attach a certificate, and must never adjoin an exponential at all: the exponent is
// rewritten as ((1+i*u)/(1-i*u))^(n/2) before the tower is built. (Non-integer n: next test.)
func TestExpImaginaryArctanIsNeverAHyperexponentialMonomialJ41ys(t *testing.T) {
	type row struct {
		expr       string
		params     []string
		elementary bool // the core integrates it (it may only decline otherwise)
	}
	rows := []row{
		{"e^(i*arctan(a*x))*x", []string{"a", "e"}, true}, // the reported row
		{"exp(i*arctan(a*x))*x", []string{"a"}, true},
		{"e^(i*arctan(a*x))", []string{"a", "e"}, true},
		{"exp(i*arctan(a+b*x))", []string{"a", "b"}, true},
		{"e^(i*arctan(a*x))/x", []string{"a", "e"}, false},
		{"e^(2*i*arctan(a*x))*x", []string{"a", "e"}, true},
		{"exp(2*i*arctan(a+b*x))*x", []string{"a", "b"}, true},
		{"exp(2*i*arctan(x))/x", nil, true},
		// The core's algebraic integrator declines x*(1+i*a*x)^3*(1+a^2*x^2)^(-3/2), also when it is
		// written by hand; later routes answer it.
		{"e^(3*i*arctan(a*x))*x", []string{"a", "e"}, false},
		{"exp(3*i*arctan(x))", nil, true},
		{"e^(-i*arctan(a*x))*x", []string{"a", "e"}, true},
		{"exp(-i*arctan(a+b*x))", []string{"a", "b"}, true},
		{"x/e^(i*arctan(a*x))", []string{"a", "e"}, true},
	}
	for _, r := range rows {
		core, err := j41ysCore(t, r.expr, r.params)
		if err != nil {
			if r.elementary {
				t.Errorf("%s: core error %v, want an elementary answer", r.expr, err)
			}
			continue // a decline, never a verdict
		}
		if core.Result == nil {
			t.Fatalf("%s: no result", r.expr)
		}
		if core.Result.NonElementaryCertificate != nil {
			t.Errorf("%s: certificate %+v: exp(r*i*arctan(u)) is algebraic, Theorem 5.9.1 does not apply", r.expr, core.Result.NonElementaryCertificate)
		}
		for _, e := range core.Extensions {
			if e.Type == "exp" {
				t.Errorf("%s: tower %s adjoins an exponential for an algebraic exp(r*i*arctan(u))", r.expr, j41ysExtensionTypes(core))
			}
		}
		if r.elementary && !core.Result.IsElementary {
			t.Errorf("%s: method %s, not elementary; want an answer", r.expr, core.Method)
		}
	}
}

// The shipped answers to the reported shapes are right on the real line (repo semantics: real
// variables and parameters, principal branches), checked by complex AD on the real axis.
func TestExpImaginaryArctanShippedAnswersRealAxisJ41ys(t *testing.T) {
	env := map[string]complex128{"a": 0.7, "b": -0.4}
	var xs []complex128
	for k := -12; k <= 12; k++ {
		if k != 0 {
			xs = append(xs, complex(float64(k)*0.37+0.011, 0))
		}
	}
	for _, expr := range []string{
		"exp(i*arctan(a*x))*x",
		"exp(i*arctan(a*x))",
		"exp(2*i*arctan(a*x))",
		"exp(3*i*arctan(a*x))*x",
		"exp(-i*arctan(a+b*x))",
	} {
		ans, err := IntegrateStringWithParams(expr, "x", []string{"a", "b"})
		if err != nil || ans == "" || strings.Contains(ans, "Non-elementary") {
			t.Errorf("%s: no answer (%q, %v)", expr, ans, err)
			continue
		}
		v, err := verifyByComplexADAtRealAxis(ans, expr, "x", env, xs)
		if err != nil || v.checked < len(xs)/2 || v.worst > 1e-8 {
			t.Errorf("%s: answer %s: real-axis check err=%v checked=%d worst=%.3g", expr, ans, err, v.checked, v.worst)
		}
	}
}

// A non-integer r gives a radical of index > 2, which the builder declines with a typed error
// (the CLAUDE.md §7 guardrail in exp_imaginary_angle.go, Ferratica-epe5x): never a monomial,
// never a certificate. Before the guardrail e^(3/2*i*arctan(a*x))*x^m spent 4 minutes in Trager's
// integral basis of y^4 = w^3 and found nothing.
func TestExpImaginaryArctanNonIntegerMultipleDeclinesJ41ys(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"e^(1/2*i*arctan(a*x))", []string{"a", "e"}},
		{"exp(3/2*i*arctan(x))/x", nil},
		{"e^(3/2*i*arctan(a*x))*x^m", []string{"a", "e", "m"}},
		{"exp(1/4*i*arctan(a+b*x))*x", []string{"a", "b"}},
		{"exp(-5/2*i*arctan(a*x))", []string{"a"}},
		{"exp(2/3*i*arctan(x))", nil},
	} {
		core, err := j41ysCore(t, tc.expr, tc.params)
		if err == nil {
			t.Errorf("%s: core returned method %s (elementary %v, certificate %v), want the typed decline",
				tc.expr, core.Method, core.Result.IsElementary, core.Result.NonElementaryCertificate != nil)
			continue
		}
		if !errors.Is(err, ErrDependentExtension) || !errors.Is(err, errImaginaryArctanRadicalIndex) || !errors.Is(err, errImaginaryAngleAlgebraicExp) {
			t.Errorf("%s: error %v, want errImaginaryArctanRadicalIndex (an ErrDependentExtension)", tc.expr, err)
		}
	}
}

// The core's decline is "not handled", not an error of the request: the post-failure routes that
// skip after an ERROR of the core still answer. RUBI 5.3.6 lines 145 and 219 pass on main through the
// binomial power product route and came back as errors while the decline was an error.
func TestExpImaginaryArctanDeclineIsNotAnErrorJ41ys(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"e^(1/2*i*arctan(a*x))*x^m", []string{"a", "e", "m"}},
		{"exp(1/2*i*arctan(x))", nil},
	} {
		outcome, err := integrateStringOutcome(tc.expr, "x", tc.params, AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Errorf("%s: error %v, want an outcome", tc.expr, err)
			continue
		}
		if outcome.Status != IntegrationStatusSuccess || isNonElementaryOutputString(outcome.Formatted) {
			t.Errorf("%s: status %s %q, want an answer as on main", tc.expr, outcome.Status, outcome.Formatted)
		}
	}
	// The outcome the service substitutes for the decline is a decline, never a verdict.
	o := imaginaryAngleCoreDeclinedOutcome("exp(1/2*i*arctan(x))", "x")
	if o.Status != IntegrationStatusUnsupported || o.Semantics == IntegrationSemanticProvedNonElementary {
		t.Errorf("declined outcome %s / %s, want unsupported and no proof", o.Status, o.Semantics)
	}
}

// Review findings (Ferratica-j41ys): none of these may become a verdict, and an answer that
// ships must be right on the real line.
//   - exp(i*arctan(2*x/(1-x^2))) = sign(1-x^2)*(1+i*x)/(1-i*x): 1+u^2 = ((1+x^2)/(1-x^2))^2 is a square,
//     so the rewrite declines (sqrt(s^2) = |s|); the quotient form had been "proved" non-elementary.
//   - exp(i*arccot(x))*x: arccot enters (9.9) as 2i*arccot(x) = log((x+i)/(x-i)); the core had issued a
//     false Theorem 5.9.1 certificate. exp(2*i*arccot(x)) = (x+i)/(x-i) is rewritten in K.
//   - exp(i*arctan(sinh(x))): u is read with sinh expanded (never the derivative-0 placeholder).
//   - exp(2*i*arctan(sqrt(x))) = (1+i*sqrt(x))/(1-i*sqrt(x)): the exponent adjoins its own angle.
//   - exp(2*i*x)*tan(x): the tangent after the exponential is refused (a decline).
func TestExpImaginaryAngleReviewCasesJ41ys(t *testing.T) {
	var xs []complex128
	for _, x := range []float64{-2.3, -1.7, -0.6, -0.2, 0.3, 0.8, 1.4, 2.6} {
		xs = append(xs, complex(x, 0))
	}
	for _, expr := range []string{
		"exp(i*arctan(2*x/(1-x^2)))",
		"exp(i*arccot(x))*x",
		"exp(2*i*arccot(x))*x",
		"exp(i*arctan(sinh(x)))",
		"exp(2*i*arctan(sqrt(x)))",
		"exp(2*i*x)*tan(x)",
	} {
		core, err := j41ysCore(t, expr, nil)
		if err == nil {
			if core.Result.NonElementaryCertificate != nil {
				t.Errorf("%s: core certificate %+v", expr, core.Result.NonElementaryCertificate)
			}
			for _, e := range core.Extensions {
				if e.Type == "exp" && strings.Contains(e.Operand, "i") {
					t.Errorf("%s: tower %s adjoins exp(%s)", expr, j41ysExtensionTypes(core), e.Operand)
				}
				if e.Type == "algebraic" && strings.TrimSpace(e.Deriv) == "0" {
					t.Errorf("%s: an algebraic generator with derivative 0 (a hyperbolic placeholder was read)", expr)
				}
			}
		}
		outcome, err := integrateStringOutcome(expr, "x", nil, AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Errorf("%s: pipeline error %v", expr, err)
			continue
		}
		if outcome.Status == IntegrationStatusNonElementary || outcome.Semantics == IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: %s / %s: an elementary integrand reported non-elementary", expr, outcome.Status, outcome.Semantics)
		}
		if outcome.Status != IntegrationStatusSuccess {
			continue
		}
		pts := xs
		if strings.Contains(expr, "sqrt") {
			pts = []complex128{0.3, 0.8, 1.4, 2.6}
		}
		v, verr := verifyByComplexADAtRealAxis(outcome.Formatted, expr, "x", nil, pts)
		if verr != nil || v.checked < len(pts)/2 || v.worst > 1e-8 {
			t.Errorf("%s: shipped %s: real-axis err=%v checked=%d worst=%.3g", expr, outcome.Formatted, verr, v.checked, v.worst)
		}
	}
	// exp(2*i*arccot(x)) is the element (x+i)/(x-i) of Q(i)(x)(arccot(x)): no exponential is adjoined.
	core, err := j41ysCore(t, "exp(2*i*arccot(x))*x", nil)
	if err != nil || !core.Result.IsElementary || !core.Verification.Certifies() {
		t.Errorf("exp(2*i*arccot(x))*x: err %v, want a certified elementary core answer", err)
	}
}

// Steps mode turned the false certificate into "proved not elementary"; it must not any more.
func TestExpImaginaryArctanStepsModeClaimsNoProofJ41ys(t *testing.T) {
	for _, expr := range []string{"exp(i*arctan(x))*x", "exp(i*arctan(a*x))", "exp(1/2*i*arctan(x))"} {
		rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if rep.Derivation != nil && rep.Derivation.Verdict == DerivationProvedNotElementary {
			t.Errorf("%s: steps mode claims a proof of non-elementarity for an elementary integrand", expr)
		}
	}
}

// Controls: without a rational multiple of i the exponential is a genuine monomial and the core
// keeps its tower and its certificate. exp(arctan(x)) and exp(2*arctan(a*x)): Dt/t = c*u'/(1+u^2)
// with c/(2i) not rational. exp(i*n*arctan(x)) with a parameter n: r = n/2 is not rational.
// (exp(i*arctan(x)+x) is split upstream into exp(x)*exp(i*arctan(x)); the structure test below
// checks that exp of that sum is a monomial over Q(i)(x)(arctan(x)).)
// ∫exp(2*arctan(a*x)) is a 2F1 with non-real parameters in RUBI 5.3.6 (line 261).
func TestExpRealArctanStaysAMonomialJ41ys(t *testing.T) {
	for _, tc := range []struct {
		expr     string
		params   []string
		wantCert bool
	}{
		{"exp(arctan(x))", nil, true},
		{"exp(2*arctan(a*x))", []string{"a"}, true},
		{"e^(2*arctan(a*x))*x", []string{"a", "e"}, false},
		{"exp(i*n*arctan(x))", []string{"n"}, false},
	} {
		core, err := j41ysCore(t, tc.expr, tc.params)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if got := j41ysExtensionTypes(core); !strings.HasSuffix(got, "exp") || !strings.Contains(got, "arctan") {
			t.Errorf("%s: tower %q, want an arctangent and an exponential monomial", tc.expr, got)
		}
		if tc.wantCert && core.Result.NonElementaryCertificate == nil {
			t.Errorf("%s: the Theorem 5.9.1 certificate was lost (method %s, elementary %v)", tc.expr, core.Method, core.Result.IsElementary)
		}
	}
}

// A tangent over √−1: exp(2*i*x) = (1+i*tan x)/(1-i*tan x) is an element of Q(i)(x)(tan x) and is
// rewritten so (Lemma 9.3.3 case 1d); exp(i*x) has degree 2 over it and the builder declines (a typed
// error, no verdict).
func TestExpImaginaryAngleOverTangentJ41ys(t *testing.T) {
	// exp(2*i*x) over tan(x), and exp(i*x) over tan(x/2) (the half-angle tangent the trigonometric
	// builders use): main adjoined both exponentials as monomials.
	for _, expr := range []string{"tan(x)*exp(2*i*x)", "tan(x/2)*exp(i*x)"} {
		core, err := j41ysCore(t, expr, nil)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if got := j41ysExtensionTypes(core); strings.Contains(got, "exp") {
			t.Errorf("%s: tower %q adjoins an exponential that is rational in the tangent", expr, got)
		}
		if !core.Result.IsElementary || !core.Verification.Certifies() {
			t.Errorf("%s: elementary %v, verification %+v", expr, core.Result.IsElementary, core.Verification)
		}
	}
	for _, expr := range []string{"tan(x)*exp(i*x)", "tan(x)*exp(3*i*x)"} {
		core, err := j41ysCore(t, expr, nil)
		if err == nil {
			if core.Result.NonElementaryCertificate != nil || strings.Contains(j41ysExtensionTypes(core), "exp") {
				t.Errorf("%s: tower %s, certificate %v: exp(odd*i*x) is algebraic over Q(i)(x)(tan x)", expr, j41ysExtensionTypes(core), core.Result.NonElementaryCertificate != nil)
			}
			continue
		}
		if !errors.Is(err, ErrDependentExtension) {
			t.Errorf("%s: error %v, want the typed dependent-extension decline", expr, err)
		}
	}
}

// j41ysField builds the tower of src (e.g. "i*arctan(x)") and returns the builder.
func j41ysField(t *testing.T, src string) (*FieldBuilder, *RationalFunc) {
	t.Helper()
	fb := NewFieldBuilder("x")
	e, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", src, errs)
	}
	r, err := fb.Build(e)
	if err != nil {
		t.Fatalf("build %s: %v", src, err)
	}
	return fb, r
}

// The structure check itself (Theorem 9.3.1 / Corollary 9.3.1(ii) with the Lemma 9.3.3 basis):
// exp(b) for b = r*i*arctan(u) is dependent for every rational r and a monomial otherwise.
func TestExpStructureCheckSeesImaginaryArctangentsJ41ys(t *testing.T) {
	fb, b := j41ysField(t, "i*arctan(x)")
	arctanVar := fb.Field.Extensions[len(fb.Field.Extensions)-1].Var
	for _, tc := range []struct {
		scale     *big.Rat
		imaginary bool
		dependent bool
	}{
		{big.NewRat(1, 1), true, true},
		{big.NewRat(2, 1), true, true},
		{big.NewRat(-3, 1), true, true},
		{big.NewRat(1, 2), true, true},
		{big.NewRat(1, 1), false, false}, // exp(arctan(x))
	} {
		arg := b.Mul(NewRationalConst(tc.scale))
		if !tc.imaginary {
			arg = NewRationalFunc(NewPolyVar(arctanVar), polyOne).Mul(NewRationalConst(tc.scale))
		}
		dep, err := CheckExpDependency(arg, fb.Field)
		if err != nil {
			t.Fatalf("exp(%s): %v", arg, err)
		}
		if (dep != nil) != tc.dependent {
			t.Errorf("exp(%s): dependent %v, want %v", arg, dep != nil, tc.dependent)
		}
		if tc.dependent {
			if err := fb.Field.AddExpExtension(arg, fmt.Sprintf("tj41ys%d", tc.scale.Num().Int64())); !errors.Is(err, ErrDependentExtension) {
				t.Errorf("exp(%s): AddExpExtension error %v, want ErrDependentExtension", arg, err)
			}
		}
	}

	// exp(i*arctan(x) + x): Db = i/(1+x^2) + 1 is not a rational combination of D(2i*arctan(x)), so
	// it is a monomial (exp(x) is transcendental over Q(i)(x)(arctan(x))).
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if dep, err := CheckExpDependency(b.Add(x), fb.Field); err != nil || dep != nil {
		t.Errorf("exp(i*arctan(x)+x): dependency %v (err %v), want a monomial", dep, err)
	}

	// An even multiple is an element of K: exp(2*i*arctan(x)) = (1+i*x)/(1-i*x).
	rewritten, ok, err := fb.tryRewriteExpWithStructure(b.Mul(NewRationalConst(big.NewRat(2, 1))))
	if err != nil || !ok {
		t.Fatalf("exp(2*i*arctan(x)): rewrite ok=%v err=%v", ok, err)
	}
	iRF := imaginaryUnitRF(fb.Field)
	want := rationalOne.Add(iRF.Mul(x)).Div(rationalOne.Sub(iRF.Mul(x)))
	if !IsZeroInField(rewritten.Sub(want).Simplify(), fb.Field) {
		t.Errorf("exp(2*i*arctan(x)) rewritten to %s, want (1+i*x)/(1-i*x)", rewritten)
	}
	// An odd multiple is algebraic of degree 2: no rewrite in K.
	if _, ok, err := fb.tryRewriteExpWithStructure(b); err != nil || ok {
		t.Errorf("exp(i*arctan(x)): rewrite ok=%v err=%v, want none (degree 2 over K)", ok, err)
	}
}

// The (9.9) solve over Q(i) must not depend on how i sits in a denominator: 1/((1-i*x)*(x-i)) is
// i/(1+x^2) = (1/2)*D(2*i*arctan(x)), with the reduced denominator -i*(x^2+1).
func TestExpStructureSolveRationalizesImaginaryDenominatorsJ41ys(t *testing.T) {
	fb, _ := j41ysField(t, "i*arctan(x)")
	terms := expStructureBasis(fb.Field)
	if len(terms) != 1 || !terms[0].imaginaryAngle {
		t.Fatalf("basis %+v, want the arctangent as 2i*arctan(x)", terms)
	}
	iRF := imaginaryUnitRF(fb.Field)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	den := rationalOne.Sub(iRF.Mul(x)).Mul(x.Sub(iRF))
	target := rationalOne.Div(den)
	coeffs, ok, err := solveExpStructureSystem(target, terms, fb.Field)
	if err != nil || !ok {
		t.Fatalf("solve: ok=%v err=%v", ok, err)
	}
	if r, isRat := rationalFuncAsRat(coeffs[0]); !isRat || r.Cmp(big.NewRat(1, 2)) != 0 {
		t.Errorf("coefficient %v, want 1/2", coeffs[0])
	}
}

// The syntactic rewrite reads the coefficient off every spelling and refuses a u that is not
// provably real, where Log w = 2i*arctan(u) is not guaranteed.
func TestReadImaginaryArctanExponentJ41ys(t *testing.T) {
	fb := NewFieldBuilder("x")
	for _, tc := range []struct {
		src  string
		want *big.Rat
	}{
		{"i*arctan(a*x)", big.NewRat(1, 1)},
		{"arctan(a*x)*i", big.NewRat(1, 1)},
		{"2*i*arctan(a+b*x)", big.NewRat(2, 1)},
		{"3/2*i*arctan(x)", big.NewRat(3, 2)},
		{"-i*arctan(x)", big.NewRat(-1, 1)},
		{"i*atan(x)/4", big.NewRat(1, 4)},
		{"i*arctan(sqrt(x))", nil}, // not provably real for real x
		{"i*arctan(i*x)", nil},     // complex argument
		{"arctan(x)", nil},         // no i
		{"i*n*arctan(x)", nil},     // non-numeric coefficient
		{"i*arctan(x)*arctan(x)", nil},
		{"i*arctan(2)", nil}, // a constant
	} {
		e, errs := parser.Parse(tc.src)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", tc.src, errs)
		}
		r, _, ok := fb.readImaginaryArctanExponent(e)
		switch {
		case tc.want == nil && ok:
			t.Errorf("%s: read r = %v, want no match", tc.src, r)
		case tc.want != nil && (!ok || r.Cmp(tc.want) != 0):
			t.Errorf("%s: read r = %v (ok %v), want %v", tc.src, r, ok, tc.want)
		}
	}
}
