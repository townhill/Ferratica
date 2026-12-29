package polynomial

// Tests of the sign-carrier repair (sign_carrier_repair.go, Ferratica-23vv): a REFUTED
// candidate G of the integrand f is replaced by (f/D(G))*G when f^2 = D(G)^2 holds exactly.

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

const signCarrierRecordPrefix = "sign-carrier repaired: eps = f/D(G), eps^2 = 1 exactly (f^2 = D(G)^2)"

// repairCase is a refuted G whose f^2 = D(G)^2.
var signCarrierFamily23vv = []struct{ name, f, g string }{
	{"Pythagorean sqrt over sin", "sqrt(1-sin(x)^2)/sin(x)", "log(sin(x))"},
	{"multiple-angle cos-heavy (trig carrier)", "sqrt(sin(2*x))/sqrt(cos(x)^3*sin(x))", "sqrt(2)*log(sec(x)+tan(x))"},
	{"multiple-angle sin-heavy mirror (trig carrier)", "sqrt(sin(2*x))/sqrt(cos(x)*sin(x)^3)", "(-1)*sqrt(2)*log(csc(x)+cot(x))"},
	{"sqrt(cos^2)", "sqrt(cos(x)^2)", "sin(x)"},
	{"sqrt(sin^2)", "sqrt(sin(x)^2)", "(-1)*cos(x)"},
	{"sqrt(sin^2) over sin", "sqrt(sin(x)^2)/sin(x)", "x"},
	{"sqrt(cos^2) over cos squared", "sqrt(cos(x)^2)/cos(x)^2", "log(sec(x)+tan(x))"},
	{"sqrt(tan^2)", "sqrt(tan(x)^2)", "(-1)*log(cos(x))"},
	{"sqrt(exp(2x))", "sqrt(exp(2*x))", "exp(x)"},
	{"parametric sqrt(a^2 cos^2)", "sqrt(a^2*cos(x)^2)", "a*sin(x)"},
	{"half-integer power", "sin(x)/sqrt(cos(x)^3)", "2/sqrt(cos(x))"},
	// n = 3: the sign carrier of a cube root is a cube root of unity (eps^3 = 1 exactly, f^3 = D(G)^3),
	// and D(G) carries the radical inside a sum, decided with one cube-root generator.
	{"cube root (n = 3)", "(sin(x)^2/cos(x)^14)^(1/3)", "3*(1/11*(tan(x)^(1/3))^11 + 1/5*(tan(x)^(1/3))^5)"},
	{"cube root, constant multiple (n = 3)", "(4*sin(x)^2/cos(x)^14)^(1/3)", "4^(1/3)*3*(1/11*(tan(x)^(1/3))^11 + 1/5*(tan(x)^(1/3))^5)"},
	// D(G) carries a radical inside a sum, so s^2 is decided in the field of G's radicals
	// (signCarrierSSquaredEqualsF): D(log(tan + sqrt(1+tan^2))) = sec^2/sqrt(1+tan^2).
	{"radical inside D(G) (field test)", "sqrt(sin(2*x))/sqrt(cos(x)^3*sin(x))", "sqrt(2)*log(tan(x)+sqrt(1+tan(x)^2))"},
	// The real candidate of the trig-root-rational-tangent route (nested radical sqrt(1+(tan^(1/2))^4) =
	// sqrt(1+tan^2), a perfect square in the half-angle tower: a collapsed atom carried with a formal sign).
	{"nested radical over tan^(1/2)", "sqrt(sin(2*x))/sqrt(cos(x)*sin(x)^3)", "2^(1/2)*1/2*log((1/sqrt(1 + (tan(x)^(1/2))^4) - 1)/(1/sqrt(1 + (tan(x)^(1/2))^4) + 1))"},
	{"radical inside D(G), cos-heavy mirror", "sqrt(sin(2*x))/sqrt(cos(x)*sin(x)^3)", "(-1)*sqrt(2)*log(cot(x)+sqrt(1+cot(x)^2))"},
}

func TestSignCarrierRepairFamily23vv(t *testing.T) {
	for _, tc := range signCarrierFamily23vv {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			// Premise: the candidate really is refuted (at a sample where the sign is wrong).
			if refuted, _ := preExactIndependentRefutation(tc.f, tc.g, "x", nil); !refuted {
				t.Fatalf("premise: G = %s must be refuted for f = %s", tc.g, tc.f)
			}
			repaired, record, ok := signCarrierRepair(tc.f, tc.g, "x", nil)
			if !ok {
				t.Fatalf("f = %s, G = %s: the repair must apply", tc.f, tc.g)
			}
			if record == nil || !record.Valid || record.IsSkipped() || !strings.HasPrefix(record.Details, "sign-carrier repaired: eps = f/D(G), eps^") ||
				!strings.Contains(record.Details, " = 1 exactly (f^") ||
				strings.Contains(record.Details, "skipped:") || strings.HasPrefix(record.Details, "refuted:") {
				t.Errorf("the record: %+v", record)
			}
			if good, why := pin23vvAnswerChecks(tc.f, repaired, "x"); !good {
				t.Errorf("f = %s: the repaired answer %q is not an antiderivative: %s", tc.f, repaired, why)
			}
			if refuted, why := preExactIndependentRefutation(tc.f, repaired, "x", nil); refuted {
				t.Errorf("f = %s: the repaired answer %q is refuted: %s", tc.f, repaired, why)
			}
		})
	}
}

// The first example of the derivation is shipped in exactly the form the lemma gives.
func TestSignCarrierRepairExampleForm23vv(t *testing.T) {
	repaired, _, ok := signCarrierRepair("sqrt(1-sin(x)^2)/sin(x)", "log(sin(x))", "x", nil)
	if !ok {
		t.Fatalf("the repair must apply")
	}
	if got, want := strings.Join(strings.Fields(repaired), ""), "(sqrt(1-sin(x)^2)/cos(x))*(log(sin(x)))"; got != want {
		t.Errorf("repaired = %q, want %q", got, want)
	}
}

// A candidate whose derivative does not have the integrand's square is NOT repaired.
func TestSignCarrierRepairDeclinesWhenSquaresDiffer23vv(t *testing.T) {
	for _, tc := range []struct{ name, f, g string }{
		{"wrong factor", "1/x", "2*log(x)"},
		{"wrong constant", "sqrt(1-sin(x)^2)/sin(x)", "2*log(sin(x))"},
		{"shifted argument", "sqrt(1-sin(x)^2)/sin(x)", "log(sin(2*x))"},
		{"unrelated", "sqrt(sin(2*x))/sqrt(cos(x)^3*sin(x))", "sqrt(2)*tan(x)"},
		{"derivative is f up to a non-sign factor", "sqrt(cos(x)^2)", "2*sin(x)"},
		{"the integrand is zero", "0*sqrt(cos(x)^2)", "0*x"},
	} {
		if repaired, _, ok := signCarrierRepair(tc.f, tc.g, "x", nil); ok {
			t.Errorf("%s: f = %s, G = %s must not be repaired, got %q", tc.name, tc.f, tc.g, repaired)
		}
	}
}

// Hyperbolic calls are excluded (Ferratica-cllv): the same shapes with sinh/cosh/tanh in f or G
// must not be repaired, whatever the squares do.
func TestSignCarrierRepairExcludesHyperbolics23vv(t *testing.T) {
	for _, tc := range []struct{ f, g string }{
		{"sqrt(cosh(x)^2)", "sinh(x)"},
		{"sqrt(sinh(x)^2)", "cosh(x)"},
		{"sqrt(1-tanh(x)^2)/tanh(x)", "log(sinh(x))"},
		{"sqrt(cos(x)^2)", "sin(x)+0*sinh(x)"},
		{"sqrt(cos(x)^2)+0*cosh(x)", "sin(x)"},
		{"sqrt(sech(x)^2)", "2*atan(tanh(x/2))"},
	} {
		if repaired, _, ok := signCarrierRepair(tc.f, tc.g, "x", nil); ok {
			t.Errorf("f = %s, G = %s: a hyperbolic call must block the repair, got %q", tc.f, tc.g, repaired)
		}
	}
}

// A radical the builder COLLAPSES (sqrt of a perfect square of the tower, sqrt(sin(x)^2) -> sin(x)) loses
// its sign. The field test carries such an atom as Z*c with a formal sign Z and demands the identity for
// BOTH signs: with f^2 equal to the Z = +1 derivative squared only, the pair must NOT verify, because the
// true D(G) = eps*cos/(1+eps*sin) has a different square wherever eps = -1.
func TestSignCarrierRepairChecksEverySignPattern23vv(t *testing.T) {
	const f, g = "cos(x)/(1+sin(x))", "log(1+sqrt(sin(x)^2))"
	if repaired, _, ok := signCarrierRepair(f, g, "x", nil); ok {
		t.Errorf("f = %s, G = %s: only the Z = +1 pattern holds, the repair must be refused, got %q", f, g, repaired)
	}
	collapsed, ok := signCarrierAnalyzeAtoms(mustParse23vv(t, "1/(1+sqrt(sin(x)^2))"), "x", nil)
	if !ok || len(collapsed) != 1 {
		t.Errorf("sqrt(sin(x)^2) must be reported as a collapsed atom, got %v ok=%v", collapsed, ok)
	}
	collapsed, ok = signCarrierAnalyzeAtoms(mustParse23vv(t, "1/(1+sqrt(1+x^2))+sqrt(2)+sqrt(4)"), "x", nil)
	if !ok || len(collapsed) != 0 {
		t.Errorf("a genuine radical, a non-square constant and a numeric perfect square are not collapsed, got %v ok=%v", collapsed, ok)
	}
	// A shortfall of generators (a radical re-expressed through earlier ones) is refused outright.
	if _, ok := signCarrierAnalyzeAtoms(mustParse23vv(t, "sqrt(x)+sqrt(x+1)+sqrt(x^2+x)"), "x", nil); ok {
		t.Errorf("sqrt(x^2+x) next to sqrt(x), sqrt(x+1) is a sign-blind merge and must be refused")
	}
}

// Anything the exact test cannot decide is "no repair": radicals inside sums, unparseable answers,
// more than two parameters, special functions.
func TestSignCarrierRepairInconclusiveMeansNoRepair23vv(t *testing.T) {
	for _, tc := range []struct{ name, f, g string }{
		{"radical inside a sum", "(cos(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))", "sqrt(2)*log(sec(x)+tan(x))"},
		{"root-sum answer", "1/(x^3+x+1)", "Σ_{z: z^3 + 1 = 0} z*log(x - z)"},
		{"no-answer text", "sqrt(cos(x)^2)", "Non-elementary integral"},
		{"special function", "sqrt(cos(x)^2)", "erf(x)"},
		{"variable exponent", "x^x", "x^x"},
		{"three parameters", "sqrt((a*b*c)^2*cos(x)^2)", "a*b*c*sin(x)"},
	} {
		if repaired, _, ok := signCarrierRepair(tc.f, tc.g, "x", nil); ok {
			t.Errorf("%s: must not be repaired, got %q", tc.name, repaired)
		}
	}
}

// The derivative the repair computes is the real derivative: G differentiates to s under principal-branch
// complex AD, for every function it supports.
func TestSignCarrierDerivativeIsExact23vv(t *testing.T) {
	for _, g := range []string{
		"x^3/3", "sqrt(x^2+1)", "log(x^2+1)", "exp(2*x)", "sin(3*x)", "cos(x)^2", "tan(x)", "cot(x)", "sec(x)", "csc(x)",
		"arctan(x)", "arcsin(x/2)", "arccos(x/3)", "x*log(x)", "sqrt(x)*sqrt(x+1)", "log(sec(x)+tan(x))", "x^(3/2)", "(x+1)/(x^2+2)",
		"sqrt(2)*arctan(sqrt(2)*x)", "a*sin(a*x)",
	} {
		gAST, errs := parser.Parse(g)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", g, errs)
		}
		s, ok := signCarrierDerivative(gAST, "x")
		if !ok {
			t.Errorf("%s: the derivative must be computable", g)
			continue
		}
		if good, why := pin23vvAnswerChecks(formatExpr(s), g, "x"); !good {
			t.Errorf("D(%s) = %s is wrong: %s", g, formatExpr(s), why)
		}
	}
	for _, g := range []string{"x^x", "sinh(x)", "erf(x)", "abs(x)", "x^a"} {
		gAST, _ := parser.Parse(g)
		if _, ok := signCarrierDerivative(gAST, "x"); ok {
			t.Errorf("%s: outside the supported set, must decline", g)
		}
	}
}

// signCarrierSquare really squares: its value at complex points equals the square of e, and it is
// radical-free exactly when no radical sits inside a sum or a function argument.
func TestSignCarrierSquare23vv(t *testing.T) {
	for _, src := range []string{
		"sqrt(1-x^2)/x", "sqrt(x)*sqrt(x+1)/(x+2)", "-sqrt(x^2+1)", "x^(3/2)", "(x+1)^(-1/2)*x", "sqrt(2)*sqrt(x)/x^(5/2)", "(x+1)/sqrt(x^2+3)",
	} {
		e, _ := parser.Parse(src)
		sq, ok := signCarrierSquare(e)
		if !ok || !signCarrierRadicalFree(sq) {
			t.Errorf("%s: its square must be computable and radical-free, got ok=%v %s", src, ok, formatExpr(sq))
			continue
		}
		// The square's VALUE equals e*e at complex points (principal branches).
		prod := ast.NewMul(cloneExprAST(e), cloneExprAST(e))
		for _, x := range []complex128{0.7 + 0.2i, -2.3 + 0.4i, 1.9 - 0.3i, 5.1 + 0.1i} {
			a, err1 := cdEval(sq, "x", map[string]complex128{"x": x})
			b, err2 := cdEval(prod, "x", map[string]complex128{"x": x})
			if err1 != nil || err2 != nil {
				continue
			}
			if d := a.v - b.v; real(d)*real(d)+imag(d)*imag(d) > 1e-18*(1+real(b.v)*real(b.v)+imag(b.v)*imag(b.v)) {
				t.Errorf("%s: square %s differs from e*e at x = %v: %v vs %v", src, formatExpr(sq), x, a.v, b.v)
			}
		}
	}
	for _, src := range []string{"sqrt(x)+1", "sin(sqrt(x))", "(1+sqrt(x))/x", "cbrt(x)", "x^(1/3)"} {
		e, _ := parser.Parse(src)
		if sq, ok := signCarrierSquare(e); ok && !signCarrierRadicalFree(sq) {
			t.Errorf("%s: a square that still carries a radical must be reported as not ok", src)
		} else if ok {
			t.Errorf("%s: a radical inside a sum / argument must decline, got %s", src, formatExpr(sq))
		}
	}
}

// The common atoms of f and D(G) cancel; the result is the same function.
func TestSignCarrierQuotientCancelsCommonAtoms23vv(t *testing.T) {
	f, _ := parser.Parse("sqrt(1-sin(x)^2)/sin(x)")
	s, _ := parser.Parse("cos(x)/sin(x)")
	q := signCarrierQuotient(f, s)
	if got, want := strings.Join(strings.Fields(formatExpr(q)), ""), "sqrt(1-sin(x)^2)/cos(x)"; got != want {
		t.Errorf("quotient = %q, want %q", got, want)
	}
	// A leading sign and a numeric factor survive.
	f2, _ := parser.Parse("-3*cos(x)/sin(x)")
	s2, _ := parser.Parse("cos(x)")
	q2 := signCarrierQuotient(f2, s2)
	for _, x := range []complex128{0.6 + 0.2i, 1.7 - 0.1i} {
		a, _ := cdEval(q2, "x", map[string]complex128{"x": x})
		b, _ := cdEval(f2, "x", map[string]complex128{"x": x})
		c, _ := cdEval(s2, "x", map[string]complex128{"x": x})
		if d := a.v - b.v/c.v; real(d)*real(d)+imag(d)*imag(d) > 1e-18 {
			t.Errorf("quotient value %v != f/s %v", a.v, b.v/c.v)
		}
	}
}

// End to end through the public entry point: the candidate walk refutes the pre-exact candidate of the
// Pythagorean integrand, and the repair ships (f/D(G))*G instead of "Non-elementary integral".
func TestSignCarrierRepairEndToEnd23vv(t *testing.T) {
	for _, expr := range []string{"sqrt(1-sin(x)^2)/sin(x)", "sin(x)/sqrt(cos(x)^3)", "sqrt(cos(x)^2)"} {
		o, err := IntegrateExpr(expr, "x", nil)
		if err != nil || o == nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if o.Status != IntegrationStatusSuccess || strings.Contains(o.Formatted, "Non-elementary") {
			t.Errorf("%s: status %v %q (engine %s)", expr, o.Status, o.Formatted, engineOf23vv(o))
			continue
		}
		if good, why := pin23vvAnswerChecks(expr, o.Formatted, "x"); !good {
			t.Errorf("%s: shipped %q does not check out: %s", expr, o.Formatted, why)
		}
	}
	// asin(log(x)) once had a refuted candidate that cannot be repaired. It has no elementary antiderivative:
	// with u = log(x) by parts leaves exp(u)/sqrt(1-u^2). The core now proves that (Ferratica-zm7jq).
	o, _ := IntegrateExpr("asin(log(x))", "x", nil)
	if o == nil || classifyIntegrationOutcomeSemantics(o) != IntegrationSemanticProvedNonElementary {
		t.Errorf("asin(log(x)) must be proved non-elementary, got %+v", o)
	}
}

// The final-answer veto tries the repair before withholding.
func TestSignCarrierRepairAtTheFinalVeto23vv(t *testing.T) {
	const f, g = "sqrt(cos(x)^2)", "sin(x)"
	in := &IntegrationOutcome{Expr: f, Variable: "x", Formatted: g, Status: IntegrationStatusSuccess,
		Certificate: &IntegrationCertificate{Engine: "exact-core", Method: "primitive", Verified: true}}
	out := vetoRefutedFinalOutcome(f, "x", nil, in)
	if out == nil || out.Status != IntegrationStatusSuccess || out.Certificate == nil || out.Certificate.Method != "sign-carrier-repair" {
		t.Fatalf("the veto must repair a repairable refuted answer, got %+v", out)
	}
	if v := out.Certificate.Verification; v == nil || !v.Valid || !strings.HasPrefix(v.Details, signCarrierRecordPrefix) {
		t.Errorf("the repair record: %+v", v)
	}
	if good, why := pin23vvAnswerChecks(f, out.Formatted, "x"); !good {
		t.Errorf("repaired %q: %s", out.Formatted, why)
	}
	// ... and withholds the unrepairable.
	bad := &IntegrationOutcome{Expr: "asin(log(x))", Variable: "x", Formatted: "x*arcsin(log(x)) - arcsin(log(x))", Status: IntegrationStatusSuccess,
		Certificate: &IntegrationCertificate{Engine: "exact-core", Method: "primitive", Verified: true}}
	if out := vetoRefutedFinalOutcome("asin(log(x))", "x", nil, bad); out.Status == IntegrationStatusSuccess || out.Certificate.Engine != "refutation-veto" {
		t.Errorf("an unrepairable refuted answer must be withheld, got %+v", out)
	}
	// A correct answer is untouched (the repair runs only on a refuted one).
	good := &IntegrationOutcome{Expr: "cos(x)", Variable: "x", Formatted: "sin(x)", Status: IntegrationStatusSuccess,
		Certificate: &IntegrationCertificate{Engine: "exact-core", Method: "primitive", Verified: true}}
	if out := vetoRefutedFinalOutcome("cos(x)", "x", nil, good); out != good {
		t.Errorf("a correct answer must be returned unchanged")
	}
}

// The stage consumes candidates the gates recorded as refuted, for the same integrand only.
func TestSignCarrierRepairStage23vv(t *testing.T) {
	const f = "sqrt(1-sin(x)^2)/sin(x)"
	opts := &IntegrateOptions{}
	work := opts.routeWorkContext()
	if _, ok := trySignCarrierRepairStage(f, "x", opts); ok {
		t.Fatalf("with nothing recorded the stage must not fire")
	}
	work.recordRefutation("some other integrand", "log(sin(x))", "w")
	if _, ok := trySignCarrierRepairStage(f, "x", opts); ok {
		t.Fatalf("a refutation of another integrand must not be used")
	}
	work.recordRefutation(f, "2*log(sin(x))", "w") // f^2 != D(G)^2: not repairable
	if _, ok := trySignCarrierRepairStage(f, "x", opts); ok {
		t.Fatalf("an unrepairable candidate must not fire the stage")
	}
	work.recordRefutation(f, "log(sin(x))", "w")
	o, ok := trySignCarrierRepairStage(f, "x", opts)
	if !ok || o == nil || o.Certificate == nil || o.Certificate.Method != "sign-carrier-repair" || o.Status != IntegrationStatusSuccess {
		t.Fatalf("the repairable recorded candidate must fire the stage: %+v", o)
	}
}

// The chain-rule derivative is huge; the repair uses the CAS's simplified derivative for eps when the ring
// identity s' = s (signs included, power 1) holds, and keeps the long form otherwise.
func TestSignCarrierRepairUsesCompactDerivative23vv(t *testing.T) {
	const f = "cos(x)^3*(1+tan(x))/(sin(2*x)^(5/2)*(2+tan(x)))"
	const g = "(1/4)*2^(1/2)*(((-1)/4*(tan(x)^(1/2))^2 - 1/6)/(tan(x)^(1/2))^3 + ((-1)/4)/sqrt(2)*arctan(tan(x)^(1/2)/sqrt(2)))"
	repaired, _, ok := signCarrierRepair(f, g, "x", nil)
	if !ok {
		t.Fatalf("the repair must apply")
	}
	gAST := mustParse23vv(t, g)
	long, _ := signCarrierDerivative(gAST, "x")
	if len(repaired) > len(g)+500 || len(repaired) > len(formatExpr(long)) {
		t.Errorf("the repaired answer should use the compact derivative, got %d characters: %s", len(repaired), repaired)
	}
	if good, why := pin23vvAnswerChecks(f, repaired, "x"); !good {
		t.Errorf("repaired answer %q: %s", repaired, why)
	}
	// The ring identity with the sign: s' = -s must be REFUSED at power 1 (but accepted at power 2).
	s := mustParse23vv(t, "sqrt(2)*sec(x)")
	neg := mustParse23vv(t, "(-1)*sqrt(2)*sec(x)")
	if signCarrierRingIdentity(s, 1, neg, "x", nil) {
		t.Errorf("s = -s must not hold as a ring identity")
	}
	if !signCarrierRingIdentity(s, 2, mustParse23vv(t, "2/cos(x)^2"), "x", nil) {
		t.Errorf("(sqrt(2) sec(x))^2 = 2/cos(x)^2 must hold")
	}
}

// n = 4 over exponentials: the hyperexponential-risch answer for cos(3/2*x)/(3^(3*x))^(1/4) is exact only
// while |Im(3x*log 3)| < pi (the fourth root of 3^(3x) carries a fourth root of unity). The builder adjoins
// exp(3x*L) and exp(-3/4*x*L) as dependent generators only when the finer one is built first, so the
// equality test tries both build orders.
func TestSignCarrierRepairFourthRootOverExponentials23vv(t *testing.T) {
	const f = "cos(3/2*x)/(3^(3*x))^(1/4)"
	const g = "((4*(sin((3/2)*x)/(1 + cos((3/2)*x)))^2 - 4)*log(3) + (16*sin((3/2)*x))/(1 + cos((3/2)*x)))/(((3*(sin((3/2)*x)/(1 + cos((3/2)*x)))^2 + 3)*log(3)^2 + 12*(sin((3/2)*x)/(1 + cos((3/2)*x)))^2 + 12)*exp((3/4)*x*log(3)))"
	if refuted, _ := preExactIndependentRefutation(f, g, "x", nil); !refuted {
		t.Fatalf("premise: the candidate is refuted off the strip")
	}
	repaired, record, ok := signCarrierRepair(f, g, "x", nil)
	if !ok {
		t.Fatalf("the n = 4 repair must apply")
	}
	if record == nil || !strings.HasPrefix(record.Details, "sign-carrier repaired: eps = f/D(G), eps^4 = 1 exactly (f^4 = D(G)^4)") {
		t.Errorf("the record: %+v", record)
	}
	far := []complex128{0.3 + 4i, -0.7 + 6i, 1.2 - 4.5i, 0.2 + 1.5i}
	if v, err := verifyByComplexADAt(repaired, f, "x", nil, far); err != nil || v.checked < 3 || v.worst > 1e-5 {
		t.Errorf("the repaired answer is not an antiderivative off the strip: %+v %v", v, err)
	}
	if good, why := pin23vvAnswerChecks(f, repaired, "x"); !good {
		t.Errorf("repaired answer %q: %s", repaired, why)
	}
}

// The builder is branch-blind for log and the inverse circular functions (it reads log(exp(a*x)) as a*x,
// may split log(u*v) and log(u^k), and collapse arcsin(sin(x))), so an identity "proved" with those calls
// built as functions would not be about the functions. They are abstracted to opaque symbols keyed by
// their canonical text first: an identity in independent indeterminates is sound.
func TestSignCarrierEqualityAbstractsBranchBlindCalls23vv(t *testing.T) {
	eq := func(a, b string) bool {
		return signCarrierSquaresEqual(mustParse23vv(t, a), mustParse23vv(t, b), "x", nil)
	}
	for _, tc := range []struct{ a, b string }{
		{"log(exp(2*x))^2", "4*x^2"},        // the jump 2*pi*i*K is lost by a*x
		{"log(x^2)^2", "4*log(x)^2"},        // log(u^k) is not k*log(u) off the real axis
		{"log(x*y)^2", "(log(x)+log(y))^2"}, // log(u*v) is not log(u)+log(v) in general
		{"arcsin(sin(x))^2", "x^2"},         // arcsin(sin(x)) = x only on |Re x| <= pi/2
		{"arctan(tan(x))^2", "x^2"},
		{"arccos(cos(x))^2", "x^2"},
	} {
		if eq(tc.a, tc.b) {
			t.Errorf("%s == %s must NOT be accepted (branch-blind builder identity)", tc.a, tc.b)
		}
	}
	// Identities that hold for the indeterminate hold for the function: same call, same text.
	for _, tc := range []struct{ a, b string }{
		{"log(x)^2*sin(x)^2", "log(x)^2*(1-cos(x)^2)"},
		{"arcsin(x/a)^2/(a^2-x^2)", "arcsin(x/a)^2*(1/a^2)/(1-(x/a)^2)"},
		{"exp(log(x))^2", "x^2"}, // exp(Log u) = u exactly
		{"(log(x)+1)^2", "log(x)^2+2*log(x)+1"},
	} {
		if !eq(tc.a, tc.b) {
			t.Errorf("%s == %s holds for every value of the opaque symbols and must be accepted", tc.a, tc.b)
		}
	}
	// End to end: log(exp(2x)) against 2x is not a sign: the candidate 2*x*log(exp(2*x))... has f^2 = s^2 only
	// in the builder's reading, and the repair must refuse it.
	if repaired, _, ok := signCarrierRepair("log(exp(2*x))", "2*x^2", "x", nil); ok {
		t.Errorf("log(exp(2x)) <- 2x^2 must not be repaired (eps = log(exp(2x))/(2x) is not constant), got %q", repaired)
	}
	if repaired, _, ok := signCarrierRepair("log(x^2)", "2*x*log(x)-2*x", "x", nil); ok {
		t.Errorf("log(x^2) <- 2x log x - 2x must not be repaired, got %q", repaired)
	}
}

// The in-place repair of the Chebyshev route's refuted answer for (x*(1-x^2))^(1/3) (the pin in
// algebraic_power_pullback_regression_test.go) is itself checked independently: principal-branch complex
// AD at every sample, never the route's own verdict.
func TestChebyshevCubeRootRepairIsIndependentlyCorrect23vv(t *testing.T) {
	for _, expr := range []string{"(x*(1-x^2))^(1/3)", "(x*(2-x^2))^(1/3)", "(x^2*(1-x))^(1/3)"} {
		got, err := IntegrateString(expr, "x")
		if err != nil || IsNoElementaryAnswerOutput(got) {
			t.Logf("%s -> %q (%v): declined, which is allowed", expr, got, err)
			continue
		}
		if good, why := pin23vvAnswerChecks(expr, got, "x"); !good {
			t.Errorf("%s: answer does not check out: %s", expr, why)
		}
		if refuted, d := preExactIndependentRefutationLimits(expr, got, "x", nil, preExactVetoLimits); refuted {
			t.Errorf("%s: shipped a refuted answer: %s", expr, d)
		}
	}
}
