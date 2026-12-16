package polynomial

import (
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// Ferratica-mrc5h: RUBI 5.3.4 rows 379 and 384 ran for over 30 minutes. The builder writes
// e^(r*i*arctan(a*x)) through sqrt(1+a^2*x^2), the denominator carries sqrt(c+a^2*c*x^2), and the two
// radicals differ by the constant sqrt(c) that no field of the request holds; the post-failure inverse-trig
// route then sent a theta image with a high power of cos(theta) to a full pipeline run that has no deadline.
//
// Two changes: that route declines such an image by shape (imageMaxTrigPower), after which the arctan-atanh
// rewrite answers the two rows in seconds; and the route of integrate_proportional_radical_unit.go, after the
// power-unit transport in the post-failure chain, writes one radical through the other up to a locally constant unit for the
// integrands no other route answers.
//
// Every end-to-end row runs in a child process with a hang bound scaled by the gate's load. The answers are
// checked by complex AD against the ORIGINAL integrand at points off the real axis and off every cut.

type pruRow struct {
	integrand string
	params    []string
	slow      bool // opt-in: BL_SLOW_TESTS=1
	// elementary: the answer must carry no special function.
	elementary bool
	// byRoute: the answer must come from this route (nothing answered these rows before it existed). The
	// other rows are answered by routes above it in the chain; they pin that the family is answered.
	byRoute bool
}

const (
	// Last-resort hang bounds, not speed assertions (the reported rows take 20-45 s alone).
	pruBound     = 120 * time.Second
	pruSlowBound = 600 * time.Second
)

// |Im(a*x)| stays far below 1 for a = 7/10, b = 7/10: off the cuts of arctan and of sqrt(1+(a*x)^2).
var pruPoints = []complex128{0.45 + 0.12i, 1.7 - 0.3i, -0.9 + 0.2i, -2.3 - 0.25i}

var pruBindings = map[string]complex128{"a": 0.7, "b": 0.7, "c": 1.3, "d": 1.3}

// These must be answered: exponents r in {1, 3, 5, -1, -3, -5}, odd k from 1 to 27, renamed
// parameters, numeric radicands, and the algebraic integrand with no arctan at all.
var pruAnsweredRows = []pruRow{
	// The two reported rows, exactly as RUBI 5.3.4 lines 379 and 384 spell them.
	{integrand: "e^(5*i*arctan(a*x))*x^2/(c+a^2*c*x^2)^(27/2)", params: []string{"a", "c", "e"}, slow: true},
	{integrand: "x^2/(e^(5*i*arctan(a*x))*(c+a^2*c*x^2)^(27/2))", params: []string{"a", "c", "e"}, slow: true},
	{integrand: "e^(i*arctan(a*x))/sqrt(c+a^2*c*x^2)", params: []string{"a", "c", "e"}},
	{integrand: "e^(3*i*arctan(a*x))/sqrt(c+a^2*c*x^2)", params: []string{"a", "c", "e"}},
	{integrand: "1/(e^(i*arctan(a*x))*(c+a^2*c*x^2)^(3/2))", params: []string{"a", "c", "e"}},
	{integrand: "1/(e^(3*i*arctan(a*x))*(c+a^2*c*x^2)^(5/2))", params: []string{"a", "c", "e"}},
	{integrand: "e^(5*i*arctan(a*x))*x/(c+a^2*c*x^2)^(7/2)", params: []string{"a", "c", "e"}},
	{integrand: "e^(-5*i*arctan(a*x))*x^3/(c+a^2*c*x^2)^(9/2)", params: []string{"a", "c", "e"}, slow: true},
	{integrand: "e^(i*arctan(b*x))*x^2/(d+b^2*d*x^2)^(3/2)", params: []string{"b", "d", "e"}},
	{integrand: "e^(3*i*arctan(x))/sqrt(2+2*x^2)"},
	{integrand: "x^2*(1+i*a*x)/(sqrt(1+a^2*x^2)*(c+a^2*c*x^2)^(5/2))", params: []string{"a", "c"}},
	// A logarithm beside two proportional radicals: undecided before the route existed.
	{integrand: "log(x)*sqrt(1+a^2*x^2)/(c+a^2*c*x^2)^(3/2)", params: []string{"a", "c"}, byRoute: true},
	{integrand: "log(x)*(1+a^2*x^2)^(3/2)/(c+a^2*c*x^2)^(5/2)", params: []string{"a", "c"}, byRoute: true},
	{integrand: "log(x)*sqrt(1+x^2)/(2+2*x^2)^(3/2)", byRoute: true},
	{integrand: "log(1+x)*sqrt(1+a*x)/(c+a*c*x)^(3/2)", params: []string{"a", "c"}, byRoute: true},
	{integrand: "log(x)/((1+a*x)^(1/3)*(c+a*c*x)^(2/3))", params: []string{"a", "c"}, byRoute: true},
	// kappa*D(log(x)^2*log(1+x)) with kappa = ((1+a*x)/(c+a*c*x))^(1/3) written in two ways: elementary only
	// because the fractional parts 1/3 and 2/3 share one unit.
	{integrand: "(1+a*x)^(1/3)/(c+a*c*x)^(1/3)*log(x)^2/(1+x)+(c+a*c*x)^(2/3)/(c*(1+a*x)^(2/3))*log(1+x)*(2*log(x)/x)",
		params: []string{"a", "c"}, byRoute: true, elementary: true},
}

// The engine answered these before the route existed and must answer them by the same route as before:
// the route runs only after a failure.
var pruUntouchedRows = []struct{ integrand, method string }{
	{"sqrt(1+x^2)/sqrt(2+2*x^2)", pruMethod},
	{"x^2*sqrt(2+2*x^2)/(1+x^2)^(3/2)", pruMethod},
	{"x/((1+x^2)^(1/3)*(3+3*x^2)^(2/3))", pruMethod},
	// RUBI 5.3.4 rows 314 and 316: the inner request of the constant-base rewrite must not answer them.
	{"1/(e^(i*arctan(a*x))*sqrt(c+a^2*c*x^2))", pruMethod},
	{"1/(e^(3*i*arctan(a*x))*sqrt(c+a^2*c*x^2))", pruMethod},
	// An elementary integral whose answer an outer route replaced by a sum of Ei terms, with the images it handed
	// to this route as inner requests.
	{"sqrt(1+a^2*x^2)*arctan(a*x)*exp(x)/sqrt(c+a^2*c*x^2)+a*exp(x)/(sqrt(1+a^2*x^2)*sqrt(c+a^2*c*x^2))", pruMethod},
}

func pruKey(integrand string) string { return blPolySubprocKey("mrc5h", integrand) }

func init() {
	for _, row := range pruAnsweredRows {
		BLRegisterSubprocCase(pruKey(row.integrand), func(t *testing.T) { checkPRUAnsweredRow(t, row) })
	}
	for _, row := range pruUntouchedRows {
		BLRegisterSubprocCase(pruKey(row.integrand), func(t *testing.T) { checkPRUUntouchedRow(t, row.integrand, row.method) })
	}
	BLRegisterSubprocCase(pruKey("declines"), checkPRUDeclines)
}

func pruIntegrate(t *testing.T, integrand string, params []string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || out == nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	return out
}

func pruMethodOf(out *IntegrationOutcome) string {
	if out == nil || out.Certificate == nil {
		return ""
	}
	return out.Certificate.Method
}

func checkPRUAnsweredRow(t *testing.T, row pruRow) {
	t.Helper()
	start := time.Now()
	out := pruIntegrate(t, row.integrand, row.params)
	t.Logf("%s: status %v, method %s, %.1f s", row.integrand, out.Status, pruMethodOf(out), time.Since(start).Seconds())
	if out.Status != IntegrationStatusSuccess || IsNoElementaryAnswerOutput(out.Formatted) {
		t.Fatalf("%s: no answer: status %v, %q", row.integrand, out.Status, out.Formatted)
	}
	if row.byRoute && pruMethodOf(out) != pruMethod {
		t.Errorf("%s: answered by %q, want the route %q", row.integrand, pruMethodOf(out), pruMethod)
	}
	if row.elementary && containsNamedSpecialFunction(out.Formatted) {
		t.Errorf("%s: a special function in the answer of an elementary integral: %q", row.integrand, out.Formatted)
	}
	if strings.Contains(out.Formatted, pruPrefix) {
		t.Errorf("%s: the unit symbol was not written back: %q", row.integrand, out.Formatted)
	}
	verdict, err := verifyByComplexADAt(out.Formatted, row.integrand, "x", pruBindings, pruPoints)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	if verdict.checked != len(pruPoints) || verdict.worst > 1e-6 {
		t.Errorf("%s: the answer %q does not differentiate back: %+v", row.integrand, out.Formatted, verdict)
	}
}

func checkPRUUntouchedRow(t *testing.T, integrand, forbidden string) {
	t.Helper()
	out := pruIntegrate(t, integrand, nil)
	if out.Status != IntegrationStatusSuccess || IsNoElementaryAnswerOutput(out.Formatted) {
		t.Fatalf("%s lost its answer: status %v, %q", integrand, out.Status, out.Formatted)
	}
	if pruMethodOf(out) == forbidden {
		t.Errorf("%s: answered by the post-failure route %q; the earlier route must keep it", integrand, forbidden)
	}
	if containsNamedSpecialFunction(out.Formatted) {
		t.Errorf("%s: a special function replaced the elementary answer: %q", integrand, out.Formatted)
	}
	verdict, err := verifyByComplexADAt(out.Formatted, integrand, "x", pruBindings, pruPoints)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if verdict.checked != len(pruPoints) || verdict.worst > 1e-6 {
		t.Errorf("%s: the answer %q does not differentiate back: %+v", integrand, out.Formatted, verdict)
	}
}

// Radicands that are NOT proportional over the constants: the route must not answer, and a decline must
// not turn into a verdict.
func checkPRUDeclines(t *testing.T) {
	t.Helper()
	for _, integrand := range []string{"e^(i*arctan(a*x))/sqrt(c+b^2*c*x^2)", "log(x)*sqrt(1+a^2*x^2)/sqrt(c+b^2*c*x^2)"} {
		out := pruIntegrate(t, integrand, []string{"a", "b", "c", "e"})
		if pruMethodOf(out) == pruMethod {
			t.Errorf("%s: answered by %q although 1+a^2*x^2 and c+b^2*c*x^2 are not proportional", integrand, pruMethod)
		}
		if outcomeProvesNonElementary(out) {
			t.Errorf("%s: a decline became a non-elementary verdict: %q", integrand, out.Formatted)
		}
	}
}

func TestProportionalRadicalUnitRowsMrc5h(t *testing.T) {
	for _, row := range pruAnsweredRows {
		t.Run(row.integrand, func(t *testing.T) {
			bound := pruBound
			if row.slow {
				if os.Getenv("BL_SLOW_TESTS") != "1" {
					t.Skip("set BL_SLOW_TESTS=1: this row takes 10-45 s")
				}
				bound = pruSlowBound
			}
			BLRunBounded(t, pruKey(row.integrand), loadbudget.Scale(bound))
		})
	}
}

func TestProportionalRadicalUnitLeavesAnsweredRowsMrc5h(t *testing.T) {
	for _, row := range pruUntouchedRows {
		t.Run(row.integrand, func(t *testing.T) {
			BLRunBounded(t, pruKey(row.integrand), loadbudget.Scale(pruBound))
		})
	}
}

func TestProportionalRadicalUnitDeclinesMrc5h(t *testing.T) {
	BLRunBounded(t, pruKey("declines"), loadbudget.Scale(pruBound))
}

func pruParse(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(text)
	if len(errs) > 0 || e == nil {
		t.Fatalf("%q does not parse: %v", text, errs)
	}
	return e
}

// The reader alone: which radicands share a carrier, and which shapes it refuses.
func TestProportionalRadicalUnitReaderMrc5h(t *testing.T) {
	cases := []struct {
		text   string
		params []string
		units  int // -1: the reader declines
	}{
		{"sqrt(1+a^2*x^2)/(c+a^2*c*x^2)^(27/2)", []string{"a", "c"}, 1},
		{"sqrt(1+x^2)/sqrt(2+2*x^2)", nil, 1},
		{"x/((1+x^2)^(1/3)*(3+3*x^2)^(2/3))", nil, 1},
		{"sqrt(1+x^2)*sqrt(2+2*x^2)*sqrt(5+5*x^2)", nil, 2},
		// Two fractional parts of one member: one unit and its square.
		{"(3+3*x)^(1/3)/(1+x)^(1/3)+(3+3*x)^(2/3)/(1+x)^(2/3)", nil, 1},
		// One radicand only, in two powers: nothing to relate.
		{"sqrt(1+x^2)/(1+x^2)^(3/2)", nil, -1},
		// The ratio depends on x.
		{"sqrt(1+x^2)/sqrt(2+3*x^2)", nil, -1},
		{"sqrt(1+a^2*x^2)/sqrt(c+b^2*c*x^2)", []string{"a", "b", "c"}, -1},
		// Integer powers are not radicals.
		{"(1+x^2)/(2+2*x^2)^3", nil, -1},
		// A radicand free of x is a constant, not a member of a class; a zero radicand has no ratio.
		{"sqrt(c)*sqrt(1+x^2)", []string{"c"}, -1},
		{"sqrt(x-x)*sqrt(1+x^2)", nil, -1},
		{"sqrt(1+x^2)*sqrt((x+1)^2-x^2-2*x-1)", nil, -1},
	}
	for _, tc := range cases {
		parsed := pruParse(t, tc.text)
		r, ok := newPRUReader(parsed, "x", tc.params)
		if ok {
			r.image(parsed) // the units are named as the image is written
		}
		switch {
		case tc.units < 0 && ok:
			t.Errorf("%s: the reader accepted it with %d units", tc.text, len(r.units))
		case tc.units >= 0 && !ok:
			t.Errorf("%s: the reader declined, want %d units", tc.text, tc.units)
		case tc.units >= 0 && len(r.units) != tc.units:
			t.Errorf("%s: %d units, want %d", tc.text, len(r.units), tc.units)
		}
	}
}

// image then writeBack is the identity on values: Q^p = Q^floor(p) * (Q^f/P^f) * P^f. Checked numerically
// at complex points and parameters, where principal powers do not obey the naive identity.
func TestProportionalRadicalUnitImageRoundTripMrc5h(t *testing.T) {
	cases := []struct {
		text   string
		params []string
	}{
		{"x*sqrt(1+a^2*x^2)/(c+a^2*c*x^2)^(7/2)", []string{"a", "c"}},
		{"x/((1+x^2)^(1/3)*(3+3*x^2)^(2/3))", nil},
		{"(c+a^2*c*x^2)^(-5/2)*(1+a^2*x^2)^(3/2)", []string{"a", "c"}},
		{"(c+a*c*x)^(-5/3)*(1+a*x)^(1/4)+(c+a*c*x)^(3/4)+sqrt(c+a*c*x)", []string{"a", "c"}},
	}
	bind := map[string]complex128{"a": 0.7 - 0.4i, "c": -1.3 + 0.6i}
	for _, tc := range cases {
		parsed := pruParse(t, tc.text)
		r, ok := newPRUReader(parsed, "x", tc.params)
		if !ok {
			t.Fatalf("%s: the reader declined", tc.text)
		}
		back := r.writeBack(r.image(parsed))
		if strings.Contains(formatExpr(back), pruPrefix) {
			t.Fatalf("%s: unit symbol left in %s", tc.text, formatExpr(back))
		}
		for _, x := range []complex128{0.45 + 0.9i, -1.7 - 2.3i, 3.1 + 0.2i} {
			env := map[string]complex128{"x": x}
			for k, v := range bind {
				env[k] = v
			}
			want, err1 := cdEval(parsed, "x", env)
			got, err2 := cdEval(back, "x", env)
			if err1 != nil || err2 != nil {
				t.Fatalf("%s at %v: %v, %v", tc.text, x, err1, err2)
			}
			if d := want.v - got.v; real(d)*real(d)+imag(d)*imag(d) > 1e-20*(real(want.v)*real(want.v)+imag(want.v)*imag(want.v)) {
				t.Errorf("%s at x = %v: image written back is %v, the integrand is %v", tc.text, x, got.v, want.v)
			}
		}
	}
}

// The exposure of e^(r*i*arctan(u)): odd integer r with u real only (Bronstein Lemma 9.3.3, p.287, as the
// builder applies it). Everything else stays as written.
func TestProportionalRadicalUnitExposeMrc5h(t *testing.T) {
	cases := []struct {
		text    string
		params  []string
		exposed bool
	}{
		{"e^(5*i*arctan(a*x))", []string{"a", "e"}, true},
		{"e^(-3*i*arctan(a*x))", []string{"a", "e"}, true},
		{"exp(i*arctan(x))", nil, true},
		// Even r: (1+i*u)^r*(1+u^2)^(-r/2) is rational, no radical to relate.
		{"e^(2*i*arctan(a*x))", []string{"a", "e"}, false},
		// A real exponent is not a point of the unit circle.
		{"e^(5*arctan(a*x))", []string{"a", "e"}, false},
		// Not an integer multiple.
		{"e^(n*i*arctan(a*x))", []string{"a", "e", "n"}, false},
	}
	for _, tc := range cases {
		parsed := pruParse(t, tc.text)
		got := pruExposeImaginaryArctan(parsed, NewFieldBuilderWithParams("x", tc.params), "x", tc.params)
		changed := formatExpr(got) != formatExpr(parsed)
		if changed != tc.exposed {
			t.Errorf("%s: exposed = %v (%s), want %v", tc.text, changed, formatExpr(got), tc.exposed)
		}
		if changed && strings.Contains(strings.ToLower(formatExpr(got)), "arctan") {
			t.Errorf("%s: arctan left in the exposed form %s", tc.text, formatExpr(got))
		}
	}
}

// The acceptance check refuses a wrong answer: the true answer of row 380's small sibling times 11/10.
func TestProportionalRadicalUnitCheckRefusesTamperedAnswerMrc5h(t *testing.T) {
	integrand := "x/(sqrt(1+x^2)*sqrt(2+2*x^2))"
	good := "sqrt(1+x^2)*log(1+x^2)/(2*sqrt(2+2*x^2))"
	if _, ok := pruCheck(integrand, good, "x"); !ok {
		t.Fatalf("the correct answer %q was refused", good)
	}
	if _, ok := pruCheck(integrand, "11/10*("+good+")", "x"); ok {
		t.Errorf("the answer scaled by 11/10 was accepted")
	}
	if _, ok := pruCheck(integrand, good+"+x/1000", "x"); ok {
		t.Errorf("the answer plus x/1000 was accepted")
	}
}

// The theta image of row 379 that the post-failure inverse-trig route handed to a full, unbounded pipeline
// run (as that route spells it): cos(t)^27 is above the linearizer's bound trigLinMaxPower, and the image
// pipeline now declines it by shape.
func TestInverseTrigImagePipelineDeclinesHighTrigPowerMrc5h(t *testing.T) {
	powers := []struct {
		image string
		want  int
	}{
		{"(sin(t)^2/cos(t)^2*e^(5*i*t))/(K1^27*1^27/cos(t)^27*a^2)*(1/cos(t)^2)/a", 27},
		{"1*(e^(5*i*t))^1*sin(t)^2*cos(t)^23*a^(-3)*K1^(-27)", 23},
		{"e^(i*t)*sin(t)/cos(t)^13", 13},
		{"e^(i*t)*sin(t)^2*cos(t)^12", 12},
		{"e^(i*t)*cos(t)", 1},
		{"e^(i*t)*t^40", 0},
		{"e^(i*t)*sin(a)^40*cos(t)^3", 3},
		{"e^(i*t)*(1+cos(t)^14)^2", 14},
	}
	for _, tc := range powers {
		if got := imageMaxTrigPower(pruParse(t, tc.image), "t"); got != tc.want {
			t.Errorf("imageMaxTrigPower(%s) = %d, want %d", tc.image, got, tc.want)
		}
	}
	s := &invTrigSubstitution{family: &invTrigFamily{}, theta: "t", kappas: []string{"K1"}}
	start := time.Now()
	if ans, ok := s.integrateImagePipeline(pruParse(t, powers[0].image), []string{"a", "e"}); ok {
		t.Errorf("the image with cos(t)^27 was answered: %s", ans)
	}
	if spent := time.Since(start); spent > loadbudget.Scale(5*time.Second) {
		t.Errorf("declining by shape took %v", spent)
	}
}
