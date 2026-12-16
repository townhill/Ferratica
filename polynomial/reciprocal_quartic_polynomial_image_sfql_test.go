package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-sfql: a reciprocal quartic radical whose reciprocal image S(t) is a constant
// (or polynomial), under t = x + delta/x, with sqrt(g) = x*sqrt(Q(t)). The reported member is
//
//	int (x^2-1)/(x*sqrt(-x^4+2*x^3+6*x^2+2*x-1)) dx,   Q = 9-(t-1)^2,  S = 1,
//
// with the signed-root primitive arctan((x^2-x+1)/sqrt(g)), since (x^2-x+1)^2 + g = 9*x^2. The
// quadratic-image dispatch declined a constant image, because the sqrt-quadratic handlers present
// int dt/sqrt(Q) for a negative leading coefficient as a bare arcsin, which hides sqrt(Q) and so
// cannot be transported by the signed rule sqrt(Q) -> sqrt(g)/x. The principal
// arcsin((t-1)/3) differentiates to sign(x) times the integrand, losing the x < 0 sheet.
//
// Every check here is INDEPENDENT of the integrator: forward-mode complex AD of the printed answer
// at points off the real axis on both sides of Re x = 0, and, where g > 0 on both real half-lines, on
// the real axis itself (verifyByComplexADAtRealAxis), which is exactly where a lost sheet shows.

// sfqlOffAxisPoints straddle Re x = 0 so a primitive valid on only one sheet of sqrt(g)/x fails.
var sfqlOffAxisPoints = []complex128{0.3 + 0.2i, 1.4 + 0.3i, -0.7 + 0.4i, -1.8 - 0.2i, 0.6 - 0.3i, -0.4 - 0.5i}

type sfqlCase struct {
	expr   string
	params []string
	values []map[string]complex128 // nil entry = no parameters
}

// sfqlFamily covers the constant image with a negative leading coefficient (the bug), with an
// irrational sqrt(-a), with an even quartic, with the skew substitution delta = -1, and with a
// positive leading coefficient (log form); a non-constant polynomial image; and the symbolic
// coefficient field (parameters in the cross terms, in the leading coefficient, and as a scale).
var sfqlFamily = []sfqlCase{
	// The reported integral: g = -(x+1)^2*(x^2-4*x+1) is not squarefree, which the field route accepts.
	{expr: "(x^2-1)/(x*sqrt(-x^4+2*x^3+6*x^2+2*x-1))"},
	// Squarefree g (Q = 10-(t-1)^2): a genuine genus-1 curve, so no square-factor rescue applies.
	{expr: "(x^2-1)/(x*sqrt(-x^4+2*x^3+7*x^2+2*x-1))"},
	{expr: "(x^2-1)/(x*sqrt(-x^4+x^3+5*x^2+x-1))"},
	{expr: "(x^2-1)/(x*sqrt(-2*x^4+x^3+9*x^2+x-2))"},  // a = -2: the constant sqrt(2) appears
	{expr: "(x^2-1)/(x*sqrt(-x^4+3*x^2-1))"},          // even quartic, Q = 5 - t^2
	{expr: "(x^2+1)/(x*sqrt(-x^4+x^3+9*x^2-x-1))"},    // skew: t = x - 1/x, Q = -t^2+t+7
	{expr: "(x^2-1)/(x*sqrt(x^4+2*x^3+6*x^2+2*x+1))"}, // a > 0: log(u*sqrt(a) + s) form
	{expr: "3*(x^2-1)/(x*sqrt(-x^4+2*x^3+7*x^2+2*x-1))"},
	// Non-constant polynomial image S = t: the Hermite part -sqrt(g)/x plus the arctan.
	{expr: "(x^4-1)/(x^2*sqrt(-x^4+2*x^3+7*x^2+2*x-1))"},
	// Coefficient field Q(parameters). c = -2 checks that the arctan presentation chosen for c > 0
	// is still an identity when sqrt(c) is imaginary.
	{expr: "(x^2-1)/(x*sqrt(-x^4+2*p*x^3+q*x^2+2*p*x-1))", params: []string{"p", "q"},
		values: []map[string]complex128{{"p": 1, "q": 7}, {"p": -1, "q": 5}, {"p": 2, "q": 3}}},
	{expr: "(x^2-1)/(x*sqrt(-c*x^4+2*x^3+7*x^2+2*x-c))", params: []string{"c"},
		values: []map[string]complex128{{"c": 2}, {"c": 3}, {"c": -2}}},
	{expr: "(x^2+1)/(x*sqrt(-c*x^4+x^3+9*x^2-x-c))", params: []string{"c"},
		values: []map[string]complex128{{"c": 3}, {"c": 1}}},
	{expr: "k*(x^4-1)/(x^2*sqrt(-x^4+2*p*x^3+q*x^2+2*p*x-1))", params: []string{"k", "p", "q"},
		values: []map[string]complex128{{"k": 3, "p": -1, "q": 5}, {"k": -2, "p": 1, "q": 9}}},
}

func (c sfqlCase) parameterSets() []map[string]complex128 {
	if len(c.values) == 0 {
		return []map[string]complex128{nil}
	}
	return c.values
}

func assertSfqlOffAxisAntiderivative(t *testing.T, c sfqlCase, answer string) {
	t.Helper()
	for _, params := range c.parameterSets() {
		v, err := verifyByComplexADAt(answer, c.expr, "x", params, sfqlOffAxisPoints)
		if err != nil || v.checked != len(sfqlOffAxisPoints) || v.worst > 1e-10 {
			t.Fatalf("%s at %v: printed answer fails independent complex AD: %+v, %v\nanswer: %s",
				c.expr, params, v, err, answer)
		}
	}
}

// TestReciprocalQuarticPolynomialImage_Route exercises the route directly (fast, in process).
func TestReciprocalQuarticPolynomialImage_Route(t *testing.T) {
	for _, c := range sfqlFamily {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(c.expr)
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			answer, ok := tryIntegrateReciprocalQuarticRadical(parsed, "x")
			if !ok {
				t.Fatalf("reciprocal-quartic route declined %s", c.expr)
			}
			assertSfqlOffAxisAntiderivative(t, c, answer)
		})
	}
}

// TestReciprocalQuarticPolynomialImage_RealAxisBothSheets checks the signed transport where the
// integrand is real on BOTH half-lines: g = -x^4+2x^3+7x^2+2x-1 > 0 at x = 1, 2 and near x = -1
// (Q = 10-(t-1)^2 > 0 for t in (1-sqrt 10, 1+sqrt 10), and t = x+1/x reaches -2 at x = -1).
func TestReciprocalQuarticPolynomialImage_RealAxisBothSheets(t *testing.T) {
	const expr = "(x^2-1)/(x*sqrt(-x^4+2*x^3+7*x^2+2*x-1))"
	realPoints := []complex128{1, 2, 0.5, -1, -0.9, -1.1}
	parsed, errs := parser.Parse(expr)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	answer, ok := tryIntegrateReciprocalQuarticRadical(parsed, "x")
	if !ok {
		t.Fatalf("route declined %s", expr)
	}
	v, err := verifyByComplexADAtRealAxis(answer, expr, "x", nil, realPoints)
	if err != nil || v.checked != len(realPoints) || v.worst > 1e-10 {
		t.Fatalf("answer fails on the real axis: %+v, %v\nanswer: %s", v, err, answer)
	}
	// Control: the principal arcsin presentation the bead warns against loses the x < 0 sheet, and
	// these same points must see it (otherwise the check above proves nothing about the sign).
	const principal = "arcsin((x + 1/x - 1)/sqrt(10))"
	if pv, perr := verifyByComplexADAtRealAxis(principal, expr, "x", nil, realPoints); perr == nil && pv.checked == len(realPoints) && pv.worst <= 1e-6 {
		t.Fatalf("control: principal arcsin unexpectedly passed the real-axis check: %+v", pv)
	}
	if pv, perr := verifyByComplexADAtRealAxis(principal, expr, "x", nil, realPoints[:3]); perr != nil || pv.checked != 3 || pv.worst > 1e-10 {
		t.Fatalf("control: principal arcsin should be right for x > 0: %+v, %v", pv, perr)
	}
}

// TestReciprocalQuarticPolynomialImage_HelperDeclines pins the helper's scope: a rational (not
// polynomial) image, and a degenerate "conic" Q = a*(t-r)^2 (C = 0), on which s/(t-r) is constant.
func TestReciprocalQuarticPolynomialImage_HelperDeclines(t *testing.T) {
	tv := NewRationalFunc(NewPolyVar("t"), polyOne)
	one := NewRationalFuncFromInt(1)
	conic := tv.Mul(tv).Neg().Add(tv.Mul(NewRationalFuncFromInt(2))).Add(NewRationalFuncFromInt(9)) // -t^2+2t+9
	degenerate := tv.Sub(one).Mul(tv.Sub(one)).Neg()                                                // -(t-1)^2
	if _, ok := integrateReciprocalPolynomialImage(one, conic, "t"); !ok {
		t.Fatal("constant image on a genuine conic should be integrated")
	}
	if a, ok := integrateReciprocalPolynomialImage(one.Div(tv), conic, "t"); ok {
		t.Fatalf("rational image 1/t is not this helper's: %v", a)
	}
	if a, ok := integrateReciprocalPolynomialImage(one, degenerate, "t"); ok {
		t.Fatalf("degenerate conic -(t-1)^2 must decline: %v", a)
	}
}

func sfqlPublicKey(expr string) string {
	return blPolySubprocKey("sfql-reciprocal-polynomial-image", expr)
}

func init() {
	for _, c := range sfqlFamily {
		c := c
		BLRegisterSubprocCase(sfqlPublicKey(c.expr), func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.Params = c.params
			outcome, err := IntegrateExpr(c.expr, "x", opts)
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr(%q): %v", c.expr, err)
			}
			if outcome.Status != IntegrationStatusSuccess || IsNoElementaryAnswerOutput(outcome.Formatted) {
				t.Fatalf("%s: status %q, answer %q; want a certified elementary primitive",
					c.expr, outcome.Status, outcome.Formatted)
			}
			if outcome.Certificate == nil || !outcome.Certificate.Verified {
				t.Fatalf("%s: answer %q is not certified: %#v", c.expr, outcome.Formatted, outcome.Certificate)
			}
			assertSfqlOffAxisAntiderivative(t, c, outcome.Formatted)
		})
	}
}

// TestReciprocalQuarticPolynomialImage_Public runs the whole pipeline (bounded in a child process):
// the reported integral and its family must get a certified elementary answer, never a
// non-elementary verdict or an undecided decline.
func TestReciprocalQuarticPolynomialImage_Public(t *testing.T) {
	for _, c := range sfqlFamily {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			BLRunBounded(t, sfqlPublicKey(c.expr), parallelLoadTimeout(120*time.Second))
		})
	}
}
