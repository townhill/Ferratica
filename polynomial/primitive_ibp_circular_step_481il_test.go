package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// R^(k/2) and sqrt(R) are powers of one generator (Corless-Jeffrey Thm 5(c)): the substitution
// sqrt(R) -> r must send R^(k/2) to r^k. It used to rewrite the sqrt calls only.
func TestReplaceSqrtByRadicandRewritesHalfIntegerPowers481il(t *testing.T) {
	const radicand, r = "(x^2 - 1)^2 - 1", "-x*sqrt(x^2-2)"
	for _, tc := range []struct{ name, expr, want string }{
		{"sqrt call", "1/sqrt((x^2-1)^2-1)", "1/(" + r + ")"},
		{"power 3/2", "((x^2-1)^2-1)^(3/2)", "(" + r + ")^3"},
		{"power -3/2", "x*((x^2-1)^2-1)^(-3/2)", "x/(" + r + ")^3"},
		{"power 1/2", "((x^2-1)^2-1)^(1/2)", r},
		{"both spellings", "sqrt((x^2-1)^2-1)+1/((x^2-1)^2-1)^(5/2)", "(" + r + ")+1/(" + r + ")^5"},
		{"inside a call", "log(x+((x^2-1)^2-1)^(3/2))", "log(x+(" + r + ")^3)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expr, err := parseStandaloneExpr(tc.expr)
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			replacement, err := parseStandaloneExpr(r)
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			want, err := parseStandaloneExpr(tc.want)
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			got, ok := replaceSqrtByRadicand(expr, radicand, "x", replacement)
			if !ok {
				t.Fatalf("%s: no radical replaced", tc.expr)
			}
			for _, x := range pin481ilPoints {
				env := map[string]complex128{"x": x}
				g, errG := cdEval(got, "x", env)
				w, errW := cdEval(want, "x", env)
				if errG != nil || errW != nil {
					t.Fatalf("evaluate at %v: %v, %v", x, errG, errW)
				}
				if cmplx.Abs(g.v-w.v) > 1e-9*(1+cmplx.Abs(w.v)) {
					t.Errorf("%s at x=%v: %s = %v, want %v", tc.expr, x, formatExpr(got), g.v, w.v)
				}
			}
		})
	}
}

// A power that is not a half-integer power of the radicand, and another radicand, keep their text.
func TestReplaceSqrtByRadicandLeavesOtherPowers481il(t *testing.T) {
	replacement, err := parseStandaloneExpr("-x*sqrt(x^2-2)")
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	for _, text := range []string{"((x^2-1)^2-1)^(1/3)", "((x^2-1)^2-1)^3", "((x^2-1)^2+1)^(3/2)", "sqrt(x^2-2)"} {
		expr, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatalf("parse: %v", err)
		}
		if got, ok := replaceSqrtByRadicand(expr, "(x^2 - 1)^2 - 1", "x", replacement); ok {
			t.Errorf("%s was rewritten to %s", text, formatExpr(got))
		}
	}
}

// undoesPrimitiveIBPStep recognizes the step back (w2 = V, f2 = D(w), each up to a constant factor) and
// nothing else.
func TestUndoesPrimitiveIBPStep481il(t *testing.T) {
	// The step in progress: 1/(x-1) * acsc(x) became log(x-1) * D(acsc(x)).
	const primitivePrime = "-1/(x*sqrt(x^2-1))"
	for _, tc := range []struct {
		name, primitive, cofactor, variable string
		want                                bool
	}{
		{"the step back", "log(x-1)", "1/(x*sqrt(x^2-1))", "x", true},
		{"constant factors", "log(3*(x-1))", "7/(x*sqrt(x^2-1))", "x", true},
		{"another spelling of the cofactor", "log(x-1)", "sqrt(x^2-1)/(x^3-x)", "x", true},
		{"another primitive", "log(x+1)", "1/(x*sqrt(x^2-1))", "x", false},
		{"the cofactor carries a function", "log(x-1)", "x/(x*sqrt(x^2-1))", "x", false},
		{"the first primitive again", "arcsec(x)", "log(x-1)", "x", false},
		{"another variable", "log(t-1)", "1/(t*sqrt(t^2-1))", "t", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			work := newIntegrationRouteWork()
			primitive, err := parseStandaloneExpr(tc.primitive)
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			if work.undoesPrimitiveIBPStep(primitive, tc.cofactor, tc.variable) {
				t.Fatal("a request with no step in progress reports a step back")
			}
			work.primitiveIBPSteps = []primitiveIBPStep{{cofactor: "1/(x-1)", primitivePrime: primitivePrime, variable: "x"}}
			if got := work.undoesPrimitiveIBPStep(primitive, tc.cofactor, tc.variable); got != tc.want {
				t.Errorf("undoesPrimitiveIBPStep(%s, %s) = %v, want %v", tc.primitive, tc.cofactor, got, tc.want)
			}
		})
	}
}

// The record lives for the duration of the remainder's request only, and a request that integrates the
// same integral in another form starts with the record and with budgets of its own.
func TestPrimitiveIBPStepRecordScope481il(t *testing.T) {
	work := newIntegrationRouteWork()
	if work.freshKeepingPrimitiveIBPSteps() != nil || (*integrationRouteWork)(nil).freshKeepingPrimitiveIBPSteps() != nil {
		t.Fatal("no step in progress must mean a fresh request")
	}
	if got, ok := work.integratePrimitiveIBPRemainder("x", "1", "1", "x"); !ok || strings.TrimSpace(got) == "" {
		t.Fatalf("remainder x: %q, %v", got, ok)
	}
	if len(work.primitiveIBPSteps) != 0 {
		t.Fatalf("the step outlived its remainder: %v", work.primitiveIBPSteps)
	}

	work.primitiveIBPSteps = []primitiveIBPStep{{cofactor: "1/(x-1)", primitivePrime: "1/x", variable: "x"}}
	work.primitiveIBPDepth = integrationWorkMaxPrimitiveIBPDepth
	inner := work.freshKeepingPrimitiveIBPSteps()
	if inner == nil || len(inner.primitiveIBPSteps) != 1 || inner.primitiveIBPSteps[0] != work.primitiveIBPSteps[0] {
		t.Fatalf("the inner request lost the step: %+v", inner)
	}
	if !inner.enterPrimitiveIBP() {
		t.Error("the inner request inherited the exhausted depth")
	}
	if inner.core != work.core {
		t.Error("the inner request does not share the core memo")
	}
	inner.primitiveIBPSteps[0].variable = "t"
	if work.primitiveIBPSteps[0].variable != "x" {
		t.Error("the two requests share one record")
	}
}

// Products of two primitives, where each by-parts step leaves another such product, keep their answers.
func TestCircularStepKeepsByPartsAnswers481il(t *testing.T) {
	for _, integrand := range []string{
		"arcsin(x)*log(x)",
		"log(x)*log(x+1)",
		"x*arctan(x)*log(x)",
		"log(x)/x^2*log(x+1)",
	} {
		got, err := IntegrateString(integrand, "x")
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Errorf("%s lost its answer: %s", integrand, got)
			continue
		}
		points := pin481ilPoints[:2]
		verdict, err := verifyByComplexADAt(got, integrand, "x", nil, points)
		if err != nil {
			t.Errorf("%s: %v", integrand, err)
			continue
		}
		if verdict.checked != len(points) || verdict.worst > 1e-6 {
			t.Errorf("%s: the answer %s does not differentiate back: %+v", integrand, got, verdict)
		}
	}
}
