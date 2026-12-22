package polynomial

import (
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-uw6g: the base variable x is a primitive monomial (Dx = 1), so
// Bronstein (2005a) Lemma 5.1.2 gives deg(Dp) = deg(p) - 1 when D(lc(p)) = 0 and an
// integral can be one degree higher in x than its integrand. Bronstein (2005a) bound
// (10.4) for f = a/d reads deg_x(b) <= 1 + max(deg_x(a), deg_x(d)). Du & Raab, JSC 130
// (2025) 102432, Example 40 cites the same bound as phi(x) = x + 1 w.r.t. (1,0).

// Du & Raab Example 5: over C(t1,t2) with D(t1) = 1 and D(t2) = t2^2 + 1 (t1 = x,
// t2 = tan(x)), the integrand t1/(t2^2+1) = x*cos(x)^2 has, with v = t2^2 + 1, the
// integral u/v where eq. (14) reads u = (1/4)t1^2 t2^2 + (1/2)t1 t2 + (1/4)t1^2 + 1/4.
// deg_t1(u) = 2 = deg_t1(integrand numerator) + 1. The Theorem 10.2.1 ansatz with the
// special denominator s = t2^2 + 1 lives in Phase 4 (tryParallelIntegratePhase4), whose
// (10.4) per-variable bounds carry the +1 for delta(t) = 0 monomials.
func TestParallelRischDuRaabExample5RecoversEq14(t *testing.T) {
	builder := NewFieldBuilder("x")
	f, err := builder.BuildNormalized(mustParseDegreeBoundExpr(t, "x/(1+tan(x)^2)"))
	if err != nil || f == nil {
		t.Fatalf("build integrand: %v", err)
	}
	f = f.Simplify()
	field := builder.Field
	t2 := tanGeneratorName(t, field)

	// u/v from eq. (14), built directly in the tower with t1 = x and t2 = tan(x).
	x := NewPolyVar("x")
	u2 := NewPolyVar(t2)
	quarter := NewPolyConst(rat(1, 4))
	half := NewPolyConst(rat(1, 2))
	u := quarter.Mul(x).Mul(x).Mul(u2).Mul(u2).
		Add(half.Mul(x).Mul(u2)).
		Add(quarter.Mul(x).Mul(x)).
		Add(quarter)
	v := u2.Mul(u2).Add(polyOne)
	want := NewRationalFunc(u, v).Simplify()

	// The eq. (14) integral is correct: D(u/v) = t1/(t2^2+1).
	if d := field.DerivOp.DerivRationalFunc(want).Simplify(); !IsZeroInField(d.Sub(f), field) {
		t.Fatalf("eq. (14) does not differentiate to the integrand: D(u/v) = %s, f = %s", d, f)
	}

	for name, run := range map[string]func() (*RationalFunc, []parallelLogTerm, bool){
		"phase4": func() (*RationalFunc, []parallelLogTerm, bool) {
			return tryParallelIntegratePhase4(f, field, time.Time{})
		},
		"heuristic": func() (*RationalFunc, []parallelLogTerm, bool) {
			return tryParallelRischHeuristic(f, field, time.Time{})
		},
	} {
		got, logs, ok := run()
		if !ok || got == nil {
			t.Fatalf("%s declined Du-Raab Example 5", name)
		}
		if len(logs) != 0 {
			t.Fatalf("%s: Example 5 has no logarithmic part, got %d log terms", name, len(logs))
		}
		// Integrals are unique up to a constant; eq. (14) fixes u's constant term 1/4, so
		// compare the non-constant difference by differentiation AND the exact shape.
		diff := got.Sub(want).Simplify()
		if dd := field.DerivOp.DerivRationalFunc(diff).Simplify(); !IsZeroInField(dd, field) {
			t.Fatalf("%s: integral %s differs from eq. (14) %s by a non-constant", name, got, want)
		}
		if !IsZeroInField(diff, field) {
			t.Fatalf("%s: integral %s is not eq. (14) %s exactly (difference %s)", name, got, want, diff)
		}
	}
}

// Step C (AST candidates): integrands whose integral has higher x-degree. Before the
// fix every one of these declined because x^(deg f + 1) was never offered.
func TestParallelRischStepCOffersLemma512DegreePlusOne(t *testing.T) {
	cases := []string{
		"x",
		"x^3",
		"x*log(x)",
		"x^2*log(x)",
		"x*log(x)^2",
		"x*atan(x)",
		// At the MaxPolyDegree cap (6): the +1 is applied after the cap, so x^7 is offered.
		"x^6*log(x)",
		// Not polynomial in x: (10.4) reads f = (x^4*log(x) + 1)/x, so the bound is
		// 1 + max(4, 1) = 5 and x^4*log(x) is offered (the old heuristic stopped at x^2).
		"x^3*log(x) + 1/x",
	}
	for _, s := range cases {
		t.Run(s, func(t *testing.T) {
			builder := NewFieldBuilder("x")
			anti, f, ok := tryParallelRischFromASTCandidatesInBuilder(builder, mustParseDegreeBoundExpr(t, s), time.Time{})
			if !ok || anti == nil || f == nil {
				t.Fatalf("Step C declined %s", s)
			}
			got := builder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
			if !IsZeroInField(got.Sub(f), builder.Field) {
				t.Fatalf("D(anti) != f: got %s, want %s (anti=%s)", got, f, anti)
			}
		})
	}
}

func TestParallelRischCandidateBaseDegreeFollowsBound104(t *testing.T) {
	cases := []struct {
		expr    string
		wantMax int // highest x^i that must be offered
	}{
		{"x", 2},
		{"x^3", 4},
		{"x*exp(x)", 2},
		{"x/(1+tan(x)^2)", 2},
		{"x^6*log(x)", 7},
		{"x^9*log(x)", 7}, // integrand degree capped at MaxPolyDegree = 6, then +1
		{"x^3*log(x) + 1/x", 5},
		{"log(x)/x^2", 3},
		{"exp(x)/(x^2+1)^2", 5},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			cands := GenerateCandidatesForParallelRisch(mustParseDegreeBoundExpr(t, tc.expr), "x")
			keys := make(map[string]bool, len(cands))
			for _, c := range cands {
				keys[c.Key] = true
			}
			if !keys[ast.FormatS(powSymbol(ast.NewVariable("x"), tc.wantMax))] {
				t.Fatalf("x^%d not offered for %s", tc.wantMax, tc.expr)
			}
			if keys[ast.FormatS(powSymbol(ast.NewVariable("x"), tc.wantMax+1))] {
				t.Fatalf("x^%d offered for %s, past the (10.4) bound", tc.wantMax+1, tc.expr)
			}
		})
	}
}

func TestRationalDegreesInVar(t *testing.T) {
	cases := []struct {
		expr   string
		a, d   int
		wantOK bool
	}{
		{"x", 1, 0, true},
		{"x^3*log(x)", 3, 0, true},
		{"x/(1+tan(x)^2)", 1, 0, true},
		{"x^3*log(x) + 1/x", 4, 1, true},
		{"(x+1)^2/(x-1)^3", 2, 3, true},
		{"1/(x^2+1)^(-2)", 4, 0, true},
		{"x^(1/2)", 0, 0, false},
		{"exp(x)/x^2", 0, 2, true},
	}
	for _, tc := range cases {
		a, d, ok := rationalDegreesInVar(mustParseDegreeBoundExpr(t, tc.expr), "x")
		if ok != tc.wantOK || (ok && (a != tc.a || d != tc.d)) {
			t.Fatalf("rationalDegreesInVar(%s) = (%d, %d, %v), want (%d, %d, %v)", tc.expr, a, d, ok, tc.a, tc.d, tc.wantOK)
		}
	}
}

func mustParseDegreeBoundExpr(t *testing.T, s string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %s", s, errs[0].Message)
	}
	return parsed
}

func tanGeneratorName(t *testing.T, field *DifferentialField) string {
	t.Helper()
	for _, ext := range field.Extensions {
		if ext.Type == ExtensionTan {
			return ext.Var
		}
	}
	t.Fatalf("no tan generator in %s", field)
	return ""
}
