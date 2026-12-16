package polynomial

// Ferratica-d523: the rendered root-sum evaluators (rsEnv.rsEval, float64, and rsBigEnv, 256
// bits, rootsum_rendered_verify.go / rootsum_highprec_eval.go) did not know sec, csc and cot, so
// every sample of an answer or an integrand written with them was a decline and the branch-aware
// verifier could say nothing about, e.g., the Charlwood integrand sqrt(-sqrt(-1+sec(x))+sqrt(1+sec(x))).
// They are meromorphic (no cut, poles only), with derivatives algebraic in sin and cos, exactly as in
// cdEval (complex_ad_verifier.go):
//
//	D(sec u) = sin u / cos^2 u * u',   D(csc u) = -cos u / sin^2 u * u',   D(cot u) = -u' / sin^2 u.
//
// Three kinds of check, so that agreement with cdEval is not the only evidence:
//
//  1. both evaluators agree with cdEval on VALUE and DERIVATIVE over a family of arguments (affine,
//     polynomial, nested) at real and complex points;
//  2. each evaluator satisfies identities that do not involve cdEval (sec^2 - tan^2 = 1,
//     csc^2 - cot^2 = 1, sec*cos = 1, ...) and its derivative matches a finite difference of its own
//     values;
//  3. a pole is a decline, never a value; and root-sum answers whose logarithms contain sec, csc and
//     cot go through the whole verifier (both evaluators, the 256-bit arbiter included) and are
//     matched when right and refuted when wrong.

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// d523EvalPoints: real and complex, away from the poles of every function used below (sec at
// pi/2 + k*pi, csc and cot at k*pi, and the inner functions of the nested cases).
var d523EvalPoints = []complex128{
	0.3, -0.7, 1.1,
	complex(0.4, 0.1), complex(-1.2, -0.3), complex(0.3, 0.8), complex(2.2, 0.4), complex(-0.5, 0.9),
}

var d523EvalExprs = []string{
	"sec(x)", "csc(x)", "cot(x)",
	"sec(2*x+1)", "csc(x^2)", "cot(x/3+2/5)",
	"sec(csc(x))", "cot(sec(x))", "csc(cot(x)+2)",
	"1/(1+sec(x)^2)", "cot(x)*sec(x)+csc(x)^2", "x*cot(x)-sec(x)*csc(x)",
}

func d523Float64Eval(t *testing.T, e ast.Expr, x complex128) (rsDual, bool) {
	t.Helper()
	env := newRsEnv(nil, nil, "x")
	env.syms["x"] = rsDual{x, 1}
	return env.rsEval(e)
}

func d523BigEval(t *testing.T, e ast.Expr, x complex128) (rsDual, bool) {
	t.Helper()
	env, ok := newRsBigEnv(nil)
	if !ok {
		t.Fatal("newRsBigEnv failed")
	}
	xb, ok := rsBigFromComplex(x)
	if !ok {
		t.Fatalf("cannot widen %v", x)
	}
	env.syms["x"] = rsBigDual{xb, rsBigOne()}
	out, ok := env.evalTop(e)
	if !ok {
		return rsDual{}, false
	}
	v, okv := out.v.c128()
	d, okd := out.d.c128()
	if !okv || !okd {
		return rsDual{}, false
	}
	return rsDual{v, d}, true
}

func d523Close(a, b complex128, tol float64) bool {
	return cmplx.Abs(a-b) <= tol*(1+cmplx.Abs(b))
}

// (1) Agreement with cdEval on value and derivative, both evaluators.
func TestRootSumEvaluatorsSecCscCotAgreeWithCdEval(t *testing.T) {
	compared := map[string]int{}
	for _, src := range d523EvalExprs {
		e := d523Parse(t, src)
		for _, x := range d523EvalPoints {
			want, err := cdEval(e, "x", map[string]complex128{"x": x})
			if err != nil {
				continue // cdEval says undefined (a pole in this expression at this point)
			}
			f64, ok := d523Float64Eval(t, e, x)
			if !ok {
				t.Errorf("rsEval declined %q at %v, cdEval gives %v", src, x, want.v)
				continue
			}
			if !d523Close(f64.v, want.v, 1e-12) || !d523Close(f64.d, want.d, 1e-12) {
				t.Errorf("rsEval %q at %v: got (%v, %v), cdEval (%v, %v)", src, x, f64.v, f64.d, want.v, want.d)
			}
			big, ok := d523BigEval(t, e, x)
			if !ok {
				t.Errorf("rsBigEnv declined %q at %v, cdEval gives %v", src, x, want.v)
				continue
			}
			if !d523Close(big.v, want.v, 1e-9) || !d523Close(big.d, want.d, 1e-9) {
				t.Errorf("rsBigEnv %q at %v: got (%v, %v), cdEval (%v, %v)", src, x, big.v, big.d, want.v, want.d)
			}
			compared[src]++
		}
	}
	for _, src := range d523EvalExprs {
		if compared[src] < 4 {
			t.Errorf("only %d points compared for %q: the test is not exercising it", compared[src], src)
		}
	}
}

// (2) Identities and finite differences that do not involve cdEval.
func TestRootSumEvaluatorsSecCscCotIdentities(t *testing.T) {
	identities := []string{
		"sec(x)^2-tan(x)^2-1",
		"csc(x)^2-cot(x)^2-1",
		"sec(x)*cos(x)-1",
		"csc(x)*sin(x)-1",
		"cot(x)*tan(x)-1",
		"cot(x)-cos(x)*csc(x)",
		"sec(2*x+1)*cos(2*x+1)-1",
	}
	evals := map[string]func(*testing.T, ast.Expr, complex128) (rsDual, bool){
		"float64": d523Float64Eval, "256-bit": d523BigEval,
	}
	for name, ev := range evals {
		tol := 1e-12
		if name == "256-bit" {
			tol = 1e-10 // values are lifted from complex128
		}
		for _, src := range identities {
			e := d523Parse(t, src)
			for _, x := range d523EvalPoints {
				got, ok := ev(t, e, x)
				if !ok {
					t.Errorf("%s evaluator declined %q at %v", name, src, x)
					continue
				}
				if cmplx.Abs(got.v) > tol || cmplx.Abs(got.d) > tol {
					t.Errorf("%s evaluator: %q at %v = (%v, %v), want (0, 0)", name, src, x, got.v, got.d)
				}
			}
		}
		// The derivative against a central difference of the evaluator's own values.
		const h = 1e-6
		for _, src := range d523EvalExprs {
			e := d523Parse(t, src)
			for _, x := range d523EvalPoints {
				c, okc := ev(t, e, x)
				p, okp := ev(t, e, x+h)
				m, okm := ev(t, e, x-h)
				if !okc || !okp || !okm {
					continue
				}
				fd := (p.v - m.v) / complex(2*h, 0)
				if cmplx.Abs(fd-c.d) > 1e-6*(1+cmplx.Abs(c.d)) {
					t.Errorf("%s evaluator: %q at %v: derivative %v, central difference %v", name, src, x, c.d, fd)
				}
			}
		}
	}
}

// (3a) A pole is a decline.
func TestRootSumEvaluatorsSecCscCotPolesDecline(t *testing.T) {
	poles := []struct {
		src string
		x   complex128
	}{
		{"sec(x)", complex(math.Pi/2, 0)},
		{"sec(x)", complex(-math.Pi/2, 0)},
		{"sec(x)", complex(3*math.Pi/2, 0)},
		{"csc(x)", 0},
		{"csc(x)", complex(math.Pi, 0)},
		{"cot(x)", 0},
		{"cot(x)", complex(math.Pi, 0)},
		{"sec(2*x)", complex(math.Pi/4, 0)},
		{"1/sec(x)+csc(x)", 0},
	}
	for _, p := range poles {
		e := d523Parse(t, p.src)
		if got, ok := d523Float64Eval(t, e, p.x); ok {
			t.Errorf("rsEval must decline %q at %v, got %v", p.src, p.x, got)
		}
	}
	// The 256-bit evaluator declines where the lifted sin or cos is exactly zero.
	for _, p := range []struct {
		src string
		x   complex128
	}{{"csc(x)", 0}, {"cot(x)", 0}, {"csc(x)^2", 0}} {
		e := d523Parse(t, p.src)
		if got, ok := d523BigEval(t, e, p.x); ok {
			t.Errorf("rsBigEnv must decline %q at %v, got %v", p.src, p.x, got)
		}
	}
}

// (3b) Whole-verifier tests: a root-sum answer with sec, csc or cot inside its logarithm. With
// r^2 + 1 = 0 and y = sec x, csc x, cot x one has
//
//	Sum_r (1/(2r)) log(y - r) = arctan(y)  (up to a constant),   so   D = y'/(1+y^2),
//
// and the integrands below are exactly those derivatives (for cot, y' = -csc^2 and 1 + cot^2 =
// csc^2, so the derivative is -1).
func TestRootSumRenderedVerifierSecCscCot(t *testing.T) {
	cases := []struct {
		name, fn, integrand, wrong string
	}{
		{"sec", "sec", "sec(x)*tan(x)/(1+sec(x)^2)", "-sec(x)*tan(x)/(1+sec(x)^2)"},
		{"csc", "csc", "-csc(x)*cot(x)/(1+csc(x)^2)", "csc(x)*cot(x)/(1+csc(x)^2)"},
		{"cot", "cot", "-1", "1"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			answer := "Σ_{r: r^2+1 = 0} ((1)/(2*r))*log(" + tc.fn + "(x)-r)"
			if v := verifyRenderedRootSumNumeric(tc.integrand, answer, "x"); v != renderedMatch {
				t.Errorf("verifyRenderedRootSumNumeric(%q, %q) = %v, want Match", tc.integrand, answer, v)
			}
			if v := verifyRenderedRootSumNumeric(tc.wrong, answer, "x"); v != renderedMismatch {
				t.Errorf("verifyRenderedRootSumNumeric(%q, %q) = %v, want Mismatch", tc.wrong, answer, v)
			}
			// The same through an argument that is not the bare variable.
			shifted := strings.ReplaceAll(answer, "(x)-r", "(2*x+1)-r")
			integrand2 := strings.ReplaceAll(tc.integrand, "(x)", "(2*x+1)")
			// d/dx F(2x+1) = 2 F'(2x+1): scale the integrand by 2.
			if v := verifyRenderedRootSumNumeric("2*("+integrand2+")", shifted, "x"); v != renderedMatch {
				t.Errorf("verifyRenderedRootSumNumeric(2*(%q), %q) = %v, want Match", integrand2, shifted, v)
			}
			if v := verifyRenderedRootSumNumeric(integrand2, shifted, "x"); v != renderedMismatch {
				t.Errorf("verifyRenderedRootSumNumeric(%q, %q) = %v, want Mismatch (missing factor 2)", integrand2, shifted, v)
			}
		})
	}
}
