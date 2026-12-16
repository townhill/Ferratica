package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-py81. After Hermite-reducing a repeated origin pole, the symbolic Laurent
// route is left with a constant multiple of the primitive of 1/y, y^2 = A*x^2 + C. For A > 0 it
// wrote atanh(x*sqrt(A)/y)/sqrt(A), which is off the real branch by i*pi/2 whenever C < 0; it now
// writes log(x*sqrt(A) + y)/sqrt(A). For A < 0 it keeps arctan(x*sqrt(-A)/y)/sqrt(-A).
//
// A parameter is a symbol, so an answer must hold for EVERY value of it, not only positive ones.
// arcsin(x/a) for sqrt(a^2-x^2)/x^2 is the trap: it differentiates to sign(a)/sqrt(a^2-x^2). The
// derivative is therefore checked at parameter sets with both signs, and realness (a statement
// about presentation) only at positive ones.
//
// Each case also asserts that the Laurent route is the one answering: a green form check on some
// other route would prove nothing about this one.
func TestSymbolicQuadraticLaurentTailForm(t *testing.T) {
	type tailCase struct {
		integrand string
		want      string   // tail function that must appear
		forbid    []string // tail functions that must not
		realX     float64  // a real point inside the real domain for a=2, b=3
	}
	positive := map[string]float64{"a": 2, "b": 3}
	signs := []map[string]float64{positive, {"a": -3, "b": -2}, {"a": -2, "b": 3}, {"a": 3, "b": -2}}
	arctanForbid := []string{"arcsin", "atanh", "log"}
	logForbid := []string{"arcsin", "atanh", "arctan"}
	cases := []tailCase{
		// A < 0 for positive parameters: arctan, written in y, whatever square roots K holds.
		{"sqrt(a^2-x^2)/x^2", "arctan", arctanForbid, 1.1},
		{"(a^2-x^2)^(3/2)/x^2", "arctan", arctanForbid, 1.1},
		{"sqrt(a^2-b^2*x^2)/x^2", "arctan", arctanForbid, 0.4},
		{"sqrt(a^2-b*x^2)/x^2", "arctan", arctanForbid, 0.7},
		{"sqrt(b-b*x^2)/x^2", "arctan", arctanForbid, 0.6},
		{"sqrt(a-x^2)/x^2", "arctan", arctanForbid, 0.8},
		{"sqrt(a-b*x^2)/x^2", "arctan", arctanForbid, 0.5},
		{"sqrt(b-b^2*x^2)/x^2", "arctan", arctanForbid, 0.4},
		{"sqrt((a-b)^2-x^2)/x^2", "arctan", arctanForbid, 0.5},

		// A > 0 for positive parameters: log, real on the real branch for either sign of C.
		{"sqrt(x^2-a^2)/x^2", "log", logForbid, 3.0},
		{"(x^2-a^2)^(3/2)/x^2", "log", logForbid, 3.0},
		{"sqrt(x^2+a^2)/x^2", "log", logForbid, 1.5},
		{"sqrt(b^2*x^2-a^2)/x^2", "log", logForbid, 1.0},
		{"sqrt(b*x^2-a^2)/x^2", "log", logForbid, 2.0},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", DefaultIntegrateOptions())
			if err != nil || out == nil {
				t.Fatalf("integration failed: %v", err)
			}
			if out.Certificate == nil || out.Certificate.Method != "symbolic-quadratic-laurent-hermite-reduction" {
				method := "(nil certificate)"
				if out.Certificate != nil {
					method = out.Certificate.Method
				}
				t.Fatalf("answered by %s, not the Laurent route: %s", method, out.Formatted)
			}
			answer := out.Formatted
			if !strings.Contains(answer, tc.want+"(") {
				t.Errorf("tail is not %s: %s", tc.want, answer)
			}
			for _, f := range tc.forbid {
				if strings.Contains(answer, f+"(") {
					t.Errorf("tail uses %s: %s", f, answer)
				}
			}
			for _, params := range signs {
				assertRadicalPullbackDerivative(t, tc.integrand, answer, params)
			}
			assertRealOnRealBranch(t, answer, tc.realX, positive)
		})
	}
}

// assertRealOnRealBranch evaluates a primitive and its derivative at a real point inside the
// real domain of its radicals. A real antiderivative is real there; a form on the wrong branch
// (atanh of an argument above 1, say) carries a nonzero imaginary part.
func assertRealOnRealBranch(t *testing.T, answer string, x float64, params map[string]float64) {
	t.Helper()
	expr, errs := parser.Parse(answer)
	if len(errs) != 0 || expr == nil {
		t.Fatalf("cannot parse answer %q: %v", answer, errs)
	}
	env := map[string]complex128{"x": complex(x, 0)}
	for k, v := range params {
		env[k] = complex(v, 0)
	}
	val, err := cdEval(expr, "x", env)
	if err != nil {
		t.Fatalf("cannot evaluate %q at x=%v: %v", answer, x, err)
	}
	const tol = 1e-9
	if scale := 1 + cmplx.Abs(val.v); math.Abs(imag(val.v)) > tol*scale {
		t.Errorf("not real at x=%v: value %v, answer %s", x, val.v, answer)
	}
	if scale := 1 + cmplx.Abs(val.d); math.Abs(imag(val.d)) > tol*scale {
		t.Errorf("derivative not real at x=%v: %v, answer %s", x, val.d, answer)
	}
}
