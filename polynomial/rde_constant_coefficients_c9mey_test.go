package polynomial

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-c9mey: RUBI 4.1.2.1 line 806, (a+b*sin(e+f*x))^m/(c+d*sin(e+f*x))^3, ran past five minutes.
// Its half-angle image has a tangent t with Dt and all coefficients of the Risch equation in Q(params)[t], and SPDE's
// extended-Euclidean step over those seven parameters took 37 s, four times over. The coefficient system
// (rde_constant_coefficients.go) decides the same equation in milliseconds.

// c9meyTrigRows are the row and variations: another denominator power, cos, a hyperbolic sine, a numerator factor, and
// numeric coefficients. RUBI answers the family "Unintegrable". What is pinned is that the request ends, and with the
// proof that there is no elementary antiderivative for generic parameters (Ferratica-zm7jq). By hand, with
// s = sin(e+f*x) or cos(e+f*x): the integrand is (a+b*s)^m times an algebraic differential with a pole of order n = 2 or 3
// at c+d*s = 0, and the residue there is a polynomial in m of degree n-1 with leading coefficient (b/(a-b*c/d))^(n-1)/(n-1)!
// times a nonzero factor. It is not zero for generic m, and no logarithm can carry the factor (a+b*s)^m.
var c9meyTrigRows = []struct {
	integrand string
	params    []string
}{
	{"(a+b*sin(e+f*x))^m/(c+d*sin(e+f*x))^3", []string{"a", "b", "c", "d", "e", "f", "m"}},
	{"(a+b*sin(e+f*x))^m/(c+d*sin(e+f*x))^2", []string{"a", "b", "c", "d", "e", "f", "m"}},
	{"(a+b*cos(e+f*x))^m/(c+d*cos(e+f*x))^3", []string{"a", "b", "c", "d", "e", "f", "m"}},
	{"(a+b*sin(e+f*x))^m*sin(e+f*x)/(c+d*sin(e+f*x))^3", []string{"a", "b", "c", "d", "e", "f", "m"}},
	{"(1+2*sin(x))^m/(3+sin(x))^3", []string{"m"}},
}

func init() {
	for i, tc := range c9meyTrigRows {
		BLRegisterSubprocCase(fmt.Sprintf("symbolic-power-sine-pole-c9mey-%d", i), func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{Params: tc.params, AllowSplit: true, AllowHeuristics: true, Verify: true})
			if err != nil || out == nil {
				t.Fatalf("%s: %v", tc.integrand, err)
			}
			if out.Status != IntegrationStatusNonElementary || classifyIntegrationOutcomeSemantics(out) != IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: status %s (%s), %q; want the proof that there is no elementary antiderivative",
					tc.integrand, out.Status, classifyIntegrationOutcomeSemantics(out), out.Formatted)
			}
		})
	}
}

func TestSymbolicPowerOfSineOverPowerTerminates(t *testing.T) {
	for i := range c9meyTrigRows {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			BLRunBounded(t, fmt.Sprintf("symbolic-power-sine-pole-c9mey-%d", i), loadbudget.Scale(60*time.Second))
		})
	}
}

// c9meyRF reads an element of Q(p, q, m)(x, t). (mustParseRational is tied to the main variable t.)
func c9meyRF(t *testing.T, src string) *RationalFunc {
	t.Helper()
	return rjcsr3RF(t, NewFieldBuilderWithParams("x", []string{"t", "p", "q", "m"}), src)
}

// c9meyMonomialD is the derivation of Q(params)(x)(t) with Dx = 1 and Dt = dt, or of Q(params)(t) when overX is
// false.
func c9meyMonomialD(t *testing.T, dt string, overX bool) *DiffOperator {
	t.Helper()
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"t": c9meyRF(t, dt)}, ConstantVars: map[string]bool{}}
	if overX {
		D.VarDeriv["x"] = rationalOne
	}
	for _, v := range []string{"p", "q", "m"} {
		D.VarDeriv[v] = rationalZero
		D.ConstantVars[v] = true
	}
	return D
}

// c9meyPolyT reads a polynomial in t (c9meyPoly is the one in x).
func c9meyPolyT(t *testing.T, src string) *PolyOverField {
	t.Helper()
	p, err := rationalToPolyOverFieldExact(c9meyRF(t, src), "t")
	if err != nil {
		t.Fatalf("%s: %v", src, err)
	}
	return p
}

// Where the coefficient system may replace SPDE. The refusals are the point: each one is an equation on which the
// system alone would give a wrong "no solution" or is not a system over K.
func TestConstantCoefficientOperatorScope(t *testing.T) {
	for _, tc := range []struct {
		name, dt string
		overX    bool
		A, B, C  string
		n        int
		ok       bool
	}{
		{"tangent over Q(x), injective", "t^2+1", true, "(t^2+1)*(t+p)", "m*t+q", "t", 2, true},
		{"exponential over Q(x), injective", "t", true, "(t+p)^2", "m*t+q", "t", 1, true},
		// D(p*x/(t^2+1)) + 2*t*p*x/(t^2+1) = p/(t^2+1). After the special denominator r = p*x solves
		// (t^2+1)*Dr = p*(t^2+1), and L = (t^2+1)^2*d/dt kills the constants.
		{"tangent over Q(x), constants in the kernel", "t^2+1", true, "t^2+1", "0", "p*(t^2+1)", 0, false},
		// L(t-p) = 0 and q = x*(t-p) is the solution.
		{"tangent over Q(x), t-p in the kernel", "t^2+1", true, "(t-p)*(t^2+2)", "-(t^2+2)*(t^2+1)", "(t-p)^2*(t^2+2)", 1, false},
		// Over a field of constants the equation is the system, kernel or not.
		{"tangent over constants, t-p in the kernel", "t^2+1", false, "(t-p)*(t^2+2)", "-(t^2+2)*(t^2+1)", "(t-p)^2*(t^2+2)", 1, true},
		{"coefficient depends on x", "t^2+1", true, "(t^2+1)*(t+p)", "m*t+x", "t", 2, false},
		{"right side depends on x", "t^2+1", true, "(t^2+1)*(t+p)", "m*t+q", "x*t", 2, false},
		{"Dt depends on x", "x*(t^2+1)", true, "(t^2+1)*(t+p)", "m*t+q", "t", 2, false},
		// Example 6.4.1 (p.203) has coefficients in Q: the book's SPDE decides it.
		{"tangent over Q(x), no parameter", "t^2+1", true, "t^2", "t^3-2*t^2+t", "t", 0, false},
		{"exponential over Q(x), no parameter", "t", true, "(t+1)^2", "3*t+1", "t", 1, false},
		{"tangent over Q(x), the only parameter in Dt", "p*(t^2+1)", true, "(t+1)^2", "3*t+1", "t", 1, true},
		{"base case over constants, no parameter", "1", false, "(t+1)^2", "3*t+1", "t", 1, true},
		{"SPDE can take a step", "t^2+1", true, "t+p", "m*t+q", "t", 1, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			d, err := newRDEDriverForStep(c9meyMonomialD(t, tc.dt, tc.overX), nil, "t")
			if err != nil {
				t.Fatal(err)
			}
			if d.k.base != tc.overX || d.k.constant == tc.overX {
				t.Fatalf("coefficient field: base=%v constant=%v", d.k.base, d.k.constant)
			}
			op, ok := d.constantCoefficientOperator(c9meyPolyT(t, tc.A), c9meyPolyT(t, tc.B), c9meyPolyT(t, tc.C), tc.n)
			if ok != tc.ok {
				t.Fatalf("ok = %v, want %v", ok, tc.ok)
			}
			if !ok {
				return
			}
			if want := c9meyPolyT(t, "("+tc.A+")*("+tc.dt+")"); !normalizePolyOverFieldInput(op.Sub(want)).IsZero() {
				t.Fatalf("operator %v, want A*Dt = %v", op, want)
			}
		})
	}
}

// Whole equations Dy + f*y = g through the driver. Every solution is checked by hand.
func TestRischDEConstantCoefficientMonomial(t *testing.T) {
	for _, tc := range []struct {
		name, dt, f, g, want string // want = "" is a proof of "no solution"
	}{
		// The solution contains x although f, g and Dt do not.
		{"x in the solution", "t^2+1", "2*t", "1/(t^2+1)", "x/(t^2+1)"},
		{"x in the solution, parameter", "t^2+1", "2*t", "p/(t^2+1)", "p*x/(t^2+1)"},
		// y = 1/(t-p)^2: Dy = -2*(t^2+1)/(t-p)^3.
		{"symbolic pole, solvable", "t^2+1", "m*(t^2+1)/(t-q)", "-2*(t^2+1)/(t-p)^3+m*(t^2+1)/((t-q)*(t-p)^2)", "1/(t-p)^2"},
		{"symbolic pole, unsolvable", "t^2+1", "m*(t^2+1)/(t-q)", "1/(t-p)^2", ""},
		// y = 1/(t+1)^2 with t = exp(x): Dy = -2*t/(t+1)^3.
		{"exponential, solvable", "t", "m*t/(t-q)", "-2*t/(t+1)^3+m*t/((t-q)*(t+1)^2)", "1/(t+1)^2"},
		{"exponential, unsolvable", "t", "m*t/(t-q)", "1/(t+1)^2", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			y, decision, reason, cert, err := rischDEChapter6(c9meyRF(t, tc.f), c9meyRF(t, tc.g),
				c9meyMonomialD(t, tc.dt, true), nil, "t", 0)
			if err != nil {
				t.Fatal(err)
			}
			if tc.want == "" {
				if decision != rdeDecidedNoSolution || cert == nil {
					t.Fatalf("decision %v (%s), y = %v, certificate %v; want a certified \"no solution\"", decision, reason, y, cert)
				}
				return
			}
			if decision != rdeSolved {
				t.Fatalf("decision %v (%s), want y = %s", decision, reason, tc.want)
			}
			if !y.Sub(c9meyRF(t, tc.want)).Simplify().IsZero() {
				t.Fatalf("y = %v, want %s", y, tc.want)
			}
		})
	}
}

// Steps mode over Q(params)(x): the recorded step and the certificate name the operator that was solved and the
// injectivity that makes the coefficients of q constant. Over a field of constants neither is needed.
func TestConstantCoefficientStepNamesInjectivity(t *testing.T) {
	for _, tc := range []struct {
		name, f, g string
		solvable   bool
	}{
		{"unsolvable", "m*(t^2+1)/(t-q)", "1/(t-p)^2", false},
		{"solvable", "m*(t^2+1)/(t-q)", "-2*(t^2+1)/(t-p)^3+m*(t^2+1)/((t-q)*(t-p)^2)", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fb := NewFieldBuilderWithParams("x", []string{"m", "p", "q"})
			if _, _, err := fb.Field.AddTanExtension(rjcsr3RF(t, fb, "x"), "t"); err != nil {
				t.Fatal(err)
			}
			fb.Field.steps = newStepRecorder()
			res := rdeSolve(t, fb, tc.f, tc.g)
			if res.HasSolution != tc.solvable {
				t.Fatalf("HasSolution = %v, certificate %v", res.HasSolution, res.Certificate)
			}
			step := rdeRecordedStep(t, fb.Field, "rde.spde")
			if !strings.Contains(step.Deviation, "injective") {
				t.Fatalf("deviation %q", step.Deviation)
			}
			if line := rdeWorkLine(t, step, "L(q) = "); !strings.Contains(line, "injective") {
				t.Fatalf("work line %q", line)
			}
			if !tc.solvable && (res.Certificate == nil || !strings.Contains(res.Certificate.Step, "coefficient comparison") ||
				!strings.Contains(res.Certificate.Theorem, "injectivity")) {
				t.Fatalf("certificate %v", res.Certificate)
			}
		})
	}
	fb := rjcsr3Field(t, "base")
	if res := rdeSolve(t, fb, "1", "1/x^2"); res.Certificate == nil || strings.Contains(res.Certificate.Theorem, "injectivity") {
		t.Fatalf("base case: certificate %v", res.Certificate)
	}
}

// Differential test against SPDE: the same verdict and the same solution on random equations with coefficients in
// Q(p, q)[t], for a tangent, an exponential and a nonlinear monomial over Q(x). Half are built from a solution.
func TestConstantCoefficientSystemMatchesSPDE(t *testing.T) {
	rng := rand.New(rand.NewSource(20261203))
	coeff := func() string { return []string{"0", "1", "-1", "2", "p", "-3", "q", "p-q"}[rng.Intn(8)] }
	polyOf := func(deg int) string {
		parts := []string{fmt.Sprintf("t^%d", deg)}
		for j := deg - 1; j >= 0; j-- {
			parts = append(parts, fmt.Sprintf("(%s)*t^%d", coeff(), j))
		}
		return strings.Join(parts, "+")
	}
	solved, refuted, kernels := 0, 0, 0
	for round := 0; round < 150; round++ {
		dt := []string{"t^2+1", "t", "t^3-t"}[round%3]
		D := c9meyMonomialD(t, dt, true)
		d, err := newRDEDriverForStep(D, nil, "t")
		if err != nil {
			t.Fatal(err)
		}
		n := rng.Intn(3)
		A, B := c9meyPolyT(t, polyOf(n+1+rng.Intn(2))), c9meyPolyT(t, polyOf(rng.Intn(4)))
		C := c9meyPolyT(t, polyOf(rng.Intn(5)))
		if rng.Intn(2) == 0 {
			q := c9meyPolyT(t, polyOf(n))
			dq, err := D.DerivPolyOverField(q)
			if err != nil {
				t.Fatal(err)
			}
			C = normalizePolyOverFieldInput(A.Mul(dq).Add(B.Mul(q)))
		}
		if C.IsZero() {
			continue
		}
		label := fmt.Sprintf("round %d: Dt = %s, (%v)*Dq + (%v)*q = %v, deg q <= %d", round, dt, A, B, C, n)
		op, ok := d.constantCoefficientOperator(A, B, C, n)
		if !ok {
			kernels++
			continue
		}
		got, has, decided := solveConstantBaseRDEByCoefficients(op, B, C, "t", n)
		if !decided {
			t.Fatalf("%s: the system is not decided", label)
		}
		want, wantHas := c9meySPDE(t, d, A, B, C, n)
		if has != wantHas {
			t.Fatalf("%s: hasSolution = %v, SPDE says %v", label, has, wantHas)
		}
		// The elimination alone: the specialization test in front of it decides the unsolvable systems of this sample.
		if _, decision := solveBaseRDETopDown(baseRDEColumns(op, B, "t", n), C, max(op.Degree()-1, c9meyDegree(B))); decision == rdeUndecided || (decision == rdeSolved) != wantHas {
			t.Fatalf("%s: the elimination alone gives decision %v, SPDE hasSolution = %v", label, decision, wantHas)
		}
		if !has {
			refuted++
			continue
		}
		solved++
		if !normalizePolyOverFieldInput(got.Sub(want)).IsZero() {
			t.Fatalf("%s: q = %v, SPDE gives %v", label, got, want)
		}
	}
	if solved < 40 || refuted < 40 || kernels > 20 {
		t.Fatalf("the sample is one-sided: %d solvable, %d refuted, %d refused", solved, refuted, kernels)
	}
}

// c9meySPDE solves A*Dq + B*q = C, deg q <= n, by steps 4 and 5 of the driver.
func c9meySPDE(t *testing.T, d *rdeDriver, A, B, C *PolyOverField, n int) (*PolyOverField, bool) {
	t.Helper()
	spde, err := SPDEWithField(A, B, C, d.D, d.t, n, nil)
	if err != nil {
		t.Fatal(err)
	}
	if !spde.HasSolution {
		return nil, false
	}
	h, decision, err := d.polyRDE(spde.BBar, spde.CBar, spde.M)
	if err != nil || (decision != rdeSolved && decision != rdeDecidedNoSolution) {
		t.Fatalf("PolyRischDE: decision %v, err %v", decision, err)
	}
	if decision == rdeDecidedNoSolution {
		return nil, false
	}
	return normalizePolyOverFieldInput(spde.Alpha.Mul(h).Add(spde.Beta)), true
}
