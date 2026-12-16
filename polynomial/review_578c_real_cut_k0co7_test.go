package polynomial

// Ferratica-k0co7: the real axis is part of the domain.
//
// Semantics (decided by the project, 2026-11-06): variables and parameters are REAL, functions take
// their principal complex values (sqrt of a negative real is +i*sqrt|R|, the top of the cut,
// Corless-Jeffrey p.28), and an antiderivative, a simplification or a verification identity must hold
// at EVERY real x where both sides are defined, including the real intervals where a radicand is
// negative: there the integrand lies on a branch cut, which no open cell of the x-plane contains.
//
// The open-CAD component analysis of Ferratica-81g2 only considered open regions of C, so it
// accepted candidates that are wrong on such intervals:
//
//   - verify(sqrt(1/x), 2*sqrt(x)) was accepted ("component sqrt(x) = -x*sqrt(1/x) fails but occurs
//     on no region of C"); D(2*sqrt(x)) = 1/sqrt(x) = -sqrt(1/x) for x < 0 (Corless-Jeffrey p.32,
//     Aslaksen test 3: sqrt(1/z) = exp(pi*i*K(-ln z))/sqrt(z), K(-ln z) = 1 exactly on z < 0).
//   - int sqrt(cot x)*sqrt(tan x) returned arctan(tan x) (derivative 1; the integrand is -1 wherever
//     tan x < 0), and int sqrt(cot x) + sqrt(tan x) was wrong at 5 of 11 real samples.
//   - normalizeForVerification still applied the unguarded sqrt(1/x) -> sqrt(1)/sqrt(x).

import (
	"math"
	"math/big"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"ferratica/ast"
)

// k0co7Split is the function-algebra split of expr and its realized components.
func k0co7Split(t *testing.T, expr string) (sqrtComponentSplit, map[int][]componentRealizationCell) {
	t.Helper()
	a := ve7d1Parse(t, expr)
	split, ok := computeSqrtComponentSplit(a, "x", radicalTransportParams("x", a))
	if !ok {
		t.Fatalf("%s: computeSqrtComponentSplit declined", expr)
	}
	realized, ok := realizedSqrtComponents(split)
	if !ok {
		t.Fatalf("%s: realizedSqrtComponents declined", expr)
	}
	return split, realized
}

// ---------------------------------------------------------------------------------------------
// (a) the real axis in the realization CAD
// ---------------------------------------------------------------------------------------------

// A component that occurs ONLY on the real axis is realized: sqrt(1/x) = -1/sqrt(x) exactly for
// x < 0. Every code-1 cell is a real-axis cell with x < 0 (the plane has none), every real cell of
// code 0 has x > 0, and the plane's code-0 cells are still there.
func TestRealizationFindsComponentsThatOccurOnlyOnTheRealAxis_k0co7(t *testing.T) {
	for _, tc := range []struct {
		expr     string
		radicand string // the real radicand whose sign decides eps: negative on code 1, positive on code 0
	}{
		{"sqrt(1/x) + 1/sqrt(x)", "x"},
		{"sqrt(1/(x+1)) + 1/sqrt(x+1)", "x+1"},
		{"sqrt(1/(2*x-3)) + 1/sqrt(2*x-3)", "2*x-3"},
		{"sqrt(1/(x^2-1)) + 1/sqrt(x^2-1)", "x^2-1"},
		{"sqrt(1/x)*sqrt(x)", "x"},
		{"sqrt(1/(x+1)) + sqrt(x+1)", "x+1"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			_, realized := k0co7Split(t, tc.expr)
			radicand := ve7d1Parse(t, tc.radicand)
			sign := func(c componentRealizationCell) float64 {
				uF, _ := c.u.Float64()
				v, err := ve7d1Eval(radicand, complex(uF, 0))
				if err != nil {
					t.Fatalf("radicand %s at %v: %v", tc.radicand, uF, err)
				}
				return real(v)
			}
			code1 := realized[1]
			if len(code1) == 0 {
				t.Fatalf("code 1 (the real-axis-only component) is not realized: codes %v", sortedCodes(realized))
			}
			for _, c := range code1 {
				if !c.onRealAxis || c.v.Sign() != 0 {
					t.Errorf("code 1 cell at x = %s is not a real-axis cell", c.u.RatString())
				}
				if sign(c) >= 0 {
					t.Errorf("code 1 cell at x = %s has radicand %s = %v >= 0", c.u.RatString(), tc.radicand, sign(c))
				}
			}
			planar, onAxis := 0, 0
			for _, c := range realized[0] {
				if c.onRealAxis {
					onAxis++
					if sign(c) <= 0 {
						t.Errorf("code 0 real cell at x = %s has radicand %s = %v <= 0", c.u.RatString(), tc.radicand, sign(c))
					}
				} else {
					planar++
				}
			}
			if planar == 0 || onAxis == 0 {
				t.Errorf("code 0 should keep its planar cells and gain real ones, got %d planar and %d real", planar, onAxis)
			}
		})
	}
}

// With a parameter the real-axis CAD runs over (a, x): the cells realizing eps = -1 satisfy a*x < 0.
func TestRealizationOnRealAxisIsParametric_k0co7(t *testing.T) {
	_, realized := k0co7Split(t, "sqrt(1/(a*x)) + 1/sqrt(a*x)")
	cells := realized[1]
	if len(cells) == 0 {
		t.Fatalf("code 1 is not realized: codes %v", sortedCodes(realized))
	}
	sawNegA, sawPosA := false, false
	for _, c := range cells {
		a, ok := c.params["a"]
		if !c.onRealAxis || !ok {
			t.Fatalf("code 1 cell without a real-axis flag or a binding for a: %+v", c)
		}
		if new(big.Rat).Mul(a, c.u).Sign() >= 0 {
			t.Errorf("code 1 cell has a = %s, x = %s: a*x >= 0", a.RatString(), c.u.RatString())
		}
		sawNegA = sawNegA || a.Sign() < 0
		sawPosA = sawPosA || a.Sign() > 0
	}
	if !sawNegA || !sawPosA {
		t.Errorf("a*x < 0 occurs for both signs of a; cells saw negative a: %v, positive a: %v", sawNegA, sawPosA)
	}
}

// Radicals that agree on the real axis keep their codes: nothing new is realized where K = 0
// (the real-axis CAD adds cells, never a spurious component).
func TestRealizationOnRealAxisAddsNoSpuriousComponent_k0co7(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want []int
	}{
		{"sqrt(1-x)*sqrt(1+x) + sqrt(1-x^2)", []int{0}},
		{"sqrt(1-a*x)*sqrt(1+a*x) + sqrt(1-a^2*x^2)", []int{0}},
		{"sqrt(x)*sqrt(x+1) + sqrt(x^2+x)", []int{0, 1}},
		{"sqrt(x^2)", []int{0, 1}},
	} {
		_, realized := k0co7Split(t, tc.expr)
		got := sortedCodes(realized)
		if len(got) != len(tc.want) {
			t.Errorf("%s: realized codes %v, want %v", tc.expr, got, tc.want)
			continue
		}
		for i := range got {
			if got[i] != tc.want[i] {
				t.Errorf("%s: realized codes %v, want %v", tc.expr, got, tc.want)
			}
		}
	}
}

// The exact evaluation reads a negative real radicand from above: sqrt(1/x)/(sqrt(x)/x) at x = -2 is -1.
func TestComponentEpsCodeAtReadsNegativeRealsFromAbove_k0co7(t *testing.T) {
	split, _ := k0co7Split(t, "sqrt(1/x) + sqrt(x)")
	deps := nonExactComponentDeps(split)
	if len(deps) != 1 {
		t.Fatalf("want one non-exact dependency, got %d", len(deps))
	}
	for _, tc := range []struct {
		x    int64
		code int
	}{{-2, 1}, {-1, 1}, {3, 0}, {1, 0}} {
		code, ok := componentEpsCodeAt(deps, "x", nil, gaussRat{re: big.NewRat(tc.x, 1), im: new(big.Rat)})
		if !ok || code != tc.code {
			t.Errorf("eps code at x = %d is %d (ok=%v), want %d", tc.x, code, ok, tc.code)
		}
	}
	// A radicand that vanishes has no decisive ratio.
	if _, ok := componentEpsCodeAt(deps, "x", nil, gaussRat{re: new(big.Rat), im: new(big.Rat)}); ok {
		t.Errorf("eps at x = 0 should be undecided")
	}
}

// The real-axis evaluator reads both sides of a tan sign change the same way. Without the snap,
// tan(x)^2 carries a rounding-level imaginary part for tan(x) < 0 and a negative zero from a
// negation lands on the lower side of the cut (verifyByComplexADAt's comment, Ferratica-qte3).
func TestRealAxisEvaluationSnapsNegativeZeroAndNoise_k0co7(t *testing.T) {
	radicand := ve7d1Parse(t, "sqrt(-5*tan(x)^2-1)")
	want := math.Sqrt(5*math.Pow(math.Tan(0.7), 2) + 1)
	for _, x := range []float64{0.7, -0.7} {
		env := map[string]complex128{"x": complex(x, 0), cdRealAxisKey: 0}
		got, err := cdEval(radicand, "x", env)
		if err != nil {
			t.Fatalf("cdEval at %v: %v", x, err)
		}
		if real(got.v) != 0 || math.Abs(imag(got.v)-want) > 1e-12 {
			t.Errorf("real-axis sqrt(-5*tan(x)^2-1) at x = %v is %v, want +%.12fi exactly", x, got.v, want)
		}
	}
	// sqrt of a negated positive: the negation is complex(-4, -0), which cmplx.Sqrt reads from below.
	neg := ve7d1Parse(t, "sqrt(-x)")
	got, err := cdEval(neg, "x", map[string]complex128{"x": complex(4, 0), cdRealAxisKey: 0})
	if err != nil || real(got.v) != 0 || imag(got.v) != 2 {
		t.Errorf("real-axis sqrt(-x) at x = 4 is %v (err %v), want +2i", got.v, err)
	}
}

// Negative control and positive controls of the real-axis comparison itself: the wrong answer is
// refuted exactly on the negative half line; the right ones are not refuted anywhere on the real line.
func TestRealAxisADRefutesTheWrongAnswerAndKeepsTheRightOnes_k0co7(t *testing.T) {
	neg := []complex128{complex(-6.3, 0), complex(-2.5, 0), complex(-0.55, 0)}
	pos := []complex128{complex(0.35, 0), complex(1.3, 0), complex(4.7, 0)}
	all := append(append([]complex128{}, neg...), pos...)

	wrong, err := verifyByComplexADAtRealAxis("2*sqrt(x)", "sqrt(1/x)", "x", nil, neg)
	if err != nil || wrong.checked != len(neg) || wrong.worst < 1 {
		t.Errorf("2*sqrt(x) against sqrt(1/x) on x < 0: worst %.3g over %d (err %v), want a disagreement of order 2", wrong.worst, wrong.checked, err)
	}
	right, err := verifyByComplexADAtRealAxis("2*sqrt(x)", "sqrt(1/x)", "x", nil, pos)
	if err != nil || right.checked != len(pos) || right.worst > 1e-9 {
		t.Errorf("2*sqrt(x) against sqrt(1/x) on x > 0: worst %.3g over %d (err %v), want agreement", right.worst, right.checked, err)
	}
	for _, tc := range []struct{ answer, integrand string }{
		{"2*x*sqrt(1/x)", "sqrt(1/x)"},
		{"2*sqrt(x)", "1/sqrt(x)"},
		{"2*sqrt(x)", "x/(x*sqrt(x))"},
		{"x*sqrt(1/x)*sqrt(x)", "sqrt(1/x)*sqrt(x)"},
		{"2*(x+1)*sqrt(1/(x+1))", "sqrt(1/(x+1))"},
	} {
		v, err := verifyByComplexADAtRealAxis(tc.answer, tc.integrand, "x", nil, all)
		if err != nil || v.checked < len(all)-1 || v.worst > 1e-9 {
			t.Errorf("control D(%s) = %s: worst %.3g over %d samples (err %v), want exact agreement on the whole real line", tc.answer, tc.integrand, v.worst, v.checked, err)
		}
	}
	if _, err := verifyByComplexADAtRealAxis("x", "1", "x", nil, []complex128{complex(1, 0.1)}); err == nil {
		t.Errorf("a sample off the real axis should be rejected by the real-axis verifier")
	}
}

// The witness search over the realizing cells: it finds a real witness for the wrong answer in the
// component that occurs only on the real axis, and none for the right answer in any component.
func TestRealizationWitnessSearchOnTheRealAxis_k0co7(t *testing.T) {
	split, realized := k0co7Split(t, "sqrt(1/x) + sqrt(x)")
	deps := nonExactComponentDeps(split)
	cells1 := realized[1]
	if len(cells1) == 0 {
		t.Fatalf("code 1 is not realized")
	}
	w, found := componentRealizationWitness(cells1, "2*sqrt(x)", "sqrt(1/x)", "x", deps, []int{-1})
	if !found {
		t.Fatalf("no witness for 2*sqrt(x) against sqrt(1/x) on the real-axis component")
	}
	if imag(w.point) != 0 || real(w.point) >= 0 {
		t.Errorf("witness %v should be a negative real", w.point)
	}
	if w.relErr < 1 {
		t.Errorf("witness relative error %.3g, want order 2", w.relErr)
	}
	// Positive control: the right answer has no witness in either component.
	for code, cells := range realized {
		eps := epsFromComponentCode(code, len(deps))
		if w, found := componentRealizationWitness(cells, "2*x*sqrt(1/x)", "sqrt(1/x)", "x", deps, eps); found {
			t.Errorf("2*x*sqrt(1/x) is right, yet component code %d has a witness at %v (rel. error %.3g)", code, w.point, w.relErr)
		}
	}
	// And in the plane component the wrong answer is right (x > 0 and off the axis): no witness there.
	if w, found := componentRealizationWitness(realized[0], "2*sqrt(x)", "sqrt(1/x)", "x", deps, []int{1}); found {
		t.Errorf("2*sqrt(x) is an antiderivative of sqrt(1/x) on the +1 component, yet a witness at %v was found", w.point)
	}
}

// ---------------------------------------------------------------------------------------------
// the verifier
// ---------------------------------------------------------------------------------------------

var k0co7Witness = regexp.MustCompile(`witness x = (-?[0-9.]+)`)

// Candidates that are wrong on a real interval are refuted with a real witness there.
func TestVerifyRefutesAntiderivativeWrongOnTheNegativeHalfLine_k0co7(t *testing.T) {
	for _, tc := range []struct {
		integrand, answer string
		below             float64 // the witness must lie below this value (the radicand is negative there)
	}{
		{"sqrt(1/x)", "2*sqrt(x)", 0},
		// The pair a pre-k0co7 test pinned as verified: 2*x*sqrt(1/x) is -2*sqrt(x) for x < 0.
		{"1/sqrt(x)", "2*x*sqrt(1/x)", 0},
		{"sqrt(1/(x+1))", "2*sqrt(x+1)", -1},
		// Variations: other affine radicands and scales, a shifted pole, a reciprocal inside a product.
		{"sqrt(1/(2*x-3))", "sqrt(2*x-3)", 1.5},
		{"sqrt(1/(x-2))", "2*sqrt(x-2)", 2},
		{"sqrt(1/(3*x+1))", "(2/3)*sqrt(3*x+1)", -1.0 / 3},
		{"x*sqrt(1/x)", "(2/3)*x*sqrt(x)", 0},
		// The answer that the old pipeline shipped for sqrt(1/x)*sqrt(x): wrong for x < 0.
		{"sqrt(1/x)*sqrt(x)", "x", 0},
		{"sqrt(1/(x+1))*sqrt(x+1)", "x", -1},
	} {
		tc := tc
		t.Run(tc.integrand+"|"+tc.answer, func(t *testing.T) {
			v := VerifyByDifferentiation(tc.integrand, tc.answer, "x")
			if v.AcceptsUncertified() {
				t.Fatalf("accepted (%v): %s", v.Kind(), v.Details)
			}
			if !v.Refuted() {
				t.Fatalf("not refuted, kind %v: %s", v.Kind(), v.Details)
			}
			m := k0co7Witness.FindStringSubmatch(v.Details)
			if m == nil {
				t.Fatalf("refuted without a witness: %s", v.Details)
			}
			x, err := strconv.ParseFloat(m[1], 64)
			if err != nil || !(x < tc.below) {
				t.Errorf("witness x = %s should be a real point below %v: %s", m[1], tc.below, v.Details)
			}
		})
	}
	// With a parameter: a*x < 0 is realized for both signs of a.
	if v := VerifyByDifferentiation("sqrt(1/(a*x))", "2*sqrt(a*x)/a", "x"); v.AcceptsUncertified() {
		t.Errorf("sqrt(1/(a*x)) against 2*sqrt(a*x)/a was accepted: %s", v.Details)
	}
}

// Controls: right answers stay accepted, with the certificate they had.
func TestVerifyKeepsRightReciprocalRadicalAnswers_k0co7(t *testing.T) {
	for _, tc := range []struct{ integrand, answer string }{
		{"sqrt(1/x)", "2*x*sqrt(1/x)"},
		{"1/sqrt(x)", "2*sqrt(x)"},
		{"sqrt(1/(x+1))", "2*(x+1)*sqrt(1/(x+1))"},
		{"sqrt(1/x)*sqrt(x)", "x*sqrt(1/x)*sqrt(x)"},
		{"sqrt(1/(x+1))*sqrt(x+1)", "x*sqrt(1/(x+1))*sqrt(x+1)"},
	} {
		v := VerifyByDifferentiation(tc.integrand, tc.answer, "x")
		if !v.AcceptsUncertified() || v.Refuted() {
			t.Errorf("control D(%s) = %s: %v: %s", tc.answer, tc.integrand, v.Kind(), v.Details)
		}
	}
	// The pair of Kummer-dependent radicals whose components all occur in the plane: unchanged.
	pair := "sqrt(x)*sqrt(x+1)"
	answer, err := IntegrateString(pair, "x")
	if err != nil {
		t.Fatalf("integrate(%s): %v", pair, err)
	}
	if v := VerifyByDifferentiation(pair, answer, "x"); !v.AcceptsUncertified() || v.Refuted() {
		t.Errorf("control D(%s) = %s: %v: %s", answer, pair, v.Kind(), v.Details)
	}
	// And that known-wrong answers of the plane analysis stay refuted (c3q0).
	if v := VerifyByDifferentiation("1/(sqrt(x+100)*sqrt(x+99))", "log(x + sqrt(x^2 + 199*x + 9900) + 199/2)", "x"); !v.Refuted() {
		t.Errorf("the merged-radical answer of c3q0 should stay refuted: %v: %s", v.Kind(), v.Details)
	}
}

// normalizeForVerification leaves sqrt(p/q) alone unless q is a positive number: the split
// sqrt(1/x) -> sqrt(1)/sqrt(x) is off by the sign -1 on x < 0. Whatever it returns denotes the same
// function as its input at every real x, including the negative ones.
func TestNormalizeForVerificationDoesNotSplitSqrtOfAReciprocal_k0co7(t *testing.T) {
	for _, tc := range []struct {
		in        string
		unchanged bool // the input is returned as it is: q is not a positive number
	}{
		{"sqrt(1/x)", true},
		{"sqrt(1/(x+1))", true},
		{"sqrt((x+1)/x)", true},
		{"sqrt(x/(x+1))", true},
		{"cos(x)*sqrt(1/sin(x))", true},
		{"sqrt(x/4)", false},
		{"sqrt((x+1)/3)", false},
	} {
		in := ve7d1Parse(t, tc.in)
		out := normalizeForVerification(in, "x")
		text := strings.TrimSpace(formatExpr(out))
		if tc.unchanged && strings.Join(strings.Fields(text), "") != strings.Join(strings.Fields(tc.in), "") {
			t.Errorf("normalizeForVerification(%s) = %s: a sqrt of a non-numeric quotient was rewritten", tc.in, text)
		}
		for _, x := range []float64{-3.5, -1.7, -0.4, 0.6, 2.5} {
			a, errA := ve7d1Eval(in, complex(x, 0))
			b, errB := ve7d1Eval(out, complex(x, 0))
			if errA != nil || errB != nil {
				continue
			}
			if d := a - b; math.Hypot(real(d), imag(d)) > 1e-12 {
				t.Errorf("normalizeForVerification(%s) = %s differs at x = %v: %v against %v", tc.in, text, x, a, b)
			}
		}
	}
}

// ---------------------------------------------------------------------------------------------
// (b) the integrator
// ---------------------------------------------------------------------------------------------

// The rewrite of the integrand: sqrt(W) -> eps/sqrt(Z), eps a fresh name.
func TestReciprocalSignPlanRewritesTheReciprocalRadical_k0co7(t *testing.T) {
	for _, tc := range []struct {
		in, rewritten string
	}{
		{"sqrt(cot(x))*sqrt(tan(x))", "epsRecip/sqrt(tan(x))*sqrt(tan(x))"},
		{"sqrt(cot(x))+sqrt(tan(x))", "epsRecip/sqrt(tan(x))+sqrt(tan(x))"},
		{"sqrt(1/tan(x))+sqrt(tan(x))", "epsRecip/sqrt(tan(x))+sqrt(tan(x))"},
		{"cos(x)*sqrt(1/sin(x))+cos(x)*sqrt(sin(x))", "cos(x)*epsRecip/sqrt(sin(x))+cos(x)*sqrt(sin(x))"},
		{"sqrt(cot(2*x))*sqrt(tan(2*x))", "epsRecip/sqrt(tan(2*x))*sqrt(tan(2*x))"},
	} {
		plan, ok := planReciprocalRadicalSign(ve7d1Parse(t, tc.in), "x", nil)
		if !ok {
			t.Errorf("%s: no plan", tc.in)
			continue
		}
		if got := strings.Join(strings.Fields(formatExpr(plan.rewritten)), ""); got != strings.Join(strings.Fields(tc.rewritten), "") {
			t.Errorf("%s: rewritten to %s, want %s", tc.in, got, tc.rewritten)
		}
	}
	// A name that is already in use is not reused; declared parameters keep their place.
	plan, ok := planReciprocalRadicalSign(ve7d1Parse(t, "epsRecip*sqrt(cot(x))+sqrt(tan(x))"), "x", []string{"epsRecip"})
	if !ok || plan.groups[0].sym == "epsRecip" || len(plan.params) != 2 || plan.params[0] != "epsRecip" || plan.params[1] != plan.groups[0].sym {
		t.Errorf("a taken name must not be reused: %+v (ok=%v)", plan, ok)
	}
	// Nothing to do: a single radical, unrelated radicals, a parameter-only pair; and a half-integer
	// power of a paired radicand, which the sqrt-call substitution would leave behind.
	for _, in := range []string{"sqrt(cot(x))", "sqrt(tan(x))+sqrt(sin(x))", "sqrt(a)+sqrt(1/a)", "sqrt(tan(x))+sqrt(cot(x))+cot(x)^(3/2)"} {
		if plan, ok := planReciprocalRadicalSign(ve7d1Parse(t, in), "x", nil); ok {
			t.Errorf("%s: unexpected plan %s", in, formatExpr(plan.rewritten))
		}
	}
}

// k0co7Row is one integrand with real points on both signs of the radicand that decides its sign.
type k0co7Row struct {
	integrand string
	radicand  string
	xs        []complex128
	required  bool // the row must be answered (a decline is a failure), not merely not-wrong
}

func k0co7Rows() []k0co7Row {
	trig1 := append(ve7d1Reals(0.4, 1.3, 2.0, 2.6, 3.0), complex(2.0, 0.3), complex(2.0, -0.3), complex(0.4, 0.3), complex(-1.1, 0.2), complex(2.6, -0.15))
	trig2 := append(ve7d1Reals(0.4, 1.3, 2.0, 2.6, 3.0), complex(1.0, 0.15), complex(1.0, -0.15), complex(0.2, 0.15), complex(-0.55, 0.1))
	wide := append(ve7d1Reals(0.3, 0.9, 1.7, 2.2, 2.9, 3.7, 4.4, 5.3, -0.8, -2.0, -2.6), complex(2.0, 0.3), complex(-1.1, -0.2), complex(4.0, 0.25))
	sin1 := append(ve7d1Reals(0.4, 1.3, 2.0, 3.5, 4.0, 5.0, -0.6, -2.0), complex(4.0, 0.3), complex(-1.0, -0.2))
	rat := append(ve7d1Reals(-2.5, -0.5, 0.7, 3), complex(-2.5, 0.3), complex(1.5, -0.2), complex(-0.5, -0.1))
	rat1 := append(ve7d1Reals(-3.5, -2.5, -1.4, -0.5, 0.7, 3), complex(-2.5, 0.3), complex(1.5, -0.2), complex(-1.4, -0.1))
	return []k0co7Row{
		// The rows of the report.
		{"sqrt(cot(x))*sqrt(tan(x))", "tan(x)", trig1, true},
		{"sqrt(cot(x))+sqrt(tan(x))", "tan(x)", trig1, true},
		{"sqrt(cot(2*x))*sqrt(tan(2*x))", "tan(2*x)", trig2, true},
		{"sqrt(1/x)*sqrt(x)", "x", rat, true},
		{"sqrt(1/(x+1))+sqrt(x+1)", "x+1", rat1, true},
		// Variations of the family: other spellings of the reciprocal, other arguments and other
		// radicands, a product with a factor, the rational pair without the product.
		{"sqrt(1/tan(x))*sqrt(tan(x))", "tan(x)", trig1, false},
		{"sqrt(cot(x))*sqrt(tan(x))*cos(x)", "tan(x)", trig1, false},
		{"sqrt(cot(3*x+1))*sqrt(tan(3*x+1))", "tan(3*x+1)", wide, false},
		{"sqrt(cot(x/2))+sqrt(tan(x/2))", "tan(x/2)", wide, false},
		{"cos(x)*sqrt(1/sin(x))+cos(x)*sqrt(sin(x))", "sin(x)", sin1, false},
		{"sqrt(1/sin(x))*sqrt(sin(x))*cos(x)", "sin(x)", sin1, false},
		{"sqrt(1/x)+sqrt(x)", "x", rat, false},
		{"sqrt(1/(2*x+3))*sqrt(2*x+3)", "2*x+3", append(ve7d1Reals(-4.5, -2.5, -1.7, -0.5, 0.7, 3), complex(-2.5, 0.3)), false},
		{"x*sqrt(1/x)*sqrt(x)", "x", rat, false},
	}
}

// Integration returns an antiderivative on every real interval and off the real axis, or declines.
func TestIntegrateReciprocalRadicalPairIsRightOnEveryRealInterval_k0co7(t *testing.T) {
	for _, row := range k0co7Rows() {
		row := row
		t.Run(strings.NewReplacer("/", "_", "*", "x", "(", "_", ")", "_", "^", "p", "+", "plus").Replace(row.integrand), func(t *testing.T) {
			ve7d1BothSigns(t, row.radicand, row.xs)
			got, err := IntegrateString(row.integrand, "x")
			if err != nil {
				t.Fatalf("integrate(%s): %v", row.integrand, err)
			}
			lower := strings.ToLower(got)
			if strings.Contains(lower, "non-elementary") || strings.Contains(lower, "undecided") || strings.TrimSpace(got) == "" {
				if row.required {
					t.Fatalf("integrate(%s) = %q: no formula", row.integrand, got)
				}
				t.Logf("integrate(%s) declined (%q): never a wrong answer", row.integrand, got)
				return
			}
			if strings.Contains(got, "epsRecip") {
				t.Errorf("integrate(%s) = %s: the internal sign symbol leaked", row.integrand, got)
			}
			if bad := ve7d1Mismatches(t, row.integrand, got, row.xs); len(bad) != 0 {
				t.Errorf("integrate(%s) = %s\nD(answer) differs from the integrand at:\n  %s", row.integrand, got, strings.Join(bad, "\n  "))
			}
		})
	}
}

// The three trig rows with a closed form: the answer is the expected x*sqrt(cot x)*sqrt(tan x) up
// to an equivalent spelling, which the real-line evaluation decides; it must not be the merged
// arctan(tan(x)) that has derivative 1 where the integrand is -1.
func TestIntegrateSqrtCotTimesSqrtTanIsNotTheMergedAnswer_k0co7(t *testing.T) {
	merged := "arctan(tan(x))"
	pts := ve7d1Reals(2.0, 2.6, 3.0)
	if bad := ve7d1Mismatches(t, "sqrt(cot(x))*sqrt(tan(x))", merged, pts); len(bad) != 3 {
		t.Fatalf("the merged answer should be wrong at the three points with tan(x) < 0: %v", bad)
	}
	if bad := ve7d1Mismatches(t, "sqrt(cot(x))*sqrt(tan(x))", "x*sqrt(cot(x))*sqrt(tan(x))", append(pts, ve7d1Reals(0.4, 1.3)...)); len(bad) != 0 {
		t.Fatalf("the expected closed form disagrees with the integrand: %v", bad)
	}
	got, err := IntegrateString("sqrt(cot(x))*sqrt(tan(x))", "x")
	if err != nil {
		t.Fatalf("integrate: %v", err)
	}
	if strings.Contains(strings.ReplaceAll(got, " ", ""), merged) && !strings.Contains(got, "sqrt(cot(x))") {
		t.Errorf("integrate(sqrt(cot(x))*sqrt(tan(x))) = %s: the merged answer", got)
	}
	if !strings.Contains(got, "sqrt(cot(x))") || !strings.Contains(got, "sqrt(tan(x))") {
		t.Errorf("integrate(sqrt(cot(x))*sqrt(tan(x))) = %s: the answer should carry the integrand's own sign sqrt(cot(x))*sqrt(tan(x))", got)
	}
}

// The outcome of the route is a record of its own and says what it did.
func TestReciprocalSignRouteOutcome_k0co7(t *testing.T) {
	outcome, err := IntegrateExpr("sqrt(cot(x))*sqrt(tan(x))", "x", DefaultIntegrateOptions())
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr: %v", err)
	}
	if outcome.Status != IntegrationStatusSuccess {
		t.Errorf("status %v, want success (answer %s)", outcome.Status, outcome.Formatted)
	}
	if outcome.Certificate == nil || outcome.Certificate.Engine != "reciprocal-radical-sign" {
		t.Fatalf("certificate %+v, want the reciprocal-radical-sign route", outcome.Certificate)
	}
	if outcome.Certificate.Verification == nil || !outcome.Certificate.Verification.Certifies() {
		t.Errorf("the route's verification should certify: %+v", outcome.Certificate.Verification)
	}
	if !strings.Contains(outcome.Certificate.Reason, "eps") {
		t.Errorf("the reason should say what eps is: %s", outcome.Certificate.Reason)
	}
	if outcome.Expr != "sqrt(cot(x))*sqrt(tan(x))" {
		t.Errorf("the outcome's expression is %q, not the request", outcome.Expr)
	}
}

// The single-radical behaviour of radical_reciprocal_transport.go is untouched: no pair, no route.
func TestReciprocalSignRouteLeavesSingleRadicalsAlone_k0co7(t *testing.T) {
	for _, in := range []string{"sqrt(cot(x))", "sqrt(1/tan(x))", "cos(x)*sqrt(1/sin(x))", "sqrt(1/x)", "sqrt(tan(x))"} {
		if outcome, handled := integrateOverReciprocalRadicalSign(in, "x", DefaultIntegrateOptions()); handled {
			t.Errorf("%s: the route claimed a single radical: %+v", in, outcome)
		}
	}
}

// The guard withholds a merged answer that the real line refutes and leaves a right one alone.
func TestGuardReciprocalRadicalPairAnswer_k0co7(t *testing.T) {
	expr := "sqrt(cot(x))*sqrt(tan(x))"
	merged := guardReciprocalRadicalPairAnswer(expr, "x", &IntegrationOutcome{Expr: expr, Variable: "x", Formatted: "arctan(tan(x))", Status: IntegrationStatusSuccess}, nil)
	if merged.Formatted != UndecidedIntegralText || merged.Status != IntegrationStatusUnsupported {
		t.Errorf("the merged answer is shipped: %+v", merged)
	}
	if merged.Certificate == nil || merged.Certificate.Verification == nil || !merged.Certificate.Verification.Refuted() {
		t.Errorf("the withheld answer should carry the real-axis refutation: %+v", merged.Certificate)
	}
	right := &IntegrationOutcome{Expr: expr, Variable: "x", Formatted: "x*sqrt(cot(x))*sqrt(tan(x))", Status: IntegrationStatusSuccess}
	if got := guardReciprocalRadicalPairAnswer(expr, "x", right, nil); got != right {
		t.Errorf("a right answer was replaced: %+v", got)
	}
	// Integrands without a transcendental reciprocal pair are none of its business, even with a wrong answer.
	plain := &IntegrationOutcome{Expr: "sqrt(x)", Variable: "x", Formatted: "x", Status: IntegrationStatusSuccess}
	if got := guardReciprocalRadicalPairAnswer("sqrt(x)", "x", plain, nil); got != plain {
		t.Errorf("the guard fired without a reciprocal pair: %+v", got)
	}
}

// The restored answer is free of the sign symbol and uses only the integrand's own radicals.
func TestRestoreReciprocalSignSubstitutesTheProduct_k0co7(t *testing.T) {
	plan, ok := planReciprocalRadicalSign(ve7d1Parse(t, "sqrt(cot(x))*sqrt(tan(x))"), "x", nil)
	if !ok {
		t.Fatalf("no plan")
	}
	answer := ve7d1Parse(t, plan.groups[0].sym+"*x + "+plan.groups[0].sym+"^2")
	restored := strings.Join(strings.Fields(formatExpr(restoreReciprocalSign(answer, plan.groups))), "")
	want := "sqrt(cot(x))*sqrt(tan(x))*x+(sqrt(cot(x))*sqrt(tan(x)))^2"
	if restored != want {
		t.Errorf("restored %s, want %s", restored, want)
	}
	var walk func(ast.Expr) bool
	walk = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.Symbol:
			return n.Name == plan.groups[0].sym
		case *ast.BinaryExpr:
			return walk(n.Left) || walk(n.Right)
		case *ast.UnaryExpr:
			return walk(n.Expr)
		case *ast.CallExpr:
			for _, a := range n.Args {
				if walk(a) {
					return true
				}
			}
		}
		return false
	}
	if walk(restoreReciprocalSign(answer, plan.groups)) {
		t.Errorf("the sign symbol survived the restore")
	}
}

// ---------------------------------------------------------------------------------------------
// the label of the reciprocal-sign route follows the inner evidence, not the sample sweep
// ---------------------------------------------------------------------------------------------

// k0co7Inner is the inner outcome of the route for expr: the integrand with each sqrt(W) written as
// epsRecip/sqrt(Z), integrated with eps a generic constant.
func k0co7Inner(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	plan, ok := planReciprocalRadicalSign(ve7d1Parse(t, expr), "x", nil)
	if !ok {
		t.Fatalf("%s: no reciprocal-sign plan", expr)
	}
	inner, err := IntegrateExpr(strings.TrimSpace(formatExpr(plan.rewritten)), "x", DefaultIntegrateOptions())
	if err != nil || inner == nil {
		t.Fatalf("%s: inner integration failed: %v", expr, err)
	}
	return inner
}

// reciprocalSignRecord on stubbed inner outcomes: only a certificate that Certifies() for the inner
// answer itself transports; everything else is pending review (Verified = false), and a refutation
// declines.
func TestReciprocalSignRecordFollowsTheInnerEvidence_k0co7(t *testing.T) {
	stub := func(ver *VerificationResult, reason string, semantics IntegrationSemanticStatus) *IntegrationOutcome {
		return &IntegrationOutcome{
			Status: IntegrationStatusSuccess, Semantics: semantics, Formatted: "epsRecip*x",
			Certificate: &IntegrationCertificate{Verified: ver.Certifies(), Verification: ver, Reason: reason},
		}
	}
	certified := newVerified("exact transformation (stub)")
	rec, ok := reciprocalSignRecord(stub(certified, "", IntegrationSemanticProvedElementary))
	if !ok || !rec.Certifies() || rec.Kind() != VerdictVerified {
		t.Fatalf("a certified inner outcome must transport its certificate, got %v (ok=%v): %+v", rec.Kind(), ok, rec)
	}
	for _, want := range []string{"inner antiderivative certified for a generic constant eps", "locally constant", "specialisation is exact", "Thm 3.2.3/3.2.4", "exact transformation (stub)"} {
		if !strings.Contains(rec.Details, want) {
			t.Errorf("certified record Details should mention %q: %s", want, rec.Details)
		}
	}

	for _, tc := range []struct {
		name  string
		inner *IntegrationOutcome
	}{
		{"pending review", stub(pendingReviewRecord("legacy theorem text (stub)"), "", IntegrationSemanticElementaryPendingReview)},
		{"skipped", stub(newSkipped("skipped: stub"), "", IntegrationSemanticProvedElementary)},
		{"inconclusive", stub(newInconclusive(nil, "stub"), "", IntegrationSemanticProvedElementary)},
		{"route recomputation", stub(newRouteRecomputation("stub"), "", IntegrationSemanticElementaryPendingReview)},
		// A certified record that describes the PRE-transport string is no certificate of the one returned.
		{"record of another string", stub(newVerified("stub"), "the retained verification record (stub) is that of the pre-transport form", IntegrationSemanticProvedElementary)},
		// Certified, but the outcome itself is labelled pending review.
		{"label pending review", stub(newVerified("stub"), "", IntegrationSemanticElementaryPendingReview)},
		{"no certificate", &IntegrationOutcome{Status: IntegrationStatusSuccess, Formatted: "epsRecip*x"}},
		{"no outcome", nil},
	} {
		rec, ok := reciprocalSignRecord(tc.inner)
		if !ok {
			t.Errorf("%s: declined, but the answer should ship pending review", tc.name)
			continue
		}
		if rec.Certifies() || rec.Kind() != VerdictPendingReview || !rec.Unreviewed() || !rec.AcceptsUnskipped() || rec.Refuted() {
			t.Errorf("%s: want a non-certifying pending-review record that ships, got %v: %+v", tc.name, rec.Kind(), rec)
		}
		if successSemantics(rec) != IntegrationSemanticElementaryPendingReview {
			t.Errorf("%s: semantics %v, want elementary_pending_review", tc.name, successSemantics(rec))
		}
		if !strings.Contains(rec.Details, "not certified") || !strings.Contains(rec.Details, "evidence, not a certificate") {
			t.Errorf("%s: Details should say the inner answer is not certified and the samples are evidence: %s", tc.name, rec.Details)
		}
	}

	if _, ok := reciprocalSignRecord(stub(newRefuted(nil, "refuted: stub"), "", IntegrationSemanticProvedElementary)); ok {
		t.Errorf("a refuted inner outcome must decline")
	}
}

// Real case, certified inner: the integral of the constant eps carries an exact transformation
// certificate, so the answer ships Verified with the specialisation argument as its justification.
func TestReciprocalSignRouteShipsVerifiedWhenTheInnerOutcomeIsCertified_k0co7(t *testing.T) {
	for _, expr := range []string{
		"sqrt(cot(x))*sqrt(tan(x))",
		"sqrt(cot(2*x))*sqrt(tan(2*x))",
		"sqrt(1/tan(x))*sqrt(tan(x))",
		"sqrt(cot(3*x+1))*sqrt(tan(3*x+1))",
	} {
		inner := k0co7Inner(t, expr)
		if !reciprocalSignInnerCertifies(inner) {
			t.Fatalf("%s: precondition: the inner outcome should be certified (Verified=%v, %+v); pick another integrand", expr, inner.Certificate != nil && inner.Certificate.Verified, inner.Certificate)
		}
		outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
		if err != nil || outcome == nil || outcome.Certificate == nil {
			t.Fatalf("%s: IntegrateExpr: %v", expr, err)
		}
		cert := outcome.Certificate
		if cert.Engine != "reciprocal-radical-sign" {
			t.Fatalf("%s: engine %q, want the reciprocal-sign route (answer %s)", expr, cert.Engine, outcome.Formatted)
		}
		if !cert.Verified || !cert.Verification.Certifies() || outcome.Semantics != IntegrationSemanticProvedElementary || outcome.Status != IntegrationStatusSuccess {
			t.Errorf("%s: want Verified, proved_elementary, success; got Verified=%v kind=%v semantics=%v status=%v", expr, cert.Verified, cert.Verification.Kind(), outcome.Semantics, outcome.Status)
		}
		if !strings.Contains(cert.Verification.Details, "inner antiderivative certified for a generic constant eps") ||
			!strings.Contains(cert.Verification.Details, "specialisation is exact") {
			t.Errorf("%s: the record should name the transported certificate: %s", expr, cert.Verification.Details)
		}
	}
}

// Real case, uncertified inner: cos-free integrand sqrt(1/sin x)*sqrt(sin x)/(1+cos x) has an inner
// answer that only ships pending review (a legacy theorem text), so the outer answer is right at real
// x on both signs of sin x and is NOT refuted, but it is not labelled verified either.
func TestReciprocalSignRouteShipsPendingReviewWhenTheInnerOutcomeIsNotCertified_k0co7(t *testing.T) {
	expr := "sqrt(1/sin(x))*sqrt(sin(x))/(1+cos(x))"
	inner := k0co7Inner(t, expr)
	if reciprocalSignInnerCertifies(inner) {
		t.Fatalf("precondition: the inner outcome of %s is now certified (%+v); replace this example by an integrand whose inner outcome is not", expr, inner.Certificate)
	}
	outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil || outcome == nil || outcome.Certificate == nil {
		t.Fatalf("IntegrateExpr(%s): %v", expr, err)
	}
	cert := outcome.Certificate
	if cert.Engine != "reciprocal-radical-sign" {
		t.Fatalf("engine %q, want the reciprocal-sign route (answer %s)", cert.Engine, outcome.Formatted)
	}
	if cert.Verified || cert.Verification.Certifies() {
		t.Errorf("an uncertified inner outcome must not ship a certificate: Verified=%v kind=%v: %s", cert.Verified, cert.Verification.Kind(), cert.Verification.Details)
	}
	if cert.Verification.Kind() != VerdictPendingReview || cert.Verification.Refuted() || !cert.Verification.AcceptsUnskipped() {
		t.Errorf("want a pending-review record that ships and is not refuted, got %v: %s", cert.Verification.Kind(), cert.Verification.Details)
	}
	if outcome.Semantics != IntegrationSemanticElementaryPendingReview || outcome.Status != IntegrationStatusSuccess {
		t.Errorf("semantics %v status %v, want elementary_pending_review and success", outcome.Semantics, outcome.Status)
	}
	// Coverage is unchanged: the answer is still right on both signs of sin(x) and off the axis.
	xs := append(ve7d1Reals(0.4, 1.3, 2.0, 3.5, 4.0, 5.0, -0.6, -2.0), complex(4.0, 0.3), complex(-1.0, -0.2))
	ve7d1BothSigns(t, "sin(x)", xs)
	if bad := ve7d1Mismatches(t, expr, outcome.Formatted, xs); len(bad) != 0 {
		t.Errorf("answer %s differs from the integrand at:\n  %s", outcome.Formatted, strings.Join(bad, "\n  "))
	}
}

// Whatever route a row takes, the reciprocal-sign label equals the inner evidence.
func TestReciprocalSignLabelEqualsTheInnerEvidenceOnEveryRow_k0co7(t *testing.T) {
	for _, row := range k0co7Rows() {
		outcome, err := IntegrateExpr(row.integrand, "x", DefaultIntegrateOptions())
		if err != nil || outcome == nil || outcome.Certificate == nil || outcome.Certificate.Engine != "reciprocal-radical-sign" {
			continue // another route answered, or the row declined
		}
		inner := k0co7Inner(t, row.integrand)
		if got, want := outcome.Certificate.Verified, reciprocalSignInnerCertifies(inner); got != want {
			t.Errorf("%s: Certificate.Verified = %v, but the inner outcome's evidence says %v", row.integrand, got, want)
		}
		if !outcome.Certificate.Verified && outcome.Semantics != IntegrationSemanticElementaryPendingReview {
			t.Errorf("%s: an uncertified answer must be labelled pending review, got %v", row.integrand, outcome.Semantics)
		}
	}
}
