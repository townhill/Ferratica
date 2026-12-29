package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-r5fpp. The independent refuter skipped every sample where the answer was undefined,
// so an answer undefined at EVERY sample gave "no counterexample", and the gate shipped it: an allowlisted
// route on its theorem text (step 4), an unreviewed one on its legacy text (4b), a sample (4c), and even the
// exact field certificate (3a), whose field normalization cancels what the shipped string divides by.
// occw3 (identical_zero_divisor.go) reads only divisors that are 0 as RATIONAL functions; these are 0
// through a non-rational identity, or only for one sign of a parameter.
//
// The cases below are 0 in float64 by construction, on every platform: a - a is exactly 0, exp(0) is exactly
// 1, and cos(pi/2) in float64 is 6.1e-17, below cdEval's pole threshold.
var r5fppUndefinedEverywhere = []struct {
	name, integrand, answer string
}{
	{"identity divisor", "1/(x+a)", "log(x+a) + log(x+b)/(exp(a-a) - 1)"},
	{"logarithm of a zero", "1/(x+a)", "log(x+a) + x*log(exp(a-a) - 1)"},
	{"negative power of a zero", "1/(x+a)", "log(x+a) + log(x+b)*(exp(a-a) - 1)^(-1/2)"},
	{"a pole for every x", "1/(x+a)", "log(x+a) + tan(pi/2)*log(x+b)"},
	{"a logarithmic branch point for every x", "1/(x+a)", "log(x+a) + x*arctanh(exp(a-a))"},
	// Undefined at every sample of ONE parameter sign: sqrt(a^2) + a is 0 for a < 0 (sqrt(fl(a*a)) = |a| in
	// binary64 round-to-nearest), and 2a for a > 0, where the answer is log(x+a) + 0 and correct.
	{"undefined for a < 0 only", "1/(x+a)", "log(x+a) + (sqrt(a^2) - a)/(sqrt(a^2) + a)*log(x+b)"},
}

// These shipped on the base (measured 2026-12-05 on darwin/arm64): their divisor is 0 by an identity that
// float64 may or may not reproduce exactly (exp(a)*exp(b) = exp(a+b), cosh^2 - sinh^2 = 1,
// log(exp(a)) = a for real a, sin^2 + cos^2 = 1). Where the divisor is exactly 0 at a binding and at its
// perturbed binding, the answer must be declined as unexamined; where it rounds to a nonzero residue, the
// case is the documented known limit (the answer is huge there, not undefined) and is only logged.
var r5fppUndefinedWhereFloatIsExact = []struct {
	name, integrand, answer, divisor string
}{
	{"exp product identity divisor", "1/(x+a)", "log(x+a) + log(x+b)/(exp(a)*exp(b) - exp(a+b))", "exp(a)*exp(b) - exp(a+b)"},
	{"hyperbolic Pythagoras divisor", "1/(x+a)", "log(x+a) + log(x+b)/(cosh(a)^2 - sinh(a)^2 - 1)", "cosh(a)^2 - sinh(a)^2 - 1"},
	{"logarithm of an identity zero", "1/(x+a)", "log(x+a) + x*log(exp(a)*exp(b) - exp(a+b))", "exp(a)*exp(b) - exp(a+b)"},
	{"log-exp identity divisor (field certificate on the base)", "1/(x+a)", "log(x+a) + log(x+b)/(log(exp(a)) - a)", "log(exp(a)) - a"},
	{"trigonometric Pythagoras divisor", "1/(x+a)", "log(x+a) + log(x+b)/(sin(a)^2 + cos(a)^2 - 1)", "sin(a)^2 + cos(a)^2 - 1"},
}

const r5fppTheorem = "a theorem statement the route would ship as its certificate"

func r5fppRequireUnexamined(t *testing.T, label string, d preExactDecision) {
	t.Helper()
	if d.Accepted {
		t.Fatalf("%s: shipped an answer whose value is undefined at every sample of a parameter binding: %s", label, d.Reason)
	}
	// A divisor that is 0 by the exact values of its constants is found without a sample (Ferratica-55txl), and
	// that is a refutation.
	if exact := d.Refuted && strings.Contains(d.Reason, undefinedAnswerWitness); !exact && (d.Refuted || !d.Unexamined) {
		t.Fatalf("%s: declined, but not as unexamined (refuted=%v unexamined=%v): %s", label, d.Refuted, d.Unexamined, d.Reason)
	}
	if !strings.Contains(d.Reason, "undefined") || strings.Contains(d.Reason, "found no counterexample") {
		t.Fatalf("%s: the reason must say the answer is undefined and claim no search: %s", label, d.Reason)
	}
}

// r5fppExactZeroAtABinding reports whether divisor is exactly 0 in cdEval at some refuter binding AND at
// that binding's perturbed binding: then the float64 evaluation reproduces the identity on this platform.
func r5fppExactZeroAtABinding(t *testing.T, divisor string) bool {
	t.Helper()
	e, errs := parser.Parse(divisor)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", divisor, errs)
	}
	names := radicalTransportParams("x", e)
	isZero := func(b map[string]complex128) bool {
		v, err := cdEval(e, "x", preExactEvalEnv("x", b, complex(0.35, 0.1)))
		return err == nil && v.v == 0
	}
	for _, b := range radicalTransportBindings(names) {
		if isZero(b) && isZero(preExactPerturbedBinding(b, names)) {
			return true
		}
	}
	return false
}

func r5fppGate(method, integrand, answer string) preExactDecision {
	return acceptPreExactCandidate(preExactAcceptance{
		Method: method, TheoremDetails: r5fppTheorem,
		Expr: integrand, Formatted: answer, Variable: "x",
	})
}

// Step (4): an allowlisted route with theorem text and no verification of its own.
func TestPreExactGateDeclinesAnswerUndefinedAtEverySampleR5fpp(t *testing.T) {
	if !soundPreExactTheorems["parameter-affine-descent"] {
		t.Fatalf("the test needs an allowlisted method")
	}
	for _, tc := range r5fppUndefinedEverywhere {
		r5fppRequireUnexamined(t, tc.name, r5fppGate("parameter-affine-descent", tc.integrand, tc.answer))
	}
	for _, tc := range r5fppUndefinedWhereFloatIsExact {
		if !r5fppExactZeroAtABinding(t, tc.divisor) {
			t.Logf("%s: float64 leaves a residue for %s at every binding on this platform (the known limit); not asserted", tc.name, tc.divisor)
			continue
		}
		r5fppRequireUnexamined(t, tc.name, r5fppGate("parameter-affine-descent", tc.integrand, tc.answer))
	}
}

// Every other road the gate had to ship the same strings: an unreviewed route on its legacy text (4b), a
// sampled check (4c), a check of the route's own that says verified (3), and the Verify-off service path.
// Step (2c) comes before the exact field certificate (3a) as well.
func TestPreExactGateDeclinesUndefinedAnswerOnEveryRoadR5fpp(t *testing.T) {
	for _, tc := range r5fppUndefinedEverywhere {
		roads := []struct {
			label string
			a     preExactAcceptance
		}{
			{"pending review (4b)", preExactAcceptance{Method: "r5fpp-unreviewed-route", TheoremDetails: r5fppTheorem}},
			{"instantiated sample (4c)", preExactAcceptance{Method: "r5fpp-unreviewed-route", Ver: newInstantiated("passed at two parameter tuples")}},
			{"numeric sample (4c)", preExactAcceptance{Method: "r5fpp-unreviewed-route", Ver: newNumericallyConsistent("finite differences agreed")}},
			{"route verified (3)", preExactAcceptance{Method: "parameter-affine-descent", TheoremDetails: r5fppTheorem, Ver: newVerified("symbolic difference simplified to 0")}},
		}
		for _, road := range roads {
			a := road.a
			a.Expr, a.Formatted, a.Variable = tc.integrand, tc.answer, "x"
			r5fppRequireUnexamined(t, tc.name+" / "+road.label, acceptPreExactCandidate(a))
		}
		opts := DefaultIntegrateOptions()
		opts.Verify = false
		if _, ok := acceptVerifyOptionalPreExact(opts, "r5fpp-unreviewed-route", r5fppTheorem, tc.integrand, tc.answer, "x", nil); ok {
			t.Fatalf("%s: the Verify-off path shipped an answer undefined at every sample of a binding", tc.name)
		}
	}
}

// The refuter reports the binding and the reason, and never calls it a refutation.
func TestPreExactRefuterReportsUnexaminedBindingR5fpp(t *testing.T) {
	const answer = "log(x+a) + (sqrt(a^2) - a)/(sqrt(a^2) + a)*log(x+b)"
	rep := preExactIndependentRefutationReport("1/(x+a)", answer, "x", nil)
	if rep.refuted || !rep.unexamined {
		t.Fatalf("refuted=%v unexamined=%v: the answer is undefined for a < 0 and correct for a > 0", rep.refuted, rep.unexamined)
	}
	for _, want := range []string{"division by zero", "a=-1.3", "22", "perturbed binding"} {
		if !strings.Contains(rep.unexaminedDetail, want) {
			t.Errorf("detail %q does not name %q", rep.unexaminedDetail, want)
		}
	}
	// The two-value API the final veto and the routes use is unchanged: refutation only.
	if refuted, detail := preExactIndependentRefutation("1/(x+a)", answer, "x", nil); refuted || detail != "" {
		t.Fatalf("an unexamined answer is not a refutation: %v %q", refuted, detail)
	}
}

// Controls: what must NOT be reported unexamined.
func TestPreExactRefuterKeepsPartlyUndefinedAnswersR5fpp(t *testing.T) {
	for _, tc := range []struct {
		name, integrand, answer string
	}{
		// Correct answers whose value is undefined at SOME samples where the integrand is defined:
		// exp(30*x) underflows below cdEval's 1e-13 divisor threshold for Re x < -1, and log(exp(30*x))
		// is "log at zero" there. The other samples agree.
		{"division by zero at some samples", "1/(x+a)", "log(x+a) + exp(30*x)/exp(30*x)"},
		{"log at zero at some samples", "1/(x+a)", "log(x+a) + log(exp(30*x)) - 30*x"},
		// A singularity of the DERIVATIVE only, at every sample: sqrt(a - a)*x is the constant 0, but
		// cdEval's dual part of sqrt at a constant 0 is 0/0. The answer has a value everywhere.
		{"derivative-only singularity everywhere", "1/(x+a)", "log(x+a) + sqrt(a - a)*x"},
		{"zero under a positive fractional power", "1/(x+a)", "log(x+a) + (a - a)^(3/2)*x"},
		{"finite branch point everywhere", "1/(x+a)", "log(x+a) + arcsin(exp(a-a))*x - pi/2*x"},
		// An evaluator limitation is not undefinedness: an unknown function is unsupported at every sample.
		{"unsupported function everywhere", "1/(x+a)", "log(x+a) + r5fppNoSuchFunction(a)"},
		// The integrand itself is undefined everywhere: no sample is informative, so nothing is claimed.
		{"integrand undefined everywhere", "arctanh(exp(a-a))/(x+a)", "log(x+a)*arctanh(exp(a-a))"},
		// Correct answers with poles and branch cuts.
		{"logarithm", "1/x", "log(x)"},
		{"pole", "1/(x-1)^2", "-1/(x-1)"},
		{"square root", "1/sqrt(x)", "2*sqrt(x)"},
		{"arcsine", "1/sqrt(1-x^2)", "arcsin(x)"},
		{"parametric arctangent", "1/(x^2+a)", "arctan(x/sqrt(a))/sqrt(a)"},
	} {
		rep := preExactIndependentRefutationReport(tc.integrand, tc.answer, "x", nil)
		if rep.unexamined {
			t.Errorf("%s: reported unexamined: %s", tc.name, rep.unexaminedDetail)
		}
		if rep.refuted {
			t.Errorf("%s: refuted: %s", tc.name, rep.detail)
		}
	}
	// And the correct ones still ship through the gate on an allowlisted route.
	for _, answer := range []string{"log(x+a) + exp(30*x)/exp(30*x)", "log(x+a) + log(exp(30*x)) - 30*x", "log(x+a) + sqrt(a - a)*x"} {
		d := r5fppGate("parameter-affine-descent", "1/(x+a)", answer)
		if !d.Accepted || d.Unexamined {
			t.Errorf("%s: a correct answer was declined: %s", answer, d.Reason)
		}
	}
}

// Correct answers that the evaluator or the binding makes undefined at EVERY informative sample. The
// confirmation (preExactUndefinedConfirmed) rescues both: the 256-bit evaluator has a value that agrees,
// or a perturbed binding of the same signs does.
func TestPreExactRefuterRescuesCoincidentalUndefinednessR5fpp(t *testing.T) {
	for _, tc := range []struct {
		name, integrand, answer string
	}{
		// -1.3 + -2.7 = -4 exactly in float64: m + n + 4 is 0 at the negative binding, so all 22 samples
		// divide by zero. The answer is correct for every m + n != -4.
		{"parameter sum hits an integer", "x^(m+n+3)", "x^(m+n+4)/(m+n+4)"},
		// 10*2.3 = 23 exactly in float64: 10*a - 23 is 0 at the positive binding.
		{"parameter multiple hits an integer", "x^(10*a-24)", "x^(10*a-23)/(10*a-23)"},
		// The two cases above are rescued by the 256-bit pass, whose exact sum of the float64 values is not
		// the integer (fl(-1.3) + fl(-2.7) = -4 - 2.2e-16). fl(2.3) + fl(3.7) is EXACTLY 6 (the rounding
		// errors cancel), so a + b - 6 is 0 at 256 bits too and only the perturbed binding rescues this one.
		{"parameter sum is an exact integer", "x^(a+b-7)", "x^(a+b-6)/(a+b-6)"},
		// The same with the divisor under a logarithm of x: the answer is undefined, not merely large.
		{"parameter sum under a log", "log(x)*x^(m+n+3)", "x^(m+n+4)*log(x)/(m+n+4) - x^(m+n+4)/(m+n+4)^2"},
		// E is a free symbol for FieldBuilder.buildSymbol, but cdEval reads it as Euler's number, the one
		// value where E - e is 0; at 256 bits too, so only freeing the spelling rescues it. The first is
		// TestHiddenZeroReadsSymbolsAsTheBuilderDoes's row, which the unconfirmed rule turned away.
		{"free spelling E pinned to Euler's number", "1/((x-E)*(x-exp(1)))", "1/(E - exp(1))*log(x - E) + (-1)/(E - exp(1))*log(x - exp(1))"},
		{"free spelling E beside Euler's e", "1/((x-E)*(x-e))", "1/(E - e)*log(x - E) + 1/(e - E)*log(x - e)"},
		{"free spelling Pi beside pi", "1/((x-Pi)*(x-pi))", "1/(Pi - pi)*log(x - Pi) + 1/(pi - Pi)*log(x - pi)"},
		// No parameters: exp(100*x) underflows below cdEval's 1e-13 for every sample with Re x < 0, where
		// the answer is "log at zero", and the integrand is below the comparison range at the others.
		{"float64 underflow at every informative sample", "1/(1+exp(100*x))", "log(exp(100*x)/(1+exp(100*x)))/100"},
	} {
		rep := preExactIndependentRefutationReport(tc.integrand, tc.answer, "x", nil)
		if rep.unexamined || rep.refuted {
			t.Errorf("%s: unexamined=%v refuted=%v: %s%s", tc.name, rep.unexamined, rep.refuted, rep.unexaminedDetail, rep.detail)
		}
		if tc.name == "float64 underflow at every informative sample" {
			continue // the gate's other steps decide this one; the refuter must only not decline it
		}
		if d := r5fppGate("parameter-affine-descent", tc.integrand, tc.answer); !d.Accepted || d.Unexamined {
			t.Errorf("%s: a correct answer was declined: %s", tc.name, d.Reason)
		}
	}
}

// preExactPerturbedBinding keeps every sign and moves every value off the integers the fixed values hit.
func TestPreExactPerturbedBindingR5fpp(t *testing.T) {
	names := []string{"a", "b", "c", "d"}
	for _, b := range radicalTransportBindings(names) {
		p := preExactPerturbedBinding(b, names)
		if len(p) != len(b) {
			t.Fatalf("perturbed binding %v lost a parameter of %v", p, b)
		}
		for _, n := range names {
			if real(p[n])*real(b[n]) <= 0 || imag(p[n]) != 0 || p[n] == b[n] {
				t.Errorf("%s: %v -> %v must keep its sign, stay real and move", n, b[n], p[n])
			}
		}
		for i, m := range names {
			for _, n := range names[i+1:] {
				for _, s := range []complex128{p[m] + p[n], p[m] - p[n], 10 * p[m]} {
					if real(s) == float64(int64(real(s))) {
						t.Errorf("%s, %s: %v is an integer", m, n, s)
					}
				}
			}
		}
	}
}

// The perturbed pass frees E, Pi and PI (free symbols for FieldBuilder.buildSymbol) and moves them off the
// constant cdEval gave them; e and pi, which the builder reads as the constants, stay pinned.
func TestPreExactPerturbedSidesFreesBuilderSpellingsR5fpp(t *testing.T) {
	a, errs := parser.Parse("E + Pi + PI + e + pi + c*x")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	names := []string{"c"}
	aFree, _, perturbed := preExactPerturbedSides(a, a, map[string]complex128{"c": 2.3}, names)
	got := map[string]bool{}
	collectFreeSymbols(aFree, got)
	for _, pinned := range []string{"e", "pi", "c", "x"} {
		if !got[pinned] {
			t.Errorf("%s must stay as it is: %v", pinned, got)
		}
	}
	for _, spelling := range []string{"E", "Pi", "PI"} {
		renamed, ok := builderFreeSymbolName(spelling)
		if !ok || got[spelling] || !got[renamed] {
			t.Errorf("%s must be renamed to %q: %v", spelling, renamed, got)
		}
		v, ok := perturbed[renamed]
		if !ok || imag(v) != 0 || real(v) <= 0 {
			t.Errorf("%s has no positive perturbed value: %v", spelling, perturbed)
		}
	}
	if real(perturbed["c"]) == 2.3 || len(perturbed) != 4 {
		t.Errorf("perturbed binding %v: want c moved and E, Pi, PI added", perturbed)
	}
	for _, k := range []string{"e", "pi"} {
		if _, ok := perturbed[k]; ok {
			t.Errorf("%s is a constant for the builder and must not be bound: %v", k, perturbed)
		}
	}
}

// cdEval's reasons: only the VALUE singularities count, never a derivative-only singularity, a reason that
// covers finite values too, or an evaluator limitation.
func TestCdUndefinedValueUndefinedR5fpp(t *testing.T) {
	for _, reason := range []string{"division by zero", "log at zero", "zero base under a negative power",
		"tan at a pole", "coth at a pole", "Gamma at a pole", "digamma at a pole",
		"arctan at a branch point", "arccot at a branch point", "arctanh at a branch point", "li at one"} {
		if !(cdUndefined{reason}).valueUndefined() {
			t.Errorf("%q: the value is undefined there", reason)
		}
	}
	for _, reason := range []string{"sqrt at zero", "zero base under a non-natural power", "zero base under a variable exponent",
		"arcsin at a branch point", "arccoth at a branch point", "reciprocal inverse trig at zero", "unsupported function foo",
		"unbound symbol q", "erf outside the evaluator's range", "appellf1 parameter alpha is not a constant", "li at zero"} {
		if (cdUndefined{reason}).valueUndefined() {
			t.Errorf("%q: not a statement that the value is undefined", reason)
		}
	}
	// A constant zero base under a negative power is reported as such.
	if _, err := cdPowConst(cdual{0, 0}, complex(-0.5, 0)); err == nil || !strings.Contains(err.Error(), "negative power") {
		t.Errorf("0^(-1/2): %v", err)
	}
	if _, err := cdPowConst(cdual{0, 0}, complex(1.5, 0)); err == nil || strings.Contains(err.Error(), "negative power") {
		t.Errorf("0^(3/2): %v", err)
	}
}
