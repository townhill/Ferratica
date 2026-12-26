package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/ast"
)

// Ferratica-gfzjs: the sequence and metric commands decided "the limit equals the target"
// by comparing PRINTED forms, so a sequence converging to sqrt(2)/2 was reported as not converging
// to it (the limit prints 1 / sqrt(2)). The comparison is now an exact difference test with three
// outcomes, and "cannot decide" is never "different".

func gfzjsRelationName(r constantRelation) string {
	switch r {
	case constantsEqual:
		return "equal"
	case constantsDiffer:
		return "differ"
	}
	return "undecided"
}

// gfzjsWithin runs f and fails the test if it has not returned after d, scaled for shard load by
// parallelLoadTimeout. (A runaway goroutine is left behind on failure; the test binary exits
// anyway.)
func gfzjsWithin(t *testing.T, d time.Duration, what string, f func()) {
	t.Helper()
	done := make(chan struct{})
	go func() {
		defer close(done)
		f()
	}()
	effective := parallelLoadTimeout(d)
	select {
	case <-done:
	case <-time.After(effective):
		t.Fatalf("%s did not return within %v", what, effective)
	}
}

func TestGfzjsCompareConstants(t *testing.T) {
	type pair struct{ a, b string }
	for _, tc := range []struct {
		want  constantRelation
		pairs []pair
	}{
		{constantsEqual, []pair{
			// The bead's row: the limit text and the target are two spellings of one number.
			{"1 / sqrt(2)", "(1/2)*sqrt(2)"},
			{"1/sqrt(2)", "sqrt(2)/2"},
			{"1/sqrt(2)", "2/sqrt(8)"},
			{"1/sqrt(2)", "sqrt(1/2)"},
			{"sqrt(2)/2", "sqrt(1/2)"},
			{"sqrt(2)*sqrt(3)", "sqrt(6)"},
			{"sqrt(2)/sqrt(3)", "sqrt(6)/3"},
			{"1/(1+sqrt(2))", "sqrt(2)-1"},
			{"sqrt(12)", "2*sqrt(3)"},
			{"sqrt(18)", "3*sqrt(2)"},
			{"sqrt(8)", "2*sqrt(2)"},
			{"4^(1/4)", "sqrt(2)"},
			{"2^(1/3)", "cbrt(2)"},
			{"cbrt(2)^2", "cbrt(4)"},
			// Denesting, which the builder alone does not see.
			{"sqrt(3+2*sqrt(2))", "1+sqrt(2)"},
			{"sqrt(5+2*sqrt(6))", "sqrt(2)+sqrt(3)"},
			// A cancelling expression against exact 0: its float value is ~1e-16, not 0.
			{"sqrt(3)*sqrt(3) - 3", "0"},
			{"sqrt(2)/2 - 1/sqrt(2)", "0"},
			{"(sqrt(2)+1)*(sqrt(2)-1) - 1", "0"},
			{"sqrt(2)^2 - 2", "0"},
			{"sqrt(10)*sqrt(10) - 10", "0"},
			{"1/(sqrt(2)-1) - sqrt(2) - 1", "0"},
			{"sqrt(5+2*sqrt(6)) - sqrt(2) - sqrt(3)", "0"},
			// An identity the simplifier knows on the original text, not on the prepared form.
			{"log(exp(2))", "2"},
			{"ln(exp(2))", "2"},
			{"log(exp(1)^3)", "3"},
			// Overflow and underflow: the principal-branch veto cannot run, but every radical has a
			// positive base, so merging them is an exact identity.
			{"exp(1000)*sqrt(2)*sqrt(3)", "exp(1000)*sqrt(6)"},
			{"exp(-1000)*sqrt(2)*sqrt(3)", "exp(-1000)*sqrt(6)"},
			{"10^400*sqrt(2)*sqrt(3)", "10^400*sqrt(6)"},
			// Rationals, and a decimal against a fraction.
			{"1/2", "0.5"},
			{"4/2", "2"},
			{"0", "sin(pi)"},
			// Transcendental constants: the same atom in different spellings.
			{"pi/2", "(1/2)*pi"},
			{"exp(1)", "e"},
			{"exp(2)", "e^2"},
			{"exp(-1)", "1/e"},
			{"log(2)", "ln(2)"},
			{"log(8)", "3*log(2)"},
			{"log(4)/2", "log(2)"},
			{"log(1/2)", "-log(2)"},
			{"exp(1)*pi", "pi*e"},
			// A parameter: an identity in the parameter holds for every value.
			{"a+1", "1+a"},
			{"a*(a+1)", "a^2+a"},
		}},
		{constantsDiffer, []pair{
			{"1/sqrt(2)", "sqrt(2)/3"},
			{"1/sqrt(2)", "1"},
			{"sqrt(2)", "sqrt(3)"},
			{"sqrt(12)", "3*sqrt(2)"},
			{"sqrt(2)", "1.4142"},
			{"2^(1/3)", "2^(2/3)"},
			{"sqrt(1+sqrt(2))", "3"},
			{"1", "2"},
			{"1/3", "0.333"},
			// One transcendental constant against algebraic numbers.
			{"exp(1)", "2"},
			{"e", "27/10"},
			{"pi", "3"},
			{"pi", "22/7"},
			{"pi/2", "sqrt(2)"},
			{"pi+sqrt(2)", "pi"},
			{"exp(1)", "exp(1)+1"},
			{"exp(2)", "e"},
			{"log(2)", "1"},
			{"log(2)", "0"},
			{"log(3)", "sqrt(2)"},
			// Transcendental constants that the exact field cannot separate: interval arithmetic
			// proves them different.
			{"pi", "e"},
			{"pi/2", "e"},
			{"log(2)", "log(3)"},
			{"pi+e", "e+pi+1/1000000"},
			{"exp(1)+pi+log(2)", "pi+log(2)+exp(1)+1"},
			{"sin(1)", "cos(1)"},
			{"sin(1)", "0"},
			{"cos(1)", "0"},
			{"atan(2)", "0"},
			{"cosh(1)", "0"},
			// Decimal approximations are different numbers.
			{"exp(1)", "2.718281828"},
			{"exp(1)", "2.7182818284590452"},
			{"pi", "3.14159265358979"},
			{"1/sqrt(2)", "0.7071067811865476"},
			{"sqrt(2)", "1.4142135623730951"},
			{"2^(1/3)", "63/50"},
		}},
		{constantsUndecided, []pair{
			// A parameter may take the value that makes the sides equal.
			{"0", "a"},
			{"a", "b"},
			{"1/2", "a"},
			// Function values the exact arithmetic has no relation for.
			{"atan(1)", "pi/4"},
			{"cos(pi/5)", "(1+sqrt(5))/4"},
			// Principal-branch radicals: the field merges them, the values do not agree.
			{"sqrt(-2)*sqrt(-3)", "sqrt(6)"},
			{"sqrt(-2)*sqrt(-3)", "-sqrt(6)"},
			{"(-8)^(1/3)", "-2"},
			{"sqrt(a)*sqrt(b)", "sqrt(a*b)"},
			// An exp/log identity that holds only on the principal strip |Im a| < pi.
			{"log(exp(a))", "a"},
			{"log(exp(2*a))", "2*a"},
			// The veto cannot run (overflow, underflow) and a radical has a negative base: not
			// accepted on the strength of a branch-blind field zero.
			{"exp(1000)*sqrt(-2)*sqrt(-3)", "exp(1000)*sqrt(6)"},
			{"exp(-1000)*sqrt(-2)*sqrt(-3)", "exp(-1000)*sqrt(6)"},
			{"10^400*sqrt(-2)*sqrt(-3)", "10^400*sqrt(6)"},
			{"exp(1000)*sqrt(a)*sqrt(b)", "exp(1000)*sqrt(a*b)"},
		}},
	} {
		for _, p := range tc.pairs {
			for _, ordered := range [][2]string{{p.a, p.b}, {p.b, p.a}} {
				got, err := compareConstantTexts(ordered[0], ordered[1])
				if err != nil {
					t.Errorf("compare(%s, %s): %v", ordered[0], ordered[1], err)
					continue
				}
				if got.relation != tc.want {
					t.Errorf("compare(%s, %s) = %s (%s), want %s", ordered[0], ordered[1], gfzjsRelationName(got.relation), got.reason, gfzjsRelationName(tc.want))
				}
				if got.reason == "" {
					t.Errorf("compare(%s, %s) gave no reason", ordered[0], ordered[1])
				}
			}
		}
	}
}

// A zero test that rests on a merge of radicals is not accepted when the principal-branch values
// of the expressions as written disagree (Corless-Jeffrey 1996, Thms 1-5).
func TestGfzjsCompareConstantsBranchVeto(t *testing.T) {
	got, err := compareConstantTexts("sqrt(-2)*sqrt(-3)", "sqrt(6)")
	if err != nil {
		t.Fatal(err)
	}
	if got.relation != constantsUndecided || !strings.Contains(got.reason, "branch") {
		t.Errorf("sqrt(-2)*sqrt(-3) vs sqrt(6) = %s (%s); want undecided with a branch reason", gfzjsRelationName(got.relation), got.reason)
	}
	// The same pair with positive radicands is an identity on the principal branches.
	got, err = compareConstantTexts("sqrt(2)*sqrt(3)", "sqrt(6)")
	if err != nil || got.relation != constantsEqual {
		t.Errorf("sqrt(2)*sqrt(3) vs sqrt(6) = %s, %v; want equal", gfzjsRelationName(got.relation), err)
	}
	// cos(k*pi) = (-1)^k is read exactly (foldKnownZeroValues, Ferratica-jv44s).
	got, err = compareConstantTexts("cos(2*pi)", "1")
	if err != nil || got.relation != constantsEqual {
		t.Errorf("cos(2*pi) vs 1 = %s, %v; want equal", gfzjsRelationName(got.relation), err)
	}
}

// The decision tree of the sequence commands for the bead's rows, through the public entry points.
func TestGfzjsMetricSequenceConverges(t *testing.T) {
	type tc struct {
		seq, metric, target string
		// want: "true", "false", or "undecided" (an error and no converges field)
		want string
	}
	for _, c := range []tc{
		// The bead's reproduction: 1/sqrt(2) + 1/n converges to sqrt(2)/2.
		{"1/sqrt(2) + 1/n", "euclidean", "sqrt(2)/2", "true"},
		// Other spellings of the same constant.
		{"1/sqrt(2) + 1/n", "euclidean", "(1/2)*sqrt(2)", "true"},
		{"1/sqrt(2) + 1/n", "euclidean", "2/sqrt(8)", "true"},
		{"1/sqrt(2) + 1/n", "euclidean", "sqrt(1/2)", "true"},
		{"1/sqrt(2) + 1/n", "euclidean", "1/sqrt(2)", "true"},
		{"sqrt(2)/2 + 1/n", "l2", "1/sqrt(2)", "true"},
		{"sqrt(2)/2 + 1/n", "taxicab", "sqrt(1/2)", "true"},
		{"sqrt(12) + 1/n", "euclidean", "2*sqrt(3)", "true"},
		// A genuinely different target.
		{"1/sqrt(2) + 1/n", "euclidean", "sqrt(2)/3", "false"},
		{"1/sqrt(2) + 1/n", "euclidean", "0.7071", "false"},
		{"1/sqrt(2) + 1/n", "euclidean", "1", "false"},
		{"1/sqrt(2) + 1/n", "euclidean", "0", "false"},
		{"1/sqrt(2) + 1/n", "euclidean", "sqrt(3)/2", "false"},
		// The limit exp(1) against its spellings and against other numbers.
		{"(1+1/n)^n", "euclidean", "e", "true"},
		{"(1+1/n)^n", "euclidean", "exp(1)", "true"},
		{"(1+2/n)^n", "euclidean", "e^2", "true"},
		{"(1+2/n)^n", "euclidean", "exp(2)", "true"},
		{"(1+1/n)^n", "euclidean", "2", "false"},
		{"(1+1/n)^n", "euclidean", "27/10", "false"},
		{"(1+1/n)^n", "euclidean", "e^2", "false"},
		// pi and log(2) limits.
		{"pi/2 + 1/n", "euclidean", "pi/2", "true"},
		{"pi/2 + 1/n", "euclidean", "(1/2)*pi", "true"},
		{"pi/2 + 1/n", "euclidean", "1", "false"},
		{"n*(2^(1/n)-1)", "euclidean", "log(2)", "true"},
		{"n*(2^(1/n)-1)", "euclidean", "ln(2)", "true"},
		{"n*(2^(1/n)-1)", "euclidean", "log(4)/2", "true"},
		{"n*(2^(1/n)-1)", "euclidean", "1", "false"},
		// Rational limits.
		{"1/n", "euclidean", "0", "true"},
		{"(n+1)/n", "euclidean", "1", "true"},
		{"1/n", "euclidean", "1", "false"},
		// Mismatched transcendental targets and decimal approximations are certified different by
		// interval arithmetic (the most common ways to get a wrong target).
		{"pi/2 + 1/n", "euclidean", "e", "false"},
		{"pi + 1/n", "euclidean", "e", "false"},
		{"e + 1/n", "euclidean", "pi/2", "false"},
		{"(1+1/n)^n", "euclidean", "pi", "false"},
		{"(1+1/n)^n", "euclidean", "2.718281828", "false"},
		{"(1+1/n)^n", "euclidean", "2.7182818284590452", "false"},
		{"1/sqrt(2) + 1/n", "euclidean", "0.7071067811865476", "false"},
		{"n*(2^(1/n)-1)", "euclidean", "log(3)", "false"},
		{"1/sqrt(2) + 1/n", "euclidean", "atan(1)", "false"},
		{"sin(1) + 1/n", "euclidean", "0", "false"},
		{"cos(1) + 1/n", "euclidean", "0", "false"},
		{"atan(2) + 1/n", "euclidean", "0", "false"},
		{"cosh(1) + 1/n", "euclidean", "0", "false"},
		{"atan(1) + 1/n", "euclidean", "0", "false"},
		{"sin(1) + 1/n", "euclidean", "sin(1)", "true"},
		// A target the exact test cannot decide: unknown, not "false".
		{"1/n", "euclidean", "a", "undecided"},
		{"pi/4 + 1/n", "euclidean", "atan(1)", "undecided"},
		{"cos(pi/5) + 1/n", "euclidean", "(1+sqrt(5))/4", "undecided"},
		// A sequence the limit engine cannot decide stays unknown whatever the target.
		{"sin(n)", "euclidean", "0", "undecided"},
		// Divergent sequences converge to nothing: no comparison with the target is needed.
		{"n^2", "euclidean", "0", "false"},
		{"n^2", "euclidean", "a", "false"},
		{"-n", "euclidean", "0", "false"},
		{"(-1)^n", "euclidean", "0", "false"},
	} {
		got, err := MetricSequenceConvergesString(c.seq, c.metric, c.target, "n")
		switch c.want {
		case "undecided":
			if err == nil || strings.Contains(got, "converges") {
				t.Errorf("metric_sequence_converges(%s, %s, %s, n) = %q, %v; want an undecided error and no converges field", c.seq, c.metric, c.target, got, err)
			}
		default:
			if err != nil || !packqObjectHasField(got, "converges", c.want) {
				t.Errorf("metric_sequence_converges(%s, %s, %s, n) = %q, %v; want converges = %s", c.seq, c.metric, c.target, got, err, c.want)
			}
		}
	}
}

// The remaining rows of the issue: n^2, -n, 1/n, (1+1/n)^n and an unresolved case through every
// sequence command, with the limit engine's own sentinel texts classified exactly.
func TestGfzjsSequenceCommandsRows(t *testing.T) {
	for _, tc := range []struct {
		seq       string
		converges string // "true", "false" or "undecided"
		limit     string
		null      string
	}{
		{"n^2", "false", limitPositiveInfinity, "false"},
		{"-n", "false", limitNegativeInfinity, "false"},
		{"1/n", "true", "0", "true"},
		{"(1+1/n)^n", "true", "exp(1)", "false"},
		{"1/sqrt(2)+1/n", "true", "1 / sqrt(2)", "false"},
		// Limits that are zero by an identity, not by their printed form.
		{"sqrt(2)/2 - 1/sqrt(2) + 1/n", "true", "0", "true"},
		{"n*(2^(1/n)-1) - log(2)", "true", "0", "true"},
		{"(-1)^n", "false", limitDoesNotExist, "false"},
		{"sin(n)", "undecided", "", "undecided"},
	} {
		got, err := SequenceConvergenceDataString(tc.seq, "n")
		null, nullErr := IsNullSequenceString(tc.seq, "n")
		cauchy, cauchyErr := IsCauchySequenceString(tc.seq, "n")
		if tc.converges == "undecided" {
			if err == nil || strings.Contains(got, "converges") {
				t.Errorf("sequence_convergence_data(%s) = %q, %v; want an undecided error", tc.seq, got, err)
			}
			if nullErr == nil || cauchyErr == nil {
				t.Errorf("%s: is_null_sequence/is_cauchy_sequence must be undecided, got %q %v / %q %v", tc.seq, null, nullErr, cauchy, cauchyErr)
			}
			continue
		}
		if err != nil || !packqObjectHasField(got, "converges", tc.converges) || !packqObjectHasField(got, "limit", tc.limit) {
			t.Errorf("sequence_convergence_data(%s) = %q, %v; want converges = %s, limit = %s", tc.seq, got, err, tc.converges, tc.limit)
		}
		if nullErr != nil || !strings.Contains(null, "null_sequence = "+tc.null) {
			t.Errorf("is_null_sequence(%s) = %q, %v; want null_sequence = %s", tc.seq, null, nullErr, tc.null)
		}
		if cauchyErr != nil || cauchy != tc.converges {
			t.Errorf("is_cauchy_sequence(%s) = %q, %v; want %s", tc.seq, cauchy, cauchyErr, tc.converges)
		}
	}

	// A limit that is a parameter is zero only for one value of it: unknown, not "not null".
	got, err := IsNullSequenceString("a+1/n", "n")
	if err == nil || strings.Contains(got, "null_sequence") {
		t.Errorf("is_null_sequence(a+1/n, n) = %q, %v; want an undecided error", got, err)
	}
	got, err = IsNullSequenceString("a/n", "n")
	if err != nil || !strings.Contains(got, "null_sequence = true") {
		t.Errorf("is_null_sequence(a/n, n) = %q, %v; want null_sequence = true", got, err)
	}
}

// classifyRealLimitText is the typed outcome of a real-variable limit: only the engine's exact
// non-value texts are non-values, and a finite value must be a well-formed constant.
func TestGfzjsClassifyRealLimitText(t *testing.T) {
	for _, tc := range []struct {
		text string
		kind sequenceVerdictKind
		ok   bool
	}{
		{"0", sequenceConverges, true},
		{"1 / sqrt(2)", sequenceConverges, true},
		{"exp(1)", sequenceConverges, true},
		{"a", sequenceConverges, true},
		{"a + pi*exp(1)", sequenceConverges, true},
		{limitPositiveInfinity, sequenceDivergesToInfinity, true},
		{limitNegativeInfinity, sequenceDivergesToInfinity, true},
		{limitDoesNotExist, sequenceUndecided, false},
		{"", sequenceUndecided, false},
		// Not a value: unparsable, still a function of the sequence variable, or an infinity
		// inside a larger expression.
		{"1 +", sequenceUndecided, false},
		{"n + 1", sequenceUndecided, false},
		{"Infinity + 1", sequenceUndecided, false},
		{"2*Infinity", sequenceUndecided, false},
		// Not a value of the input's symbols: the engine's internal variables leak into a limit
		// (tanh(1 / l), the parity variable m of tanh(m)).
		{"tanh(1 / l)", sequenceUndecided, false},
		{"tanh(m)", sequenceUndecided, false},
		{"b", sequenceUndecided, false},
	} {
		kind, ok := classifyRealLimitText(tc.text, map[string]bool{"a": true})
		if kind != tc.kind || ok != tc.ok {
			t.Errorf("classifyRealLimitText(%q) = %v, %v; want %v, %v", tc.text, kind, ok, tc.kind, tc.ok)
		}
	}
}

func TestGfzjsMetricVectorSequences(t *testing.T) {
	for _, tc := range []struct {
		seq, target string
		want        string // "true", "false" or "undecided"
	}{
		{"[1/n, 1/sqrt(2)+1/n]", "[0, sqrt(2)/2]", "true"},
		{"[1/n, 1/sqrt(2)+1/n]", "[0, 2/sqrt(8)]", "true"},
		{"[(1+1/n)^n, pi/2+1/n]", "[e, (1/2)*pi]", "true"},
		{"[1/n, 1/sqrt(2)+1/n]", "[0, 1]", "false"},
		{"[1/n, 1/sqrt(2)+1/n]", "[1, sqrt(2)/2]", "false"},
		// One component provably differs, another cannot be decided: the vector does not converge.
		{"[1/n, 1/sqrt(2)+1/n]", "[a, 1]", "false"},
		// Every component is either equal or undecided.
		{"[1/n, 1/sqrt(2)+1/n]", "[a, sqrt(2)/2]", "undecided"},
		// A component that diverges settles it.
		{"[1/n, n]", "[0, 0]", "false"},
		{"[1/n, sin(n)]", "[0, 0]", "undecided"},
	} {
		got, err := MetricSequenceConvergesString(tc.seq, "euclidean", tc.target, "n")
		if tc.want == "undecided" {
			if err == nil || strings.Contains(got, "converges") {
				t.Errorf("metric_sequence_converges(%s, euclidean, %s, n) = %q, %v; want an undecided error", tc.seq, tc.target, got, err)
			}
			continue
		}
		if err != nil || !packqObjectHasField(got, "converges", tc.want) {
			t.Errorf("metric_sequence_converges(%s, euclidean, %s, n) = %q, %v; want converges = %s", tc.seq, tc.target, got, err, tc.want)
		}
	}
	// A target component that is not constant is malformed input, not a mismatch.
	if got, err := MetricSequenceConvergesString("[1/n, 1/n]", "euclidean", "[0, n]", "n"); err == nil {
		t.Errorf("metric_sequence_converges([1/n, 1/n], euclidean, [0, n], n) = %q; want an error (the target must be constant)", got)
	}
}

// A power too large to evaluate exactly is a resource limit, not a verdict, and must not hang.
func TestGfzjsCompareConstantsHugePowerIsUndecided(t *testing.T) {
	for _, tc := range [][2]string{
		{"0", "2^10000000"},
		{"2^10000000", "2^10000000"},
		{"1/2", "(3/2)^(10^9)"},
		{"2^(2^62)", "1"},
		{"sqrt(2)", "7^1000000"},
	} {
		got, err := compareConstantTexts(tc[0], tc[1])
		if err != nil || got.relation != constantsUndecided {
			t.Errorf("compare(%s, %s) = %s, %v; want undecided", tc[0], tc[1], gfzjsRelationName(got.relation), err)
		}
	}
	// A large but modest power is still compared exactly.
	got, err := compareConstantTexts("2^1000", "2^999*2")
	if err != nil || got.relation != constantsEqual {
		t.Errorf("compare(2^1000, 2^999*2) = %s, %v; want equal", gfzjsRelationName(got.relation), err)
	}
}

// The even and odd subsequences may tend to one number written two ways. combineOneSidedLimits
// compares texts and exact rationals only; the subsequence proof now falls back on the exact
// constant test, and an undecided pair stays undecided.
func TestGfzjsSubsequenceLimitsInDifferentSpellings(t *testing.T) {
	// even n: sqrt(2)/2, odd n: 1/sqrt(2), the same number.
	same := "cos(pi*n)/n + sqrt(2)/2*(1+cos(pi*n))/2 + 1/sqrt(2)*(1-cos(pi*n))/2"
	got, err := SequenceConvergenceDataString(same, "n")
	if err != nil || !packqObjectHasField(got, "converges", "true") {
		t.Errorf("sequence_convergence_data(%s) = %q, %v; want converges = true", same, got, err)
	}
	got, err = MetricSequenceConvergesString(same, "euclidean", "2/sqrt(8)", "n")
	if err != nil || !packqObjectHasField(got, "converges", "true") {
		t.Errorf("metric_sequence_converges(%s, euclidean, 2/sqrt(8)) = %q, %v; want converges = true", same, got, err)
	}
	// even n: sqrt(2)/2, odd n: sqrt(3)/2, certified different numbers: no limit.
	differ := "cos(pi*n)/n + sqrt(2)/2*(1+cos(pi*n))/2 + sqrt(3)/2*(1-cos(pi*n))/2"
	got, err = SequenceConvergenceDataString(differ, "n")
	if err != nil || !packqObjectHasField(got, "converges", "false") || !strings.Contains(got, limitDoesNotExist) {
		t.Errorf("sequence_convergence_data(%s) = %q, %v; want converges = false (no limit)", differ, got, err)
	}
	// even n: log(2), odd n: log(3): interval arithmetic separates the two constants, so the
	// sequence has no limit.
	apart := "cos(pi*n)/n + log(2)*(1+cos(pi*n))/2 + log(3)*(1-cos(pi*n))/2"
	got, err = SequenceConvergenceDataString(apart, "n")
	if err != nil || !packqObjectHasField(got, "converges", "false") || !strings.Contains(got, limitDoesNotExist) {
		t.Errorf("sequence_convergence_data(%s) = %q, %v; want converges = false (no limit)", apart, got, err)
	}
	// even n: pi/4, odd n: atan(1): the expansion at infinity knows atan(1).
	quarter := "cos(pi*n)/n + pi/4*(1+cos(pi*n))/2 + atan(1)*(1-cos(pi*n))/2"
	got, err = SequenceConvergenceDataString(quarter, "n")
	if err != nil || !packqObjectHasField(got, "converges", "true") || !strings.Contains(got, "limit = (1/4)*pi") {
		t.Errorf("sequence_convergence_data(%s) = %q, %v; want the limit pi/4", quarter, got, err)
	}
	// even n: pi/4, odd n: atan(1/2)+atan(1/3): the same number that neither the field nor the
	// enclosures can prove equal, so the sequence stays undecided, not "not convergent".
	undecided := "cos(pi*n)/n + pi/4*(1+cos(pi*n))/2 + (atan(1/2)+atan(1/3))*(1-cos(pi*n))/2"
	got, err = SequenceConvergenceDataString(undecided, "n")
	if err == nil || strings.Contains(got, "converges") {
		t.Errorf("sequence_convergence_data(%s) = %q, %v; want an undecided error", undecided, got, err)
	}
}

// An engine artifact with a symbol the input does not have (tanh(1 / l), the parity variable of
// tanh(m)) is no limit: it used to be reported as a convergent sequence with that "limit".
func TestGfzjsLeakedEngineVariablesAreNotLimits(t *testing.T) {
	for _, seq := range []string{
		"cos(pi*n)*tanh(n) - cos(pi*n)*tanh(n) + tanh(n)",
		"tanh(n/2 - (1-(-1)^n)/4)",
	} {
		seq := seq
		gfzjsWithin(t, 120*time.Second, "sequence commands on "+seq, func() {
			if got, err := SequenceLimitString(seq, "n"); err == nil && (strings.Contains(got, "tanh(m)") || strings.Contains(got, "l)")) {
				t.Errorf("sequence_limit(%s) = %q; a leaked internal variable is not a limit", seq, got)
			}
			if got, err := SequenceConvergenceDataString(seq, "n"); err == nil && (strings.Contains(got, "tanh(m)") || strings.Contains(got, "/ l")) {
				t.Errorf("sequence_convergence_data(%s) = %q; a leaked internal variable is not a limit", seq, got)
			}
		})
	}
}

// Signs, realness and branch safety by construction, with the sequence variable positive.
func TestGfzjsSignRealnessAndBranchSafety(t *testing.T) {
	pos := map[string]bool{"n": true}
	for _, tc := range []struct {
		expr      string
		sign      int
		real      bool
		branchOK  bool
		withNoPos bool // branch-safe when n is NOT known positive
	}{
		{"2", 1, true, true, true},
		{"-3", -1, true, true, true},
		{"0", 0, true, true, true},
		{"pi", 1, true, true, true},
		{"n", 1, true, true, true},
		{"1/n", 1, true, true, true},
		{"n^2+1", 1, true, true, true},
		{"-n", -1, true, true, true},
		{"n-5", 0, true, true, true},
		{"exp(n-5)", 1, true, true, true},
		{"sqrt(n)", 1, true, true, false},
		{"sqrt(n)*sqrt(n+1)", 1, true, true, false},
		{"log(n)", 0, true, true, false},
		{"log(2)", 1, true, true, true},
		{"n^(1/3)", 1, true, true, false},
		{"(1+1/n)^n", 1, true, true, false},
		{"cosh(n)", 1, true, true, true},
		{"abs(n-5)", 0, true, true, true},
		// Negative or unknown bases: not branch-safe, and a free symbol is not known real.
		{"sqrt(-2)", 0, false, false, false},
		{"sqrt(n-5)", 0, false, false, false},
		{"sqrt(a)", 0, false, false, false},
		{"log(n-5)", 0, false, false, false},
		{"(-2)^(1/3)", 0, false, false, false},
		{"(-1)^n", 0, false, false, false},
		{"a", 0, false, true, true},
		{"a*exp(n)", 0, false, true, true},
		{"atan(n)", 0, true, false, false},
	} {
		parsed, err := parseStandaloneExpr(tc.expr)
		if err != nil {
			t.Fatal(err)
		}
		if got := constantSignOf(parsed, pos); got != tc.sign {
			t.Errorf("constantSignOf(%s) = %d; want %d", tc.expr, got, tc.sign)
		}
		if got := constantIsRealValued(parsed, pos); got != tc.real {
			t.Errorf("constantIsRealValued(%s) = %v; want %v", tc.expr, got, tc.real)
		}
		if got := constantBranchSafe(parsed, pos); got != tc.branchOK {
			t.Errorf("constantBranchSafe(%s, n positive) = %v; want %v", tc.expr, got, tc.branchOK)
		}
		if got := constantBranchSafe(parsed, nil); got != tc.withNoPos {
			t.Errorf("constantBranchSafe(%s, no positive symbols) = %v; want %v", tc.expr, got, tc.withNoPos)
		}
	}
}

// The principal-branch veto compares against the size of the terms, and refuses to rely on an
// evaluation that overflowed or underflowed.
func TestGfzjsErrorScaleAndUnreliableEvaluation(t *testing.T) {
	cancel, _ := parseStandaloneExpr("sqrt(3)*sqrt(3) - 3")
	scale, ok := constantErrorScale(cancel, nil)
	if !ok || scale < 5 {
		t.Errorf("constantErrorScale(sqrt(3)*sqrt(3) - 3) = %g, %v; want the sum of the term magnitudes (about 12)", scale, ok)
	}
	if got := constantNumericVeto(cancel, gfzjsParse(t, "0")); got != constantVetoAgrees {
		t.Errorf("sqrt(3)*sqrt(3) - 3 vs 0: veto = %v; want agreement", got)
	}
	for _, text := range []string{"exp(1000)*sqrt(2)", "exp(-1000)*sqrt(2)", "10^400*sqrt(2)", "exp(-800)"} {
		if _, ok := constantErrorScale(gfzjsParse(t, text), nil); ok {
			t.Errorf("constantErrorScale(%s) should be unreliable (overflow or underflow)", text)
		}
	}
	if got := constantNumericVeto(gfzjsParse(t, "sqrt(-2)*sqrt(-3)"), gfzjsParse(t, "sqrt(6)")); got != constantVetoSeparated {
		t.Errorf("sqrt(-2)*sqrt(-3) vs sqrt(6): veto = %v; want a separation", got)
	}
	// An exp/log identity that holds on the principal strip only is caught by the large-imaginary
	// parameter samples.
	if got := constantNumericVeto(gfzjsParse(t, "log(exp(a))"), gfzjsParse(t, "a")); got != constantVetoSeparated {
		t.Errorf("log(exp(a)) vs a must be separated at a parameter with |Im a| > pi; got %v", got)
	}
	if got := constantNumericVeto(gfzjsParse(t, "exp(log(a))"), gfzjsParse(t, "a")); got != constantVetoAgrees {
		t.Errorf("exp(log(a)) = a holds for every nonzero a; got %v", got)
	}
}

// The float veto has a resolution: a window wider than the change a wrong sheet makes cannot
// resolve the pair, and an evaluation that crosses a pole, or divides by, roots or takes the
// logarithm of a cancelled value, is not a value at all (Ferratica-gfzjs review round 3).
func TestGfzjsVetoResolutionAndPoles(t *testing.T) {
	for _, tc := range []struct {
		a, b string
		want constantVeto
	}{
		// Resolved: the window is far below the change of a wrong sheet.
		{"100 + sqrt(-2)*sqrt(-3)", "100 + sqrt(6)", constantVetoSeparated},
		{"100 + sqrt(2)*sqrt(3)", "100 + sqrt(6)", constantVetoAgrees},
		// A large literal rounds the wrong sheet away: unresolved, never "agrees".
		{"10^10 + sqrt(-2)*sqrt(-3)", "10^10 + sqrt(6)", constantVetoUnresolved},
		{"10^30 + sqrt(-2)*sqrt(-3)", "10^30 + sqrt(6)", constantVetoUnresolved},
		{"10^100 + sqrt(-2)*sqrt(-3)", "10^100 + sqrt(6)", constantVetoUnresolved},
		{"10^12*(sqrt(2)*sqrt(3) - sqrt(6)) + sqrt(-2)*sqrt(-3)", "sqrt(6)", constantVetoUnresolved},
		// A tiny coefficient on the product shrinks the change below the window.
		{"1 + 10^(-20)*sqrt(-2)*sqrt(-3)", "1 + 10^(-20)*sqrt(6)", constantVetoUnresolved},
		// Poles and 0/0: no value, whatever the float evaluator returns.
		{"tan(pi/2)", "0", constantVetoUnresolved},
		{"tan(3*pi/2)", "0", constantVetoUnresolved},
		{"tan(-pi/2)", "0", constantVetoUnresolved},
		{"tan(pi/4 + pi/4)", "0", constantVetoUnresolved},
		{"sin(pi)/(1 + cos(pi))", "0", constantVetoUnresolved},
		{"sin(pi)/cos(pi/2)", "0", constantVetoUnresolved},
		// A cancelled value is no argument of a division, a root or a logarithm.
		{"1/(sqrt(2)*sqrt(2) - 2)", "0", constantVetoUnresolved},
		{"log(sqrt(2)*sqrt(2) - 2)", "0", constantVetoUnresolved},
		{"sqrt(sqrt(2)*sqrt(2) - 2)", "0", constantVetoUnresolved},
		{"(sqrt(2)*sqrt(2) - 2)^(-1)", "0", constantVetoUnresolved},
		{"(sqrt(2)*sqrt(2) - 2)^(1/2)", "0", constantVetoUnresolved},
	} {
		if got := constantNumericVeto(gfzjsParse(t, tc.a), gfzjsParse(t, tc.b)); got != tc.want {
			t.Errorf("constantNumericVeto(%s, %s) = %v; want %v", tc.a, tc.b, got, tc.want)
		}
	}
}

// A zero in the field is not "equal" when one side has no value, and not when a wrong-sheet
// product hides under a large term.
func TestGfzjsCompareConstantsPolesAndHiddenSheets(t *testing.T) {
	notEqual := func(a, b string) {
		t.Helper()
		got, err := compareConstantTexts(a, b)
		if err != nil {
			t.Fatalf("%s vs %s: %v", a, b, err)
		}
		if got.relation == constantsEqual {
			t.Errorf("%s vs %s = equal (%s); want undecided or different", a, b, got.reason)
		}
	}
	// The tan(k*pi/2) family, in several spellings, against zero, a number and itself plus a number.
	for _, k := range []string{"1", "3", "5", "-1", "-3", "7"} {
		pole := "tan(" + k + "*pi/2)"
		notEqual(pole, "0")
		notEqual("0", pole)
		notEqual(pole, "1")
		notEqual(pole, pole)
		notEqual(pole+" + 1", "1")
		notEqual("sin("+k+"*pi)/(1 + cos("+k+"*pi))", "0")
		notEqual("sin("+k+"*pi)/cos("+k+"*pi/2)", "0")
		notEqual("sin("+k+"*pi)/(1 + cos("+k+"*pi))", pole)
	}
	notEqual("tan(pi/4 + pi/4)", "0")
	notEqual("1/(sqrt(2)*sqrt(2) - 2)", "0")
	notEqual("log(sqrt(2)*sqrt(2) - 2)", "0")
	// A wrong sheet under a large literal or a cancelling zero term, for several magnitudes.
	for _, lit := range []string{"10^10", "10^12", "10^20", "10^30", "10^100", "10^400"} {
		notEqual(lit+" + sqrt(-2)*sqrt(-3)", lit+" + sqrt(6)")
		notEqual(lit+" + sqrt(-3)*sqrt(-5)", lit+" + sqrt(15)")
		notEqual(lit+"*(sqrt(2)*sqrt(3) - sqrt(6)) + sqrt(-2)*sqrt(-3)", "sqrt(6)")
		notEqual(lit+"*(sqrt(2)*sqrt(3) - sqrt(6)) + sqrt(-2)*sqrt(-3)", "sqrt(6) + "+lit+"*(sqrt(3)*sqrt(5) - sqrt(15))")
	}
	notEqual("1 + 10^(-20)*sqrt(-2)*sqrt(-3)", "1 + 10^(-20)*sqrt(6)")
	// Real pairs with rigorous enclosures are still accepted at any magnitude.
	for _, tc := range [][2]string{
		{"exp(1000)*sqrt(2)*sqrt(3)", "exp(1000)*sqrt(6)"},
		{"exp(-1000)*sqrt(2)*sqrt(3)", "exp(-1000)*sqrt(6)"},
		{"10^400*sqrt(2)*sqrt(3)", "10^400*sqrt(6)"},
		{"10^30 + sqrt(2)*sqrt(3)", "10^30 + sqrt(6)"},
		{"10^100 + sqrt(3)*sqrt(5)", "sqrt(15) + 10^100"},
		{"sqrt(3)*sqrt(3) - 3", "0"},
		{"sin(pi)/(2 + cos(pi))", "0"},
	} {
		got, err := compareConstantTexts(tc[0], tc[1])
		if err != nil || got.relation != constantsEqual {
			t.Errorf("%s vs %s = %s (%s), %v; want equal", tc[0], tc[1], gfzjsRelationName(got.relation), got.reason, err)
		}
	}
}

func gfzjsParse(t *testing.T, text string) ast.Expr {
	t.Helper()
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatal(err)
	}
	return parsed
}

// The limit engine's function list: a formula with abs, sign or floor is not sent to it.
func TestGfzjsLimitEngineAdmission(t *testing.T) {
	for text, want := range map[string]bool{
		"sin(n)/n":                    true,
		"(1+1/n)^n":                   true,
		"exp(-n)+atan(n)":             true,
		"abs(n)":                      false,
		"sign(1/n)":                   false,
		"floor(1/n)":                  false,
		"n + abs(sin(n))":             false,
		"f(n)":                        false,
		"sqrt(n+1)-sqrt(n)+tanh(1/n)": true,
	} {
		if got := sequenceLimitEngineAdmits(gfzjsParse(t, text)); got != want {
			t.Errorf("sequenceLimitEngineAdmits(%s) = %v; want %v", text, got, want)
		}
	}
}

// The target is DISPLAYED as written unless the simplifier's text is certified the same number
// (the simplifier merges radicals regardless of branch), so a correct verdict never prints a
// contradictory target (Ferratica-gfzjs review round 3).
func TestGfzjsTargetDisplayIsBranchCorrect(t *testing.T) {
	for _, tc := range []struct {
		seq, metric, target string
		wantTrue            bool
		badTarget           string // must not appear as "target = <badTarget>"
	}{
		{"0", "discrete", "sqrt(-1)*sqrt(-1)+1", true, "2"},
		{"1/n", "euclidean", "sqrt(-1)*sqrt(-1)+1", true, "2"},
		{"-1+1/n", "euclidean", "sqrt(-1)*sqrt(-1)", true, "1"},
	} {
		got, err := MetricSequenceConvergesString(tc.seq, tc.metric, tc.target, "n")
		if err != nil {
			t.Errorf("metric_sequence_converges(%s, %s, %s, n): %v", tc.seq, tc.metric, tc.target, err)
			continue
		}
		if strings.Contains(got, "converges = true") != tc.wantTrue {
			t.Errorf("metric_sequence_converges(%s, %s, %s, n) = %s; want converges = %v", tc.seq, tc.metric, tc.target, got, tc.wantTrue)
		}
		for _, field := range []string{"target = " + tc.badTarget + ",", "target = " + tc.badTarget + "}", "target = " + tc.badTarget + " "} {
			if strings.Contains(got, field) {
				t.Errorf("metric_sequence_converges(%s, %s, %s, n) prints the branch-blind target %q: %s", tc.seq, tc.metric, tc.target, tc.badTarget, got)
			}
		}
	}
	// A target the exact field cannot decide is undecided, and its message shows it as written, not
	// as the branch-blind merge (2*sqrt(6)).
	for _, tc := range [][2]string{{"sqrt(-2)*sqrt(-3)+sqrt(6)", "2*sqrt(6)"}, {"sqrt(-3)*sqrt(-5)+sqrt(15)", "2*sqrt(15)"}} {
		_, err := MetricSequenceConvergesString("0", "discrete", tc[0], "n")
		if err == nil {
			t.Errorf("metric_sequence_converges(0, discrete, %s, n) must be undecided", tc[0])
		} else if strings.Contains(err.Error(), tc[1]) {
			t.Errorf("the undecided message for %s prints the branch-blind merge %s: %v", tc[0], tc[1], err)
		}
	}
	// A target the simplifier rewrites correctly keeps its simplified form.
	got, err := MetricSequenceConvergesString("1/sqrt(2)+1/n", "euclidean", "sqrt(2)/2", "n")
	if err != nil || !strings.Contains(got, "converges = true") {
		t.Errorf("1/sqrt(2)+1/n -> sqrt(2)/2 = %s, %v; want converges", got, err)
	}
	// A pole target is reported as written, never as the 0/0 quotient the simplifier rewrites it to.
	for _, pole := range []string{"tan(pi/2)", "tan(3*pi/2)"} {
		_, err := MetricSequenceConvergesString("0", "discrete", pole, "n")
		if err == nil {
			t.Errorf("metric_sequence_converges(0, discrete, %s, n) must be undecided", pole)
			continue
		}
		if strings.Contains(err.Error(), "sin(pi)") {
			t.Errorf("the undecided message for %s prints the simplifier's rewrite: %v", pole, err)
		}
	}
}

// The limit engine answers for the formula the normalizer hands it, which merges radicals without
// regard to branch. A sequence whose principal-branch values change under that merge is undecided,
// not "converges to the merged limit" (Ferratica-gfzjs review round 3).
func TestGfzjsMergedRadicalSequenceIsNotCertified(t *testing.T) {
	for _, tc := range []struct{ seq, wrongTarget string }{
		{"sqrt(-2)*sqrt(-3)+1/n", "sqrt(6)"},
		{"sqrt(-3)*sqrt(-5)+1/n", "sqrt(15)"},
		{"sqrt(-1)*sqrt(-1)+1/n", "1"},
		{"1/n+sqrt(-2)*sqrt(-7)", "sqrt(14)"},
		{"(sqrt(-2)*sqrt(-3)+1/n)/2", "sqrt(6)/2"},
	} {
		got, err := MetricSequenceConvergesString(tc.seq, "euclidean", tc.wrongTarget, "n")
		if err == nil {
			t.Errorf("metric_sequence_converges(%s, euclidean, %s, n) = %s; want undecided", tc.seq, tc.wrongTarget, got)
		}
		if got, err := IsNullSequenceString(tc.seq+"-"+tc.wrongTarget, "n"); err == nil && strings.Contains(got, "null_sequence = true") {
			t.Errorf("is_null_sequence(%s - %s) = %s; the merged-radical limit must not be certified", tc.seq, tc.wrongTarget, got)
		}
	}
	// Sequences whose merges are exact keep their verdicts, with constant and n-dependent radicals.
	for _, tc := range []struct{ seq, target string }{
		{"sqrt(2)*sqrt(3)+1/n", "sqrt(6)"},
		{"sqrt(2)*sqrt(3)*sqrt(5)+1/n", "sqrt(30)"},
		{"sqrt(n+1)-sqrt(n)", "0"},
		{"1/sqrt(2)+1/n", "sqrt(2)/2"},
	} {
		got, err := MetricSequenceConvergesString(tc.seq, "euclidean", tc.target, "n")
		if err != nil || !strings.Contains(got, "converges = true") {
			t.Errorf("metric_sequence_converges(%s, euclidean, %s, n) = %s, %v; want converges = true", tc.seq, tc.target, got, err)
		}
	}
}
