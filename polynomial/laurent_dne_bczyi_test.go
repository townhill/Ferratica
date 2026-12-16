package polynomial

import (
	"errors"
	"strings"
	"testing"
)

// Ferratica-bczyi: the limit engine reports a divergent or oscillating
// limit by the TEXT "Does not exist" (also "Infinity" and "-Infinity"). That text
// parses as the variable-free product Does*not*exist, so isFiniteLaurentLimit
// used to count it as a finite value, and detectFinitePoleOrder reported pole
// order 0 for exp(1/x), sin(1/x), x*exp(1/x), ... at 0. Every Laurent API then
// turned that into a confident number (residue 0, "removable", pole order 0).
//
// Two independent defects are covered:
//
//   - sentinels were not rejected by isFiniteLaurentLimit;
//   - limit data can never certify meromorphy. The probe reports 0 for
//     x*exp(1/x) at 0 (and x*sin(1/x) really tends to 0), so even with the
//     sentinel rejected a finite limit proves nothing. Essential singularities
//     are refuted structurally instead, by ONE narrow rule
//     (laurentNonMeromorphicComposition): expr = R0 + R*h(u)^k with R0, R
//     rational, R != 0, k != 0, u rational with a pole at z0 and h from a fixed
//     list. Anything else is undecided and is never reported as "not
//     meromorphic". A zero limit is NOT a refutation either: a limit value is
//     only as reliable as the engine's rules (it used to report 0 for
//     x/tan(x/2), whose true limit is 1; fixed under bead packq).

const laurentBczyiEssential = "essential or unsupported"

// laurentBczyiEssentialPoint is one expression at one expansion point, all of
// whose singularities are essential (or whose local behavior is outside the
// supported meromorphic model), so no Laurent API may answer with a number.
type laurentBczyiEssentialPoint struct {
	expr  string
	point string
}

var laurentBczyiEssentialCases = []laurentBczyiEssentialPoint{
	// The reported cases.
	{"exp(1/x)", "0"},
	{"sin(1/x)", "0"},
	{"cos(1/x)", "0"},
	{"x*exp(1/x)", "0"},
	// Variations: other essential-singularity families.
	{"exp(1/x^2)", "0"},
	{"sin(1/x^2)", "0"},
	{"x^2*exp(1/x)", "0"},
	{"x^3*exp(1/x)", "0"},
	{"exp(1/x)/x", "0"},
	{"sin(1/x)/x", "0"},
	{"exp(1/x)/(x-1)", "0"},
	{"1/x + sin(1/x)", "0"},
	// Expansion points other than the origin.
	{"exp(1/(x-1))", "1"},
	{"sin(1/(x-2))", "2"},
	{"(x-1)*exp(1/(x-1))", "1"},
}

// requireLaurentBczyiNoNumber fails unless the API declined: an error, or the
// singularity classifier's "essential or unsupported". Anything else is a
// confident answer about a point where none is certified.
func requireLaurentBczyiNoNumber(t *testing.T, api, expr, point, got string, err error) {
	t.Helper()
	if err != nil {
		return
	}
	if got == laurentBczyiEssential {
		return
	}
	t.Errorf("%s(%s, x, %s) = %q with no error; want an error or %q", api, expr, point, got, laurentBczyiEssential)
}

func TestLaurentEssentialSingularitiesDeclineBczyi(t *testing.T) {
	for _, tc := range laurentBczyiEssentialCases {
		tc := tc
		t.Run(tc.expr+"@"+tc.point, func(t *testing.T) {
			got, err := ResidueString(tc.expr, "x", tc.point)
			requireLaurentBczyiNoNumber(t, "residue", tc.expr, tc.point, got, err)

			got, err = PoleOrderString(tc.expr, "x", tc.point)
			requireLaurentBczyiNoNumber(t, "pole_order", tc.expr, tc.point, got, err)

			got, err = ZeroOrderString(tc.expr, "x", tc.point)
			requireLaurentBczyiNoNumber(t, "zero_order", tc.expr, tc.point, got, err)

			got, err = PrincipalPartString(tc.expr, "x", tc.point, "3")
			requireLaurentBczyiNoNumber(t, "principal_part", tc.expr, tc.point, got, err)

			got, err = LaurentSeriesString(tc.expr, "x", tc.point, "3", "0")
			requireLaurentBczyiNoNumber(t, "laurent_series", tc.expr, tc.point, got, err)

			got, err = SeriesString(tc.expr, "x", tc.point, "0")
			requireLaurentBczyiNoNumber(t, "series", tc.expr, tc.point, got, err)

			// The classifier maps a declined analysis to this text and must never
			// report a removable, analytic or pole verdict here.
			got, err = SingularityTypeString(tc.expr, "x", tc.point)
			if err != nil {
				t.Errorf("singularity_type(%s, x, %s) returned error %v; want %q", tc.expr, tc.point, err, laurentBczyiEssential)
			} else if got != laurentBczyiEssential {
				t.Errorf("singularity_type(%s, x, %s) = %q; want %q", tc.expr, tc.point, got, laurentBczyiEssential)
			}
		})
	}
}

// The REPL examples from the bead, spelled out with their wrong values so a
// regression names the exact symptom.
func TestLaurentEssentialSingularitiesReportedValuesBczyi(t *testing.T) {
	for _, tc := range []struct {
		name  string
		run   func() (string, error)
		wrong []string
	}{
		{"residue(exp(1/x))", func() (string, error) { return ResidueString("exp(1/x)", "x", "0") }, []string{"0", "1"}},
		{"residue(sin(1/x))", func() (string, error) { return ResidueString("sin(1/x)", "x", "0") }, []string{"0", "1"}},
		{"residue(x*exp(1/x))", func() (string, error) { return ResidueString("x*exp(1/x)", "x", "0") }, []string{"0", "1/2"}},
		{"singularity_type(exp(1/x))", func() (string, error) { return SingularityTypeString("exp(1/x)", "x", "0") }, []string{"removable", "analytic"}},
		{"singularity_type(sin(1/x))", func() (string, error) { return SingularityTypeString("sin(1/x)", "x", "0") }, []string{"removable", "analytic"}},
		{"pole_order(exp(1/x))", func() (string, error) { return PoleOrderString("exp(1/x)", "x", "0") }, []string{"0"}},
		{"zero_order(exp(1/x))", func() (string, error) { return ZeroOrderString("exp(1/x)", "x", "0") }, []string{"0", "infinity"}},
		{"principal_part(exp(1/x),3)", func() (string, error) { return PrincipalPartString("exp(1/x)", "x", "0", "3") }, []string{"0"}},
		{"laurent_series(exp(1/x),3,0)", func() (string, error) { return LaurentSeriesString("exp(1/x)", "x", "0", "3", "0") }, []string{"0"}},
		{"series(exp(1/x),0)", func() (string, error) { return SeriesString("exp(1/x)", "x", "0", "0") }, []string{"0"}},
	} {
		got, err := tc.run()
		for _, wrong := range tc.wrong {
			if err == nil && got == wrong {
				t.Errorf("%s = %q, the pre-fix wrong answer", tc.name, got)
			}
		}
		// Whatever text comes back must never be the glued sentinel.
		if strings.Contains(strings.ToLower(got), "does") || strings.Contains(strings.ToLower(got), "exist") {
			t.Errorf("%s leaked the limit sentinel into its result: %q", tc.name, got)
		}
		if err == nil && got != laurentBczyiEssential {
			t.Errorf("%s = %q with no error; want an error or %q", tc.name, got, laurentBczyiEssential)
		}
	}
}

// Controls: genuine poles (odd and even order, where the real two-sided limit
// legitimately reports "Does not exist" or "Infinity" at the lower orders),
// removable points and zeros must keep their values.
//
// residue(1/sin(x), x, 0) and residue(1/tan(x), x, 0) were deliberately absent
// here: they printed 0 on main 3b532e0de because the limit engine reported
// lim x/tan(x/2) = 0 (true value 1). Bead packq fixed the engine and pins both
// residues at 1 in limit_engine_packq_test.go. Their pole ORDERS are pinned
// below.
func TestLaurentControlsKeepValuesBczyi(t *testing.T) {
	for _, tc := range []struct {
		name string
		run  func() (string, error)
		want string
	}{
		{"residue(1/x)", func() (string, error) { return ResidueString("1/x", "x", "0") }, "1"},
		{"residue(exp(x)/x^3)", func() (string, error) { return ResidueString("exp(x)/x^3", "x", "0") }, "1/2"},
		{"residue(1/(x^2-1) at 1)", func() (string, error) { return ResidueString("1/(x^2-1)", "x", "1") }, "1/2"},
		{"pole_order(1/x^3)", func() (string, error) { return PoleOrderString("1/x^3", "x", "0") }, "3"},
		{"pole_order(1/x^2)", func() (string, error) { return PoleOrderString("1/x^2", "x", "0") }, "2"},
		{"pole_order(1/x)", func() (string, error) { return PoleOrderString("1/x", "x", "0") }, "1"},
		{"pole_order(exp(x)/x^3)", func() (string, error) { return PoleOrderString("exp(x)/x^3", "x", "0") }, "3"},
		{"pole_order(1/sin(x))", func() (string, error) { return PoleOrderString("1/sin(x)", "x", "0") }, "1"},
		{"pole_order(cos(x)/x^3)", func() (string, error) { return PoleOrderString("cos(x)/x^3", "x", "0") }, "3"},
		{"pole_order(1/(x-1)^3 at 1)", func() (string, error) { return PoleOrderString("1/(x-1)^3", "x", "1") }, "3"},
		{"singularity_type(sin(x)/x)", func() (string, error) { return SingularityTypeString("sin(x)/x", "x", "0") }, "removable"},
		{"singularity_type(1/x^3)", func() (string, error) { return SingularityTypeString("1/x^3", "x", "0") }, "pole of order 3"},
		{"singularity_type(1/sin(x))", func() (string, error) { return SingularityTypeString("1/sin(x)", "x", "0") }, "pole of order 1"},
		{"zero_order(sin(x))", func() (string, error) { return ZeroOrderString("sin(x)", "x", "0") }, "1"},
		{"zero_order(sin(x)-x)", func() (string, error) { return ZeroOrderString("sin(x)-x", "x", "0") }, "3"},
		{"zero_order(sin(x)/x)", func() (string, error) { return ZeroOrderString("sin(x)/x", "x", "0") }, "0"},
		{"zero_order(1-cos(x))", func() (string, error) { return ZeroOrderString("1-cos(x)", "x", "0") }, "2"},
	} {
		got, err := tc.run()
		if err != nil {
			t.Errorf("%s returned error: %v", tc.name, err)
			continue
		}
		if got != tc.want {
			t.Errorf("%s = %q, want %q", tc.name, got, tc.want)
		}
	}
}

// A removable zero (the first finite limit is at k = 0) is not a certificate of
// non-meromorphy: the zero test applies only from k = 1.
func TestLaurentRemovableZeroLimitAtOrderZeroBczyi(t *testing.T) {
	got, err := LaurentSeriesString("(1-cos(x))/x", "x", "0", "1", "3")
	if err != nil {
		t.Fatalf("laurent_series((1-cos(x))/x) returned error: %v", err)
	}
	if !strings.Contains(got, "1/2*x") || strings.Contains(got, "/(x") {
		t.Fatalf("unexpected series for (1-cos(x))/x: %q", got)
	}
	if got, err := SingularityTypeString("(1-cos(x))/x", "x", "0"); err != nil || got != "removable" {
		t.Fatalf("singularity_type((1-cos(x))/x) = %q, %v; want removable", got, err)
	}
}

// Every text the limit engine can emit INSTEAD of a value is rejected by
// isFiniteLaurentLimit; real values pass.
func TestIsFiniteLaurentLimitRejectsEngineSentinelsBczyi(t *testing.T) {
	for _, sentinel := range laurentLimitSentinels {
		for _, text := range []string{sentinel, " " + sentinel + " ", strings.ToLower(sentinel), strings.ToUpper(sentinel)} {
			if isFiniteLaurentLimit(text, "x") {
				t.Errorf("isFiniteLaurentLimit(%q) = true; a sentinel is not a value", text)
			}
		}
	}
	for _, text := range []string{"", "   ", "Does not exist", "Infinity", "-Infinity", "+Infinity", "undefined", "NaN", "indeterminate", "unresolved", "unable to determine limit symbolically", "x", "1/x"} {
		if isFiniteLaurentLimit(text, "x") {
			t.Errorf("isFiniteLaurentLimit(%q) = true; want false", text)
		}
	}
	for _, text := range []string{"0", "1", "-1/2", "exp(1)", "sqrt(2)", "pi", "a+b", "exp(1/2)"} {
		if !isFiniteLaurentLimit(text, "x") {
			t.Errorf("isFiniteLaurentLimit(%q) = false; want true", text)
		}
	}
}

// The sentinels above are exactly the ones the engine returns: take them from
// LimitString itself so a new spelling in limit_string.go cannot slip through.
func TestEngineLimitSentinelsAreRejectedBczyi(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want string
	}{
		{"exp(1/x)", limitDoesNotExist},
		{"sin(1/x)", limitDoesNotExist},
		{"1/x", limitDoesNotExist},
		{"1/x^2", limitPositiveInfinity},
		{"-1/x^2", limitNegativeInfinity},
	} {
		got, err := LimitString(tc.expr, "x", "0")
		if err != nil {
			t.Errorf("LimitString(%s) returned error: %v", tc.expr, err)
			continue
		}
		if got != tc.want {
			t.Errorf("LimitString(%s) = %q, want %q", tc.expr, got, tc.want)
		}
		if !isLaurentLimitSentinel(got) {
			t.Errorf("isLaurentLimitSentinel(%q) = false for the engine result of %s", got, tc.expr)
		}
		if isFiniteLaurentLimit(got, "x") {
			t.Errorf("isFiniteLaurentLimit(%q) = true for the engine result of %s", got, tc.expr)
		}
	}
}

// laurentBczyiCompositionRefuted reports whether the narrow rule refutes
// meromorphy of expr at point.
func laurentBczyiCompositionRefuted(t *testing.T, expr, point string) bool {
	t.Helper()
	parsed, pointAST, err := parseLaurentPointInputs(expr, "x", point)
	if err != nil {
		t.Fatalf("parse %s: %v", expr, err)
	}
	_, found := laurentNonMeromorphicComposition(parsed, "x", pointAST)
	return found
}

// The rule refutes only expr = R0 + R*h(u)^k with R0, R rational, R != 0, k != 0,
// u rational with a pole at z0, h from the fixed list.
func TestLaurentNonMeromorphicCompositionBczyi(t *testing.T) {
	for _, tc := range laurentBczyiEssentialCases {
		if !laurentBczyiCompositionRefuted(t, tc.expr, tc.point) {
			t.Errorf("laurentNonMeromorphicComposition(%s at %s) = false; want a refutation", tc.expr, tc.point)
		}
	}
	// Each family of the rule, with a rational cofactor R and a rational
	// summand R0 where they apply.
	for _, tc := range []struct{ expr, point string }{
		// (i) entire transcendental h, and negative / larger powers k.
		{"cosh(1/x)", "0"},
		{"sinh(1/x)", "0"},
		{"exp(-1/x^2)", "0"},
		{"exp(2/x)", "0"},
		{"exp(-3/(x-1)^2)", "1"},
		{"2^(1/x)", "0"},
		{"exp(1/x)^2", "0"},
		{"sin(1/x)^3/x", "0"},
		{"1/sin(1/x)", "0"},
		{"x/cos(1/x)^2", "0"},
		{"exp(1/(x^2-1))", "1"},
		{"exp(1/(x^2-1))", "-1"},
		{"sin(1/(x-1)^3) + 7", "1"},
		{"(x+1)*exp(1/x) - 1/(x^2+1)", "0"},
		// (ii) poles accumulate at the point.
		{"tan(1/x)", "0"},
		{"cot(1/x)", "0"},
		{"x*tanh(1/x)", "0"},
		{"sec(1/x)^2", "0"},
		// (iii) a cut of the principal branch passes through the point.
		{"log(1/x)", "0"},
		{"atan(1/x)", "0"},
		{"asin(1/x)", "0"},
		{"acosh(1/x)", "0"},
		{"log(1/(x-3)) + x", "3"},
		// (iv) non-integer constant power, with k*p/q not an integer.
		{"(1/x)^(1/3)", "0"},
		{"(1/x)^(1/2)", "0"},
		{"x*(1/x)^(1/2)", "0"},
	} {
		if !laurentBczyiCompositionRefuted(t, tc.expr, tc.point) {
			t.Errorf("laurentNonMeromorphicComposition(%s at %s) = false; want a refutation", tc.expr, tc.point)
		}
	}
	// Outside the rule: the operand is analytic (or only removably singular) at
	// the point, the power is an integer, no atom is present, or the atom's power
	// cancels. None of these is refuted.
	for _, tc := range []struct{ expr, point string }{
		{"exp(1/x)", "1"},
		{"sin(1/(x-2))", "0"},
		{"exp(x)/x^3", "0"},
		{"exp(1/(x^2+1))", "0"},
		{"sin(x)/x", "0"},
		{"exp(sin(x)/x)", "0"},
		{"1/sin(x)", "0"},
		{"1/tan(x)", "0"},
		{"(1-cos(x))/x", "0"},
		{"cos(x)/x^3", "0"},
		{"x^(-3)", "0"},
		{"(1/x)^2", "0"},
		{"sqrt(x+1)", "0"},
		{"exp(1/(x-1))", "0"},
		{"1^(1/x)", "0"},
		{"exp(1/x) - exp(1/x) + 1/x", "0"},
		{"0*exp(1/x)", "0"},
		// asec(1/x) = acos(x), which is analytic at 0: the reciprocal inverse
		// functions are not on the list.
		{"asec(1/x)", "0"},
		{"acsc(1/x)", "0"},
		// A sum of the atom with a NON-rational term is not R0 + R*h^k.
		{"exp(1/x) + exp(x)", "0"},
		// Two different powers of the atom are neither (P) nor (S).
		{"exp(1/x)^2 + exp(1/x)", "0"},
	} {
		if laurentBczyiCompositionRefuted(t, tc.expr, tc.point) {
			t.Errorf("laurentNonMeromorphicComposition(%s at %s) = true; outside the narrow rule", tc.expr, tc.point)
		}
	}
}

// A refutation of a sub-expression must never become a refutation of a
// meromorphic whole. Each of these contains a sub-expression that is not
// meromorphic at 0, or a function of a non-meromorphic value, and each is
// meromorphic (analytic, in most cases) at 0. The narrow rule must not fire, so
// no path returns laurentNotMeromorphicError or prints "not meromorphic".
func TestLaurentNarrowRuleNeverRefutesMeromorphicBczyi(t *testing.T) {
	for _, tc := range []struct {
		expr string
		why  string
	}{
		{"exp(1/x)*exp(-1/x)", "= 1"},
		{"(1/x)^(1/2)*(1/x)^(1/2)", "= 1/x"},
		{"sin(1/x)^2+cos(1/x)^2", "= 1"},
		{"exp(log(1/x))", "= 1/x"},
		{"cos(sqrt(x))", "analytic at 0"},
		{"exp(2*log(x))", "= x^2"},
		{"exp(1/x)/exp(1/x)", "= 1"},
		{"exp(1/x) - exp(1/x) + 1/x", "= 1/x"},
		{"(sin(1/x)^2+cos(1/x)^2)/x", "= 1/x"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			if laurentBczyiCompositionRefuted(t, tc.expr, "0") {
				t.Errorf("laurentNonMeromorphicComposition(%s) refuted a meromorphic function (%s)", tc.expr, tc.why)
			}
			parsed, pointAST, err := parseLaurentPointInputs(tc.expr, "x", "0")
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			_, err = laurentSeriesDataForExpr(tc.expr, parsed, "x", pointAST, 3, 0)
			var notMeromorphic *laurentNotMeromorphicError
			if errors.As(err, &notMeromorphic) {
				t.Errorf("laurentSeriesDataForExpr(%s) returned %v for a meromorphic function (%s)", tc.expr, err, tc.why)
			}
			type api struct {
				name string
				run  func() (string, error)
			}
			for _, a := range []api{
				{"residue", func() (string, error) { return ResidueString(tc.expr, "x", "0") }},
				{"pole_order", func() (string, error) { return PoleOrderString(tc.expr, "x", "0") }},
				{"principal_part", func() (string, error) { return PrincipalPartString(tc.expr, "x", "0", "3") }},
				{"laurent_series", func() (string, error) { return LaurentSeriesString(tc.expr, "x", "0", "3", "0") }},
				{"singularity_type", func() (string, error) { return SingularityTypeString(tc.expr, "x", "0") }},
			} {
				got, err := a.run()
				if err != nil && strings.Contains(err.Error(), "not meromorphic") {
					t.Errorf("%s(%s) = %q, %v: false refutation of a meromorphic function (%s)", a.name, tc.expr, got, err, tc.why)
				}
			}
		})
	}
}

// A refutation must hold for EVERY value of the parameters it prints about. The
// rule therefore fires only when u contains no symbol but x, the leading Laurent
// coefficient of u at z0 is a nonzero rational constant, and R contains no symbol
// but x. exp(a/x) is essential for every a != 0 but is the constant 1 at a = 0,
// a*exp(1/x) is 0 at a = 0, and exp(1/(a*x)) is undefined there, so none is
// refuted: they are undecided and fall through to the existing path.
func TestLaurentRefutationNeedsParameterFreeCertificateBczyi(t *testing.T) {
	for _, tc := range []struct{ expr, point string }{
		{"exp(a/x)", "0"},
		{"sin(a/x)", "0"},
		{"a*exp(1/x)", "0"},
		{"exp(1/(a*x))", "0"},
		{"exp(1/(x-a))", "a"},
		{"x*exp(a/x)", "0"},
		{"exp(1/x) + a*exp(1/x)", "0"},
	} {
		if laurentBczyiCompositionRefuted(t, tc.expr, tc.point) {
			t.Errorf("laurentNonMeromorphicComposition(%s at %s) refuted a parametric input; the claim fails at a special parameter value", tc.expr, tc.point)
		}
		parsed, pointAST, err := parseLaurentPointInputs(tc.expr, "x", tc.point)
		if err != nil {
			t.Fatalf("parse %s: %v", tc.expr, err)
		}
		_, err = laurentSeriesDataForExpr(tc.expr, parsed, "x", pointAST, 3, 0)
		var notMeromorphic *laurentNotMeromorphicError
		if errors.As(err, &notMeromorphic) {
			t.Errorf("laurentSeriesDataForExpr(%s at %s) returned the not-meromorphic refutation %v", tc.expr, tc.point, err)
		}
	}

	// Where the existing path can be checked it must not print a wrong number.
	// These all decline today (an error, or "essential or unsupported").
	// x*exp(a/x) is not in this list: it is not refuted structurally (a may be
	// 0). Its limit probe used to report 0 (bead packq), so the existing path
	// printed residue 0 / "removable", which is wrong for a != 0; the engine now
	// declines it, and TestPackqLaurentDoesNotCallEssentialSingularityRemovable
	// pins that.
	for _, tc := range []struct{ expr, point string }{
		{"exp(a/x)", "0"},
		{"sin(a/x)", "0"},
		{"a*exp(1/x)", "0"},
		{"exp(1/(a*x))", "0"},
		{"exp(1/(x-a))", "a"},
	} {
		got, err := ResidueString(tc.expr, "x", tc.point)
		requireLaurentBczyiNoNumber(t, "residue", tc.expr, tc.point, got, err)
		got, err = PoleOrderString(tc.expr, "x", tc.point)
		requireLaurentBczyiNoNumber(t, "pole_order", tc.expr, tc.point, got, err)
		got, err = LaurentSeriesString(tc.expr, "x", tc.point, "3", "0")
		requireLaurentBczyiNoNumber(t, "laurent_series", tc.expr, tc.point, got, err)
		got, err = SingularityTypeString(tc.expr, "x", tc.point)
		if err != nil || got != laurentBczyiEssential {
			t.Errorf("singularity_type(%s, x, %s) = %q, %v; want %q", tc.expr, tc.point, got, err, laurentBczyiEssential)
		}
	}

	// The certificate itself: parameter-free, rational leading coefficient.
	for _, tc := range []struct {
		operand, point string
		want           bool
	}{
		{"1/x", "0", true},
		{"-3/(x-1)^2", "1", true},
		{"1/(x^2-1)", "1", true},
		{"x/(x-1)", "1", true},
		{"1/(x^2+1)", "0", false}, // no pole
		{"x", "0", false},
		{"a/x", "0", false},
		{"1/(a*x)", "0", false},
		{"1/(x-a)", "a", false},
		{"pi/x", "0", false},
	} {
		parsed, pointAST, err := parseLaurentPointInputs(tc.operand, "x", tc.point)
		if err != nil {
			t.Fatalf("parse %s: %v", tc.operand, err)
		}
		if got := laurentRationalOperandHasPole(parsed, "x", pointAST); got != tc.want {
			t.Errorf("laurentRationalOperandHasPole(%s at %s) = %v, want %v", tc.operand, tc.point, got, tc.want)
		}
	}
}

// exp(exp(1/x)) has an operand that is itself not rational, so it is outside the
// narrow rule and may be undecided. It must still never print a number.
func TestLaurentNestedEssentialIsNotANumberBczyi(t *testing.T) {
	for _, expr := range []string{"exp(exp(1/x))", "sin(exp(1/x))", "exp(sin(1/x))"} {
		got, err := ResidueString(expr, "x", "0")
		requireLaurentBczyiNoNumber(t, "residue", expr, "0", got, err)
		got, err = PoleOrderString(expr, "x", "0")
		requireLaurentBczyiNoNumber(t, "pole_order", expr, "0", got, err)
		got, err = PrincipalPartString(expr, "x", "0", "3")
		requireLaurentBczyiNoNumber(t, "principal_part", expr, "0", got, err)
		got, err = LaurentSeriesString(expr, "x", "0", "3", "0")
		requireLaurentBczyiNoNumber(t, "laurent_series", expr, "0", got, err)
		got, err = SingularityTypeString(expr, "x", "0")
		if err != nil || got != laurentBczyiEssential {
			t.Errorf("singularity_type(%s, x, 0) = %q, %v; want %q", expr, got, err, laurentBczyiEssential)
		}
	}
}

// laurentSeriesDataForExpr returns the typed refutation for a proved essential
// singularity, and still returns data for meromorphic input; a plain
// detectFinitePoleOrder keeps the order of genuine poles and removable points.
func TestLaurentSeriesDataTypedRefutationBczyi(t *testing.T) {
	data := func(expr, point string) (*laurentSeriesData, error) {
		t.Helper()
		parsed, pointAST, err := parseLaurentPointInputs(expr, "x", point)
		if err != nil {
			t.Fatalf("parse %s: %v", expr, err)
		}
		return laurentSeriesDataForExpr(expr, parsed, "x", pointAST, 3, 0)
	}
	for _, tc := range laurentBczyiEssentialCases {
		d, err := data(tc.expr, tc.point)
		var notMeromorphic *laurentNotMeromorphicError
		if !errors.As(err, &notMeromorphic) {
			t.Errorf("laurentSeriesDataForExpr(%s at %s) = %v, %v; want laurentNotMeromorphicError", tc.expr, tc.point, d, err)
			continue
		}
		if !strings.Contains(err.Error(), "not meromorphic") || strings.Contains(strings.ToLower(err.Error()), "does not exist") {
			t.Errorf("unexpected refutation text %q", err.Error())
		}
	}

	for _, tc := range []struct {
		expr, point string
		want        int
	}{
		{"1/sin(x)", "0", 1},
		{"exp(x)/x^3", "0", 3},
		{"cos(x)/x^3", "0", 3},
		{"1/tan(x)", "0", 1},
		{"sin(x)/x", "0", 0},
		{"sin(x)", "0", 0},
		{"exp(x)/(x-1)^2", "1", 2},
	} {
		parsed, pointAST, err := parseLaurentPointInputs(tc.expr, "x", tc.point)
		if err != nil {
			t.Fatalf("parse %s: %v", tc.expr, err)
		}
		order, err := detectFinitePoleOrder(parsed, "x", pointAST, defaultLaurentPoleSearchOrder)
		if err != nil {
			t.Errorf("detectFinitePoleOrder(%s at %s) returned error %v; want %d", tc.expr, tc.point, err, tc.want)
			continue
		}
		if order != tc.want {
			t.Errorf("detectFinitePoleOrder(%s at %s) = %d, want %d", tc.expr, tc.point, order, tc.want)
		}
	}
}

// Analytic operands at the expansion point must keep working: the refutation
// fires only at a pole of the operand.
func TestLaurentEssentialFunctionAwayFromThePoleBczyi(t *testing.T) {
	for _, tc := range []struct {
		name string
		run  func() (string, error)
		want string
	}{
		{"residue(exp(1/x)/(x-1) at 1)", func() (string, error) { return ResidueString("exp(1/x)/(x-1)", "x", "1") }, "exp(1)"},
		{"pole_order(exp(1/x)/(x-1) at 1)", func() (string, error) { return PoleOrderString("exp(1/x)/(x-1)", "x", "1") }, "1"},
		{"residue(sin(x)/x^2)", func() (string, error) { return ResidueString("sin(x)/x^2", "x", "0") }, "1"},
		// The expression is undefined at 0 (sin(0)/0) but the singularity is removable.
		{"singularity_type(exp(sin(x)/x))", func() (string, error) { return SingularityTypeString("exp(sin(x)/x)", "x", "0") }, "removable"},
	} {
		got, err := tc.run()
		if err != nil {
			t.Errorf("%s returned error: %v", tc.name, err)
			continue
		}
		if got != tc.want {
			t.Errorf("%s = %q, want %q", tc.name, got, tc.want)
		}
	}
}

// The analytic Taylor fallback evaluates by substitution, which turns
// x*exp(1/x) at 0 into 0*exp(1/0) = 0. It must decline whenever the
// substituted expression divides by zero.
func TestSeriesTaylorStringRejectsDivisionByZeroBczyi(t *testing.T) {
	for _, expr := range []string{"x*exp(1/x)", "x*sin(1/x)", "x*cos(1/x)", "x^2*exp(1/x)"} {
		parsed, pointAST, err := parseLaurentPointInputs(expr, "x", "0")
		if err != nil {
			t.Fatalf("parse %s: %v", expr, err)
		}
		if got, err := seriesTaylorString(parsed, "x", pointAST, 2); err == nil {
			t.Errorf("seriesTaylorString(%s, 0) = %q with no error; the point is a singularity", expr, got)
		}
	}
	parsed, pointAST, err := parseLaurentPointInputs("exp(x)*sin(x)", "x", "0")
	if err != nil {
		t.Fatalf("parse control: %v", err)
	}
	if got, err := seriesTaylorString(parsed, "x", pointAST, 2); err != nil || strings.TrimSpace(got) == "" || got == "0" {
		t.Errorf("seriesTaylorString(exp(x)*sin(x), 0) = %q, %v; want a nonzero series", got, err)
	}
}
