package polynomial

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// Bead Ferratica-packq: the limit engine returned values where the
// mathematics gives none. These tests pin the corrected answers, the controls
// that must not move, and the families each root cause generalises to.
//
// Root causes (limit_soundness.go has the details):
//  1. Direct substitution trusted the field builder, which folds a literal 0
//     factor or numerator before it reads the other operand (0/sin(0)^3 -> 0).
//  2. ast.Format printed the base of (-1)^n as -1^n, which reads back as -(1^n).
//  3. sqrt(0) was left as opaque text, so a squeeze to 0 was never recognised.
//  4. L'Hopital's rule was applied as an equivalence; it is an implication.
//  5. (-1)^g was not known to be a bounded oscillating factor.
//  6. Sign errors in the growth-hierarchy product rule.

type packqLimitCase struct {
	expr, variable, point, dir string
	want                       string
}

func runPackqLimitCases(t *testing.T, cases []packqLimitCase) {
	t.Helper()
	for _, tc := range cases {
		name := "limit(" + tc.expr + ", " + tc.variable + ", " + tc.point + ")"
		if tc.dir != "" {
			name += "[" + tc.dir + "]"
		}
		t.Run(name, func(t *testing.T) {
			var got string
			var err error
			if tc.dir == "" {
				got, err = LimitString(tc.expr, tc.variable, tc.point)
			} else {
				got, err = LimitString(tc.expr, tc.variable, tc.point, tc.dir)
			}
			if tc.want == "UNDECIDED" {
				// A limit that cannot be decided must say so: an error, and never a value.
				if err == nil {
					t.Fatalf("%s = %q; this limit is not decidable by the engine and must report an error", name, got)
				}
				return
			}
			if err != nil {
				t.Fatalf("%s returned error %v, want %q", name, err, tc.want)
			}
			if got != tc.want {
				t.Fatalf("%s = %q, want %q", name, got, tc.want)
			}
		})
	}
}

// The rows reported in the bead, with the true value of each.
func TestPackqReportedRows(t *testing.T) {
	runPackqLimitCases(t, []packqLimitCase{
		// (-1)^n does not converge: -1^n was read as the constant -1.
		{"(-1)^n", "n", "inf", "", limitDoesNotExist},
		{"2*(-1)^n", "n", "inf", "", limitDoesNotExist},
		{"(-1)^x", "x", "inf", "", limitDoesNotExist},

		// x/sin(x)^3 ~ 1/x^2 -> +inf; x^2/sin(x)^3 ~ 1/x has opposite one-sided limits.
		{"x/sin(x)^3", "x", "0", "", limitPositiveInfinity},
		{"x^2/sin(x)^3", "x", "0", "", limitDoesNotExist},
		{"x^2/sin(x)^3", "x", "0", "+", limitPositiveInfinity},
		{"x^2/sin(x)^3", "x", "0", "-", limitNegativeInfinity},

		// Squeeze: |cos n|/sqrt(n) <= 1/sqrt(n) -> 0.
		{"cos(n)/sqrt(n)", "n", "inf", "", "0"},

		// x*exp(1/x): +inf from the right, 0 from the left.
		{"x*exp(1/x)", "x", "0", "", limitDoesNotExist},
		{"x*exp(1/x)", "x", "0", "+", limitPositiveInfinity},
		{"x*exp(1/x)", "x", "0", "-", "0"},
		// For symbolic a the sign of a decides: no value may be returned.
		{"x*exp(a/x)", "x", "0", "", "UNDECIDED"},
		{"x*exp(a/x)", "x", "0", "+", "UNDECIDED"},

		// x/tan(x/2) = 2 * (x/2)/tan(x/2) -> 2.
		{"x/tan(x/2)", "x", "0", "", "2"},
	})
}

// Controls that were right before and must stay right.
func TestPackqControls(t *testing.T) {
	runPackqLimitCases(t, []packqLimitCase{
		{"sin(n)/n", "n", "inf", "", "0"},
		{"x/sin(x)", "x", "0", "", "1"},
		{"sin(x)/x", "x", "0", "", "1"},
		{"(1+1/n)^n", "n", "inf", "", "exp(1)"},
		{"1/x", "x", "0", "", limitDoesNotExist},
		{"1/x^2", "x", "0", "", limitPositiveInfinity},
		{"x*sin(1/x)", "x", "0", "", "0"},
		{"exp(-1/x^2)", "x", "0", "", "0"},
		{"x^x", "x", "0", "+", "1"},
		{"(sin(x)-x)/x^3", "x", "0", "", "-1/6"},
		{"(1-cos(x))/x^2", "x", "0", "", "1/2"},
		{"(x^2-1)/(x-1)", "x", "1", "", "2"},
		{"sin(1/x)", "x", "0", "", limitDoesNotExist},
		{"sin(x)/x", "x", "inf", "", "0"},
	})
}

// The zero-shortcut family: a literal 0 numerator or factor over or beside a
// quantity that is undefined at the point. Every one of these returned 0.
func TestPackqZeroTimesUndefinedFamily(t *testing.T) {
	runPackqLimitCases(t, []packqLimitCase{
		{"x/tan(x)", "x", "0", "", "1"},
		{"x*cot(x)", "x", "0", "", "1"},
		{"x*cos(x)/sin(x)", "x", "0", "", "1"},
		{"(x*sin(x))/(1-cos(x))", "x", "0", "", "2"},
		{"a*x/sin(x)", "x", "0", "", "a"},
		{"x/(a*sin(x))", "x", "0", "", "1 / a"},
		{"x/arctan(x)", "x", "0", "", "1"},
		{"x/arcsin(x)", "x", "0", "", "1"},
		{"x/sin(x)^2", "x", "0", "", limitDoesNotExist},
		{"x/sin(x)^2", "x", "0", "+", limitPositiveInfinity},
		{"x/sin(x)^2", "x", "0", "-", limitNegativeInfinity},
		{"x^2/sin(x)^2", "x", "0", "", "1"},
		{"x^3/sin(x)^2", "x", "0", "", "0"},
		{"x/tan(x)^2", "x", "0", "", limitDoesNotExist},
		{"1/sin(x)", "x", "0", "", limitDoesNotExist},
		{"1/tan(x)", "x", "0", "", limitDoesNotExist},
		{"x*exp(-1/x)", "x", "0", "", limitDoesNotExist},
		{"x*exp(-1/x)", "x", "0", "+", "0"},
		{"x*exp(-1/x)", "x", "0", "-", limitNegativeInfinity},
		{"(x-1)*exp(1/(x-1))", "x", "1", "", limitDoesNotExist},
		{"(x-1)*exp(1/(x-1))", "x", "1", "+", limitPositiveInfinity},
		{"(x-1)*exp(-1/(x-1))", "x", "1", "+", "0"},
		{"x*log(x)", "x", "0", "+", "0"},
		{"x^2*log(x)", "x", "0", "+", "0"},
		{"(x-1)*log(x-1)", "x", "1", "+", "0"},
		{"x^(1/x)", "x", "0", "+", "0"},
		{"log(x)", "x", "0", "+", limitNegativeInfinity},
		{"log(x)/x", "x", "0", "+", limitNegativeInfinity},
		// A two-sided limit of log at 0 is not read off the right side alone.
		{"log(x)", "x", "0", "", "UNDECIDED"},
	})
}

// L'Hopital's rule is an implication: a quotient of derivatives with no limit
// says nothing about the quotient (Rudin, Thm 5.13).
func TestPackqLHopitalIsAnImplication(t *testing.T) {
	runPackqLimitCases(t, []packqLimitCase{
		// f'/g' = (2x sin(1/x) - cos(1/x))/cos(x) oscillates, f/g ~ x sin(1/x) -> 0.
		{"(x^2*sin(1/x))/sin(x)", "x", "0", "", "0"},
		{"(x^2*cos(1/x))/sin(x)", "x", "0", "", "0"},
		// Odd-order poles: the one-sided limits exist and differ.
		{"x^2/sin(x)^3", "x", "0", "", limitDoesNotExist},
	})
}

// A bounded oscillating factor: sin, cos, and (-1)^g.
func TestPackqBoundedOscillationFamily(t *testing.T) {
	runPackqLimitCases(t, []packqLimitCase{
		{"sqrt(x)*cos(1/x)", "x", "0", "+", "0"},
		{"x*cos(1/x)", "x", "0", "", "0"},
		{"sin(1/x)/x", "x", "0", "+", limitDoesNotExist},
		{"cos(n)/n^2", "n", "inf", "", "0"},
		{"sin(n)/n", "n", "inf", "", "0"},
		{"n*cos(n)/n^2", "n", "inf", "", "0"},
		{"n*exp(-n)*cos(n)", "n", "inf", "", "0"},
		{"2*sin(1/x)", "x", "0", "", limitDoesNotExist},
		// The amplitude is a parameter that may be 0: no verdict.
		{"y*sin(1/x)", "x", "0", "", "UNDECIDED"},
		{"a*(-1)^n", "n", "inf", "", "UNDECIDED"},
	})
}

// (-1)^g and negative constant bases. The variable is a real variable: the
// principal power of -1 is exp(i*pi*g), which has no limit as g -> inf.
func TestPackqNegativeBaseFamily(t *testing.T) {
	runPackqLimitCases(t, []packqLimitCase{
		{"(-1)^n", "n", "inf", "", limitDoesNotExist},
		{"(-1)^(n+1)", "n", "inf", "", limitDoesNotExist},
		{"5*(-1)^n", "n", "inf", "", limitDoesNotExist},
		{"-3*(-1)^n", "n", "inf", "", limitDoesNotExist},
		{"n*(-1)^n", "n", "inf", "", limitDoesNotExist},
		{"(-1)^n/n", "n", "inf", "", "0"},
		{"(-1)^n/(n+1)", "n", "inf", "", "0"},
		{"(-1)^n*exp(-n)", "n", "inf", "", "0"},
		{"(-1)^n*sin(n)/n", "n", "inf", "", "0"},
		// |u| < 1: the modulus |u|^g -> 0.
		{"(-1/2)^n", "n", "inf", "", "0"},
		{"(1/2)^n*(-1)^n", "n", "inf", "", "0"},
		// |u| > 1: the modulus diverges while the phase alternates.
		{"(-2)^n", "n", "inf", "", limitDoesNotExist},
		// Positive constant bases: u^g -> inf or 0 by the sign of ln u.
		{"2^n", "n", "inf", "", limitPositiveInfinity},
		{"(1/2)^n", "n", "inf", "", "0"},
		{"2^n", "n", "-inf", "", "0"},
		{"2^(-n)", "n", "inf", "", "0"},
		// The same powers approached at a finite point.
		{"(-1)^(1/x)", "x", "0", "+", limitDoesNotExist},
		{"(-1)^x", "x", "-inf", "", limitDoesNotExist},
		// A sum with one convergent and one oscillating term is not decided here,
		// and must never be reported as a number.
		{"3*(-1)^n+1", "n", "inf", "", "UNDECIDED"},
	})
}

// Sign errors in the growth hierarchy: the product rule returned +Infinity for
// every product of a constant or rational factor with exp(x), whatever its sign,
// and for sin(x)*exp(x).
func TestPackqGrowthHierarchySigns(t *testing.T) {
	runPackqLimitCases(t, []packqLimitCase{
		{"-3*exp(x)", "x", "inf", "", limitNegativeInfinity},
		{"3*exp(x)", "x", "inf", "", limitPositiveInfinity},
		{"(-1/x)*exp(x)", "x", "inf", "", limitNegativeInfinity},
		{"(1/x)*exp(x)", "x", "inf", "", limitPositiveInfinity},
		{"(-5)*x*exp(x)", "x", "inf", "", limitNegativeInfinity},
		{"x*log(1/x)", "x", "inf", "", limitNegativeInfinity},
		{"x*log(x)", "x", "inf", "", limitPositiveInfinity},
		{"-3*exp(-x)", "x", "-inf", "", limitNegativeInfinity},
		{"3*exp(-x)", "x", "-inf", "", limitPositiveInfinity},
		{"x*exp(-x)", "x", "-inf", "", limitNegativeInfinity},
		{"x*exp(x)", "x", "-inf", "", "0"},
		{"sin(x)*exp(x)", "x", "inf", "", limitDoesNotExist},
		{"sin(x)*exp(-x)", "x", "inf", "", "0"},
		{"x*exp(-x)*cos(x)", "x", "inf", "", "0"},
		{"log(x)*exp(-x)", "x", "inf", "", "0"},
		{"cos(x)/sqrt(x)", "x", "inf", "", "0"},
		{"cos(x)/x^2", "x", "inf", "", "0"},
		{"sqrt(x+1)-sqrt(x)", "x", "inf", "", "0"},
		{"exp(x)/x", "x", "inf", "", limitPositiveInfinity},
		{"x^5/exp(x)", "x", "inf", "", "0"},
		{"log(x)/x", "x", "inf", "", "0"},
		{"log(x)^2/x", "x", "inf", "", "0"},
		// A parameter of unknown sign: no value.
		{"y*exp(x)", "x", "inf", "", "UNDECIDED"},
	})
}

// Two terms that are both infinite may cancel; the rule must not claim a sign.
func TestPackqGrowthDoesNotClaimCancellation(t *testing.T) {
	for _, expr := range []string{"exp(x)*exp(-x)", "exp(x)/exp(x)", "x*log(x)/(x*log(x))"} {
		got, err := LimitString(expr, "x", "inf")
		if err == nil && (got == limitPositiveInfinity || got == limitNegativeInfinity || got == limitDoesNotExist) {
			t.Errorf("limit(%s, x, inf) = %q; the infinite factors cancel (the value is 1) and no infinity may be claimed", expr, got)
		}
	}
}

// The helper predicates.
func TestPackqProvablyUndefinedAtPoint(t *testing.T) {
	zero := ast.NewNumberLiteral(big.NewRat(0, 1))
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	pi := ast.NewVariable("pi")
	for _, tc := range []struct {
		expr  string
		point ast.Expr
		want  bool
	}{
		{"x/sin(x)", zero, true},
		{"sin(x)/x", zero, true},
		{"sin(x)/x", one, false},
		{"x*exp(1/x)", zero, true},
		{"x*exp(1/x)", one, false},
		{"x/tan(x/2)", zero, true},
		{"x/sin(x)^3", zero, true},
		{"x^2/sin(x)^3", one, false},
		{"log(x)", zero, true},
		{"log(x)", one, false},
		{"1/(x-1)", one, true},
		{"1/x^2", zero, true},
		{"x^(-1)", zero, true},
		{"x^x", zero, true},
		{"x^2", zero, false},
		{"sqrt(x)", zero, false},
		{"tan(x)", zero, false},
		{"cot(x)", zero, true},
		{"csc(x)", zero, true},
		{"x/arctan(x)", zero, true},
		{"x/arcsin(x)", zero, true},
		{"1/sin(x)", pi, true},
		{"(x-pi)/sin(x)", pi, true},
		{"tan(x)", ast.NewDiv(pi, ast.NewNumberLiteral(big.NewRat(2, 1))), true},
		{"exp(x)/(x+1)", zero, false},
		{"(x^2-1)/(x-1)", zero, false},
	} {
		parsed, err := parseStandaloneExpr(tc.expr)
		if err != nil {
			t.Fatalf("parse %s: %v", tc.expr, err)
		}
		parsed = normalizeStandaloneExpr(parsed, "x")
		if got := limitExprProvablyUndefinedAtPoint(parsed, "x", tc.point); got != tc.want {
			t.Errorf("limitExprProvablyUndefinedAtPoint(%s at %s) = %v, want %v", tc.expr, ast.Format(tc.point), got, tc.want)
		}
	}
}

func TestPackqFoldKnownZeroValues(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"sqrt(0)", "0"},
		{"0^(1/2)", "0"},
		{"2+sqrt(0)", "2+0"},
		{"arctan(0)", "0"},
		{"sinh(0)", "0"},
		{"sin(pi)", "0"},
		{"sin(2*pi)", "0"},
		{"tan(3*pi)", "0"},
		{"cos(pi/2)", "0"},
		{"cos(3*pi/2)", "0"},
		// The other exact values at multiples of pi/2 (Ferratica-jv44s): without them
		// 1 + cos(pi) is not read as 0 and sin(pi)/sqrt(1 + cos(pi)) passes for defined.
		{"cos(pi)", "-1"},
		{"cos(2*pi)", "1"},
		{"cos(-3*pi)", "-1"},
		{"sin(pi/2)", "1"},
		{"sin(3*pi/2)", "-1"},
		{"sin(-pi/2)", "-1"},
		{"sin(5*pi/2)", "1"},
		// Not known: untouched.
		{"cos(pi/3)", "cos(pi/3)"},
		{"tan(pi/2)", "tan(pi/2)"},
		{"sin(1)", "sin(1)"},
		{"cosh(0)", "cosh(0)"},
		{"0^0", "0^0"},
		{"0^(-1)", "0^(-1)"},
	} {
		parsed, err := parseStandaloneExpr(tc.in)
		if err != nil {
			t.Fatalf("parse %s: %v", tc.in, err)
		}
		got := formatExpr(foldKnownZeroValues(parsed))
		want, err := parseStandaloneExpr(tc.want)
		if err != nil {
			t.Fatalf("parse %s: %v", tc.want, err)
		}
		if got != formatExpr(want) {
			t.Errorf("foldKnownZeroValues(%s) = %s, want %s", tc.in, got, formatExpr(want))
		}
	}
}

func TestPackqCombineOneSidedLimits(t *testing.T) {
	for _, tc := range []struct {
		right, left, want string
		ok                bool
	}{
		{"Infinity", "Infinity", "Infinity", true},
		{"0", "0", "0", true},
		{"1/2", "1/2", "1/2", true},
		{"Infinity", "-Infinity", limitDoesNotExist, true},
		{"-Infinity", "Infinity", limitDoesNotExist, true},
		{"Infinity", "0", limitDoesNotExist, true},
		{"0", "-Infinity", limitDoesNotExist, true},
		{"1", "2", limitDoesNotExist, true},
		{"1/2", "2/4", "1/2", true},
		// A side that is itself undecided settles nothing.
		{"", "0", "", false},
		{"0", "", "", false},
		{limitDoesNotExist, "0", "", false},
		{"0", limitDoesNotExist, "", false},
		// Two constants that are not exact rationals are not compared by text.
		{"exp(1)", "e", "", false},
	} {
		got, ok := combineOneSidedLimits(tc.right, tc.left)
		if ok != tc.ok || got != tc.want {
			t.Errorf("combineOneSidedLimits(%q, %q) = (%q, %v), want (%q, %v)", tc.right, tc.left, got, ok, tc.want, tc.ok)
		}
	}
}

func TestPackqCertifiedNonzeroConstant(t *testing.T) {
	for _, tc := range []struct {
		text string
		want bool
	}{
		{"2", true},
		{"-1/3", true},
		{"pi", true},
		{"exp(1)", true},
		{"2/sqrt(pi)", true},
		{"0", false},
		{"", false},
		{limitDoesNotExist, false},
		// A parameter may be 0.
		{"y", false},
		{"a+1", false},
		{"2*y", false},
	} {
		if got := limitTextIsCertifiedNonzeroConstant(tc.text); got != tc.want {
			t.Errorf("limitTextIsCertifiedNonzeroConstant(%q) = %v, want %v", tc.text, got, tc.want)
		}
	}
}

// The downstream commands named in the bead.
func TestPackqDownstreamCommands(t *testing.T) {
	for _, tc := range []struct {
		name string
		run  func() (string, error)
		want string
	}{
		// bczyi left these out: they printed 0 because lim x/tan(x/2) was 0.
		{"residue(1/sin(x), x, 0)", func() (string, error) { return ResidueString("1/sin(x)", "x", "0") }, "1"},
		{"residue(1/tan(x), x, 0)", func() (string, error) { return ResidueString("1/tan(x)", "x", "0") }, "1"},
		{"pole_order(1/sin(x), x, 0)", func() (string, error) { return PoleOrderString("1/sin(x)", "x", "0") }, "1"},
		{"pole_order(1/sin(x)^3, x, 0)", func() (string, error) { return PoleOrderString("1/sin(x)^3", "x", "0") }, "3"},
		{"singularity_type(1/sin(x), x, 0)", func() (string, error) { return SingularityTypeString("1/sin(x)", "x", "0") }, "pole of order 1"},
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

	// sequence_convergence_data((-1)^n, n): not convergent, and no limit of -1.
	got, err := SequenceConvergenceDataString("(-1)^n", "n")
	if err != nil {
		t.Fatalf("sequence_convergence_data((-1)^n, n) returned error: %v", err)
	}
	if !strings.Contains(got, "converges = false") || strings.Contains(got, "limit = -1") {
		t.Errorf("sequence_convergence_data((-1)^n, n) = %q, want converges = false and no limit of -1", got)
	}
	got, err = SequenceLimitString("(-1)^n", "n")
	if err != nil || got != limitDoesNotExist {
		t.Errorf("sequence_limit((-1)^n, n) = %q, %v; want %q", got, err, limitDoesNotExist)
	}

	// is_null_sequence(cos(n)/sqrt(n), n): true.
	got, err = IsNullSequenceString("cos(n)/sqrt(n)", "n")
	if err != nil {
		t.Fatalf("is_null_sequence(cos(n)/sqrt(n), n) returned error: %v", err)
	}
	if !strings.Contains(got, "null_sequence = true") {
		t.Errorf("is_null_sequence(cos(n)/sqrt(n), n) = %q, want null_sequence = true", got)
	}

	// Controls: the sequences that were right stay right.
	got, err = IsNullSequenceString("sin(n)/n", "n")
	if err != nil || !strings.Contains(got, "null_sequence = true") {
		t.Errorf("is_null_sequence(sin(n)/n, n) = %q, %v; want null_sequence = true", got, err)
	}
	got, err = IsNullSequenceString("(-1)^n", "n")
	if err != nil || strings.Contains(got, "null_sequence = true") {
		t.Errorf("is_null_sequence((-1)^n, n) = %q, %v; (-1)^n is not null", got, err)
	}
}

// For symbolic a the Laurent data of x*exp(a/x) must not be reported as a
// removable singularity with residue 0 (the engine's limit used to be 0).
func TestPackqLaurentDoesNotCallEssentialSingularityRemovable(t *testing.T) {
	for _, expr := range []string{"x*exp(a/x)", "x*exp(1/x)"} {
		got, err := ResidueString(expr, "x", "0")
		requireLaurentBczyiNoNumber(t, "residue", expr, "0", got, err)
		got, err = PoleOrderString(expr, "x", "0")
		requireLaurentBczyiNoNumber(t, "pole_order", expr, "0", got, err)
		got, err = SingularityTypeString(expr, "x", "0")
		if err == nil && got == "removable" {
			t.Errorf("singularity_type(%s, x, 0) = %q; the singularity is essential for a != 0", expr, got)
		}
	}
}

// A sequence is the restriction of a function to the integers, and the engine's
// limit is a REAL-variable limit. A finite limit or an infinite limit restricts
// soundly; "Does not exist" proves nothing about the integer sequence:
// sin(pi*n) = 0 and (-1)^(2n) = 1 for every integer n although both oscillate on
// the reals. The sequence commands must never turn a real-variable "Does not
// exist" into "not convergent".
func TestPackqSequenceVerdicts(t *testing.T) {
	type verdict struct {
		seq string
		// kind: "converges", "infinite", "nolimit" (proven) or "undecided"
		kind  string
		limit string
	}
	for _, tc := range []verdict{
		// Integer identities settle these exactly.
		{"sin(pi*n)", "converges", "0"},
		{"sin(n*pi)", "converges", "0"},
		{"sin(2*pi*n)", "converges", "0"},
		{"sin(pi*(n+3))", "converges", "0"},
		{"(-1)^(2*n)", "converges", "1"},
		{"(-1)^(2*n+1)", "converges", "-1"},
		{"(-1)^(4*n)", "converges", "1"},
		{"3*(-1)^(2*n)+1", "converges", "4"},
		// Even and odd subsequences with different limits.
		{"(-1)^n", "nolimit", limitDoesNotExist},
		{"(-1)^(n+1)", "nolimit", limitDoesNotExist},
		{"cos(pi*n)", "nolimit", limitDoesNotExist},
		{"3*(-1)^n+1", "nolimit", limitDoesNotExist},
		{"n*(-1)^n", "nolimit", limitDoesNotExist},
		// Finite and infinite real limits restrict to the integers.
		{"1/n", "converges", "0"},
		{"(n+1)/n", "converges", "1"},
		{"sin(n)/n", "converges", "0"},
		{"cos(n)/sqrt(n)", "converges", "0"},
		{"(-1)^n/n", "converges", "0"},
		{"(1+1/n)^n", "converges", "exp(1)"},
		{"n^2", "infinite", limitPositiveInfinity},
		{"-n^2", "infinite", limitNegativeInfinity},
		{"exp(n)", "infinite", limitPositiveInfinity},
		// Real "Does not exist" with no exact integer proof: undecided, not
		// "not convergent". sin(n) really diverges, but the engine cannot say so.
		{"sin(n)", "undecided", ""},
		{"cos(n)", "undecided", ""},
		{"sin(pi*n/2)", "undecided", ""},
		{"a*(-1)^n", "undecided", ""},
	} {
		got, err := SequenceConvergenceDataString(tc.seq, "n")
		switch tc.kind {
		case "converges":
			if err != nil || !strings.Contains(got, "converges = true") || !packqObjectHasField(got, "limit", tc.limit) {
				t.Errorf("sequence_convergence_data(%s, n) = %q, %v; want converges = true with limit %s", tc.seq, got, err, tc.limit)
			}
		case "infinite", "nolimit":
			if err != nil || !strings.Contains(got, "converges = false") || !strings.Contains(got, tc.limit) {
				t.Errorf("sequence_convergence_data(%s, n) = %q, %v; want converges = false with limit %s", tc.seq, got, err, tc.limit)
			}
		case "undecided":
			if err == nil || strings.Contains(got, "converges") {
				t.Errorf("sequence_convergence_data(%s, n) = %q, %v; want an undecided error and no converges field", tc.seq, got, err)
			}
		}

		// The other commands agree with the verdict.
		limit, limErr := SequenceLimitString(tc.seq, "n")
		cauchy, cauErr := IsCauchySequenceString(tc.seq, "n")
		null, nullErr := IsNullSequenceString(tc.seq, "n")
		if tc.kind == "undecided" {
			if limErr == nil || cauErr == nil || nullErr == nil {
				t.Errorf("%s: sequence_limit/is_cauchy_sequence/is_null_sequence must report an error, got %q %q %q", tc.seq, limit, cauchy, null)
			}
			continue
		}
		if limErr != nil || cauErr != nil || nullErr != nil {
			t.Errorf("%s: unexpected errors %v %v %v", tc.seq, limErr, cauErr, nullErr)
			continue
		}
		if limit != tc.limit {
			t.Errorf("sequence_limit(%s, n) = %q, want %q", tc.seq, limit, tc.limit)
		}
		if want := boolString(tc.kind == "converges"); cauchy != want {
			t.Errorf("is_cauchy_sequence(%s, n) = %q, want %s", tc.seq, cauchy, want)
		}
		wantNull := tc.kind == "converges" && tc.limit == "0"
		if !strings.Contains(null, "null_sequence = "+boolString(wantNull)) {
			t.Errorf("is_null_sequence(%s, n) = %q, want null_sequence = %v", tc.seq, null, wantNull)
		}
	}
}

// packqObjectHasField reports whether a formatted object has the field "name = value".
func packqObjectHasField(object, name, value string) bool {
	text := strings.Trim(strings.TrimSpace(object), "{}")
	for _, part := range strings.Split(text, ", ") {
		if strings.TrimSpace(part) == name+" = "+value {
			return true
		}
	}
	return false
}

// metric_sequence_converges and product_sequence_convergence_data map the same
// verdict to their own fields.
func TestPackqSequenceMetricAndProductCommands(t *testing.T) {
	got, err := MetricSequenceConvergesString("sin(pi*n)", "euclidean", "0", "n")
	if err != nil || !strings.Contains(got, "converges = true") {
		t.Errorf("metric_sequence_converges(sin(pi*n), euclidean, 0, n) = %q, %v; want converges = true", got, err)
	}
	got, err = MetricSequenceConvergesString("(-1)^n", "euclidean", "0", "n")
	if err != nil || !strings.Contains(got, "converges = false") {
		t.Errorf("metric_sequence_converges((-1)^n, euclidean, 0, n) = %q, %v; want converges = false", got, err)
	}
	got, err = MetricSequenceConvergesString("1/n", "euclidean", "1", "n")
	if err != nil || !strings.Contains(got, "converges = false") {
		t.Errorf("metric_sequence_converges(1/n, euclidean, 1, n) = %q, %v; want converges = false (the limit is 0)", got, err)
	}
	if got, err = MetricSequenceConvergesString("sin(n)", "euclidean", "0", "n"); err == nil || strings.Contains(got, "converges") {
		t.Errorf("metric_sequence_converges(sin(n), euclidean, 0, n) = %q, %v; want an undecided error", got, err)
	}

	got, err = ProductSequenceConvergenceDataString("[1/n, sin(pi*n)]", "n")
	if err != nil || !strings.Contains(got, "limit = [0, 0]") {
		t.Errorf("product_sequence_convergence_data([1/n, sin(pi*n)], n) = %q, %v; want limit = [0, 0]", got, err)
	}
	got, err = ProductSequenceConvergenceDataString("[1/n, (-1)^n]", "n")
	if err != nil || !strings.Contains(got, "converges = false") {
		t.Errorf("product_sequence_convergence_data([1/n, (-1)^n], n) = %q, %v; want converges = false", got, err)
	}
	if got, err = ProductSequenceConvergenceDataString("[1/n, sin(n)]", "n"); err == nil || strings.Contains(got, "converges") {
		t.Errorf("product_sequence_convergence_data([1/n, sin(n)], n) = %q, %v; want an undecided error", got, err)
	}
}

// The integer rewrites are exact identities for an integer n and nothing more.
func TestPackqSequenceIntegerRewrite(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"sin(pi*n)", "0"},
		{"sin(2*n*pi+pi)", "0"},
		{"cos(2*pi*n)", "1"},
		{"cos(pi*n)", "(-1)^n"},
		{"cos(pi*(2*n+1))", "-1"},
		{"(-1)^(2*n)", "1"},
		{"(-1)^(2*n+1)", "-1"},
		{"(-1)^(n/2*4)", "1"},
		// Not integer-valued exponents or arguments, or odd slope: unchanged.
		{"(-1)^n", "(-1)^n"},
		{"(-1)^(n/2)", "(-1)^(n/2)"},
		{"(-1)^(n^2)", "(-1)^(n^2)"},
		{"sin(pi*n/2)", "sin(pi*n/2)"},
		{"sin(n)", "sin(n)"},
		{"sin(pi*n^2)", "sin(pi*n^2)"},
		{"cos(2*n)", "cos(2*n)"},
		{"2^n", "2^n"},
	} {
		parsed, err := parseStandaloneExpr(tc.in)
		if err != nil {
			t.Fatalf("parse %s: %v", tc.in, err)
		}
		parsed = normalizeStandaloneExpr(parsed, "n")
		got := formatExpr(sequenceIntegerRewrite(parsed, "n"))
		want, err := parseStandaloneExpr(tc.want)
		if err != nil {
			t.Fatalf("parse %s: %v", tc.want, err)
		}
		if got != formatExpr(normalizeStandaloneExpr(want, "n")) {
			t.Errorf("sequenceIntegerRewrite(%s) = %s, want %s", tc.in, got, tc.want)
		}
	}
}
