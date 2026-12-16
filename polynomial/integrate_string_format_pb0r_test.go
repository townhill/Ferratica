package polynomial

import (
	"math/big"
	"testing"
)

func TestSimplifyAndCombineLogPartsForDisplay_CombinesOppositeSigns(t *testing.T) {
	x := NewPolyVar("x")
	a := NewRationalFunc(x.Add(NewPolyConst(big.NewRat(1, 1))), polyOne)
	b := NewRationalFunc(x.Sub(NewPolyConst(big.NewRat(1, 1))), polyOne)

	logs := []LogPart{
		{
			CoeffPoly: NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))),
			ArgPoly:   NewPolyOverFieldConst(a),
		},
		{
			CoeffPoly: NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1))),
			ArgPoly:   NewPolyOverFieldConst(b),
		},
	}

	out := simplifyAndCombineLogPartsForDisplay(logs, "x")
	if len(out) != 1 {
		t.Fatalf("expected 1 combined log part, got %d (%v)", len(out), out)
	}
	if out[0].CoeffPoly == nil || out[0].CoeffPoly.Const == nil {
		t.Fatalf("missing combined coefficient: %+v", out[0])
	}
	if !out[0].CoeffPoly.Const.Sub(NewRationalConst(big.NewRat(2, 1))).Simplify().IsZero() {
		t.Fatalf("expected combined coefficient 2, got %v", out[0].CoeffPoly.Const)
	}

	argRF, err := polyOverFieldToRationalFuncMultivariate(out[0].ArgPoly)
	if err != nil {
		t.Fatalf("failed converting combined arg: %v", err)
	}
	expectedArg := a.Div(b).Simplify()
	if !argRF.Sub(expectedArg).Simplify().IsZero() {
		t.Fatalf("combined argument mismatch: got %v want %v", argRF, expectedArg)
	}
}

func TestCombineRealLogPartsForDisplay_CombinesOppositeSigns(t *testing.T) {
	x := NewPolyVar("x")
	a := NewRationalFunc(x.Add(NewPolyConst(big.NewRat(2, 1))), polyOne)
	b := NewRationalFunc(x.Sub(NewPolyConst(big.NewRat(2, 1))), polyOne)

	parts := []*RealLogTerm{
		{
			Coeff: NewRationalConst(big.NewRat(3, 1)),
			Arg:   a,
		},
		{
			Coeff: NewRationalConst(big.NewRat(-3, 1)),
			Arg:   b,
		},
	}

	out := combineRealLogPartsForDisplay(parts)
	if len(out) != 1 {
		t.Fatalf("expected 1 combined real-log term, got %d (%v)", len(out), out)
	}
	if out[0] == nil {
		t.Fatalf("combined output is nil")
	}
	if !out[0].Coeff.Sub(NewRationalConst(big.NewRat(3, 1))).Simplify().IsZero() {
		t.Fatalf("expected combined coefficient 3, got %v", out[0].Coeff)
	}
	expectedArg := a.Div(b).Simplify()
	if !out[0].Arg.Sub(expectedArg).Simplify().IsZero() {
		t.Fatalf("combined argument mismatch: got %v want %v", out[0].Arg, expectedArg)
	}
}

func TestFormatRealLogTerm_PreservesNegativeCoefficient(t *testing.T) {
	got := formatRealLogTerm(&RealLogTerm{
		Coeff: NewRationalConst(big.NewRat(-1, 1)),
		Arg:   NewRationalFunc(NewPolyVar("x"), polyOne),
	}, "x")

	if got != "-log(x)" {
		t.Fatalf("expected -log(x), got %q", got)
	}
	if got == "log(1 / x)" || got == "log(1/x)" {
		t.Fatalf("unexpected reciprocal rewrite: %q", got)
	}
}

func TestFormatIntegrationResult_RealLogPartPreservesNegativeCoefficient(t *testing.T) {
	got := FormatIntegrationResult(&IntegrationResult{
		RealLogParts: []*RealLogTerm{{
			Coeff: NewRationalConst(big.NewRat(-1, 1)),
			Arg:   NewRationalFunc(NewPolyVar("x"), polyOne),
		}},
		IsElementary: true,
	}, "x")

	if got != "-log(x)" {
		t.Fatalf("expected public formatter to preserve -log(x), got %q", got)
	}
}

func TestNeedsParens(t *testing.T) {
	cases := []struct {
		input string
		want  bool
	}{
		// Top-level operators -- should need parens
		{"x + 1", true},
		{"x - 1", true},
		{"3 + x", true},
		{"a + b + c", true},

		// Operators only inside parens/functions -- should NOT need parens
		{"log(x-1)", false},
		{"arctan(x-3)", false},
		{"x^(-2)", false},
		{"sqrt(x+1)", false},
		{"log(x+1)", false},
		{"sin(a-b)", false},
		{"f(g(x+1)-2)", false},

		// Leading minus still needs parens in multiplication/division contexts
		{"-log(x)", true},
		{"-x", true},
		{"-1", true},

		// Simple terms without operators
		{"x", false},
		{"log(x)", false},
		{"42", false},
		{"", false},

		// Mixed: operator both inside and outside
		{"log(x-1) + 2", true},
		{"log(x+1) - log(x-1)", true},

		// Nested parentheses
		{"((x+1))", false},
		{"a*(b+c)", false},
	}
	for _, tc := range cases {
		got := needsParens(tc.input)
		if got != tc.want {
			t.Errorf("needsParens(%q) = %v, want %v", tc.input, got, tc.want)
		}
	}
}

func TestSimplifyRadicalFactor_LargePrimes(t *testing.T) {
	cases := []struct {
		input   int64
		wantA   int64 // rational coefficient
		wantRad int64 // radicand (0 = perfect square)
	}{
		// 41^2 = 1681 -> 41*sqrt(0)
		{1681, 41, 0},
		// 41^2 * 3 = 5043 -> 41*sqrt(3)
		{5043, 41, 3},
		// 43^2 * 5 = 9245 -> 43*sqrt(5)
		{9245, 43, 5},
		// 97^2 * 2 = 18818 -> 97*sqrt(2)
		{18818, 97, 2},
		// 101^2 = 10201 -> 101*sqrt(0)
		{10201, 101, 0},
		// Small cases still work
		{12, 2, 3},
		{50, 5, 2},
		{1, 1, 0},
	}
	for _, tc := range cases {
		n := big.NewInt(tc.input)
		rf := simplifyRadicalFactor(n)
		if rf == nil {
			t.Fatalf("simplifyRadicalFactor(%d) = nil", tc.input)
		}
		gotA := rf.rational.Num().Int64()
		gotRad := rf.radicand.Int64()
		if gotA != tc.wantA || gotRad != tc.wantRad {
			t.Errorf("simplifyRadicalFactor(%d): got a=%d rad=%d, want a=%d rad=%d",
				tc.input, gotA, gotRad, tc.wantA, tc.wantRad)
		}
	}
}
