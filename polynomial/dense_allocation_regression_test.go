package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

var denseAllocationRegressionSink densePoly

func TestMultiplyMonomialKeysExactMerge(t *testing.T) {
	tests := []struct {
		name string
		a    map[string]int
		b    map[string]int
		want map[string]int
	}{
		{name: "constants", a: nil, b: nil, want: map[string]int{}},
		{name: "disjoint_sorted", a: map[string]int{"x": 2}, b: map[string]int{"a": 3}, want: map[string]int{"a": 3, "x": 2}},
		{name: "shared_variable", a: map[string]int{"a": 1, "x": 2}, b: map[string]int{"x": 5, "z": 1}, want: map[string]int{"a": 1, "x": 7, "z": 1}},
		{name: "inverse_cancels", a: map[string]int{"x": 4, "y": 1}, b: map[string]int{"x": -4}, want: map[string]int{"y": 1}},
		{name: "negative_survives", a: map[string]int{"a": -2}, b: map[string]int{"z": 3}, want: map[string]int{"a": -2, "z": 3}},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			gotKey := multiplyMonomialKeys(encodeMonomial(tc.a), encodeMonomial(tc.b))
			got := decodeMonomial(gotKey)
			if len(got) != len(tc.want) {
				t.Fatalf("multiplyMonomialKeys decoded to %v, want %v", got, tc.want)
			}
			for name, power := range tc.want {
				if got[name] != power {
					t.Fatalf("multiplyMonomialKeys exponent %s=%d, want %d (all=%v)", name, got[name], power, got)
				}
			}
		})
	}
}

func TestPolyMVToDenseAllocationGrowthIsLinear(t *testing.T) {
	const terms = 64
	var head, tail *TermMV
	for exp := terms; exp >= 1; exp-- {
		term := &TermMV{Coeff: NewPolyConst(big.NewRat(int64(exp), 1)), Exp: exp}
		if head == nil {
			head = term
		} else {
			tail.Next = term
		}
		tail = term
	}
	p := &PolyMV{Var: "x", Head: head}

	allocs := testing.AllocsPerRun(3, func() {
		denseAllocationRegressionSink = polyMVToDense(p)
	})
	// A single-pass conversion is linear and stays comfortably below this loose
	// per-term envelope. The former multiply-plus-clone assembly was quadratic and
	// exceeded it by several times at this size.
	if allocs > 16*terms {
		t.Fatalf("polyMVToDense allocated %.0f objects for %d terms; want <= %d", allocs, terms, 16*terms)
	}
	if len(denseAllocationRegressionSink) != terms {
		t.Fatalf("polyMVToDense produced %d terms, want %d", len(denseAllocationRegressionSink), terms)
	}
}

func TestLi2LogOverShiftDifferential(t *testing.T) {
	// Inference may reuse the input generators. Neither branch needs a
	// special-function generator, including when the argument is algebraic.
	families := func(t *testing.T, expr, arg string) []li2Phase7ScaledCandidate {
		t.Helper()
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatal(err)
		}
		fb := NewFieldBuilder("x")
		f, err := fb.Build(parsed)
		if err != nil {
			t.Fatal(err)
		}
		for _, u := range collectLi2Phase7LogArgumentCandidates(parsed, "x") {
			if u.argExpr == arg {
				n := len(fb.Field.Extensions)
				result := li2LogShiftCandidates(fb, f, u)
				if len(fb.Field.Extensions) != n {
					t.Fatalf("rebuilt candidate tower for %s", expr)
				}
				return result
			}
		}
		t.Fatalf("missing log(%s) in %s", arg, expr)
		return nil
	}
	for _, arg := range []string{"1 + x^2", "x + sqrt(1 + x^2)"} {
		if got := families(t, "x*log(1+x^2)*log(x+sqrt(1+x^2))/sqrt(1+x^2)", arg); len(got) != 0 {
			t.Fatalf("unrelated logarithm accepted: %v", got)
		}
	}
	for _, tc := range []struct {
		expr string
		arg  string
		plus bool
	}{
		{expr: "log(x)/(1+x)", arg: "x", plus: true},
		{expr: "log(x)/(2+2*x)", arg: "x", plus: true},
		{expr: "log(x)/(3+3*x)", arg: "x", plus: true},
		{expr: "log(x)/(4+4*x)", arg: "x", plus: true},
		{expr: "sqrt(2)*log(x)/(1+x)", arg: "x", plus: true},
		{expr: "log(sqrt(x))/(2*sqrt(x)*(1+sqrt(x)))", arg: "sqrt(x)", plus: true},
		{expr: "5*log(x)/(1+x)", arg: "x", plus: true},
		{expr: "log(x)/(1-x)", arg: "x", plus: false},
		{expr: "log(x)/(2-2*x)", arg: "x", plus: false},
		{expr: "log(x)/(3-3*x)", arg: "x", plus: false},
		{expr: "log(2*x)/(1+2*x)", arg: "2*x", plus: true},
		{expr: "log(2*x)/(2+4*x)", arg: "2*x", plus: true},
		{expr: "log(3*x)/(1+3*x)", arg: "3*x", plus: true},
		{expr: "log(x/2)/(2+x)", arg: "x/2", plus: true},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			got := families(t, tc.expr, tc.arg)
			want := "log-over-one-minus:"
			if tc.plus {
				want = "log-over-one-plus:"
			}
			if len(got) != 1 || !strings.HasPrefix(got[0].key, want) {
				t.Fatalf("got %v, want %s", got, want)
			}
		})
	}
}

// TestLi2LogOverShiftScaledDenominatorsStayElementary is the end-to-end guard for the
// same property: these four all regressed to "Non-elementary integral" when the fallback
// searched for a literal 1±u factor instead of one up to a constant unit.
func TestLi2LogOverShiftScaledDenominatorsStayElementary(t *testing.T) {
	for _, expr := range []string{
		"log(x)/(2+2*x)",
		"log(x)/(3-3*x)",
		"log(2*x)/(2+4*x)",
		"log(x/2)/(2+x)",
	} {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", expr, err)
			}
			if !strings.Contains(got, "Li_2(") {
				t.Fatalf("IntegrateString(%q) = %q, want a Li_2 antiderivative", expr, got)
			}
		})
	}
}
