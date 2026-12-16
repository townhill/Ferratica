package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Tests for the section 7 partial fraction orders o_ij(gamma).
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_18.png = journal p. 983.

// sscFieldAndTower builds a field from src and returns it together with its rank decomposition,
// so that further elements can be built over the SAME field (and hence the same generators).
func sscFieldAndTower(t *testing.T, src string) (*FieldBuilder, *PurelyExponentialTower) {
	t.Helper()
	expr, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	builder := NewFieldBuilder("x")
	if _, err := builder.Build(expr); err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	tower, err := AnalyzePurelyExponentialTower(builder.Field)
	if err != nil {
		t.Fatalf("AnalyzePurelyExponentialTower(%q): %v", src, err)
	}
	return builder, tower
}

func sscBuildOver(t *testing.T, builder *FieldBuilder, src string) *RationalFunc {
	t.Helper()
	expr, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	rf, err := builder.Build(expr)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	return rf.Simplify()
}

// Example 7.1, p. 983. E = C(x, exp x, exp(-exp(2x)+x)) and gamma = exp(-exp(2x)+x) = theta_2.
//
// The paper: "Here theta_1 does not appear in gamma, yet it does appear in v, i.e. n_1 = -1
// while o_1(gamma) = 0."
//
// So o_2(gamma) = 1, which bounds the TOP-rank exponent to n_2 in {-1, 0, 1}, and o_1(gamma) = 0,
// which does NOT bound the lower-rank exponent: the true v has n_1 = -1. This test pins both
// halves, including the failure of the bound at the lower rank, because an implementation that
// applied o_ij(gamma) at every rank would silently miss Example 7.1's own answer.
func TestPartialFractionOrderExample71LowerRankBoundFails(t *testing.T) {
	_, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	if tower.NumLevels() != 2 {
		t.Fatalf("expected a two-level tower, got r = %d", tower.NumLevels())
	}
	theta1 := tower.Levels[0][0].Var
	theta2 := tower.Levels[1][0].Var

	gamma := NewRationalFunc(NewPolyVar(theta2), polyOne).Simplify()

	orders, err := tower.PartialFractionOrders(gamma)
	if err != nil {
		t.Fatalf("PartialFractionOrders: %v", err)
	}
	if orders[theta2] != 1 {
		t.Fatalf("o_2(gamma) = %d, want 1", orders[theta2])
	}
	if orders[theta1] != 0 {
		t.Fatalf("o_1(gamma) = %d, want 0 (theta_1 does not appear in gamma)", orders[theta1])
	}

	// The top-rank bound is usable: |n_2| <= 1.
	bounds, gens, err := tower.TopRankExponentBounds(gamma, 2)
	if err != nil {
		t.Fatalf("TopRankExponentBounds: %v", err)
	}
	if len(bounds) != 1 || len(gens) != 1 {
		t.Fatalf("expected one level-2 generator, got %d bounds / %d generators", len(bounds), len(gens))
	}
	if bounds[0] != 1 {
		t.Fatalf("top-rank bound = %d, want 1", bounds[0])
	}

	// The counterexample itself: the true v = theta_2 * theta_1^{-1} carries n_1 = -1, which
	// exceeds o_1(gamma) = 0. Anything that clamped lower ranks by o would exclude the answer.
	const trueLowerExponent = -1
	if abs(trueLowerExponent) <= orders[theta1] {
		t.Fatalf("Example 7.1 requires |n_1| = %d > o_1(gamma) = %d; the lower-rank bound must NOT hold",
			abs(trueLowerExponent), orders[theta1])
	}
}

func abs(n int) int {
	if n < 0 {
		return -n
	}
	return n
}

// The definition on p. 983: m is the order of the pole at theta = 0 and l is the degree of the
// polynomial part; the P_ab/Q_b^{n_ab} terms, whose Q_b are irreducible and NOT equal to theta,
// contribute to neither.
func TestPartialFractionOrderPoleAndDegree(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	theta := tower.Levels[1][0].Var

	cases := []struct {
		src     string
		m, l, o int
	}{
		{"exp(-exp(2*x)+x)", 0, 1, 1},                        // theta
		{"1/exp(-exp(2*x)+x)", 1, 0, 1},                      // theta^-1
		{"exp(-exp(2*x)+x)^3", 0, 3, 3},                      // theta^3
		{"1/exp(-exp(2*x)+x)^4", 4, 0, 4},                    // theta^-4
		{"exp(-exp(2*x)+x) + 1/exp(-exp(2*x)+x)^2", 2, 1, 2}, // max(m, l) with both present
		{"exp(-exp(2*x)+x)/(exp(-exp(2*x)+x)+1)", 0, 0, 0},   // proper, denominator Q_b != theta
		{"1/(exp(-exp(2*x)+x)+1)", 0, 0, 0},                  // proper, no pole at theta = 0
		{"(exp(-exp(2*x)+x)^2+1)/exp(-exp(2*x)+x)", 1, 1, 1}, // both parts
		{"x^2 + 1/x", 0, 0, 0},                               // free of theta
		{"exp(x)", 0, 0, 0},                                  // a different generator only
	}
	for _, tc := range cases {
		t.Run(tc.src, func(t *testing.T) {
			gamma := sscBuildOver(t, builder, tc.src)
			m, l, err := partialFractionPoleAndDegree(gamma, theta)
			if err != nil {
				t.Fatalf("partialFractionPoleAndDegree: %v", err)
			}
			if m != tc.m || l != tc.l {
				t.Fatalf("(m, l) = (%d, %d), want (%d, %d)", m, l, tc.m, tc.l)
			}
			o, err := PartialFractionOrder(gamma, theta)
			if err != nil {
				t.Fatalf("PartialFractionOrder: %v", err)
			}
			if o != tc.o {
				t.Fatalf("o = %d, want %d", o, tc.o)
			}
		})
	}
}

// A common power of theta in numerator and denominator must cancel before the pole order is
// read off, or o comes out too large and the exponent search is needlessly widened.
func TestPartialFractionOrderReducesCommonPowers(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	theta := tower.Levels[1][0].Var

	// theta^2 / theta^3 = theta^-1, so m = 1 and not 3.
	gamma := sscBuildOver(t, builder, "exp(-exp(2*x)+x)^2/exp(-exp(2*x)+x)^3")
	m, l, err := partialFractionPoleAndDegree(gamma, theta)
	if err != nil {
		t.Fatalf("partialFractionPoleAndDegree: %v", err)
	}
	if m != 1 || l != 0 {
		t.Fatalf("(m, l) = (%d, %d), want (1, 0)", m, l)
	}

	// theta^3 / theta = theta^2, so l = 2 and not 3.
	gamma = sscBuildOver(t, builder, "exp(-exp(2*x)+x)^3/exp(-exp(2*x)+x)")
	m, l, err = partialFractionPoleAndDegree(gamma, theta)
	if err != nil {
		t.Fatalf("partialFractionPoleAndDegree: %v", err)
	}
	if m != 0 || l != 2 {
		t.Fatalf("(m, l) = (%d, %d), want (0, 2)", m, l)
	}
}

// Orders are computed per generator, and coefficients drawn from the other generators must not
// disturb the count.
func TestPartialFractionOrdersPerGenerator(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	theta1 := tower.Levels[0][0].Var
	theta2 := tower.Levels[1][0].Var

	// gamma = exp(x)^2 * exp(-exp(2x)+x) has o_1 = 2 and o_2 = 1.
	gamma := sscBuildOver(t, builder, "exp(x)^2*exp(-exp(2*x)+x)")
	orders, err := tower.PartialFractionOrders(gamma)
	if err != nil {
		t.Fatalf("PartialFractionOrders: %v", err)
	}
	if orders[theta1] != 2 {
		t.Fatalf("o(%s) = %d, want 2", theta1, orders[theta1])
	}
	if orders[theta2] != 1 {
		t.Fatalf("o(%s) = %d, want 1", theta2, orders[theta2])
	}
	if len(orders) != 2 {
		t.Fatalf("expected orders for 2 generators, got %d", len(orders))
	}
}

func TestPartialFractionOrderZeroAndErrors(t *testing.T) {
	if o, err := PartialFractionOrder(rationalZero, "t"); err != nil || o != 0 {
		t.Fatalf("PartialFractionOrder(0, t) = (%d, %v), want (0, nil)", o, err)
	}
	if _, err := PartialFractionOrder(nil, "t"); err == nil {
		t.Fatal("expected an error for a nil element")
	}
	if _, err := PartialFractionOrder(NewRationalOne(), ""); err == nil {
		t.Fatal("expected an error for an empty variable name")
	}
	var tower *PurelyExponentialTower
	if _, err := tower.PartialFractionOrders(NewRationalOne()); err == nil {
		t.Fatal("expected an error for a nil tower")
	}
}

func TestTopRankExponentBoundsRejectsOutOfRange(t *testing.T) {
	_, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	gamma := NewRationalOne()
	for _, s := range []int{-1, 0, 3, 99} {
		if _, _, err := tower.TopRankExponentBounds(gamma, s); err == nil {
			t.Fatalf("TopRankExponentBounds(_, %d) must fail: valid range is [1, %d]", s, tower.NumLevels())
		}
	}
}
