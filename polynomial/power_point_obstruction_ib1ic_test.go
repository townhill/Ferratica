package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

func parsePowerPointRF(t *testing.T, text string) *RationalFunc {
	t.Helper()
	poly, err := parseStandalonePolyMV(text, "a")
	if err != nil {
		t.Fatalf("parse %q: %v", text, err)
	}
	return NewRationalFunc(poly, polyOne)
}

// A true m-th power has an m-th power value at every point, so no point may refute it.
func TestPowerPointObstructionNeverRefutesAPower(t *testing.T) {
	cases := []struct {
		base   string
		degree int
	}{
		{"a + b", 2},
		{"a*b - 3*c", 2},
		{"a^2 + b*c - d", 2},
		{"2*a - b + c*d*h", 3},
		{"a - 1", 4},
		{"a*b*c*d*h*f*g + 1", 2},
	}
	for _, tc := range cases {
		base := parsePowerPointRF(t, tc.base)
		power := rationalOne
		for i := 0; i < tc.degree; i++ {
			power = power.Mul(base).Simplify()
		}
		if rationalFuncProvedNonPowerAtPoint(power, tc.degree) {
			t.Errorf("(%s)^%d was 'proved' not to be a %d-th power", tc.base, tc.degree, tc.degree)
		}
		// The same for a quotient of two powers.
		quotient, err := power.DivSafe(parsePowerPointRF(t, "(a + 2)^"+string(rune('0'+tc.degree))))
		if err != nil {
			t.Fatalf("quotient: %v", err)
		}
		if rationalFuncProvedNonPowerAtPoint(quotient.Simplify(), tc.degree) {
			t.Errorf("(%s)^%d/(a+2)^%d was 'proved' not to be a power", tc.base, tc.degree, tc.degree)
		}
	}
}

func TestPowerPointObstructionRefutesNonPowers(t *testing.T) {
	cases := []struct {
		text   string
		degree int
	}{
		{"a^2 + b", 2},
		{"a^2 - 4*b*c", 2},
		{"-(a + b)^2", 2},
		{"2*(a + b)^2", 2},
		{"(a + b)^2 + c", 2},
		{"(a + b)^3 + 1", 3},
		{"(a + b)^2", 3},
		{"a*b*c*d*h*f*g + 1", 2},
	}
	for _, tc := range cases {
		if !rationalFuncProvedNonPowerAtPoint(parsePowerPointRF(t, tc.text), tc.degree) {
			t.Errorf("%s: no point refuted the degree-%d power", tc.text, tc.degree)
		}
	}
}

// The filter must not change what the exact test returns.
func TestConstantFieldSquareRootUnchangedByPointFilter(t *testing.T) {
	for _, base := range []string{"a + b", "a*b - 3*c", "a^2 + b*c - d"} {
		baseRF := parsePowerPointRF(t, base)
		square := baseRF.Mul(baseRF).Simplify()
		root, ok := sqrtConstantFieldSquareRF(square, "x")
		if !ok || root == nil {
			t.Fatalf("(%s)^2: no root", base)
		}
		if !root.Mul(root).Sub(square).Simplify().IsZero() {
			t.Fatalf("(%s)^2: root %s does not square to the input", base, root.String())
		}
		if _, ok := sqrtConstantFieldSquareRF(square.Add(rationalOne).Simplify(), "x"); ok {
			t.Fatalf("(%s)^2 + 1 reported as a square", base)
		}
	}
}

func TestEvalPolyMVAtRatPoint(t *testing.T) {
	p, err := parseStandalonePolyMV("a^2*b - 3*c + 7", "a")
	if err != nil {
		t.Fatal(err)
	}
	point := map[string]*big.Rat{"a": big.NewRat(2, 1), "b": big.NewRat(5, 3), "c": big.NewRat(1, 2)}
	got, ok := evalPolyMVAtRatPoint(p, point)
	want := big.NewRat(73, 6) // 4*5/3 - 3/2 + 7
	if !ok || got.Cmp(want) != 0 {
		t.Fatalf("got %v ok=%v, want %v", got, ok, want)
	}
	delete(point, "c")
	if _, ok := evalPolyMVAtRatPoint(p, point); ok {
		t.Fatal("an unbound variable must not evaluate")
	}
}

// RUBI 5.1.2 (batch 15): the quadratic numerator row stopped finishing after the gcd content
// rule of r2v09 reduced the residue factor further; its 308-term discriminant then spent more
// than ten minutes in the exact perfect-square test. The siblings are the family around it.
func TestArcsinOverLinearFifthPowerFinishes(t *testing.T) {
	if testing.Short() {
		t.Skip("integrates three parametric rows")
	}
	params := []string{"a", "b", "c", "d", "e", "f", "g", "h"}
	for _, integrand := range []string{
		"(f+g*x+h*x^2)*(a+b*arcsin(c*x))/(d+e*x)^5",
		"(f+g*x)*(a+b*arcsin(c*x))/(d+e*x)^5",
		"(f+g*x+h*x^2)*(a+b*arcsin(c*x))/(d+e*x)^4",
	} {
		start := time.Now()
		answer, err := IntegrateStringWithParams(integrand, "x", params)
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if answer == "" || strings.Contains(answer, "Non-elementary") || !strings.Contains(answer, "arcsin") {
			t.Fatalf("%s: unexpected answer %.120s", integrand, answer)
		}
		t.Logf("%s: %.1fs", integrand, time.Since(start).Seconds())
	}
}
