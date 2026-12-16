package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-6zlv7. PolyExtendedDiophantine multiplied the whole right-hand side by the
// Bezout cofactor before reducing modulo b; the dense division then left a spurious common factor
// in every parametric coefficient, and Hermite reduction compounded it (7 MB numerators on the
// Euler pieces of (a+c*x^2)^(3/2)/(d+e*x)^5). The solution with deg s < deg b is unique modulo b
// when gcd(a, b) = 1 (Bronstein, Symbolic Integration I, §1.3 p.13), so reducing c modulo b first
// returns the same s; these tests pin the value and the identity, and the size on the parametric
// family that motivated the change.

func parsePolyOverField(t *testing.T, s, v string) *PolyOverField {
	t.Helper()
	expr, errs := parser.Parse(s)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	fb := NewFieldBuilder(v)
	rf, err := fb.BuildNormalized(expr)
	if err != nil || rf == nil || !rf.Den.IsConstant() {
		t.Fatalf("%s: not a polynomial in %s: %v %v", s, v, rf, err)
	}
	p := PolyMVToPolyOverField(rf.Num, v)
	if !rf.Den.IsOne() {
		p = p.Mul(NewPolyOverFieldConst(NewRationalFunc(polyOne, rf.Den)))
	}
	return p
}

func TestPolyExtendedDiophantineReduceFirstMatchesTextbookOrder(t *testing.T) {
	cases := []struct{ a, b, c string }{
		// Hermite's shape: a = U*V', b = V squarefree, deg c >= deg b, gcd(a, b) = 1.
		{"4*t^3 - 2*t", "t^4 - t^2 + 2", "t^9 + 3*t^5 - t + 7"},
		{"t*(4*e^2*t^3 - 2*(2*a*e^2 + 4*c*d^2)*t)", "e^2*t^4 - (2*a*e^2 + 4*c*d^2)*t^2 + a^2*e^2", "t^12 + d*t^7 - c*t^3 + a"},
		{"3*t^2 + 2*t + 1", "t^3 + t + 1", "t^5"},
		{"t^2 + 1", "t^2 + 2", "1"},
	}
	for _, tc := range cases {
		t.Run(tc.c, func(t *testing.T) {
			a, b, c := parsePolyOverField(t, tc.a, "t"), parsePolyOverField(t, tc.b, "t"), parsePolyOverField(t, tc.c, "t")
			s, u, err := PolyExtendedDiophantine(a, b, c)
			if err != nil {
				t.Fatal(err)
			}
			if !s.IsZero() && s.Degree() >= b.Degree() {
				t.Fatalf("deg s = %d is not below deg b = %d", s.Degree(), b.Degree())
			}
			if !s.Mul(a).Add(u.Mul(b)).Sub(c).IsZero() {
				t.Fatalf("s*a + t*b != c")
			}
			// The textbook order on the same inputs: s0*(c/g) reduced modulo b.
			s0, _, g, err := PolyExtendedGCD(a, b)
			if err != nil || g.Degree() != 0 {
				t.Fatalf("gcd: %v %v", g, err)
			}
			q, r, err := PolyDivide(c, g)
			if err != nil || !r.IsZero() {
				t.Fatal("c/g")
			}
			sText, _, err := reduceCoeffModB(s0.Mul(q), NewPolyOverFieldZero(), b, a)
			if err != nil {
				t.Fatal(err)
			}
			if !s.Sub(sText).IsZero() {
				t.Fatalf("reduce-first s differs from the textbook s:\n %v\n %v", s, sText)
			}
		})
	}
}

func TestPolyExtendedDiophantineNonConstantGCDStillSolves(t *testing.T) {
	a, b, c := parsePolyOverField(t, "t*(t+1)", "t"), parsePolyOverField(t, "t*(t+2)", "t"), parsePolyOverField(t, "t^3", "t")
	s, u, err := PolyExtendedDiophantine(a, b, c)
	if err != nil {
		t.Fatal(err)
	}
	if !s.Mul(a).Add(u.Mul(b)).Sub(c).IsZero() || (!s.IsZero() && s.Degree() >= b.Degree()) {
		t.Fatalf("invalid solution s=%v t=%v", s, u)
	}
	if _, _, err := PolyExtendedDiophantine(a, b, parsePolyOverField(t, "t+5", "t")); err == nil {
		t.Fatal("t+5 is not in the ideal (t*(t+1), t*(t+2))")
	}
}

// Hermite reduction sums each factor's B/V^j over the common denominator V^(i-1) (Bronstein §2.2
// p.41), so the returned denominator has degree sum (i-1)*deg V_i, and f = D(g) + h exactly.
func TestHermiteReduceDenominatorIsTheCommonDenominator(t *testing.T) {
	cases := []struct {
		num, den string
		gDenDeg  int
	}{
		{"x^7 - 24*x^4 - 4*x^2 + 8*x - 8", "x^8 + 6*x^6 + 12*x^4 + 8*x^2", 5}, // Bronstein Example 2.2.1: D^- = x(x^2+2)^2
		{"1", "(x^2+1)^3", 4},
		{"x^2 + 1", "(x^3 - 1)^2", 3},
		{"t^3 + a", "(e^2*t^4 - (2*a*e^2 + 4*c*d^2)*t^2 + a^2*e^2)^4", 12},
		{"t", "t^3*(t^2 + a)^2", 4},
	}
	for _, tc := range cases {
		t.Run(tc.den, func(t *testing.T) {
			v := "x"
			if strings.Contains(tc.den, "t") {
				v = "t"
			}
			A, D := parsePolyOverField(t, tc.num, v), parsePolyOverField(t, tc.den, v)
			gNum, gDen, hNum, hDen, err := HermiteReduce(A, D, CreateBaseDiffOperator(v))
			if err != nil {
				t.Fatal(err)
			}
			if gDen.Degree() != tc.gDenDeg {
				t.Fatalf("deg g_den = %d, want %d (g_den = %v)", gDen.Degree(), tc.gDenDeg, gDen)
			}
			// A/D == (gNum/gDen)' + hNum/hDen, cleared of denominators:
			// A*gDen^2*hDen == D*((gNum'*gDen - gNum*gDen')*hDen + hNum*gDen^2).
			Dop := CreateBaseDiffOperator(v)
			gNumD, _ := Dop.DerivPolyOverField(gNum)
			gDenD, _ := Dop.DerivPolyOverField(gDen)
			lhs := A.Mul(gDen).Mul(gDen).Mul(hDen)
			rhs := D.Mul(gNumD.Mul(gDen).Sub(gNum.Mul(gDenD)).Mul(hDen).Add(hNum.Mul(gDen).Mul(gDen)))
			if !lhs.Sub(rhs).IsZero() {
				t.Fatalf("f != D(g) + h")
			}
		})
	}
}

// The RUBI 1.2.1.2 row that ran for 12+ minutes, and its neighbours, through the string API the
// harness uses; each answer is checked by complex differentiation at two parameter sets.
func TestSqrtQuadraticOverLinearPowerParametricTerminates(t *testing.T) {
	for n := 2; n <= 5; n++ {
		input := fmt.Sprintf("(a+c*x^2)^(3/2)/(d+e*x)^%d", n)
		t.Run(input, func(t *testing.T) {
			s, err := IntegrateStringWithParams(input, "x", []string{"a", "c", "d", "e"})
			if err != nil || strings.TrimSpace(s) == "" || IsNoElementaryAnswerOutput(s) || strings.Contains(s, "Undecided") {
				t.Fatalf("%q, %v", s, err)
			}
			if len(s) > 200000 {
				t.Fatalf("answer is %d characters: the unreduced-fraction swell is back", len(s))
			}
			for _, p := range []map[string]float64{{"a": 3, "c": 2, "d": 5, "e": 7}, {"a": -2, "c": 3, "d": -1, "e": 2}} {
				assertRadicalPullbackDerivative(t, input, s, p)
			}
		})
	}
	_ = big.NewInt
}
