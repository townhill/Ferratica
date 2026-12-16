package polynomial

import (
	"fmt"
	"math/rand"
	"testing"
)

// Ferratica-9tqk3: the constancy test decides D(p/q) = 0 from the numerator M of the common-denominator
// derivative (derivativeIsZero, diff_common_denominator.go) instead of reducing D(p/q).

// termwiseIsZero9tqk3 is the verdict IsConstantWithDerivation gave before: the term-by-term derivative, simplified.
func termwiseIsZero9tqk3(D *DiffOperator, r *RationalFunc) bool {
	return termwiseDerivRationalFunc(D, r).Simplify().IsZero()
}

func checkZeroTestAgrees9tqk3(t *testing.T, D *DiffOperator, text string, r *RationalFunc) {
	t.Helper()
	zero, ok := D.derivativeIsZero(r.Num, r.Den)
	if !ok {
		t.Errorf("D(%s): the numerator could not be formed", text)
		return
	}
	if want := termwiseIsZero9tqk3(D, r); zero != want {
		t.Errorf("D(%s) = 0 is %v, the term-by-term derivative says %v", text, zero, want)
	}
	if got := IsConstantWithDerivation(r, D); got != zero {
		t.Errorf("IsConstantWithDerivation(%s) = %v, the zero test says %v", text, got, zero)
	}
}

func derivation9tqk3(t *testing.T, pairs ...string) *DiffOperator {
	t.Helper()
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{}}
	for i := 0; i < len(pairs); i += 2 {
		D.VarDeriv[pairs[i]] = mustParseRational(t, pairs[i+1])
	}
	return D
}

// Constants whose derivative cancels only after the chain rule sums over several generators, and
// nonconstants next to them, under derivations of every kind the towers use.
func TestDerivativeZeroTestVerdicts9tqk3(t *testing.T) {
	for _, tc := range []struct {
		name        string
		D           *DiffOperator
		constants   []string
		nonconstant []string
	}{
		{"two logarithms of one argument", derivation9tqk3(t, "x", "1", "l", "1/x", "m", "2/x"),
			[]string{"2*l - m", "(2*l - m + 3)/(m - 2*l + 5)", "(2*l - m)^3", "7"},
			[]string{"l - m", "l/x", "l^2 - m", "(2*l - m)*x"}},
		{"exponentials of opposite sign", derivation9tqk3(t, "x", "1", "e", "e", "f", "-f"),
			[]string{"e*f", "(e*f + 1)/(e*f - 1)", "e^2*f^2 - 3*e*f", "e^3*f^3/(e*f + 2)"},
			[]string{"e + f", "e/f", "e*f*x", "e^2*f"}},
		{"square root as a free symbol", derivation9tqk3(t, "x", "1", "y", "1/(2*y)"),
			[]string{"y^2 - x", "(y^2 - x)^3/(y^2 - x + 1)", "1/(x - y^2)"},
			[]string{"y", "y^2", "y^2/x", "(y^2 - x)*y"}},
		{"parameters without a derivative", derivation9tqk3(t, "x", "1", "l", "a/(a*x + b)", "m", "2*a/(a*x + b)"),
			[]string{"a/b", "(a^2 + b)/(a - b)", "2*l - m", "a*(2*l - m)/(b + m - 2*l)"},
			[]string{"l", "a*l/b", "(a*x + b)*l", "l/(a*l + b*x)"}},
		{"tangent", derivation9tqk3(t, "x", "1", "g", "g^2 + 1", "h", "2*(g^2 + 1)"),
			[]string{"h - 2*g", "(h - 2*g)/(2*g - h + 1)", "(h - 2*g)^2*x/x"},
			[]string{"g", "h - x", "g/(g^2 + 1)"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, text := range tc.constants {
				r := mustParseRational(t, text)
				if zero, ok := tc.D.derivativeIsZero(r.Num, r.Den); !ok || !zero {
					t.Errorf("D(%s): zero = %v, ok = %v, want a constant", text, zero, ok)
				}
				checkZeroTestAgrees9tqk3(t, tc.D, text, r)
			}
			for _, text := range tc.nonconstant {
				r := mustParseRational(t, text)
				if zero, ok := tc.D.derivativeIsZero(r.Num, r.Den); !ok || zero {
					t.Errorf("D(%s): zero = %v, ok = %v, want a nonconstant", text, zero, ok)
				}
				checkZeroTestAgrees9tqk3(t, tc.D, text, r)
			}
		})
	}
}

// Every element of the towers of the point-proof tests, and pseudo-random combinations of them, including
// combinations with the constants. Over an algebraic tower both tests take the generators as free symbols,
// so a constant only modulo the relations is nonconstant to both.
func TestDerivativeZeroTestMatchesTermwiseOnTowers9tqk3(t *testing.T) {
	const samplesPerTower = 12
	for _, tc := range towerCases8rv3v {
		t.Run(tc.name, func(t *testing.T) {
			field := tc.field(t)
			atoms := append(append([]string(nil), tc.constants...), tc.nonconstant...)
			for _, text := range atoms {
				checkZeroTestAgrees9tqk3(t, field.DerivOp, text, mustParseRational(t, text))
			}
			rng := rand.New(rand.NewSource(17))
			pick := func() string { return "(" + atoms[rng.Intn(len(atoms))] + ")" }
			for i := 0; i < samplesPerTower; i++ {
				text := fmt.Sprintf("%s*%s + %d*%s", pick(), pick(), rng.Intn(7)-3, pick())
				checkZeroTestAgrees9tqk3(t, field.DerivOp, text, mustParseRational(t, text))
				quotient := fmt.Sprintf("(%s)/(%s + %d)", pick(), pick(), rng.Intn(5)+1)
				checkZeroTestAgrees9tqk3(t, field.DerivOp, quotient, mustParseRational(t, quotient))
			}
		})
	}
}

func TestDerivativeZeroTestDegenerateInputs9tqk3(t *testing.T) {
	x := mustParseRational(t, "x")
	if zero, ok := (*DiffOperator)(nil).derivativeIsZero(x.Num, x.Den); !ok || !zero {
		t.Errorf("a nil derivation: zero = %v, ok = %v", zero, ok)
	}
	if zero, ok := (&DiffOperator{}).derivativeIsZero(x.Num, x.Den); !ok || !zero {
		t.Errorf("an empty derivation: zero = %v, ok = %v", zero, ok)
	}
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "a": rationalZero, "b": nil}}
	for _, tc := range []struct {
		name string
		p, q *PolyMV
		zero bool
	}{
		{"nil numerator", nil, polyOne, true},
		{"zero numerator", polyZero, x.Num, true},
		{"constant", NewPolyVar("a"), NewPolyVar("b"), true},
		{"x over a constant", x.Num, NewPolyVar("b"), false},
		{"a constant over x", NewPolyVar("a"), x.Num, false},
	} {
		if zero, ok := D.derivativeIsZero(tc.p, tc.q); !ok || zero != tc.zero {
			t.Errorf("%s: zero = %v, ok = %v, want %v", tc.name, zero, ok, tc.zero)
		}
	}
	if !IsConstantWithDerivation(nil, D) || !IsConstantWithDerivation(rationalZero, D) {
		t.Error("nil or zero was called nonconstant")
	}
}

// The case that cost the time: a fraction whose common-denominator gcd is undecided. Before, the constancy test
// tried that gcd and then summed term by term; the zero test needs neither.
func TestConstancyDecidesWithoutTheGcd9tqk3(t *testing.T) {
	P, dP := undecidedGcdPairUgvx()
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"v": rationalOne, "e": NewRationalFunc(NewPolyVar("e"), polyOne), "f": NewRationalFunc(NewPolyVar("f").Neg(), polyOne)}}
	nonconstant := &RationalFunc{Num: NewPolyVar("v").Mul(dP), Den: P}
	if _, ok := D.derivOverCommonDenominator(nonconstant.Num, nonconstant.Den); ok {
		t.Fatal("the gcd of the fixture was decided; it no longer exercises the fallback")
	}
	if zero, ok := D.derivativeIsZero(nonconstant.Num, nonconstant.Den); !ok || zero {
		t.Errorf("v*dP/P: zero = %v, ok = %v, want a nonconstant", zero, ok)
	}
	if IsConstantWithDerivation(nonconstant, D) {
		t.Error("v*dP/P was called constant")
	}
	constant := &RationalFunc{Num: NewPolyVar("e").Mul(NewPolyVar("f")).Mul(dP), Den: P}
	if !IsConstantWithDerivation(constant, D) {
		t.Error("e*f*dP/P was called nonconstant")
	}

	// Allocation counts do not depend on the machine's load. The old verdict differentiated and simplified.
	zeroTest := testing.AllocsPerRun(1, func() { IsConstantWithDerivation(nonconstant, D) })
	before := testing.AllocsPerRun(1, func() { D.DerivRationalFunc(nonconstant).Simplify() })
	t.Logf("allocations: %.0f for the zero test, %.0f to differentiate and simplify", zeroTest, before)
	if zeroTest*2 > before {
		t.Errorf("%.0f allocations for the zero test, want less than half of the %.0f to differentiate", zeroTest, before)
	}
}

// When M cannot be formed, the constancy test differentiates term by term. Here D(u) = 1/(x - 1),
// D(w) = 1/(1 + x + ... + x^1001) and D(z) = D(u) + D(w) = (2*x + x^2 + ... + x^1001)/(x^1002 - 1). The common
// multiple of the denominators is x^1002 - 1, and its cofactor (x^1002 - 1)/(x - 1) takes more steps of long
// division than PolyMVExactDiv allows, so M is not formed.
func TestConstancyFallsBackWhenTheNumeratorFails9tqk3(t *testing.T) {
	const degree = 1002
	x := NewPolyVar("x")
	geometric := polyOne
	for k := 1; k < degree; k++ {
		geometric = geometric.Add(newPolyVarExp("x", k))
	}
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x": rationalOne,
		"u": NewRationalFunc(polyOne, x.Sub(polyOne)),
		"w": NewRationalFunc(polyOne, geometric),
		"z": NewRationalFunc(geometric.Add(x).Sub(polyOne), newPolyVarExp("x", degree).Sub(polyOne)),
	}}
	u, w, z := NewPolyVar("u"), NewPolyVar("w"), NewPolyVar("z")
	constant := z.Sub(u).Sub(w)
	for _, tc := range []struct {
		name     string
		f        *RationalFunc
		constant bool
	}{
		{"z - u - w", &RationalFunc{Num: constant, Den: polyOne}, true},
		{"(z - u - w)/(z - u - w + 1)", &RationalFunc{Num: constant, Den: constant.Add(polyOne)}, true},
		{"u + w", &RationalFunc{Num: u.Add(w), Den: polyOne}, false},
		{"x*(z - u - w)", &RationalFunc{Num: x.Mul(constant), Den: polyOne}, false},
	} {
		if _, ok := D.derivativeIsZero(tc.f.Num, tc.f.Den); ok {
			t.Errorf("%s: the numerator was formed; the case no longer reaches the fallback", tc.name)
		}
		if got := IsConstantWithDerivation(tc.f, D); got != tc.constant {
			t.Errorf("IsConstantWithDerivation(%s) = %v, want %v", tc.name, got, tc.constant)
		}
	}
}
