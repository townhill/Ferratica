package polynomial

import (
	"fmt"
	"math/big"
	"math/rand"
	"testing"
)

// Ferratica-ugvx: the derivative over a common denominator (diff_common_denominator.go).

// termwiseDerivPolyMV and termwiseDerivRationalFunc are the derivative as it was computed before: one
// RationalFunc.Add per term. They are the reference for the value and for the printed form.
func termwiseDerivPolyMV(D *DiffOperator, p *PolyMV) *RationalFunc {
	if p == nil || p.IsZero() || p.Var == "" {
		return rationalZero
	}
	result := rationalZero
	for t := p.Head; t != nil; t = t.Next {
		coeffPart := termwiseDerivPolyMV(D, t.Coeff).Mul(NewRationalFunc(newPolyVarExp(p.Var, t.Exp), polyOne))
		powerPart := rationalZero
		if dv := D.VarDeriv[p.Var]; t.Exp > 0 && dv != nil && !dv.IsZero() {
			rest := NewRationalFunc(t.Coeff.Mul(newPolyVarExp(p.Var, t.Exp-1)), polyOne)
			powerPart = dv.Mul(rest).Mul(NewRationalConst(big.NewRat(int64(t.Exp), 1)))
		}
		result = result.Add(coeffPart).Add(powerPart)
	}
	return result
}

func termwiseDerivRationalFunc(D *DiffOperator, r *RationalFunc) *RationalFunc {
	left := termwiseDerivPolyMV(D, r.Num).Mul(NewRationalFunc(r.Den, polyOne))
	right := termwiseDerivPolyMV(D, r.Den).Mul(NewRationalFunc(r.Num, polyOne))
	return left.Sub(right).Div(NewRationalFunc(r.Den.Mul(r.Den), polyOne))
}

func checkAgainstTermwiseUgvx(t *testing.T, D *DiffOperator, text string, r *RationalFunc) {
	t.Helper()
	got, want := D.DerivRationalFunc(r), termwiseDerivRationalFunc(D, r)
	if !got.Sub(want).Simplify().IsZero() {
		t.Errorf("D(%s) = %s, want %s", text, got, want)
	} else if got.String() != want.String() {
		t.Errorf("D(%s) prints as %s, it used to print as %s", text, got, want)
	}
	if got, want := D.DerivPolyMV(r.Num), termwiseDerivPolyMV(D, r.Num); got.String() != want.String() {
		t.Errorf("D(%s) = %s, want %s", r.Num, got, want)
	}
}

// Every element of the towers of the point-proof tests, and pseudo-random combinations of them.
func TestDerivativeMatchesTermwiseOnTowersUgvx(t *testing.T) {
	const samplesPerTower = 25
	for _, tc := range towerCases8rv3v {
		t.Run(tc.name, func(t *testing.T) {
			field := tc.field(t)
			atoms := append(append([]string(nil), tc.constants...), tc.nonconstant...)
			for _, text := range atoms {
				checkAgainstTermwiseUgvx(t, field.DerivOp, text, mustParseRational(t, text))
			}
			rng := rand.New(rand.NewSource(11))
			pick := func() string { return "(" + tc.nonconstant[rng.Intn(len(tc.nonconstant))] + ")" }
			for i := 0; i < samplesPerTower; i++ {
				text := fmt.Sprintf("%s*%s + %d*%s", pick(), pick(), rng.Intn(7)-3, pick())
				checkAgainstTermwiseUgvx(t, field.DerivOp, text, mustParseRational(t, text))
			}
		})
	}
}

func TestDerivativeMatchesTermwiseUgvx(t *testing.T) {
	derivation := func(pairs ...string) *DiffOperator {
		D := &DiffOperator{VarDeriv: map[string]*RationalFunc{}}
		for i := 0; i < len(pairs); i += 2 {
			D.VarDeriv[pairs[i]] = mustParseRational(t, pairs[i+1])
		}
		return D
	}
	for _, tc := range []struct {
		name  string
		D     *DiffOperator
		texts []string
	}{
		{"constant denominators that cancel only in part", derivation("x", "1", "y", "1/(2*y)"),
			[]string{"y^3", "y^3*x", "y^3*x^2", "x/y", "x^2/3 + y/5", "(y^3 + x)/(7*y)"}},
		{"equal denominators", derivation("x", "1", "s", "1/(x+1)", "w", "x/(x+1)"),
			[]string{"s*w", "s/w", "(s + x)/(w - 1)", "x^3*s^2*w"}},
		{"polynomial derivatives", derivation("x", "1", "e", "e", "u", "u^2 + 1"),
			[]string{"e^2*u", "x*e/(u + e)", "1/(e^2 + 1)", "u^3 - x"}},
		{"parameters without a derivative", derivation("x", "1", "l", "a/(a*x + b)"),
			[]string{"a*l^2/b", "(a*x + b)*l", "a/b", "l/(a*l + b*x)"}},
		{"denominator constant under D", derivation("x", "1", "y", "1/(2*y)"),
			[]string{"x*y/(a + b)", "x/a", "(x + y)/(a^2*b)"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, text := range tc.texts {
				checkAgainstTermwiseUgvx(t, tc.D, text, mustParseRational(t, text))
			}
		})
	}
}

func TestDerivativeDegenerateInputsUgvx(t *testing.T) {
	x := mustParseRational(t, "x")
	if got := (*DiffOperator)(nil).DerivRationalFunc(x); !got.IsZero() {
		t.Errorf("a nil derivation gave %s", got)
	}
	if got := (&DiffOperator{}).DerivRationalFunc(x); !got.IsZero() {
		t.Errorf("an empty derivation gave %s", got)
	}
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "a": rationalZero, "b": nil}}
	for _, r := range []*RationalFunc{nil, rationalZero, rationalOne, mustParseRational(t, "a/b")} {
		if got := D.DerivRationalFunc(r); got == nil || !got.IsZero() {
			t.Errorf("D(%v) = %v, want 0", r, got)
		}
	}
	if got := D.DerivPolyMV(nil); got == nil || !got.IsZero() {
		t.Errorf("D(nil polynomial) = %v, want 0", got)
	}
}

// The cost the change removes: over a tower whose generators have different denominators the term-by-term
// sum takes several times the allocations. Allocation counts do not depend on the machine's load.
func TestDerivativeAllocationsUgvx(t *testing.T) {
	field := acscTower8rv3v(t)
	r := mustParseRational(t, "((-2*y1^2*x^2 + (2*y1^3 - 2*y1^2)*x)*t2 - 4*y1*x^2 + (4*y1^2 - 4*y1)*x)/((y3*x - 2*y3*y1^2 + 2*y3*y1)*t2)")
	common := testing.AllocsPerRun(1, func() { field.DerivOp.DerivRationalFunc(r) })
	termwise := testing.AllocsPerRun(1, func() { termwiseDerivRationalFunc(field.DerivOp, r) })
	t.Logf("allocations: %.0f over a common denominator, %.0f term by term", common, termwise)
	if common*2 > termwise {
		t.Errorf("%.0f allocations over a common denominator, want less than half of the %.0f term by term", common, termwise)
	}
}

// undecidedGcdPairUgvx returns P and dP/da, whose gcd is neither trivial nor decided
// (TestReviewUosazPolyMVGCDDecided).
func undecidedGcdPairUgvx() (p, dp *PolyMV) {
	p, _ = reviewUosazSparseSquare()
	return p, partialDerivative(p, "a")
}

// With an undecided gcd the common-denominator fraction may keep a factor that the term-by-term sum cancels,
// so the derivative is the term-by-term one.
func TestDerivativeFallsBackOnUndecidedGcdUgvx(t *testing.T) {
	P, dP := undecidedGcdPairUgvx()
	t.Run("the fraction itself", func(t *testing.T) {
		D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"v": NewRationalFunc(polyOne, P)}}
		p := NewPolyVar("v").Mul(dP)
		if d, ok := D.derivOverCommonDenominator(p, polyOne); ok {
			t.Errorf("an undecided gcd was taken for a reduced derivative: %d terms over %d", countPolyMVTerms(d.Num), countPolyMVTerms(d.Den))
		}
		if got, want := D.DerivPolyMV(p), termwiseDerivPolyMV(D, p); got.String() != want.String() {
			t.Error("the fallback is not the term-by-term derivative")
		}
	})
	t.Run("a quotient", func(t *testing.T) {
		D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"v": rationalOne}}
		r := &RationalFunc{Num: NewPolyVar("v").Mul(dP), Den: P}
		if _, ok := D.derivOverCommonDenominator(r.Num, r.Den); ok {
			t.Error("an undecided gcd was taken for a reduced derivative")
		}
		if got, want := D.DerivRationalFunc(r), termwiseDerivRationalFunc(D, r); got.String() != want.String() {
			t.Error("the fallback is not the term-by-term derivative")
		}
	})
}

// The least common denominator of 1/(x*(x+1)) and 1/(x*(x+2)) has degree 3; their product has degree 4.
func TestCommonDerivationDenominatorUgvx(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"u": mustParseRational(t, "1/(x*(x+1))"), "v": mustParseRational(t, "1/(x*(x+2))"), "w": mustParseRational(t, "3/x"),
	}}
	common := D.commonDerivationDenominator([]string{"u", "v", "w"})
	want := mustParseRational(t, "x*(x+1)*(x+2)")
	if q := NewRationalFunc(common, want.Num); !q.Num.IsConstant() || !q.Den.IsConstant() {
		t.Errorf("the common denominator is %s, want %s up to a constant", common, want)
	}
}

// NewRationalFunc marks a value whose gcd was decided, and simplifying a marked value returns it. Simplifying an
// unmarked copy of it gives the same form, so the marker changes the cost and nothing else.
func TestSimplifyMarkerUgvx(t *testing.T) {
	z := NewPolyVar("z")
	for _, text := range []string{"(x^2-1)/(x*y-y)", "(2*x+4)/(6*y)", "(a*x+b)/(c-x)", "x/(y^2+1)", "(x-1)/(1-x^2)", "7/(3*x)", "(x/2+y/3)/(5*y-x/7)"} {
		r := mustParseRational(t, text)
		s := NewRationalFunc(r.Num.Mul(z), r.Den.Mul(z))
		if !s.reduced {
			t.Errorf("%s: a decided gcd left %s unmarked", text, s)
		}
		if s.Simplify() != s {
			t.Errorf("%s: the marked value was simplified again", text)
		}
		if again := (&RationalFunc{Num: s.Num, Den: s.Den}).Simplify(); again.String() != s.String() {
			t.Errorf("%s: simplifying %s again gives %s", text, s, again)
		}
	}
	P, dP := undecidedGcdPairUgvx()
	if s, decided := newRationalFuncDecided(dP, P); decided || s.reduced {
		t.Errorf("an undecided gcd was marked as reduced (decided = %v, marker = %v)", decided, s.reduced)
	}
}

// Simplify of a fraction that did not come from NewRationalFunc may leave numeric content that a second call
// clears, so it must not mark its result.
func TestSimplifyDoesNotMarkRawFractionsUgvx(t *testing.T) {
	coeff := func(num, den int64) *PolyMV { return NewPolyConst(big.NewRat(num, den)) }
	num := NewPolyVar("x").Mul(newPolyVarExp("a", 2)).Add(coeff(12, 5).Mul(NewPolyVar("y")).Mul(NewPolyVar("b")))
	raw := &RationalFunc{Num: num, Den: coeff(-10, 1).Mul(newPolyVarExp("b", 2))}
	once := raw.Simplify()
	if once.reduced {
		t.Errorf("%s is marked", once)
	}
	if want := NewRationalFunc(raw.Num, raw.Den).String(); once.Simplify().String() != want {
		t.Errorf("simplified twice: %s, want %s", once.Simplify(), want)
	}
}
