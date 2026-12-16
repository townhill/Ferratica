package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-suq03: differentiateLogParts adds D(c log v) = c D(v)/v over the log parts of
// one result. Their arguments can be written in different main variables (the base variable x for
// one part, an algebraic generator y1 for another); PolyOverField.Add/Mul refuse two genuine
// polynomials in different variables (resolveFieldVar), so the sum has to be formed in the
// multivariate RationalFunc then. These tests pin the sum against a hand-computed RationalFunc.

// suq03LogPart is the part 1*log(arg) with arg a polynomial in variable v.
func suq03LogPart(t *testing.T, arg, v string) LogPart {
	t.Helper()
	return LogPart{
		CoeffPoly: NewPolyOverFieldConst(rationalOne),
		ArgPoly:   o8gwxConsumerPolynomial(t, arg, v),
	}
}

// suq03Expect builds the multivariate fractions the log parts below differentiate to:
//
//	D log(x)       = 1/x
//	D log(x+1)     = 1/(x+1)
//	D log(y1^2+1)  = 2*x*y1/(y1^2+1)        with D(x) = 1, D(y1) = x
func suq03Expect() (dLogX, dLogXPlus1, dLogY *RationalFunc) {
	x, y := NewPolyVar("x"), NewPolyVar("y1")
	two := NewPolyConst(big.NewRat(2, 1))
	dLogX = NewRationalFunc(polyOne, x)
	dLogXPlus1 = NewRationalFunc(polyOne, x.Add(polyOne))
	dLogY = NewRationalFunc(two.Mul(x).Mul(y), y.Mul(y).Add(polyOne))
	return dLogX, dLogXPlus1, dLogY
}

func suq03Derivation() *DiffOperator {
	return &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  rationalOne,
		"y1": NewRationalFunc(NewPolyVar("x"), polyOne),
	}}
}

func TestDifferentiateLogPartsOverDifferentMainVariables_suq03(t *testing.T) {
	dLogX, dLogXPlus1, dLogY := suq03Expect()
	logX := suq03LogPart(t, "x", "x")
	logXPlus1 := suq03LogPart(t, "x+1", "x")
	logY := suq03LogPart(t, "y1^2+1", "y1")

	cases := []struct {
		name  string
		parts []LogPart
		want  *RationalFunc
	}{
		{"x then y1", []LogPart{logX, logY}, dLogX.Add(dLogY)},
		{"y1 then x", []LogPart{logY, logX}, dLogY.Add(dLogX)},
		{"x, x+1 then y1 (switch after a shared-variable sum)", []LogPart{logX, logXPlus1, logY}, dLogX.Add(dLogXPlus1).Add(dLogY)},
		{"x, y1 then x+1 (sum stays multivariate)", []LogPart{logX, logY, logXPlus1}, dLogX.Add(dLogY).Add(dLogXPlus1)},
		{"y1, x, x+1", []LogPart{logY, logX, logXPlus1}, dLogY.Add(dLogX).Add(dLogXPlus1)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			num, den, err := differentiateLogParts(tc.parts, suq03Derivation())
			if err != nil {
				t.Fatalf("differentiateLogParts: %v", err)
			}
			got, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
			if err != nil {
				t.Fatalf("result (%s)/(%s) is not a multivariate fraction: %v", num, den, err)
			}
			if diff := got.Sub(tc.want).Simplify(); diff == nil || !diff.IsZero() {
				t.Fatalf("D(sum) = %s, want %s (difference %s)", got.Simplify(), tc.want.Simplify(), diff)
			}
		})
	}
}

// With a single main variable the sum stays an ordinary PolyOverField fraction in that variable,
// as it was before the multivariate fallback existed.
func TestDifferentiateLogPartsSharedMainVariableStaysPolynomial_suq03(t *testing.T) {
	dLogX, dLogXPlus1, _ := suq03Expect()
	num, den, err := differentiateLogParts(
		[]LogPart{suq03LogPart(t, "x", "x"), suq03LogPart(t, "x+1", "x")}, suq03Derivation())
	if err != nil {
		t.Fatalf("differentiateLogParts: %v", err)
	}
	if num.Var != "x" || den.Var != "x" {
		t.Fatalf("a sum over one main variable must remain a fraction of polynomials in x, got num var %q, den var %q", num.Var, den.Var)
	}
	got, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		t.Fatalf("result is not a multivariate fraction: %v", err)
	}
	if diff := got.Sub(dLogX.Add(dLogXPlus1)).Simplify(); diff == nil || !diff.IsZero() {
		t.Fatalf("D(sum) = %s, want 1/x + 1/(x+1)", got.Simplify())
	}
}

func TestPolyOverFieldsShareMainVar_suq03(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	y := NewPolyOverFieldVar("y1")
	one := NewPolyOverFieldConst(rationalOne)
	zero := NewPolyOverFieldZero()
	for _, tc := range []struct {
		name string
		ps   []*PolyOverField
		want bool
	}{
		{"constants only", []*PolyOverField{one, zero, one}, true},
		{"one variable", []*PolyOverField{x, one, x.Add(one)}, true},
		{"two variables", []*PolyOverField{x, one, y}, false},
		{"zero and a variable", []*PolyOverField{zero, y}, true},
	} {
		if got := polyOverFieldsShareMainVar(tc.ps...); got != tc.want {
			t.Errorf("%s: got %v, want %v", tc.name, got, tc.want)
		}
	}
}

// A log part sum_{s(alpha)=0} alpha*log(v) whose argument v is free of z is (sum alpha)*log(v), so its
// derivative is (sum alpha)*D(v)/v with sum alpha = -a_{d-1}/a_d. differentiateLogParts used to multiply
// the residue polynomial in z by D(v) in x as if it were a coefficient, which is two polynomials in
// different variables (Ferratica-suq03).
func TestDifferentiateLogPartsZFreeArgumentUsesSumOfRoots_suq03(t *testing.T) {
	x := NewPolyVar("x")
	three := NewPolyConst(big.NewRat(3, 1))
	two := NewPolyConst(big.NewRat(2, 1))
	cases := []struct {
		name, residue, arg string
		want               *RationalFunc
	}{
		// 2z^2 - 6z + 1: roots sum to 3.
		{"quadratic, D(v) not constant", "2*z^2-6*z+1", "x^2+1", NewRationalFunc(three.Mul(two).Mul(x), x.Mul(x).Add(polyOne))},
		{"quadratic, D(v) constant", "2*z^2-6*z+1", "x", NewRationalFunc(three, x)},
		// z^3 - 2z^2 + 5: roots sum to 2.
		{"cubic", "z^3-2*z^2+5", "x+1", NewRationalFunc(two, x.Add(polyOne))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			lp := LogPart{
				CoeffPoly: o8gwxConsumerPolynomial(t, tc.residue, "z"),
				ArgPoly:   o8gwxConsumerPolynomial(t, tc.arg, "x"),
			}
			num, den, err := differentiateLogParts([]LogPart{lp}, suq03Derivation())
			if err != nil {
				t.Fatalf("differentiateLogParts: %v", err)
			}
			got, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
			if err != nil {
				t.Fatalf("result (%s)/(%s) is not a multivariate fraction: %v", num, den, err)
			}
			if diff := got.Sub(tc.want).Simplify(); diff == nil || !diff.IsZero() {
				t.Fatalf("D(sum) = %s, want %s", got.Simplify(), tc.want.Simplify())
			}
		})
	}
}
