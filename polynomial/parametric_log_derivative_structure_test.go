package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-d40q: the structure-theorem case of the parametric logarithmic derivative
// problem, i.e. f in k with theta an exponential over k.
//
// WHY THE HEURISTIC CANNOT DO THIS. The algorithm box on Bronstein p.253
// (Bronstein/Chapter 7/page_269.png) contains
//
//	z <- l_s gcd(l_n, dl_n/dt)
//	if z in k then return "failed"
//
// and for these inputs l = lcm(d,e) is squarefree and normal, so l_n^- = 1, l_s = 1 and z = 1.
// Returning "failed" there is the book's own behaviour, not a defect, so the fix belongs in the
// structure-theorem fallback. p.252 names this residual case explicitly -- "the above method fails
// only if f in k and theta is an exponential over k, in which case ... v must be in k*" -- and
// p.253 adds that once Dw = 0 the problem "becomes a linear algebraic equation with integer
// unknowns", preferably closed with the structure theorems.
//
// THE LINEAR EQUATION. For v in k(x)*, Dv/v = sum_i e_i p_i'/p_i is proper (each term has numerator
// degree below denominator degree), so it has no polynomial part. Taking polynomial parts of
// n*f = Dv/v + m*w with w constant gives n*polypart(f) = m*w. That determines c = m/n when
// polypart(f) is constant and refutes the problem outright when it is not.
//
// Every expected value below is derived by hand from that identity, and each solved case is then
// re-checked by assertParametricLogDerivativeWitness, which verifies n*f - m*w = Dv/v exactly.
func d40qOperator() *DiffOperator {
	return &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(NewPolyVar("t"), polyOne), // Dt = t, i.e. t = e^x
		},
	}
}

func TestParametricLogDerivativeStructureTheoremExponentialOverK(t *testing.T) {
	x := NewPolyVar("x")
	D := d40qOperator()
	w := rationalOne // Dtheta/theta = 1 for theta = e^x

	// f = num/den, built so the polynomial part is visible by inspection.
	cases := []struct {
		name       string
		f          *RationalFunc
		wantStatus ParametricLogDerivativeStatus
		wantN      int
		wantM      int
		wantV      string
	}{
		// f = 1/x + 1. polypart = 1, so c = m/n = 1/1. Then 1*f - 1*w = 1/x = D(x)/x.
		{"1/x + 1", NewRationalFunc(polyOne.Add(x), x).Simplify(),
			ParametricLogDerivativeSolved, 1, 1, "x"},

		// f = 2/x + 3. polypart = 3, so c = 3. Then 1*f - 3*w = 2/x = D(x^2)/x^2.
		{"2/x + 3", NewRationalFunc(
			NewPolyConst(big.NewRat(3, 1)).Mul(x).Add(NewPolyConst(big.NewRat(2, 1))), x).Simplify(),
			ParametricLogDerivativeSolved, 1, 3, "x^2"},

		// f = 1/(2x) + 1. polypart = 1 so c = 1, and f - w = 1/(2x) is the logarithmic derivative
		// of x^(1/2), NOT of an element of k(x). The integer scale q = 2 fixes that:
		// 2*f - 2*w = 1/x = D(x)/x, so (n,m) = (2,2).
		{"1/(2x) + 1", NewRationalFunc(
			x.Add(NewPolyConst(big.NewRat(1, 2))),
			x).Simplify(),
			ParametricLogDerivativeSolved, 2, 2, "x"},

		// f = x + 1/x. polypart = x is NON-constant, so n*x = m*w is unsatisfiable for n != 0:
		// this is a refutation, not a failure to decide.
		{"x + 1/x", NewRationalFunc(x.Mul(x).Add(polyOne), x).Simplify(),
			ParametricLogDerivativeNoSolution, 0, 0, ""},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := ParametricLogarithmicDerivative(tc.f, w, D, "t")
			if err != nil {
				t.Fatalf("ParametricLogarithmicDerivative: %v", err)
			}
			if res == nil {
				t.Fatalf("nil result")
			}
			if res.Status != tc.wantStatus {
				t.Fatalf("status = %v, want %v (result %+v)", res.Status, tc.wantStatus, res)
			}
			if tc.wantStatus != ParametricLogDerivativeSolved {
				return
			}
			if res.N != tc.wantN || res.M != tc.wantM {
				t.Fatalf("(n,m) = (%d,%d), want (%d,%d)", res.N, res.M, tc.wantN, tc.wantM)
			}
			if got := res.V.String(); got != tc.wantV {
				t.Fatalf("v = %s, want %s", got, tc.wantV)
			}
			// Independent of the values above: check the defining identity exactly.
			assertParametricLogDerivativeWitness(t, tc.f, w, D, res)
		})
	}
}

// TestParametricLogDerivativeStructureTheoremKeepsHeuristicPrimary guards the scoping: the new
// fallback must not preempt the 7.3 heuristic where the heuristic already decides. Bronstein
// Example 7.3.1 has a genuine t-dependence and must still be solved by the heuristic path with
// (n,m) = (2,6).
func TestParametricLogDerivativeStructureTheoremKeepsHeuristicPrimary(t *testing.T) {
	x := NewPolyVar("x")
	tVar := NewPolyVar("t")
	t2 := tVar.Mul(tVar)
	xT2 := x.Mul(t2)
	twoXT2 := NewPolyConst(big.NewRat(2, 1)).Mul(xT2)

	fNum := NewPolyConst(big.NewRat(5, 1)).Mul(t2).Add(tVar).Sub(NewPolyConst(big.NewRat(6, 1)))
	f := NewRationalFunc(fNum, twoXT2).Simplify()
	w := NewRationalFunc(NewPolyConst(big.NewRat(-1, 1)), xT2).Simplify()
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(polyOne, x),
		},
	}

	res, err := ParametricLogarithmicDerivative(f, w, D, "t")
	if err != nil {
		t.Fatalf("ParametricLogarithmicDerivative: %v", err)
	}
	if res == nil || res.Status != ParametricLogDerivativeSolved || res.N != 2 || res.M != 6 {
		t.Fatalf("Example 7.3.1 must still be solved by the heuristic with (n,m)=(2,6), got %+v", res)
	}
}
