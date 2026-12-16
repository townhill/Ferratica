package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-cz847 (HANG_INVESTIGATION.md, section 8 B): buildConstantLinearEquations
// cleared denominators by multiplying every term by the product of ALL the other denominators. In
// the Riemann-Roch search of RUBI 4.3.1.2 row 231 that product of 43 denominators had degree 167 in
// w (1.8 MB printed) while only 10 were distinct and their lcm had degree 14; building the system
// took 124-191 s. For any nonzero common multiple L, sum c_i n_i/d_i = n_t/d_t is equivalent to
// sum c_i n_i (L/d_i) = n_t (L/d_t) (multiplication by L is injective on C(x)), so the least
// common multiple gives the same solutions with far fewer and smaller equations.

// cz847Fixture is a family of terms over Q(a)(x) with repeated and nested denominators and a pure
// constant factor (a^2-1)^3 in one denominator, like the (i^2-1)^12 of the row-231 basis.
type cz847Fixture struct {
	D     *polynomial.DiffOperator
	terms []*polynomial.RationalFunc
	x, a  *polynomial.PolyMV
	one   *polynomial.PolyMV
}

func newCz847Fixture() cz847Fixture {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	x, a := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("a")
	x1 := x.Add(one)
	a21 := a.Mul(a).Sub(one)
	rf := polynomial.NewRationalFunc
	D := &polynomial.DiffOperator{
		VarDeriv:     map[string]*polynomial.RationalFunc{"x": polynomial.NewRationalOne()},
		ConstantVars: map[string]bool{"a": true},
	}
	return cz847Fixture{
		D: D,
		terms: []*polynomial.RationalFunc{
			rf(one, x),                            // t0 = 1/x
			rf(one, x.Mul(x)),                     // t1 = 1/x^2
			rf(a, x.Mul(x1)),                      // t2 = a/(x(x+1))
			rf(one, x1.Mul(x1)),                   // t3 = 1/(x+1)^2
			rf(one, x),                            // t4 = 1/x again
			rf(x.Add(a), x.Mul(x).Mul(x1)),        // t5 = (x+a)/(x^2(x+1))
			rf(one, a21.Mul(a21).Mul(a21).Mul(x)), // t6 = 1/((a^2-1)^3 x)
		},
		x: x, a: a, one: one,
	}
}

// cz847Solve mirrors solveLinearCombination for one coefficient: build, solve, check constancy and
// verify the combination exactly. ok = false means "no solution".
func cz847Solve(t *testing.T, fx cz847Fixture, target *polynomial.RationalFunc, useLCM bool) (rows int, ok bool) {
	t.Helper()
	eqs, rhs, built := buildConstantLinearEquationsWith(fx.terms, target, "x", fx.D, useLCM)
	if !built {
		return 0, false
	}
	n := len(fx.terms)
	sol := make([]*polynomial.RationalFunc, n)
	for i := range sol {
		sol[i] = polynomial.NewRationalZero()
	}
	if len(eqs) > 0 {
		M := polynomial.NewRFMatrix(len(eqs), n)
		for i := range eqs {
			for j := 0; j < n; j++ {
				M.Set(i, j, eqs[i][j])
			}
		}
		s, err := polynomial.SolveLinearSystem(M, rhs)
		if err != nil {
			return len(eqs), false
		}
		sol = s
	}
	for i := range sol {
		if sol[i] == nil {
			sol[i] = polynomial.NewRationalZero()
		}
		if !isConstantInDerivation(sol[i], fx.D) {
			t.Fatalf("solution entry %d = %v is not a constant", i, sol[i])
		}
	}
	if !verifyConstantLinearCombination(fx.terms, target, sol) {
		t.Fatalf("solution %v does not reproduce the target %v", sol, target)
	}
	return len(eqs), true
}

// TestConstantLinearEquationsLCMMatchesProductCz847: the lcm form and the product form agree on
// solvability for solvable, unsolvable and zero targets, and the lcm form never has more equations.
func TestConstantLinearEquationsLCMMatchesProductCz847(t *testing.T) {
	fx := newCz847Fixture()
	tm := fx.terms
	c := func(n, d int64) *polynomial.RationalFunc { return polynomial.NewRationalConst(big.NewRat(n, d)) }
	aRF := polynomial.NewRationalFunc(fx.a, fx.one)
	x1 := fx.x.Add(fx.one)

	for _, tc := range []struct {
		name     string
		target   *polynomial.RationalFunc
		solvable bool
	}{
		{"combination of the terms", c(3, 1).Mul(tm[0]).Sub(aRF.Mul(tm[3])).Add(c(2, 1).Mul(tm[5])), true},
		// 1/(x^2(x+1)^2) = t1 - (2/a) t2 + t3: the target's denominator is not among the terms'.
		{"nested target denominator", polynomial.NewRationalFunc(fx.one, fx.x.Mul(fx.x).Mul(x1).Mul(x1)), true},
		{"constant content in a denominator", c(5, 1).Mul(tm[6]).Add(tm[1]), true},
		{"zero target", polynomial.NewRationalZero(), true},
		{"pole outside the span", polynomial.NewRationalFunc(fx.one, fx.x.Add(polynomial.NewPolyConst(big.NewRat(2, 1)))), false},
		{"polynomial target", polynomial.NewRationalFunc(fx.x, fx.one), false},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			lcmRows, lcmOK := cz847Solve(t, fx, tc.target, true)
			prodRows, prodOK := cz847Solve(t, fx, tc.target, false)
			if lcmOK != tc.solvable || prodOK != tc.solvable {
				t.Fatalf("solvable: lcm form %v, product form %v, want %v", lcmOK, prodOK, tc.solvable)
			}
			if lcmOK && lcmRows > prodRows {
				t.Errorf("lcm form has %d equations, product form %d", lcmRows, prodRows)
			}
			t.Logf("equations: lcm %d, product %d", lcmRows, prodRows)
		})
	}
}

// TestLCMDenominatorCofactorsCz847: every cofactor times its denominator is the same L, and L is
// the lcm (degree 4 in x for x, x^2, x(x+1), (x+1)^2, x, (a^2-1)^3 x and the target's 1), where
// the product has degree 8.
func TestLCMDenominatorCofactorsCz847(t *testing.T) {
	fx := newCz847Fixture()
	target := polynomial.NewRationalOne()
	cof := lcmDenominatorCofactors(fx.terms, target, "x")
	if cof == nil {
		t.Fatalf("lcmDenominatorCofactors declined on small exact denominators")
	}
	all := append(append([]*polynomial.RationalFunc(nil), fx.terms...), target)
	if len(cof) != len(all) {
		t.Fatalf("got %d cofactors, want %d", len(cof), len(all))
	}
	var L *polynomial.PolyOverField
	for k, r := range all {
		den, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, "x")
		if err != nil {
			t.Fatalf("denominator %d: %v", k, err)
		}
		prod := cof[k].Mul(den)
		if L == nil {
			L = prod
			continue
		}
		if !prod.Sub(L).IsZero() {
			t.Fatalf("cofactor %d times its denominator is %v, want the common multiple %v", k, prod, L)
		}
	}
	if L.Degree() != 4 {
		t.Errorf("common multiple has degree %d in x, want 4 (the lcm x^2 (x+1)^2)", L.Degree())
	}
}
