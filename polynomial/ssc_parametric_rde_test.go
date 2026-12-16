package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"
)

// Tests for the Theorem A.1(b) assembly.
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_20.png (journal p. 985) for the section 7
// call site, _Page_21.png (p. 986) for Theorem A.1.
//
// Every expected value below is computed BY HAND from the differential equation, not read back
// from the pipeline. Several of the Bronstein section 7.1 routines this assembly chains together
// had no production caller before it, so asserting against their own output would prove nothing.

// sscBaseDerivation is d/dx on C(x), the field section 7 lands in for the Gaussian family.
func sscBaseDerivation() (*DiffOperator, string) {
	return &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne}}, "x"
}

func sscX(t *testing.T) *RationalFunc {
	t.Helper()
	return NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
}

func sscXPow(t *testing.T, n int) *RationalFunc {
	t.Helper()
	out := NewRationalOne()
	for i := 0; i < n; i++ {
		out = out.Mul(sscX(t))
	}
	return out.Simplify()
}

// The section 7 equation for the Gaussian family. With theta = exp(-x^2), so u = -x^2 and
// u' = -2x, equating the theta^1 coefficient of (7.4) gives
//
//	B' - 2x B = A - d,
//
// where A is the polynomial coefficient of theta in gamma and d is the undetermined constant
// multiplying the single candidate u'v = theta.
//
// The expected pairs are the classical Gaussian moments, each verified by hand:
//
//	A = 1    B = 0,                          d = 1      int exp(-x^2)        -> (sqrt(pi)/2) erf(x)
//	A = x    B = -1/2,                       d = 0      int x exp(-x^2)      -> fully elementary
//	A = x^2  B = -x/2,                       d = 1/2
//	A = x^3  B = -x^2/2 - 1/2,               d = 0      fully elementary
//	A = x^4  B = -x^3/2 - 3x/4,              d = 3/4
//	A = x^5  B = -x^4/2 - x^2 - 1,           d = 0      fully elementary
//	A = x^6  B = -x^5/2 - 5x^3/4 - 15x/8,    d = 15/8
//
// The odd powers giving d = 0 is the meaningful half: those integrands ARE elementary, so the
// erf term must drop out, and a solver that always produced a nonzero d would silently attach a
// spurious erf to an elementary answer.
func TestParametricRischDEParticularGaussianMoments(t *testing.T) {
	D, fieldVar := sscBaseDerivation()
	f := sscX(t).Mul(NewRationalConst(big.NewRat(-2, 1))).Simplify()
	C := []*RationalFunc{NewRationalOne()}

	cases := []struct {
		power int
		wantD *big.Rat
	}{
		{0, big.NewRat(1, 1)},
		{1, big.NewRat(0, 1)},
		{2, big.NewRat(1, 2)},
		{3, big.NewRat(0, 1)},
		{4, big.NewRat(3, 4)},
		{5, big.NewRat(0, 1)},
		{6, big.NewRat(15, 8)},
	}
	for _, tc := range cases {
		t.Run("x^"+big.NewInt(int64(tc.power)).String(), func(t *testing.T) {
			A := sscXPow(t, tc.power)
			B, d, ok, err := ParametricRischDEParticular(f, A, C, D, fieldVar, nil)
			if err != nil {
				t.Fatalf("ParametricRischDEParticular: %v", err)
			}
			if !ok {
				t.Fatalf("expected a solution for A = x^%d", tc.power)
			}
			if len(d) != 1 {
				t.Fatalf("got %d parameters, want 1", len(d))
			}
			wantD := NewRationalConst(tc.wantD)
			if !d[0].Sub(wantD).Simplify().IsZero() {
				t.Fatalf("d = %s, want %s", d[0].String(), tc.wantD.RatString())
			}
			// The defining identity, checked independently of the solver.
			lhs := D.DerivRationalFunc(B).Add(f.Mul(B)).Simplify()
			rhs := A.Sub(d[0]).Simplify()
			if !lhs.Sub(rhs).Simplify().IsZero() {
				t.Fatalf("B' + f*B = %s but A - d = %s (B = %s)",
					lhs.String(), rhs.String(), B.String())
			}
		})
	}
}

// The same family through the Theorem A.1(b) system form: a basis plus constraints, rather than
// a particular solution. Each basis element must satisfy the equation for its own parameter.
func TestParametricRischDESystemForBasisSolvesEachParameter(t *testing.T) {
	D, fieldVar := sscBaseDerivation()
	f := sscX(t).Mul(NewRationalConst(big.NewRat(-2, 1))).Simplify()

	gList := []*RationalFunc{sscXPow(t, 2), NewRationalConst(big.NewRat(-1, 1))}
	sys, err := ParametricRischDESystemFor(f, gList, D, fieldVar, nil)
	if err != nil {
		t.Fatalf("ParametricRischDESystemFor: %v", err)
	}
	if sys == nil {
		t.Fatal("nil system")
	}
	if sys.NumParameters != 2 {
		t.Fatalf("NumParameters = %d, want 2", sys.NumParameters)
	}
	if len(sys.Basis) == 0 {
		t.Fatal("expected a nonempty solution basis")
	}
	if sys.Constraints == nil {
		t.Fatal("expected a constraint system")
	}
	if got, want := sys.Constraints.Cols, sys.NumParameters+len(sys.Basis); got != want {
		t.Fatalf("constraint matrix has %d columns, want m+r = %d", got, want)
	}

	// h_1 must solve D h + f h = g_1 = x^2 up to the constant that the constraints tie down.
	// Asserting the exact shape here is what pins the assembly: h_1 = -x/2 gives x^2 - 1/2.
	h1 := sys.Basis[0]
	lhs := D.DerivRationalFunc(h1).Add(f.Mul(h1)).Simplify()
	want := sscXPow(t, 2).Sub(NewRationalConst(big.NewRat(1, 2))).Simplify()
	if !lhs.Sub(want).Simplify().IsZero() {
		t.Fatalf("D(h_1) + f*h_1 = %s, want x^2 - 1/2 (h_1 = %s)", lhs.String(), h1.String())
	}
}

// Two undetermined parameters at once: B' - 2x B = x^2 - d_1*1 - d_2*x.
//
// By hand: with B = ax + b, B' + fB = a - 2ax^2 - 2bx. Matching x^2 gives a = -1/2; matching x
// gives -2b = -d_2; matching the constant gives a = -d_1, so d_1 = 1/2. The x term is free, so
// the solver may pick any consistent (b, d_2); the identity is what must hold.
func TestParametricRischDEParticularTwoParameters(t *testing.T) {
	D, fieldVar := sscBaseDerivation()
	f := sscX(t).Mul(NewRationalConst(big.NewRat(-2, 1))).Simplify()
	A := sscXPow(t, 2)
	C := []*RationalFunc{NewRationalOne(), sscX(t)}

	B, d, ok, err := ParametricRischDEParticular(f, A, C, D, fieldVar, nil)
	if err != nil {
		t.Fatalf("ParametricRischDEParticular: %v", err)
	}
	if !ok {
		t.Fatal("expected a solution")
	}
	if len(d) != 2 {
		t.Fatalf("got %d parameters, want 2", len(d))
	}
	for i, v := range d {
		if !v.Simplify().IsConstant() {
			t.Fatalf("d_%d = %s is not a constant", i+1, v.String())
		}
	}
	lhs := D.DerivRationalFunc(B).Add(f.Mul(B)).Simplify()
	rhs := A.Sub(C[0].Mul(d[0])).Sub(C[1].Mul(d[1])).Simplify()
	if !lhs.Sub(rhs).Simplify().IsZero() {
		t.Fatalf("B' + f*B = %s but A - sum d_i C_i = %s", lhs.String(), rhs.String())
	}
}

// Every returned parameter must be a genuine constant of the differential field. A "parameter"
// that came back depending on x would not be a constant of integration and would make the
// section 7 decomposition meaningless.
func TestParametricRischDEParticularParametersAreConstants(t *testing.T) {
	D, fieldVar := sscBaseDerivation()
	f := sscX(t).Mul(NewRationalConst(big.NewRat(-2, 1))).Simplify()
	C := []*RationalFunc{NewRationalOne()}

	for n := 0; n <= 6; n++ {
		B, d, ok, err := ParametricRischDEParticular(f, sscXPow(t, n), C, D, fieldVar, nil)
		if err != nil || !ok {
			continue
		}
		for i, v := range d {
			if !D.DerivRationalFunc(v).Simplify().IsZero() {
				t.Fatalf("x^%d: d_%d = %s has nonzero derivative", n, i+1, v.String())
			}
		}
		if B == nil {
			t.Fatalf("x^%d: solution reported but B is nil", n)
		}
	}
}

// An unreduced shape must surface as *ErrParametricRischDEUnsupported, never as "no solution".
// That distinction is what stops section 7 reporting erf-non-elementary on a case it never
// decided.
func TestParametricRischDEUnsupportedIsNotANegative(t *testing.T) {
	e := &ErrParametricRischDEUnsupported{Stage: "degree bound", Detail: "test"}
	var target *ErrParametricRischDEUnsupported
	if !errors.As(error(e), &target) {
		t.Fatal("ErrParametricRischDEUnsupported must be matchable with errors.As")
	}
	if got := e.Error(); got == "" {
		t.Fatal("the error must describe itself")
	}
	// It must say plainly that it is not a negative result, since that is its whole purpose.
	if !strings.Contains(e.Error(), "not a proof that no solution exists") {
		t.Fatalf("the message must disclaim a negative result, got %q", e.Error())
	}
}

func TestParametricRischDEArgumentErrors(t *testing.T) {
	D, fieldVar := sscBaseDerivation()
	if _, err := ParametricRischDESystemFor(rationalZero, nil, D, fieldVar, nil); err == nil {
		t.Fatal("expected an error when no right-hand side terms are given")
	}
	if _, err := ParametricRischDESystemFor(rationalZero, []*RationalFunc{NewRationalOne()}, nil, fieldVar, nil); err == nil {
		t.Fatal("expected an error for a nil derivation")
	}
	if _, err := ParametricRischDESystemFor(rationalZero, []*RationalFunc{NewRationalOne()}, D, "", nil); err == nil {
		t.Fatal("expected an error for an empty field variable")
	}
}

func TestPolyOverFieldConstantHelpers(t *testing.T) {
	c, ok := polyOverFieldAsConstant(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1))))
	if !ok {
		t.Fatal("a degree-zero polynomial must be recognised as a constant")
	}
	if !c.Sub(NewRationalConst(big.NewRat(3, 1))).Simplify().IsZero() {
		t.Fatalf("constant = %s, want 3", c.String())
	}
	if _, ok := polyOverFieldAsConstant(NewPolyOverFieldMonomial("x", rationalOne, 1)); ok {
		t.Fatal("a degree-one polynomial must not be reported as a constant")
	}

	// Dividing coefficient-wise must be exact.
	p := NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(6, 1)), 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1))))
	q, err := dividePolyOverFieldByRF(p, NewRationalConst(big.NewRat(2, 1)), "x")
	if err != nil {
		t.Fatalf("dividePolyOverFieldByRF: %v", err)
	}
	want := NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(3, 1)), 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if !q.Sub(want).IsZero() {
		t.Fatalf("(6x^2 + 4)/2 = %s, want 3x^2 + 2", q.String())
	}
	if _, err := dividePolyOverFieldByRF(p, rationalZero, "x"); err == nil {
		t.Fatal("expected an error dividing by zero")
	}
}
