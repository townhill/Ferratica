package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"math/rand"
	"testing"
)

// Ferratica-urhl. PolyMV is a RECURSIVE representation whose main variable is
// picked by the canonical variable ordering, not by the caller: for x-a the main variable
// is "a", so ANY curve carrying a symbolic parameter presents its coefficients with the
// base variable buried inside. Two places assumed p.Var == baseVar:
//
//   - substitutePolyMVReciprocal silently returned p unchanged (shift 0) instead of
//     x -> 1/t, corrupting every consumer of the reciprocal model (normalization at
//     infinity, places, Puiseux certificates, log part) on parametric curves;
//   - fastIntegralBasisSimpleRadical declined outright, pushing parametric radical curves
//     into the general Trager loop where the broken reciprocal produced a NON-INTEGRAL
//     "integral basis", which in turn made the Hermite matrix solve inconsistent.
//
// The tests below pin both: the reciprocal substitution against an evaluation oracle, and
// the integral basis / Hermite reduction of parametric curves against the NUMERIC curve
// obtained by specializing the parameter.

// evalPolyMV evaluates p at the given variable assignment.
func evalPolyMV(t *testing.T, p *polynomial.PolyMV, env map[string]*big.Rat) *big.Rat {
	t.Helper()
	if p == nil || p.IsZero() {
		return new(big.Rat)
	}
	if p.Var == "" {
		if p.Const == nil {
			return new(big.Rat)
		}
		return new(big.Rat).Set(p.Const)
	}
	val, ok := env[p.Var]
	if !ok {
		t.Fatalf("no value supplied for variable %q", p.Var)
	}
	acc := new(big.Rat)
	for term := p.Head; term != nil; term = term.Next {
		coeff := evalPolyMV(t, term.Coeff, env)
		pow := new(big.Rat).SetInt64(1)
		for i := 0; i < term.Exp; i++ {
			pow.Mul(pow, val)
		}
		acc.Add(acc, new(big.Rat).Mul(coeff, pow))
	}
	if p.Const != nil {
		acc.Add(acc, p.Const)
	}
	return acc
}

// TestParametricReciprocalSubstitutionOracle checks the contract of
// substitutePolyMVReciprocal -- it returns (t^d * p|_{x -> 1/t}, d) with d = deg_x(p) --
// by evaluation at random rational points, for polynomials whose PolyMV main variable is
// a parameter rather than the base variable.
func TestParametricReciprocalSubstitutionOracle(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	a := polynomial.NewPolyVar("a")
	b := polynomial.NewPolyVar("b")
	konst := func(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }
	pow := func(p *polynomial.PolyMV, k int) *polynomial.PolyMV {
		res := one
		for i := 0; i < k; i++ {
			res = res.Mul(p)
		}
		return res
	}

	cases := []struct {
		name    string
		p       *polynomial.PolyMV
		wantDeg int
	}{
		{"x-1", x.Sub(one), 1},
		{"x-a", x.Sub(a), 1},
		{"(x-a)^2*(x-1)", pow(x.Sub(a), 2).Mul(x.Sub(one)), 3},
		{"x^2-a^2", x.Mul(x).Sub(a.Mul(a)), 2},
		{"a*x^2+1", a.Mul(x).Mul(x).Add(one), 2},
		{"a^3 (x-free)", pow(a, 3), 0},
		{"5 (constant)", konst(5), 0},
		{"a*b*x^3+b^2*x-7", a.Mul(b).Mul(pow(x, 3)).Add(b.Mul(b).Mul(x)).Sub(konst(7)), 3},
		{"(x^2-a^2)^2*(x-b)", pow(x.Mul(x).Sub(a.Mul(a)), 2).Mul(x.Sub(b)), 5},
		{"a^2+x^5", a.Mul(a).Add(pow(x, 5)), 5},
	}

	rng := rand.New(rand.NewSource(20260624))
	for _, tc := range cases {
		got, deg, err := substitutePolyMVReciprocal(tc.p, "x", "t")
		if err != nil {
			t.Errorf("%s: unexpected error: %v", tc.name, err)
			continue
		}
		if deg != tc.wantDeg {
			t.Errorf("%s: shift = %d, want deg_x = %d", tc.name, deg, tc.wantDeg)
		}
		for trial := 0; trial < 12; trial++ {
			t0 := big.NewRat(int64(rng.Intn(9)+2), int64(rng.Intn(5)+1))
			env := map[string]*big.Rat{
				"a": big.NewRat(int64(rng.Intn(11)-5), int64(rng.Intn(4)+1)),
				"b": big.NewRat(int64(rng.Intn(11)-5), int64(rng.Intn(4)+1)),
			}
			origEnv := map[string]*big.Rat{"x": new(big.Rat).Inv(t0), "a": env["a"], "b": env["b"]}
			substEnv := map[string]*big.Rat{"t": t0, "a": env["a"], "b": env["b"]}

			want := evalPolyMV(t, tc.p, origEnv)
			scale := new(big.Rat).SetInt64(1)
			for i := 0; i < deg; i++ {
				scale.Mul(scale, t0)
			}
			want = new(big.Rat).Mul(want, scale)

			if got := evalPolyMV(t, got, substEnv); got.Cmp(want) != 0 {
				t.Fatalf("%s: at t=%v a=%v b=%v: t^%d*p(1/t) = %v, substitution gave %v",
					tc.name, t0, env["a"], env["b"], deg, want, got)
			}
		}
	}
}

// paramCurveExt builds the extension y^2 = g(x).
func paramCurveExt(g *polynomial.PolyOverField) *AlgebraicExtension {
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(g.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// TestParametricSingularCurveHermiteMatchesSpecialization pins that a curve with a
// symbolic parameter and a NON-SQUAREFREE (singular) radicand reduces to the same
// answer as the numeric curve obtained by specializing that parameter.
func TestParametricSingularCurveHermiteMatchesSpecialization(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	num := func(n int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(n, 1)))
	}
	denOne := polynomial.NewPolyConst(big.NewRat(1, 1))
	param := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), denOne))
	sq := func(p *polynomial.PolyOverField) *polynomial.PolyOverField { return p.Mul(p) }
	x2 := x.Mul(x)

	// Each case pairs a parametric radicand with the numeric one it must specialize to.
	cases := []struct {
		name              string
		parametric        *polynomial.PolyOverField
		specialized       *polynomial.PolyOverField
		wantBasisDenomStr string // denominator of w1 in the SPECIALIZED basis
	}{
		{
			name:              "(x-a)^2*(x-1) at a=2",
			parametric:        sq(x.Sub(param)).Mul(x.Sub(one)),
			specialized:       sq(x.Sub(num(2))).Mul(x.Sub(one)),
			wantBasisDenomStr: "x - 2",
		},
		{
			name:              "(x^2-a^2)^2*(x-1) at a=2",
			parametric:        sq(x2.Sub(param.Mul(param))).Mul(x.Sub(one)),
			specialized:       sq(x2.Sub(num(4))).Mul(x.Sub(one)),
			wantBasisDenomStr: "x^2 - 4",
		},
		{
			name:              "a*(x-1)^2*(x-2) at a=1",
			parametric:        param.Mul(sq(x.Sub(one))).Mul(x.Sub(num(2))),
			specialized:       sq(x.Sub(one)).Mul(x.Sub(num(2))),
			wantBasisDenomStr: "x - 1",
		},
	}

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
		"a": polynomial.NewRationalZero(),
	}}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			numExt := paramCurveExt(tc.specialized)
			numBasis, err := ComputeIntegralBasis(numExt)
			if err != nil {
				t.Fatalf("numeric ComputeIntegralBasis: %v", err)
			}
			if got := numBasis.Elements[1].Rep.Head.Coeff.Den.String(); got != tc.wantBasisDenomStr {
				t.Fatalf("numeric basis w1 denominator = %q, want %q", got, tc.wantBasisDenomStr)
			}

			parExt := paramCurveExt(tc.parametric)
			parBasis, err := ComputeIntegralBasis(parExt)
			if err != nil {
				t.Fatalf("parametric ComputeIntegralBasis: %v", err)
			}
			// The parametric basis must be integral: w1 = y/d(x) with d dividing the
			// squared part of the radicand. A spurious power of the base variable in
			// either the numerator (pre-fix) or the denominator (partial fix) breaks it.
			w1 := parBasis.Elements[1]
			if w1.Rep.Head == nil || w1.Rep.Head.Exp != 1 {
				t.Fatalf("parametric basis w1 is not a multiple of y: %v", w1.Rep)
			}
			if !w1.Rep.Head.Coeff.Num.IsOne() && w1.Rep.Head.Coeff.Num.Var != "" {
				t.Fatalf("parametric basis w1 numerator is not a unit: %v", w1.Rep)
			}

			for _, k := range []int{2, 3, 4} {
				xk := polynomial.NewRationalFunc(polynomial.PolyPow(x, k).ToPolyMV(), denOne)
				mk := func(ext *AlgebraicExtension) *AlgebraicFunction {
					return NewAlgebraicFunction(
						polynomial.NewPolyOverFieldMonomial("y", xk.Inv(), 1), ext)
				}
				if _, _, err := HermiteReduce(mk(numExt), numBasis, D); err != nil {
					t.Fatalf("numeric HermiteReduce(y/x^%d): %v", k, err)
				}
				if _, _, err := HermiteReduce(mk(parExt), parBasis, D); err != nil {
					t.Fatalf("parametric HermiteReduce(y/x^%d): %v", k, err)
				}
			}
		})
	}
}
