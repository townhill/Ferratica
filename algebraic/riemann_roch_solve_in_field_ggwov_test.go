package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-ggwov: the Riemann-Roch solve finds constants c_i of the constant field K with
// sum c_i v_i = t (Trager Ch.4 p.266: the computation is over K). It used polynomial.SolveLinearSystem
// and a syntactic residual check, so when K has algebraic constants it chose pivots that are zero in
// K, returning a "solution" that divides by zero in K (c0 = 1/(a^2-2) for (a^2-2) c0 + c1 = 1 over
// Q(sqrt 2), which its syntactic check accepted), and it missed solutions that exist only modulo
// the minimal polynomial. With the field, elimination and check are done in K, and every
// coefficient must have a denominator CERTIFIED nonzero in K.

type ggwovConstant struct {
	name    string
	minPoly *polynomial.PolyOverField // over Q, in name
	zeroInK *polynomial.PolyMV        // the minimal polynomial as a PolyMV: zero in K, not syntactically
	tower   bool                      // registered as a tower generator with D = 0, not as a constant
}

// ggwovConstants: sqrt 2 and the imaginary unit, each registered both ways a constant reaches the
// field: AddAlgebraicConstant (the field builder's constants) and AddAlgebraicExtension of a
// minimal polynomial with constant coefficients (a tower generator whose derivative is zero).
func ggwovConstants() []ggwovConstant {
	q := func(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }
	mk := func(name string, c0 int64, tower bool) ggwovConstant {
		v := polynomial.NewPolyVar(name)
		return ggwovConstant{
			name: name,
			minPoly: polynomial.NewPolyOverFieldMonomial(name, polynomial.NewRationalOne(), 2).
				Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c0, 1)))),
			zeroInK: v.Mul(v).Add(q(c0)),
			tower:   tower,
		}
	}
	return []ggwovConstant{mk("a", -2, false), mk("i", 1, false), mk("a", -2, true), mk("i", 1, true)}
}

func (k ggwovConstant) label() string {
	if k.tower {
		return k.name + "(tower)"
	}
	return k.name + "(constant)"
}

// ggwovSetup: K = Q(alpha) with alpha a root of k.minPoly, and the curve y^2 = x^3 + x over K(x).
func ggwovSetup(t *testing.T, k ggwovConstant) (*polynomial.DifferentialField, *AlgebraicExtension) {
	t.Helper()
	field := polynomial.NewDifferentialField("x")
	var err error
	if k.tower {
		err = field.AddAlgebraicExtension(k.minPoly, k.name)
	} else {
		err = field.AddAlgebraicConstant(k.zeroInK, k.name, 0)
	}
	if err != nil {
		t.Fatalf("registering %s: %v", k.label(), err)
	}
	x := polynomial.NewPolyOverFieldVar("x")
	cubic := polynomial.NewRationalFunc(x.Mul(x).Mul(x).Add(x).ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(cubic))
	return field, NewAlgebraicExtension(minPoly, "x", "y")
}

// ggwovCheckSolution: every coefficient is a well-defined constant of K (denominator certified
// nonzero) and sum c_i v_i - target is zero in K at every power of y.
func ggwovCheckSolution(t *testing.T, field *polynomial.DifferentialField, vecs []*AlgebraicFunction, target *AlgebraicFunction, sol []*polynomial.RationalFunc) {
	t.Helper()
	if len(sol) != len(vecs) {
		t.Fatalf("%d coefficients for %d vectors", len(sol), len(vecs))
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	for i, c := range sol {
		if c == nil {
			t.Fatalf("c%d is nil", i)
		}
		if st := polynomial.CertifyZeroInField(polynomial.NewRationalFunc(c.Den, one), field).Status; st != polynomial.ZeroInFieldNonZero {
			t.Fatalf("c%d = %v: denominator is %v in K, want certified nonzero", i, c, st)
		}
	}
	exps := constantCombinationExps(vecs, target)
	for _, exp := range exps {
		sum := polynomial.NewRationalZero()
		for i, v := range vecs {
			sum = sum.Add(sol[i].Mul(constantCombinationCoeff(v, exp)))
		}
		if res := sum.Sub(coeffAtPolyOverField(target.Rep, exp)); !polynomial.IsZeroInField(res, field) {
			t.Fatalf("y^%d: residual %v is not zero in K (c = %v)", exp, res, sol)
		}
	}
}

// TestSolveLinearCombinationInFieldSkipsPivotsZeroInKGgwov: (alpha^2 + c0) c0 + c1 = 1 at y^0 and at
// y^1. The column of the first unknown is zero in K, so the only solutions have c1 = 1.
func TestSolveLinearCombinationInFieldSkipsPivotsZeroInKGgwov(t *testing.T) {
	for _, k := range ggwovConstants() {
		field, ext := ggwovSetup(t, k)
		one := polynomial.NewPolyConst(big.NewRat(1, 1))
		x := polynomial.NewPolyVar("x")
		for _, power := range []int{0, 1} {
			at := func(n *polynomial.PolyMV) *AlgebraicFunction {
				return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(n, one), power), ext)
			}
			for _, tc := range []struct {
				name   string
				vecs   []*AlgebraicFunction
				target *AlgebraicFunction
			}{
				{"constant column", []*AlgebraicFunction{at(k.zeroInK), at(one)}, at(one)},
				{"x column", []*AlgebraicFunction{at(k.zeroInK.Mul(x)), at(x)}, at(x)},
				{"column zero in K first, then a coupled one", []*AlgebraicFunction{at(k.zeroInK), at(one.Add(x)), at(x)}, at(one)},
			} {
				t.Run(k.label()+"/"+tc.name, func(t *testing.T) {
					sol, ok := solveLinearCombinationInField(tc.vecs, tc.target, ext, field.DerivOp, field)
					if !ok {
						t.Fatalf("y^%d: no solution in K", power)
					}
					ggwovCheckSolution(t, field, tc.vecs, tc.target, sol)
				})
			}
		}
	}
}

// TestSolveLinearCombinationInFieldFindsSolutionsOnlyZeroInKGgwov: the vector equals the target only
// modulo the minimal polynomial (x + (alpha^2 + c0) x^2 = x in K). Syntactically the x^2 row reads
// (alpha^2 + c0) c0 = 0, which with c0 = 1 from the x row is inconsistent; in K it is 0 = 0.
func TestSolveLinearCombinationInFieldFindsSolutionsOnlyZeroInKGgwov(t *testing.T) {
	for _, k := range ggwovConstants() {
		field, ext := ggwovSetup(t, k)
		one := polynomial.NewPolyConst(big.NewRat(1, 1))
		x := polynomial.NewPolyVar("x")
		for _, power := range []int{0, 1} {
			at := func(n *polynomial.PolyMV) *AlgebraicFunction {
				return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(n, one), power), ext)
			}
			for _, tc := range []struct {
				name   string
				vecs   []*AlgebraicFunction
				target *AlgebraicFunction
			}{
				{"vector unreduced", []*AlgebraicFunction{at(x.Add(k.zeroInK.Mul(x).Mul(x)))}, at(x)},
				{"target unreduced", []*AlgebraicFunction{at(x)}, at(x.Add(k.zeroInK.Mul(x).Mul(x)))},
				{"two vectors, target unreduced", []*AlgebraicFunction{at(x), at(one)}, at(x.Mul(polynomial.NewPolyConst(big.NewRat(3, 1))).Add(k.zeroInK).Add(one))},
			} {
				t.Run(k.label()+"/"+tc.name, func(t *testing.T) {
					sol, ok := solveLinearCombinationInField(tc.vecs, tc.target, ext, field.DerivOp, field)
					if !ok {
						t.Fatalf("y^%d: no solution in K", power)
					}
					ggwovCheckSolution(t, field, tc.vecs, tc.target, sol)
				})
			}
		}
	}
}

// TestSolveLinearCombinationInFieldUnsolvableInKGgwov: a target outside the span in K still has no
// solution; the field never manufactures one.
func TestSolveLinearCombinationInFieldUnsolvableInKGgwov(t *testing.T) {
	for _, k := range ggwovConstants() {
		field, ext := ggwovSetup(t, k)
		one := polynomial.NewPolyConst(big.NewRat(1, 1))
		x := polynomial.NewPolyVar("x")
		c := func(n *polynomial.PolyMV) *AlgebraicFunction {
			return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(n, one)), ext)
		}
		// The only vector is zero in K; the target x is not.
		if sol, ok := solveLinearCombinationInField([]*AlgebraicFunction{c(k.zeroInK.Mul(x))}, c(x), ext, field.DerivOp, field); ok {
			t.Fatalf("%s: solved x = c0*(%v)*x with c = %v; the vector is zero in K", k.label(), k.zeroInK, sol)
		}
	}
}

// TestSolveLinearCombinationInFieldWithoutRelationsMatchesGgwov: with no algebraic constant (a nil
// field, or a field of parameters only) the solve is the field-blind one, coefficient for
// coefficient, on the systems of the zero-block tests (Ferratica-wvm8j).
func TestSolveLinearCombinationInFieldWithoutRelationsMatchesGgwov(t *testing.T) {
	fx := newWvm8jFixture()
	paramsOnly := polynomial.NewDifferentialField("x")
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	targets := []*AlgebraicFunction{
		fx.combination(nil, nil, r(3, 1), r(-2, 7)),
		fx.combination(r(5, 1), r(-1, 2), r(1, 1)),
		fx.combination(nil, r(-1, 1), nil, nil, r(1, 1)),
	}
	for ti, target := range targets {
		want, wantOK := solveLinearCombination(fx.vecs, target, fx.ext, fx.D)
		for _, field := range []*polynomial.DifferentialField{nil, paramsOnly} {
			got, ok := solveLinearCombinationInField(fx.vecs, target, fx.ext, fx.D, field)
			if ok != wantOK || len(got) != len(want) {
				t.Fatalf("target %d, field %v: ok %v (%d coefficients), want %v (%d)", ti, field != nil, ok, len(got), wantOK, len(want))
			}
			for i := range got {
				if !got[i].Sub(want[i]).IsZero() {
					t.Fatalf("target %d, field %v: c%d = %v, want %v", ti, field != nil, i, got[i], want[i])
				}
			}
		}
	}
}

// TestIntegrateViaRiemannRochInFieldGgwov: the field reaches the solve from the public entry point.
// f = (1 + (alpha^2 + c0) x) * d(x*y)/dx is d(x*y)/dx in K but not syntactically, and x*d(x*y)/dx
// is not a derivative in the span (its integral is elliptic), so only the solve over K finds x*y.
func TestIntegrateViaRiemannRochInFieldGgwov(t *testing.T) {
	for _, k := range ggwovConstants() {
		t.Run(k.label(), func(t *testing.T) {
			field, ext := ggwovSetup(t, k)
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			one := polynomial.NewPolyConst(big.NewRat(1, 1))
			x := polynomial.NewPolyVar("x")
			xy := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(x, one), 1), ext)
			dxy, err := xy.Deriv(field.DerivOp)
			if err != nil {
				t.Fatalf("d(x*y)/dx: %v", err)
			}
			unreduced := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(one.Add(k.zeroInK.Mul(x)), one)), ext)
			f := dxy.Mul(unreduced)

			anti, err := IntegrateViaRiemannRochInField(f, basis, field.DerivOp, field)
			if err != nil || anti == nil {
				t.Fatalf("no antiderivative over K (err %v)", err)
			}
			d, err := anti.Deriv(field.DerivOp)
			if err != nil {
				t.Fatalf("derivative of %v: %v", anti.Rep, err)
			}
			diff := d.Rep.Sub(f.Rep)
			for _, exp := range []int{0, 1} {
				if res := coeffAtPolyOverField(diff, exp); !polynomial.IsZeroInField(res, field) {
					t.Fatalf("antiderivative %v: derivative differs from f at y^%d by %v in K", anti.Rep, exp, res)
				}
			}
			t.Logf("antiderivative over K: %v", anti.Rep)
			if blind, _ := IntegrateViaRiemannRoch(f, basis, field.DerivOp); blind == nil {
				t.Logf("field-blind solve: no antiderivative (as before Ferratica-ggwov)")
			}
		})
	}
}
