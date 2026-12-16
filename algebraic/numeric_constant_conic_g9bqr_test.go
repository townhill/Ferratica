package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-g9bqr: an algebraic constant such as c = sqrt(2) has the derivation entry D(c) = 0. The quadratic routes
// read that entry as a tower generator and declined y^2 = x^2+c.

type g9bqrFixture struct {
	field *polynomial.DifferentialField
	D     *polynomial.DiffOperator
	ext   *AlgebraicExtension
	x, c  *polynomial.PolyMV
}

func g9bqrRational(n *polynomial.PolyMV) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(n, polyOneMV())
}

func g9bqrInt(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }

// g9bqrCurve is y^2 = q(x, c) over Q(c), c^2 = 2.
func g9bqrCurve(t *testing.T, q func(x, c *polynomial.PolyMV) *polynomial.PolyMV, qPrimeHalf func(x, c *polynomial.PolyMV) *polynomial.PolyMV) g9bqrFixture {
	t.Helper()
	x, c := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("c1")
	field := polynomial.NewDifferentialField("x")
	if err := field.AddAlgebraicConstant(c.Mul(c).Sub(g9bqrInt(2)), "c1", 0); err != nil {
		t.Fatal(err)
	}
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).Add(polynomial.NewPolyOverFieldConst(g9bqrRational(q(x, c)).Neg()))
	D := field.DerivOp
	D.VarDeriv["y"] = polynomial.NewRationalFunc(qPrimeHalf(x, c), polynomial.NewPolyVar("y"))
	return g9bqrFixture{field: field, D: D, ext: NewAlgebraicExtension(minPoly, "x", "y"), x: x, c: c}
}

func TestAlgebraicConstantIsAConstantOnlyWithItsField(t *testing.T) {
	fx := g9bqrCurve(t, func(x, c *polynomial.PolyMV) *polynomial.PolyMV { return x.Mul(x).Add(c) },
		func(x, _ *polynomial.PolyMV) *polynomial.PolyMV { return x })
	p := fx.x.Mul(fx.c)
	if polyMVContainsNonConstantVar(p, "x", fx.D, fx.field) {
		t.Error("c1 is a constant of the field")
	}
	if !polyMVContainsNonConstantVar(p, "x", fx.D, nil) {
		t.Error("without the field nothing reduces modulo c1^2-2, so c1 must be refused")
	}
	if !polyMVContainsNonConstantVar(fx.x.Mul(polynomial.NewPolyVar("y")), "x", fx.D, fx.field) {
		t.Error("y is not a constant")
	}
	other := polynomial.CreateBaseDiffOperator("x")
	other.VarDeriv["w"] = polynomial.NewRationalZero()
	if !polyMVContainsNonConstantVar(polynomial.NewPolyVar("w"), "x", other, fx.field) {
		t.Error("w has derivative 0 but no known relation")
	}
}

// c1^2-2 is formally nonzero and is 0 in the field: neither a leading coefficient nor a divisor.
func TestHiddenZeroLeadingCoefficientIsRefused(t *testing.T) {
	hidden := func(c *polynomial.PolyMV) *polynomial.PolyMV { return c.Mul(c).Sub(g9bqrInt(2)) }
	fx := g9bqrCurve(t,
		func(x, c *polynomial.PolyMV) *polynomial.PolyMV {
			return hidden(c).Mul(x).Mul(x).Mul(x).Add(x.Mul(x)).Add(g9bqrInt(1))
		},
		func(x, c *polynomial.PolyMV) *polynomial.PolyMV {
			return hidden(c).Mul(x).Mul(x).Mul(g9bqrInt(3)).Add(x.Mul(g9bqrInt(2)))
		})
	if !zeroInConstantField(g9bqrRational(hidden(fx.c)), fx.field) || zeroInConstantField(g9bqrRational(fx.c), fx.field) {
		t.Fatal("c1^2-2 = 0 and c1 != 0")
	}
	if zeroInConstantField(g9bqrRational(hidden(fx.c)), nil) {
		t.Error("without a field the relation is unknown")
	}
	h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", g9bqrRational(fx.x.Mul(fx.x).Mul(fx.x).Mul(fx.x)), 1), fx.ext)
	if _, _, ok := reducePolynomialNumeratorQuadratic(h, fx.ext, fx.D, fx.field); ok {
		t.Error("reduced with a leading coefficient that is 0")
	}
	rf := polynomial.NewRationalFunc(hidden(fx.c).Mul(fx.x).Add(g9bqrInt(1)), polyOneMV())
	if _, _, ok := rationalFuncInfinityLeadingInK(rf, "x", fx.field); ok {
		t.Error("read a degree off a coefficient that is 0")
	}
}

// Exact results on y^2 = q(x), deg q <= 2, over Q(sqrt(2)): elementary and verified in the function field.
func TestNumericConstantGenusZeroResultsAreCertified(t *testing.T) {
	conic := g9bqrCurve(t, func(x, c *polynomial.PolyMV) *polynomial.PolyMV { return x.Mul(x).Add(c) },
		func(x, _ *polynomial.PolyMV) *polynomial.PolyMV { return x })
	line := g9bqrCurve(t, func(x, c *polynomial.PolyMV) *polynomial.PolyMV { return x.Add(c) },
		func(_, _ *polynomial.PolyMV) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(1, 2)) })
	for _, tc := range []struct {
		name string
		fx   g9bqrFixture
		rep  *polynomial.PolyMV // the coefficient of y
	}{
		{"y on the conic", conic, g9bqrInt(1)},
		{"(x^2+c)*y on the conic", conic, conic.x.Mul(conic.x).Add(conic.c)},
		{"x*y on the line", line, line.x},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", g9bqrRational(tc.rep), 1), tc.fx.ext)
			basis, err := ComputeIntegralBasis(tc.fx.ext)
			if err != nil {
				t.Fatal(err)
			}
			res, err := IntegrateWithField(f, basis, tc.fx.D, tc.fx.field)
			if err != nil || res == nil || !res.IsElementary {
				t.Fatalf("not elementary: %v", err)
			}
			if !res.VerifiedExactly {
				t.Error("the result carries no exact certificate")
			}
		})
	}
}

// Hermite reduction of 1/(x*y), y^2 = x^2+c1*x, c1^2 = 2, is D(-c1*y/x) exactly, but only modulo c1^2-2. Without the field
// the check has no such relation and must refuse.
func TestHermiteInvariantUsesTheConstantRelations(t *testing.T) {
	fx := g9bqrCurve(t,
		func(x, c *polynomial.PolyMV) *polynomial.PolyMV { return x.Mul(x).Add(c.Mul(x)) },
		func(x, c *polynomial.PolyMV) *polynomial.PolyMV {
			return x.Add(c.Mul(polynomial.NewPolyConst(big.NewRat(1, 2))))
		})
	basis, err := ComputeIntegralBasis(fx.ext)
	if err != nil {
		t.Fatal(err)
	}
	// 1/(x*y) = y/(x*(x^2+c1*x))
	den := fx.x.Mul(fx.x.Mul(fx.x).Add(fx.c.Mul(fx.x)))
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(polyOneMV(), den), 1), fx.ext)
	g, h, err := HermiteReduceWithField(f, basis, fx.D, fx.field)
	if err != nil {
		t.Fatal(err)
	}
	if !algebraicFunctionIsZero(h) {
		t.Errorf("remainder %v, want 0", h)
	}
	dg, err := g.Deriv(fx.D)
	if err != nil {
		t.Fatal(err)
	}
	diff := dg.Add(f.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !zeroModuloAlgebraicConstants(diff, fx.field) {
		t.Errorf("D(g)-f = %v, want 0 modulo c1^2-2", diff)
	}
	if zeroModuloAlgebraicConstants(diff, nil) {
		t.Error("without the field there is no relation to use")
	}
	if zeroModuloAlgebraicConstants(f, fx.field) {
		t.Error("f is not zero")
	}
}

// The squarefree model has another generator, so it gets the constants and not the extensions.
func TestAlgebraicConstantsOnlyField(t *testing.T) {
	fx := g9bqrCurve(t, func(x, c *polynomial.PolyMV) *polynomial.PolyMV { return x.Mul(x).Add(c) },
		func(x, _ *polynomial.PolyMV) *polynomial.PolyMV { return x })
	fx.field.Extensions = append(fx.field.Extensions, &polynomial.Extension{Type: polynomial.ExtensionAlgebraic, Var: "y", MinimalPoly: fx.ext.MinimalPoly})
	only := algebraicConstantsOnlyField("x", fx.D, fx.field)
	if only == nil || !only.HasAlgebraicConstants() || len(only.Extensions) != 0 || only.DerivOp != fx.D {
		t.Fatalf("got %+v, want the constants and the derivation without extensions", only)
	}
	if got := algebraicConstantsOnlyField("x", fx.D, polynomial.NewDifferentialField("x")); got != nil {
		t.Errorf("got %+v for a field without algebraic constants, want nil", got)
	}
	if got := algebraicConstantsOnlyField("x", fx.D, nil); got != nil {
		t.Errorf("got %+v for a nil field, want nil", got)
	}
}
