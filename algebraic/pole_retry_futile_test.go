package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// p2ukuCurve is y^n + y - x (the RootOf(y^n+y-x,y) model), or with lc != nil, lc*y^n + y - 1.
func p2ukuCurve(n int, lc *polynomial.RationalFunc) *AlgebraicExtension {
	one := polynomial.NewRationalOne()
	if lc != nil {
		return NewAlgebraicExtension(
			polynomial.NewPolyOverFieldMonomial("y", lc, n).
				Add(polynomial.NewPolyOverFieldMonomial("y", one, 1)).
				Sub(polynomial.NewPolyOverFieldConst(one)),
			"x", "y")
	}
	return NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("y", one, n).
			Add(polynomial.NewPolyOverFieldMonomial("y", one, 1)).
			Sub(polynomial.NewPolyOverFieldConst(poleSupportVar("x"))),
		"x", "y")
}

// p2ukuSqrt2Field is Q(c1)(x) with c1^2 = 2, as the integrand builder makes it for sqrt(2).
func p2ukuSqrt2Field(t *testing.T) *polynomial.DifferentialField {
	t.Helper()
	c := polynomial.NewPolyVar("c1")
	field := polynomial.NewDifferentialField("x")
	if err := field.AddAlgebraicConstant(c.Mul(c).Sub(polynomial.NewPolyConst(big.NewRat(2, 1))), "c1", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	return field
}

// Ferratica-p2uku: the certificate proves a pole of exact order 1 at an unramified finite
// place. disc_y(y^5+y-x) = 3125x^4 + 256 and disc_y(x*y^3+y-1) = -x(27x+4).
//
// want = false means "not proved", not "no such pole". The cases marked conservative do have a
// simple pole at some unramified place, which the test cannot see from the denominators alone;
// a false there only keeps the retry. TestSimplePoleCertificateRefusesDerivatives pins the cases
// where false is forced.
func TestExactSimplePoleAtUnramifiedFinitePlace(t *testing.T) {
	x, a, s := poleSupportVar("x"), poleSupportVar("a"), poleSupportVar("s")
	c1 := poleSupportVar("c1")
	one := polynomial.NewRationalOne()
	quintic, cubic := p2ukuCurve(5, nil), p2ukuCurve(3, nil)
	nonMonic := p2ukuCurve(3, x)
	disc5 := poleSupportInt(3125).Mul(poleSupportPow(x, 4)).Add(poleSupportInt(256))

	plain := polynomial.NewDifferentialField("x")
	withParam := polynomial.NewDifferentialField("x")
	withParam.DerivOp = withParam.DerivOp.Clone()
	withParam.DerivOp.ConstantVars["a"] = true
	sqrt2 := p2ukuSqrt2Field(t)

	cases := []struct {
		name  string
		ext   *AlgebraicExtension
		coeff map[int]*polynomial.RationalFunc // power of y -> coefficient
		field *polynomial.DifferentialField
		want  bool
	}{
		{"y/x", quintic, map[int]*polynomial.RationalFunc{1: one.Div(x)}, plain, true},
		{"y/(x^2+1)", quintic, map[int]*polynomial.RationalFunc{1: one.Div(x.Mul(x).Add(one))}, plain, true},
		{"y on the cubic over x-2", cubic, map[int]*polynomial.RationalFunc{1: one.Div(x.Sub(poleSupportInt(2)))}, plain, true},
		{"a simple pole beside a double one", quintic, map[int]*polynomial.RationalFunc{
			4: one.Div(x.Sub(one).Mul(poleSupportPow(x.Sub(poleSupportInt(2)), 2)))}, plain, true},
		{"the pole in the y^0 coefficient", quintic, map[int]*polynomial.RationalFunc{0: one.Div(x.Sub(one))}, plain, true},
		{"a simple pole in one coefficient, double in another", quintic, map[int]*polynomial.RationalFunc{
			1: one.Div(x.Sub(one)), 2: one.Div(poleSupportPow(x.Sub(one), 2))}, plain, false},
		// Conservative: x = y^5 + y makes the curve the y-line, and at (x, y) = (0, 0) v(y) = 1, so
		// y/x^2 has a simple pole there; the denominator x^2 does not show it.
		{"double pole in x (conservative)", quintic, map[int]*polynomial.RationalFunc{1: one.Div(x.Mul(x))}, plain, false},
		// Conservative: over a root of disc5, Y^5+Y-a has one double root (e = 2) and three simple
		// ones (e = 1), where y/disc5 has a simple pole; the support of disc_y(P) is stripped.
		{"pole on the discriminant (conservative)", quintic, map[int]*polynomial.RationalFunc{1: one.Div(disc5)}, plain, false},
		{"discriminant times a double pole (conservative)", quintic, map[int]*polynomial.RationalFunc{1: one.Div(disc5.Mul(x).Mul(x))}, plain, false},
		{"no finite pole", quintic, map[int]*polynomial.RationalFunc{1: x, 0: one}, plain, false},
		// Conservative: the branch y -> 1 at x = 0 is unramified, but the support of lc_y(P) is stripped.
		{"pole at a root of lc_y(P) (conservative)", nonMonic, map[int]*polynomial.RationalFunc{1: one.Div(x)}, plain, false},
		{"non-monic P, pole off lc and disc", nonMonic, map[int]*polynomial.RationalFunc{1: one.Div(x.Sub(one))}, plain, true},
		{"declared parameter", quintic, map[int]*polynomial.RationalFunc{1: one.Div(x.Sub(a))}, withParam, true},
		{"undeclared symbol is not a constant", quintic, map[int]*polynomial.RationalFunc{1: one.Div(x.Sub(s))}, plain, false},
		{"y/(x-sqrt(2))", quintic, map[int]*polynomial.RationalFunc{1: one.Div(x.Sub(c1))}, sqrt2, true},
		{"y/(x^2-2) over Q(sqrt(2))", quintic, map[int]*polynomial.RationalFunc{1: one.Div(x.Mul(x).Sub(poleSupportInt(2)))}, sqrt2, true},
		{"y/(x-sqrt(2))^2", quintic, map[int]*polynomial.RationalFunc{1: one.Div(poleSupportPow(x.Sub(c1), 2))}, sqrt2, false},
		// (x - c1)(x + c1)(x^2 - 2) is (x^2 - 2)^2 only modulo c1^2 = 2: a double pole.
		{"a square visible only modulo c1^2 = 2", quintic, map[int]*polynomial.RationalFunc{
			1: one.Div(x.Sub(c1).Mul(x.Add(c1)).Mul(x.Mul(x).Sub(poleSupportInt(2))))}, sqrt2, false},
		{"sqrt(2) without its relation is not a constant", quintic, map[int]*polynomial.RationalFunc{1: one.Div(x.Sub(c1))}, plain, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			rep := polynomial.NewPolyOverFieldZero()
			for exp, c := range tc.coeff {
				if exp == 0 {
					rep = rep.Add(polynomial.NewPolyOverFieldConst(c))
				} else {
					rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y", c, exp))
				}
			}
			h := NewAlgebraicFunction(rep, tc.ext)
			if got := hasExactSimplePoleAtUnramifiedFinitePlace(h, tc.field.DerivOp, tc.field); got != tc.want {
				t.Fatalf("hasExactSimplePoleAtUnramifiedFinitePlace(%s) = %v, want %v", rep, got, tc.want)
			}
			if got := polynomialRouteCannotVerify(h, tc.field.DerivOp, tc.field); got != tc.want {
				t.Fatalf("polynomialRouteCannotVerify(%s) = %v, want %v (degree >= 3)", rep, got, tc.want)
			}
		})
	}

	// Degree 2: the quadratic polynomial route returns log terms too, so it is never pruned.
	conic := NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("y", one, 2).Sub(polynomial.NewPolyOverFieldConst(x)), "x", "y")
	h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one.Div(x.Sub(one)), 1), conic)
	if !hasExactSimplePoleAtUnramifiedFinitePlace(h, plain.DerivOp, plain) {
		t.Fatal("y/(x-1) on y^2 = x has a simple pole at the unramified places over x = 1")
	}
	if polynomialRouteCannotVerify(h, plain.DerivOp, plain) {
		t.Fatal("the degree-2 polynomial route must not be pruned")
	}
}

// A derivative D(g) never has a pole of exact order 1 at an unramified finite place (Trager Ch.4
// Lemmas 4.1-4.2), so the certificate must refuse every h = D(g). A true there would skip a retry
// whose polynomial route can return g, and lose an answer. Each h is computed as D(g).
func TestSimplePoleCertificateRefusesDerivatives(t *testing.T) {
	x, c1 := poleSupportVar("x"), poleSupportVar("c1")
	one := polynomial.NewRationalOne()
	quintic := p2ukuCurve(5, nil)
	cube := NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("y", one, 3).Sub(polynomial.NewPolyOverFieldConst(x)), "x", "y")
	plain := polynomial.NewDifferentialField("x")
	sqrt2 := p2ukuSqrt2Field(t)
	monomial := func(ext *AlgebraicExtension, c *polynomial.RationalFunc, n int) *AlgebraicFunction {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", c, n), ext)
	}

	cases := []struct {
		name  string
		g     *AlgebraicFunction
		field *polynomial.DifferentialField
	}{
		// D(y) = 1/(5y^4+1): simple poles, all at ramified places over the roots of disc5.
		{"y on the quintic", monomial(quintic, one, 1), plain},
		// D(3y) = 1/y^2 = y/x: a simple pole over x = 0, which is totally ramified.
		{"3y on y^3 = x", monomial(cube, poleSupportInt(3), 1), plain},
		{"y^2/x on y^3 = x", monomial(cube, one.Div(x), 2), plain},
		// A pole of order k of g at an unramified place gives order k + 1 in D(g).
		{"y/(x-1) on the quintic", monomial(quintic, one.Div(x.Sub(one)), 1), plain},
		{"y^2/(x^2+1) on the quintic", monomial(quintic, one.Div(x.Mul(x).Add(one)), 2), plain},
		{"y/(x-sqrt(2)) over Q(sqrt(2))", monomial(quintic, one.Div(x.Sub(c1)), 1), sqrt2},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			h, err := tc.g.Deriv(tc.field.DerivOp)
			if err != nil || h == nil {
				t.Fatalf("D(%s): %v", tc.g.Rep, err)
			}
			if hasExactSimplePoleAtUnramifiedFinitePlace(h, tc.field.DerivOp, tc.field) {
				t.Fatalf("h = D(%s) = %s was certified to have a simple pole at an unramified finite place", tc.g.Rep, h.Rep)
			}
		})
	}
}

// The retry declines at once with errPoleRetryCannotDiffer, and the router returns the first
// pass's outcome. RootOf(y^5+y-x,y)/(x^2+1) ran the retry's coupled system for more than 120 s
// before the fix.
func TestPoleDiversionRetryDeclinesWhenPolynomialRouteCannotVerify(t *testing.T) {
	x := poleSupportVar("x")
	one := polynomial.NewRationalOne()
	ext := p2ukuCurve(5, nil)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	field := polynomial.NewDifferentialField("x")
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one.Div(x.Mul(x).Add(one)), 1), ext)

	var seed poleRetrySeed
	first, firstErr := integrateWithFieldTracedRouted(f, basis, field.DerivOp, field, nil, &seed)
	if errors.Is(firstErr, errPoleRetryCannotDiffer) {
		t.Fatal("the first pass must never take the retry decline")
	}
	if firstErr == nil && first != nil && first.IsElementary {
		t.Fatal("the first pass answered, so the retry is never reached: the fixture no longer tests it")
	}
	if !poleDiversionCouldApply(f, basis, field) {
		t.Fatal("the router would not run the retry for this integrand: the fixture no longer tests it")
	}
	if !seed.diverted {
		t.Fatal("the first pass did not divert the remainder: the fixture no longer tests the retry")
	}
	if _, err := retryDivertedRemainder(&seed, nil); !errors.Is(err, errPoleRetryCannotDiffer) {
		t.Fatalf("retry pass: err = %v, want errPoleRetryCannotDiffer", err)
	}

	// The whole router returns the first pass's outcome unchanged.
	whole, wholeErr := integrateWithFieldTracedWhole(f, basis, field.DerivOp, field, nil)
	if errors.Is(wholeErr, errPoleRetryCannotDiffer) {
		t.Fatal("the retry's decline leaked out of the router")
	}
	if (firstErr == nil) != (wholeErr == nil) || (firstErr != nil && firstErr.Error() != wholeErr.Error()) {
		t.Fatalf("router error %v, first pass error %v", wholeErr, firstErr)
	}
	if (first == nil) != (whole == nil) || (first != nil && first.IsElementary != whole.IsElementary) {
		t.Fatalf("router result %+v, first pass result %+v", whole, first)
	}
}
