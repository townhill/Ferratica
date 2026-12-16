package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-zpoqi: the log part must reject a pole denominator whose coefficients are not
// constants BEFORE it builds the residue resultant. Trager Ch.5 §5.2 (printed p.275,
// Trager/images/Chapter 5/page_274.png) writes f = g(x,y)/D(x) with D a polynomial in x and takes
// the outer resultant with D "viewed as polynomials in X". On
// (a+b*arcsin(c+d*x))^3/(c*e+d*e*x)^(5/2) three such resultants took over 30 s each and the guard on
// R(z) then discarded every one.

func zpoqiVar(name string) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(polynomial.NewPolyVar(name), polynomial.NewPolyConst(big.NewRat(1, 1)))
}

// zpoqiLinear is lead*v + constant as a polynomial in v over the coefficient field.
func zpoqiLinear(v string, lead, constant *polynomial.RationalFunc) *polynomial.PolyOverField {
	return polynomial.NewPolyOverFieldMonomial(v, lead, 1).Add(polynomial.NewPolyOverFieldConst(constant))
}

// zpoqiDerivation has D(x) = 1, D(t) = t (a transcendental base) and D(y1) = 1/(2*y1).
func zpoqiDerivation() *polynomial.DiffOperator {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	return &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x":  polynomial.NewRationalOne(),
		"t":  zpoqiVar("t"),
		"y1": polynomial.NewRationalFunc(one, polynomial.NewPolyConst(big.NewRat(2, 1)).Mul(polynomial.NewPolyVar("y1"))),
	}}
}

func TestPoleDenominatorNonConstantVar(t *testing.T) {
	one := polynomial.NewRationalOne()
	cases := []struct {
		name    string
		denom   *polynomial.PolyOverField
		baseVar string
		poleVar string
		wantVar string // "" = not flagged
	}{
		{"constants only", zpoqiLinear("x", one, one), "x", "x", ""},
		{"parameters are constants", zpoqiLinear("x", zpoqiVar("a"), zpoqiVar("b")), "x", "x", ""},
		{"base variable inside its own coefficient", zpoqiLinear("x", zpoqiVar("x"), one), "x", "x", "x"},
		{"base variable in the constant term", zpoqiLinear("x", one, zpoqiVar("x")), "x", "x", "x"},
		{"lower radical in a coefficient", zpoqiLinear("x", zpoqiVar("y1"), one), "x", "x", "y1"},
		// Over a monomial base the lower field may carry x: K is then the field under t, and
		// D(t) = 2*x*t is an ordinary pole denominator. Only t inside its own coefficients is wrong.
		{"monomial base over x", zpoqiLinear("t", zpoqiVar("x"), one), "t", "t", ""},
		{"monomial base inside its own coefficient", zpoqiLinear("t", zpoqiVar("t"), one), "t", "t", "t"},
		// The denominator of dx = dt/D(t) is a polynomial in the variable of that derivation.
		{"differential pole in another variable", zpoqiLinear("s", zpoqiVar("t"), one), "t", "s", ""},
		{"differential pole inside its own coefficient", zpoqiLinear("s", zpoqiVar("s"), one), "t", "s", "s"},
		// D(t) = 2*x*t while the curve's base is x: the base variable is no constant of K there either.
		{"differential pole over base x", zpoqiLinear("t", zpoqiVar("x"), one), "x", "t", "x"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			v, bad := poleDenominatorNonConstantVar(tc.denom, tc.baseVar, tc.poleVar, zpoqiDerivation(), nil)
			if bad != (tc.wantVar != "") || v != tc.wantVar {
				t.Fatalf("poleDenominatorNonConstantVar = (%q, %v), want (%q, %v)", v, bad, tc.wantVar, tc.wantVar != "")
			}
		})
	}
	if v, bad := poleDenominatorNonConstantVar(nil, "x", "x", zpoqiDerivation(), nil); bad {
		t.Fatalf("a nil denominator was flagged with %q", v)
	}
}

// TestIntegrateLogPart_DeclinesNonConstantPoleDenominatorBeforeTheResultant feeds the log part
// y2/(y1*x - 1) on y2^2 = x + 1 with the lower radical y1 left in the coefficients. The decline must
// name the pole denominator and carry no R(z): that is the proof that it came before the resultant,
// with no wall-clock assertion.
func TestIntegrateLogPart_DeclinesNonConstantPoleDenominatorBeforeTheResultant(t *testing.T) {
	minPoly := polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			polynomial.NewPolyVar("x").Add(polynomial.NewPolyConst(big.NewRat(1, 1))).Neg(),
			polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y2")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	den := polynomial.NewPolyVar("y1").Mul(polynomial.NewPolyVar("x")).Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y2", coeff, 1), ext)

	terms, err := integrateLogPartCore(f, basis, zpoqiDerivation(), nil, nil, nil, false)
	if err == nil {
		t.Fatalf("expected a decline, got %d log terms", len(terms))
	}
	if !errors.Is(err, ErrResidueCoefficientsNotConstant) {
		t.Fatalf("expected ErrResidueCoefficientsNotConstant, got %v", err)
	}
	if errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatalf("a violated precondition must not read as a non-elementary proof: %v", err)
	}
	var typed *ResidueCoefficientsNotConstantError
	if !errors.As(err, &typed) {
		t.Fatalf("expected *ResidueCoefficientsNotConstantError, got %T", err)
	}
	if typed.Var != "y1" || typed.PoleDenominator == "" || typed.Rz != "" {
		t.Fatalf("the decline must come from the pole denominator, before R(z) exists: %+v", typed)
	}
	if !strings.Contains(err.Error(), "pole denominator") {
		t.Fatalf("the message must name the pole denominator: %v", err)
	}
}
