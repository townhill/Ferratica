package algebraic

import (
	"errors"
	"testing"

	"ferratica/polynomial"
)

// Only the curve's base variable can supply the poles of dx = dθ/D(θ). Each case runs many times,
// because the choice used to follow Go's random map order (Ferratica-bl7hl).
func TestDifferentialPoleDenominator(t *testing.T) {
	x, one, two := mrVar("x"), mrRat(1, 1), mrRat(2, 1)
	exp, tan, y := mrVar("t"), mrVar("s"), mrVar("y1")
	dtan := one.Add(tan.Mul(tan))
	dy := one.Add(exp).Div(two.Mul(y)) // y1² = x + t

	for _, tc := range []struct {
		name   string
		base   string
		derivs map[string]*polynomial.RationalFunc
		want   *polynomial.RationalFunc // nil: dx has no pole denominator
		other  string                   // the generator named by the decline
	}{
		{"base x", "x", map[string]*polynomial.RationalFunc{"x": one}, nil, ""},
		{"exponential base", "t", map[string]*polynomial.RationalFunc{"x": one, "t": exp}, exp, ""},
		{"tangent base", "s", map[string]*polynomial.RationalFunc{"x": one, "s": dtan}, dtan, ""},
		{"logarithmic base", "t", map[string]*polynomial.RationalFunc{"x": one, "t": one.Div(x)}, nil, ""},
		// Equal degrees, then a lower generator of higher degree: the base decides both times.
		{"two exponentials", "t", map[string]*polynomial.RationalFunc{"x": one, "t": exp, "u": mrVar("u")}, exp, ""},
		{"exponential base over a tangent", "t", map[string]*polynomial.RationalFunc{"x": one, "t": exp, "s": dtan}, exp, ""},
		{"algebraic base over x", "y1", map[string]*polynomial.RationalFunc{"x": one, "y1": one.Div(two.Mul(y))}, nil, ""},
		{"algebraic base over an exponential", "y1", map[string]*polynomial.RationalFunc{"x": one, "t": exp, "y1": dy}, nil, "t"},
		{"base x beside an exponential", "x", map[string]*polynomial.RationalFunc{"x": one, "t": exp}, nil, "t"},
		{"derivative with a denominator in x", "s", map[string]*polynomial.RationalFunc{"x": one, "s": dtan.Div(x)}, nil, ""},
		{"logarithmic base over a tangent", "t", map[string]*polynomial.RationalFunc{"x": one, "t": one.Div(x), "s": dtan}, nil, "s"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ext := NewAlgebraicExtension(polynomial.NewPolyOverFieldMonomial("y2", one, 2), tc.base, "y2")
			for run := 0; run < 50; run++ {
				got, err := differentialPoleDenominator(ext, &polynomial.DiffOperator{VarDeriv: tc.derivs})
				if tc.other != "" {
					var typed *ResidueCoefficientsNotConstantError
					if !errors.As(err, &typed) || typed.Var != tc.other || typed.BaseVar != tc.base {
						t.Fatalf("run %d: want a decline naming %s, got %v, %v", run, tc.other, got, err)
					}
					if !errors.Is(err, ErrResidueCoefficientsNotConstant) || errors.Is(err, ErrNonElementaryLogPart) {
						t.Fatalf("run %d: the decline must not read as a proof: %v", run, err)
					}
					continue
				}
				if err != nil {
					t.Fatalf("run %d: %v", run, err)
				}
				if tc.want == nil {
					if got != nil {
						t.Fatalf("run %d: got %v, want no pole denominator", run, got)
					}
					continue
				}
				if got == nil || got.Var != tc.base || !got.Sub(mrAsPolynomial(mustMxPoly(t, tc.want, tc.base), tc.base)).IsZero() {
					t.Fatalf("run %d: got %v, want %v", run, got, tc.want)
				}
			}
		})
	}
}

// The poles of dx do not matter when Hermite reduction left no remainder: there are no logarithms,
// and the finished algebraic part must not be lost to a decline.
func TestLogPartOfAZeroRemainderHasNoTerms(t *testing.T) {
	one, two, y1, exp := mrRat(1, 1), mrRat(2, 1), mrVar("y1"), mrVar("t")
	ext := NewAlgebraicExtension(polynomial.NewPolyOverFieldMonomial("y2", one, 2).
		Sub(polynomial.NewPolyOverFieldConst(one.Add(y1))), "y1", "y2")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": one, "t": exp, "y1": one.Add(exp).Div(two.Mul(y1)),
	}}
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	if terms, err := integrateLogPartCore(zero, basis, D, nil, nil, nil, false); err != nil || len(terms) != 0 {
		t.Fatalf("want no terms and no error, got %v, %v", terms, err)
	}
	y := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y2", one, 1), ext)
	if _, err := integrateLogPartCore(y, basis, D, nil, nil, nil, false); !errors.Is(err, ErrResidueCoefficientsNotConstant) {
		t.Fatalf("a nonzero remainder on this curve must decline, got %v", err)
	}
}

func mustMxPoly(t *testing.T, r *polynomial.RationalFunc, v string) mxPoly {
	t.Helper()
	p, err := mxPolyFromRF(r, v)
	if err != nil {
		t.Fatalf("not a polynomial in %s: %v", v, err)
	}
	return p
}
