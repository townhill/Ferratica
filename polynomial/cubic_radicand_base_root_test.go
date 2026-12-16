package polynomial

import (
	"testing"
)

// Ferratica-c557: f^(p/3) with f a cubic over Q is built on the BASE-root generator
// w = f^(1/3) (w^3 = f, f^(p/3) = w^p) rather than on y^3 = f^p. The fields are the same
// (gcd(p, 3) = 1 gives w = y^u f^v), but y^3 = f^2 has a degree-6 radicand with no Weierstrass model,
// which the genus-1 residue-lattice construction needs. Same reasoning as the linear radicand
// (Ferratica-i8ck); see radicandIsRationalCubicCurve for the scope.

// radicandDegreeOfSingleExtension builds expr and returns the x-degree of the radicand M of the one
// extension y^q = M(x) it adjoins, or -1 when the expression does not adjoin exactly one extension.
func radicandDegreeOfSingleExtension(t *testing.T, expr string, params []string) (int, *FieldBuilder, *RationalFunc) {
	t.Helper()
	builder := NewFieldBuilderWithParams("x", params)
	got, err := builder.BuildNormalized(parseBuilderCacheExpr(t, expr))
	if err != nil {
		t.Fatalf("build(%s): %v", expr, err)
	}
	if len(builder.Field.Extensions) != 1 {
		return -1, builder, got
	}
	ext := builder.Field.Extensions[0]
	if ext.MinimalPoly == nil || ext.MinimalPoly.Const == nil {
		t.Fatalf("build(%s): extension without a constant term", expr)
	}
	radicand := ext.MinimalPoly.Const.Neg()
	poly := PolyMVToPolyOverField(radicand.Num, "x")
	if poly == nil {
		t.Fatalf("build(%s): radicand %s is not a polynomial in x", expr, radicand.String())
	}
	return poly.Degree(), builder, got
}

func TestFieldBuilder_CubicRadicandPowerUsesTheBaseRoot(t *testing.T) {
	cases := []struct {
		expr string
		want int // x-degree of the radicand of the adjoined extension
	}{
		{"(1+x^3)^(2/3)", 3},
		{"(1-x^3)^(-2/3)", 3},
		{"(8+x^3)^(-2/3)", 3},
		{"(1+2*x^3)^(2/3)", 3},       // a non-monic leading coefficient
		{"(1+x+x^2+x^3)^(2/3)", 3},   // any cubic over Q, not only a binomial
		{"(8+x^3)^(5/3)", 3},         // improper: f * f^(2/3)
		{"(1+x^3)^(1/3)", 3},         // already the base root
		{"1/(1+x^3)^(2/3)", 3},       // the reciprocal, through the negative-exponent branch
		{"x*(1+x^3)^(2/3)/(2+x)", 3}, // inside a larger expression
		{"(1+x^3)^(4/3)/(1+2*x^3)", 3} /* improper with r = 1: unchanged */}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, _, _ := radicandDegreeOfSingleExtension(t, tc.expr, nil)
			if got != tc.want {
				t.Fatalf("%s: radicand of the adjoined extension has degree %d, want %d", tc.expr, got, tc.want)
			}
		})
	}
}

// The canonicalisation is scoped: parameters, other radicand degrees and other roots keep their
// historic presentation (y^q = f^p), which the rest of the corpus is calibrated on.
func TestFieldBuilder_CubicRadicandBaseRootIsScoped(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
		want   int
	}{
		{"(a+b*x^3)^(2/3)", []string{"a", "b"}, 6}, // parametric coefficients
		{"(1+x^2)^(2/3)", nil, 4},                  // a quadratic radicand
		{"(1+x^4)^(2/3)", nil, 8},                  // a quartic radicand
		{"(1+x^3)^(3/4)", nil, 9},                  // another root index: y^4 = f^3
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, _, _ := radicandDegreeOfSingleExtension(t, tc.expr, tc.params)
			if got != tc.want {
				t.Fatalf("%s: radicand degree %d, want the historic %d", tc.expr, got, tc.want)
			}
		})
	}
}

// The change of generator must not change the function: the built element must have the logarithmic
// derivative of f^(2/3), D(g)/g = (2/3) f'/f.
func TestFieldBuilder_CubicRadicandBaseRootPreservesTheFunction(t *testing.T) {
	_, builder, got := radicandDegreeOfSingleExtension(t, "(1+x^3)^(2/3)", nil)
	deriv := builder.Field.DerivOp.DerivRationalFunc(got).Simplify()
	ratio := deriv.Div(got).Simplify()
	want, err := NewFieldBuilder("x").BuildNormalized(parseBuilderCacheExpr(t, "2*x^2/(1+x^3)"))
	if err != nil {
		t.Fatal(err)
	}
	if !IsZeroInField(ratio.Sub(want).Simplify(), builder.Field) {
		t.Fatalf("D(g)/g = %s, want 2*x^2/(1+x^3)", ratio.String())
	}
}
