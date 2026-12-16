package polynomial

import (
	"math/big"
	"testing"

	"ferratica/parser"
)

func TestFieldBuilderNumericSqrtUsesAlgebraicConstantField(t *testing.T) {
	builder := NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	parsed, errs := parser.Parse("sqrt(3)+sqrt(1+x^3)")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}

	if _, err := builder.Build(parsed); err != nil {
		t.Fatalf("build failed: %v", err)
	}
	if !builder.Field.HasAlgebraicConstants() {
		t.Fatal("sqrt(3) must be represented in the algebraic constant field")
	}
	if len(builder.Field.Extensions) != 1 {
		t.Fatalf("expected only sqrt(1+x^3) in the function-field tower, got %d extensions", len(builder.Field.Extensions))
	}
	if got := builder.Field.Extensions[0].MinimalPoly.Degree(); got != 2 {
		t.Fatalf("expected quadratic function-field extension, got degree %d", got)
	}
}

// TestNumericSqrtPromotionIsOptInOnly pins the corpus-safety invariant: no integrand gets a
// numeric radical moved into the constant field unless the caller explicitly asks.
//
// Enabling it by default is measurably ruinous. Once such a constant is present, every
// expression carrying it pays a coefficient-field reduction per zero test and per coefficient
// normalization: int(sqrt(2-x^2)) went 0.03s -> 19s and int(1/(cos(x)+sin(x))) went ~1s ->
// non-terminating, and the arctan, hyperexp, carrier, boundary-degree and back-substitution
// families all regressed. Gating on "the expression contains a variable-dependent radical" is
// NOT sufficient narrowing — almost every algebraic integrand has one, sqrt(2-x^2) included.
func TestNumericSqrtPromotionIsOptInOnly(t *testing.T) {
	exprs := []string{
		"sqrt(2)+x",
		"arctan((2*x-sqrt(2))/sqrt(2))",
		"1/(cos(x)+sin(x))",
		"1/(2+sqrt(3))",
		"sqrt(2-x^2)",
		"x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))",
		"sqrt(3)+sqrt(1+x^3)",
		"sqrt(2)/(1+x^3)^(1/3)",
		"sqrt(5)/sqrt(1+x^2)",
	}
	for _, expr := range exprs {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse failed: %v", errs[0])
			}
			builder := NewFieldBuilder("x")
			if _, err := builder.Build(parsed); err != nil {
				t.Fatalf("build failed: %v", err)
			}
			if builder.Field.HasAlgebraicConstants() {
				t.Fatalf("promotion must be opt-in, but %q produced an algebraic constant by default", expr)
			}
		})
	}
}

// TestNumericSqrtPromotionExcludesNegativeRadicands pins the reality-information invariant:
// even with promotion requested, sqrt of a NEGATIVE rational stays out of the constant field.
// It is an imaginary constant and belongs to the imaginary-unit representation; adjoining
// sqrt(-10) with minimal polynomial c^2+10 discards the sign information that real-form
// rendering and parameter-instantiation verification depend on, which let the parametric
// cascade ship a real arctan primitive whose validity depends on an indeterminate sign
// (TestMixedLinearHalfIntegerPowerTermination).
func TestNumericSqrtPromotionExcludesNegativeRadicands(t *testing.T) {
	cases := []struct {
		expr    string
		promote bool
	}{
		{expr: "sqrt(3)+sqrt(1+x^3)", promote: true},
		{expr: "sqrt(5)/sqrt(1+x^2)", promote: true},
		{expr: "sqrt(7/2)*sqrt(1+x^2)", promote: true},
		{expr: "sqrt(-10)/sqrt(1+x^3)", promote: false},
		{expr: "sqrt(-7/2)*sqrt(1+x^2)", promote: false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 {
				t.Fatalf("parse failed: %v", errs[0])
			}
			builder := NewFieldBuilder("x")
			builder.SetPromoteNumericRadicalsToConstantField(true)
			if _, err := builder.Build(parsed); err != nil {
				t.Fatalf("build failed: %v", err)
			}
			if got := builder.Field.HasAlgebraicConstants(); got != tc.promote {
				t.Fatalf("HasAlgebraicConstants() = %v, want %v for %q", got, tc.promote, tc.expr)
			}
		})
	}
}

func TestSquarefreePolynomialOverQuadraticConstantField(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	x3 := PolyPow(x, 3)
	c := NewRationalFunc(NewPolyVar("c"), polyOne)
	a := NewRationalConst(big.NewRat(10, 1)).Add(c.Mul(NewRationalConst(big.NewRat(6, 1))))
	denom := x3.Add(NewPolyOverFieldConst(rationalOne)).
		Mul(x3.Add(NewPolyOverFieldConst(a)))

	factors, err := Squarefree(denom)
	if err != nil {
		t.Fatalf("squarefree failed: %v", err)
	}
	if got := multiplicityMeasureForTest(factors); got != 0 {
		t.Fatalf("squarefree denominator was misclassified as repeated (measure=%d, factors=%v)", got, factors)
	}
}

func TestReduceRationalFuncCanonicalizesQuadraticConstantDenominator(t *testing.T) {
	// A numeric radical is promoted into the constant field only when the tower also carries
	// a genuine algebraic FUNCTION extension, since that is the only setting where a norm
	// over the curve would otherwise annihilate it. Build such an integrand so that sqrt(3)
	// really is an algebraic constant here.
	builder := NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	parsed, errs := parser.Parse("1/((2+sqrt(3))*sqrt(1+x^3))")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	if _, err := builder.BuildNormalized(parsed); err != nil {
		t.Fatalf("build failed: %v", err)
	}
	if !builder.Field.HasAlgebraicConstants() {
		t.Fatal("sqrt(3) must be represented in the algebraic constant field")
	}
	constant := builder.Field.ConstField.AlgebraicConstants[0]
	if constant == nil || constant.MinimalPoly == nil || constant.MinimalPoly.Var == "" {
		t.Fatalf("algebraic constant is missing its minimal polynomial: %#v", constant)
	}
	constVar := constant.MinimalPoly.Var

	// 1/(2+alpha) as an element of K = Q(alpha), alpha = sqrt(3).
	denom := NewPolyConst(big.NewRat(2, 1)).Add(NewPolyVar(constVar))
	rf := NewRationalFunc(polyOne, denom)

	// The power-basis representative is produced by the CANONICAL entry point only. The
	// general ReduceRationalFuncModuloField path must stay cheap: it is called from
	// predicates like CertifyZeroInField, where inverting the denominator modulo the
	// minimal polynomial is pure waste and non-terminating in practice for coefficients
	// that are rational functions of the remaining tower variables.
	if plain, perr := ReduceRationalFuncModuloField(rf, builder.Field); perr != nil {
		t.Fatalf("plain constant-field reduction failed: %v", perr)
	} else if plain == nil || plain.Den == nil || plain.Den.IsOne() {
		t.Fatalf("plain reduction should leave the constant denominator uninverted, got %v", plain)
	}
	reduced, err := CanonicalizeRationalFuncInConstantField(rf, builder.Field)
	if err != nil {
		t.Fatalf("constant-field canonicalization failed: %v", err)
	}
	if reduced == nil || reduced.Den == nil || !reduced.Den.IsOne() {
		t.Fatalf("expected a power-basis polynomial representative, got %v", reduced)
	}
	product := reduced.Mul(NewRationalFunc(denom, polyOne))
	if !IsZeroInField(product.Add(NewRationalConst(big.NewRat(-1, 1))), builder.Field) {
		t.Fatalf("reduced representative is not the inverse of 2+%s: %v", constVar, reduced)
	}
}

func multiplicityMeasureForTest(factors []*PolyOverField) int {
	measure := 0
	for i := 2; i < len(factors); i++ {
		if factors[i] != nil {
			measure += (i - 1) * factors[i].Degree()
		}
	}
	return measure
}
