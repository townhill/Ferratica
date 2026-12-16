package algebraic

import (
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// RUBI batch 22, 4.1.2 row 1/((a+b*sin(e+f*x))^(5/2)*(c+d*sin(e+f*x))^(5/2)): after u = tan((e+f*x)/2) the exact
// core reduces 2*(1+u^2)^4*y/(f*(P*Q)^3) on y^2 = P*Q, P = a*u^2+2*b*u+a, Q = c*u^2+2*d*u+c. The second Hermite
// step used to leave a coordinate of true shape (degree 2)/(degree 4) as (degree 26)/(degree 28) over
// Q(a,b,c,d,f), and cancelling it did not finish in ten minutes. hermiteStepCoordinates forms the coordinates of
// f - g' over the denominator the step guarantees instead.

func hermiteStepSetup(t *testing.T, expr string, params []string) (*AlgebraicFunction, *IntegralBasis, *polynomial.FieldBuilder) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs[0])
	}
	builder := polynomial.NewFieldBuilderWithParams("x", params)
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("field build %q: %v", expr, err)
	}
	top := builder.Field.GetTopExtension()
	if top == nil || top.MinimalPoly == nil {
		t.Fatalf("%q: expected an algebraic extension", expr)
	}
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis %q: %v", expr, err)
	}
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("algebraic conversion %q: %v", expr, err)
	}
	return f, basis, builder
}

func hermiteStepRemainderMeasure(t *testing.T, h *AlgebraicFunction, basis *IntegralBasis, builder *polynomial.FieldBuilder) int {
	t.Helper()
	coords, err := getCoordinates(h, basis, nil)
	if err != nil {
		t.Fatalf("coordinates of the remainder: %v", err)
	}
	den, _, err := prepareHermiteData(coords, "x", builder.Field)
	if err != nil {
		t.Fatalf("remainder data: %v", err)
	}
	sq, err := polynomial.Squarefree(den)
	if err != nil {
		t.Fatalf("squarefree: %v", err)
	}
	return multiplicityMeasureFromSquarefreeFactors(sq)
}

// The five-parameter reduction of the corpus row completes, with a squarefree remainder denominator.
// HermiteReduceWithField itself checks original = v' + h before returning.
func TestHermiteStepCoordinatesFiveParameterQuarticCurve(t *testing.T) {
	const pq = "((a*x^2+2*b*x+a)*(c*x^2+2*d*x+c))"
	expr := "2*(1+x^2)^4*sqrt(" + pq + ")/(f*" + pq + "^3)"
	f, basis, builder := hermiteStepSetup(t, expr, []string{"a", "b", "c", "d", "f"})
	_, h, err := HermiteReduceWithField(f, basis, builder.Field.DerivOp, builder.Field)
	if err != nil {
		t.Fatalf("Hermite reduction: %v", err)
	}
	if m := hermiteStepRemainderMeasure(t, h, basis, builder); m != 0 {
		t.Fatalf("remainder denominator is not squarefree (measure %d)", m)
	}
}

// The direct coordinates and the generic function-field route give the same decomposition, on curves and
// multiplicities where the generic route is fast: a square root with two and three steps, a parametric linear
// factor, a cube root (three basis elements, a non-diagonal Omega), and a numerator with a polynomial part.
func TestHermiteStepCoordinatesAgreeWithGenericStep(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"sqrt(x^3+1)/(x-2)^3", nil},
		{"(x^2+1)*sqrt(x^4+x+1)/((x-1)^4*(x+2)^2)", nil},
		{"(c*x+2)^3*sqrt(a*x^2+b*x)/(a*x+b)^4", []string{"a", "b", "c"}},
		{"(x^3+1)^(1/3)/(x-2)^3", nil},
		{"x*(x^3+a)^(2/3)/(x^2+b)^3", []string{"a", "b"}},
		{"(1+x^2)^4*sqrt((x^2+2*b*x+1)*(x^2+2*d*x+1))/((x^2+2*b*x+1)*(x^2+2*d*x+1))^3", []string{"b", "d"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			f, basis, builder := hermiteStepSetup(t, tc.expr, tc.params)
			vDirect, hDirect, errDirect := HermiteReduceWithField(f, basis, builder.Field.DerivOp, builder.Field)
			vGeneric, hGeneric, errGeneric := func() (*AlgebraicFunction, *AlgebraicFunction, error) {
				hermiteGenericStepOnly = true
				defer func() { hermiteGenericStepOnly = false }()
				return HermiteReduceWithField(f, basis, builder.Field.DerivOp, builder.Field)
			}()
			if (errDirect == nil) != (errGeneric == nil) {
				t.Fatalf("direct err = %v, generic err = %v", errDirect, errGeneric)
			}
			if errDirect != nil {
				t.Fatalf("both routes failed: %v", errDirect)
			}
			minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
			if d := vDirect.Add(vGeneric.Scale(minusOne)); d.Rep != nil && !d.Rep.IsZero() {
				t.Fatalf("rational parts differ by %v", d)
			}
			if d := hDirect.Add(hGeneric.Scale(minusOne)); d.Rep != nil && !d.Rep.IsZero() {
				t.Fatalf("remainders differ by %v", d)
			}
		})
	}
}
