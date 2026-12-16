package algebraic

// Genus-0 parameterization of a LINEAR radical y^n = a*x + b, n >= 3 (Ferratica-ms5r2).
//
// tryRationalParameterization had this chart for n = 2 only, so (a+b*x)^(4/3)/(x^2*(c+d*x)) went
// to the residue machinery over Q(a, b, c, d) and did not return. The tests below check the chart
// itself EXACTLY (it is a pair of mutually inverse field maps), the pullback's result against the
// integrand in the function field (verifyIntegrationResultExactly, the log-part soundness gate),
// the boundary of the family (anything that is not a linear radical keeps its old route), and the
// freshness of the parameter name.

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// linearRadicalFixture builds the integrand's own field with the production FieldBuilder and
// returns the integrand as an element of K(x)[y]/(minimal polynomial), with the derivation.
func linearRadicalFixture(t *testing.T, integrand string) (*AlgebraicFunction, *AlgebraicExtension, *polynomial.DifferentialField) {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("%s: parse error: %v", integrand, errs)
	}
	builder := polynomial.NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil || rf == nil {
		t.Fatalf("%s: BuildNormalized: %v", integrand, err)
	}
	if len(builder.Field.Extensions) != 1 {
		t.Fatalf("%s: expected one algebraic extension, got %d", integrand, len(builder.Field.Extensions))
	}
	polyExt := builder.Field.Extensions[0]
	ext := NewAlgebraicExtension(polyExt.MinimalPoly, builder.Field.BaseVar, polyExt.Var)
	f, ok := rationalToAlgebraic(rf, ext)
	if !ok || f == nil {
		t.Fatalf("%s: integrand is not an element of the radical field", integrand)
	}
	return f, ext, builder.Field
}

// assertLinearRadicalChartIsBirational checks, exactly, that (x(t), y(t)) lies on the curve, that
// dx/dt is the derivative of x(t), and that the back substitution inverts the chart.
func assertLinearRadicalChartIsBirational(t *testing.T, name string, ext *AlgebraicExtension, p *rationalParameterization) {
	t.Helper()
	n := ext.MinimalPoly.Degree()
	radicand := ext.MinimalPoly.Const.Neg()
	onCurve, err := substituteRationalWithMap(radicand, map[string]*polynomial.RationalFunc{ext.BaseVar: p.xOfT})
	if err != nil || onCurve == nil {
		t.Fatalf("%s: substituting x(t) into the radicand: %v", name, err)
	}
	if !powRationalFuncLocal(p.yOfT, n).Sub(onCurve).Simplify().IsZero() {
		t.Fatalf("%s: (x(t), y(t)) is not on y^%d = %v: x(t) = %v, y(t) = %v", name, n, radicand, p.xOfT, p.yOfT)
	}
	if !differentiateRationalInT(p.xOfT, p.paramVar).Sub(p.dxdt).Simplify().IsZero() {
		t.Fatalf("%s: dx/dt = %v is not the derivative of x(t) = %v", name, p.dxdt, p.xOfT)
	}
	back, err := substituteRationalWithMap(p.backSub, map[string]*polynomial.RationalFunc{
		ext.BaseVar: p.xOfT,
		ext.ExtVar:  p.yOfT,
	})
	if err != nil || back == nil {
		t.Fatalf("%s: substituting the chart into the back substitution: %v", name, err)
	}
	tRat := polynomial.NewRationalFunc(polynomial.NewPolyVar(p.paramVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	if !back.Sub(tRat).Simplify().IsZero() {
		t.Fatalf("%s: back substitution %v does not invert the chart", name, p.backSub)
	}
}

func TestLinearRadicalParameterizationIsBirational(t *testing.T) {
	for _, integrand := range []string{
		"(a+b*x)^(1/3)",         // the reported family: both coefficients symbolic
		"(a+b*x)^(4/3)",         // the builder keeps y^3 = a+b*x and writes the power as (a+b*x)*y
		"(2-3*x)^(1/5)",         // numeric coefficients, another root index
		"(a*c+b*x/d)^(1/4)",     // a parametric DENOMINATOR in the radicand
		"(x/7)^(1/3)",           // no constant term
		"(a^3-b^3*x)^(2/3)/x^2", // the i8ck presentation: w^3 = a^3-b^3*x, power w^2
	} {
		t.Run(integrand, func(t *testing.T) {
			_, ext, field := linearRadicalFixture(t, integrand)
			p, ok := tryRationalParameterization(ext, field.DerivOp)
			if !ok || p == nil {
				t.Fatalf("y^%d = %v was not parameterized", ext.MinimalPoly.Degree(), ext.MinimalPoly.Const.Neg())
			}
			if !p.linearRadical || p.superelliptic || len(p.extraSubs) != 0 {
				t.Fatalf("expected the linear-radical chart, got %+v", p)
			}
			assertLinearRadicalChartIsBirational(t, integrand, ext, p)
		})
	}
}

// The chart exists only for a LINEAR radicand. A radical of higher degree has positive genus in
// general (y^3 = a+b*x^2 is an elliptic curve) and must keep reaching Trager's residue criterion;
// a square root keeps its own, older chart.
func TestLinearRadicalParameterizationBoundary(t *testing.T) {
	for _, integrand := range []string{
		"(a+b*x^2)^(1/3)",
		"(1+x^3)^(1/3)",
		"(a+b*x+x^2)^(1/4)",
	} {
		t.Run(integrand, func(t *testing.T) {
			_, ext, field := linearRadicalFixture(t, integrand)
			if p, ok := parameterizeLinearRadicalGenusZero(ext, field.DerivOp); ok {
				t.Fatalf("a radicand of degree > 1 was given the linear chart: %+v", p)
			}
		})
	}
	t.Run("square root keeps its own chart", func(t *testing.T) {
		_, ext, field := linearRadicalFixture(t, "sqrt(a+b*x)")
		if p, ok := parameterizeLinearRadicalGenusZero(ext, field.DerivOp); ok {
			t.Fatalf("n = 2 was given the n >= 3 chart: %+v", p)
		}
		p, ok := tryRationalParameterization(ext, field.DerivOp)
		if !ok || p.linearRadical {
			t.Fatalf("y^2 = a+b*x must keep the existing linear chart, got ok=%v %+v", ok, p)
		}
	})
	// A coefficient that is not a CONSTANT of K is not a coefficient of a linear radicand over
	// K(x): with D(y1) != 0 the curve y^3 = x + y1 is not y^3 = a*x + b over the constants.
	t.Run("non-constant coefficient", func(t *testing.T) {
		xVar := polynomial.NewPolyOverFieldVar("x")
		radicand := xVar.ToPolyMV().Add(polynomial.NewPolyVar("y1"))
		minConst := polynomial.NewRationalFunc(radicand.Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 3).
			Add(polynomial.NewPolyOverFieldConst(minConst))
		ext := NewAlgebraicExtension(minPoly, "x", "y2")
		D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
			"x": polynomial.NewRationalOne(),
			"y1": polynomial.NewRationalFunc(
				polynomial.NewPolyConst(big.NewRat(1, 1)),
				polynomial.NewPolyConst(big.NewRat(2, 1)).Mul(polynomial.NewPolyVar("y1")),
			),
		}}
		if p, ok := parameterizeLinearRadicalGenusZero(ext, D); ok {
			t.Fatalf("a radicand with the non-constant coefficient y1 was parameterized: %+v", p)
		}
	})
}

// The pullback's result must differentiate back to the integrand EXACTLY in the function field.
// These members have one or two parameters, where the exact gate is cheap; the four-parameter
// members are checked on their printed form in parametric_linear_radical_regression_test.go.
func TestLinearRadicalPullbackVerifiesExactly(t *testing.T) {
	for _, integrand := range []string{
		"1/(x*(a+b*x)^(1/3))",
		"(a+b*x)^(4/3)/x^2",
		"(a+b*x)^(2/3)/x^3",
		"x*(a+b*x)^(1/3)",
		"(a+b*x)^(1/4)/x",
		"1/(x^2*(a+b*x)^(3/5))",
		"(1+2*x)^(4/3)/(x^2*(3+5*x))",
		"(2-3*x)^(1/3)/(x*(1+x)^2)",
	} {
		t.Run(integrand, func(t *testing.T) {
			f, ext, field := linearRadicalFixture(t, integrand)
			D := field.DerivOp
			p, ok := tryRationalParameterization(ext, D, f)
			if !ok || !p.linearRadical {
				t.Fatalf("no linear-radical chart")
			}
			res, err := integrateViaRationalParameterization(f, p, D)
			if err != nil || res == nil || !res.IsElementary {
				t.Fatalf("pullback failed: res=%v err=%v", res, err)
			}
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			if !verifyIntegrationResultExactly(f, res, basis, D, field) {
				t.Fatalf("the pulled-back primitive does not differentiate to the integrand")
			}
			// Negative control: the same gate must refuse a different integrand.
			if verifyIntegrationResultExactly(f.Scale(polynomial.NewRationalConst(big.NewRat(2, 1))), res, basis, D, field) {
				t.Fatalf("the exact gate accepted the result against 2*f")
			}
		})
	}
}

// The parameter of the chart must be a NEW transcendental. A symbolic parameter that is itself
// called t used to be identified with it: 1/(x*(t+b*x)^(1/3)) was pulled back with
// x(t) = (t^3 - t)/b and a different function was integrated.
func TestLinearRadicalParameterNameIsFresh(t *testing.T) {
	t.Run("t in the radicand", func(t *testing.T) {
		f, ext, field := linearRadicalFixture(t, "1/(x*(t+b*x)^(1/3))")
		p, ok := tryRationalParameterization(ext, field.DerivOp, f)
		if !ok || !p.linearRadical {
			t.Fatalf("no linear-radical chart")
		}
		if p.paramVar == "t" {
			t.Fatalf("the chart reuses the constant t as its parameter")
		}
		assertLinearRadicalChartIsBirational(t, "t in the radicand", ext, p)
		res, err := integrateViaRationalParameterization(f, p, field.DerivOp)
		if err != nil || res == nil || !res.IsElementary {
			t.Fatalf("pullback failed: res=%v err=%v", res, err)
		}
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("ComputeIntegralBasis: %v", err)
		}
		if !verifyIntegrationResultExactly(f, res, basis, field.DerivOp, field) {
			t.Fatalf("the pulled-back primitive does not differentiate to the integrand")
		}
	})
	t.Run("t only in the integrand", func(t *testing.T) {
		f, ext, field := linearRadicalFixture(t, "(a+b*x)^(1/3)/(x*(t+x))")
		p, ok := tryRationalParameterization(ext, field.DerivOp, f)
		if !ok || !p.linearRadical {
			t.Fatalf("no linear-radical chart")
		}
		if p.paramVar == "t" {
			t.Fatalf("the chart reuses the integrand's constant t as its parameter")
		}
		// Without the integrand the constructor cannot see t; the pullback itself must then
		// refuse the colliding name instead of integrating a different function.
		blind, ok := tryRationalParameterization(ext, field.DerivOp)
		if !ok || blind.paramVar != "t" {
			t.Fatalf("test setup: expected the default parameter name t, got ok=%v %q", ok, blind.paramVar)
		}
		res, err := integrateViaRationalParameterization(f, blind, field.DerivOp)
		if err == nil {
			t.Fatalf("a colliding parameter name was accepted: res=%+v", res)
		}
		if !strings.Contains(err.Error(), `"t"`) {
			t.Fatalf("expected the error to name the colliding parameter, got %v", err)
		}
	})
}

// A residue that lies in K is a plain logarithm, not a root sum. The rational base case encodes
// it as a degree-1 CoeffPoly (z - z0); the chart must hand back the plain term c*log(v) that the
// residue machinery emits for the same integral, because LogTerm.Coeff is what the rest of the
// package reads (TestIntegrateFamilyKeepsYWhenNoPowerIsInBaseField caught the difference).
func TestLinearRadicalPullbackEmitsPlainTermsForResiduesInK(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		coeff     *big.Rat
	}{
		// dy/(y-1) on y^3 = x and on y^3 = a+b*x; d(y-c)/(y-c) with a parametric pole.
		{"1/(3*x^(2/3)*(x^(1/3)-1))", big.NewRat(1, 1)},
		{"b/(3*(a+b*x)^(2/3)*((a+b*x)^(1/3)-1))", big.NewRat(1, 1)},
		{"b/(3*(a+b*x)^(2/3)*((a+b*x)^(1/3)-c))", big.NewRat(1, 1)},
		{"7*b/(4*(a+b*x)^(3/4)*((a+b*x)^(1/4)+2))", big.NewRat(7, 1)},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			f, ext, field := linearRadicalFixture(t, tc.integrand)
			D := field.DerivOp
			p, ok := tryRationalParameterization(ext, D, f)
			if !ok || !p.linearRadical {
				t.Fatalf("no linear-radical chart")
			}
			res, err := integrateViaRationalParameterization(f, p, D)
			if err != nil || res == nil || !res.IsElementary {
				t.Fatalf("pullback failed: res=%v err=%v", res, err)
			}
			if len(res.LogTerms) != 1 {
				t.Fatalf("%d log terms, want 1: %+v", len(res.LogTerms), res.LogTerms)
			}
			lt := res.LogTerms[0]
			if lt.CoeffPoly != nil || lt.RootCoeffPoly != nil {
				t.Fatalf("a residue in K came back as a root sum over %v", lt.CoeffPoly)
			}
			if cf, okc := ratFromConstRationalFunc(lt.Coeff); !okc || cf.Cmp(tc.coeff) != 0 {
				t.Fatalf("coefficient %v, want %v", lt.Coeff, tc.coeff)
			}
			if lt.Argument == nil || lt.Argument.Rep == nil || lt.Argument.Rep.Degree() != 1 ||
				!lt.Argument.Rep.LeadingCoeff().IsOne() {
				t.Fatalf("argument %v, want y - (constant)", lt.Argument)
			}
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			if !verifyIntegrationResultExactly(f, res, basis, D, field) {
				t.Fatalf("the plain term does not differentiate to the integrand")
			}
		})
	}
}

// The chart writes every logarithm in t = y, so an answer that lies in K(x) comes back through
// y: b*dx/(a+b*x) is 3*dt/t = 3*log(y). The finalization of the generator-based log terms applies
// here as well (log_term_simplify.go): the emitted term is 1*log(a+b*x), with no y.
func TestLinearRadicalPullbackKeepsBaseFieldAnswersInBaseField(t *testing.T) {
	_, ext, field := linearRadicalFixture(t, "(a+b*x)^(1/3)")
	D := field.DerivOp
	radicand := polynomial.NewPolyVar("a").Add(polynomial.NewPolyVar("b").Mul(polynomial.NewPolyVar("x")))
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(polynomial.NewPolyVar("b"), radicand)), ext)

	p, ok := tryRationalParameterization(ext, D, f)
	if !ok || !p.linearRadical {
		t.Fatalf("no linear-radical chart")
	}
	res, err := integrateViaRationalParameterization(f, p, D)
	if err != nil || res == nil || !res.IsElementary {
		t.Fatalf("pullback failed: res=%v err=%v", res, err)
	}
	if len(res.LogTerms) != 1 {
		t.Fatalf("%d log terms, want 1: %+v", len(res.LogTerms), res.LogTerms)
	}
	lt := res.LogTerms[0]
	if cf, okc := ratFromConstRationalFunc(lt.Coeff); !okc || cf.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("coefficient %v, want 1 (3*log(y) must become 1*log(y^3))", lt.Coeff)
	}
	if lt.Argument == nil || lt.Argument.Rep == nil || lt.Argument.Rep.Degree() != 0 {
		t.Fatalf("argument %v still mentions y, but the answer log(a+b*x) lies in K(x)", lt.Argument)
	}
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	if !verifyIntegrationResultExactly(f, res, basis, D, field) {
		t.Fatalf("log(a+b*x) does not differentiate to b/(a+b*x)")
	}
}
