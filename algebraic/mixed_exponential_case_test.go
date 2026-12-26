package algebraic

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestMixedExponentialSpecialFibreElementary(t *testing.T) {
	// For y² = b² + s, D log((y−b)/(y+b)) = (b·Ds − 2s·Db)/(s·y).
	// The final case also has normal fibres from s = θ(1+θ).
	for _, expr := range []string{
		"(x-2)/sqrt(x^2+exp(x))",
		"(x-2)/sqrt(2*x^2+exp(x))",
		"(x-3)/(x^3+exp(x))^(1/3)",
		"(x*exp(x)/(1+exp(x))-3)/(x^3+1+exp(x))^(1/3)",
		"(x-5)/(x^5+exp(x))^(1/5)",
		"x*(x-3)/(x^3+exp(x))^(2/3)",
		"(x-3)/(2*x^3+exp(x))^(1/3)",
		"(x-2)/sqrt(3*x^2+exp(x))",
		"2*(x^2-1)/sqrt(2*x^2+exp(x^2))",
		"(x*exp(x)-2)/sqrt(x^2+exp(exp(x)))",
		// D log((y-b)/(y+b)) = (b Dη - 2 Db)/y, y² = b² + exp(η),
		// with η algebraic over Q(x). Vary both the sheet and the scale.
		"(x^2/sqrt(x^2+1)-2)/sqrt(x^2+exp(sqrt(x^2+1)))",
		"3*((x+1)*x/sqrt(x^2+2)-2)/sqrt((x+1)^2+exp(sqrt(x^2+2)))",
		"(x*(3*x^2+1)/(2*sqrt(x^3+x))-2)/sqrt(x^2+exp(sqrt(x^3+x)))",
		"(-1/log(x)^2-2)/sqrt(x^2+exp(1/log(x)))",
		"(x*log(x)+x-2)/sqrt(x^2+exp(x*log(x)))",
		"2*(x^2-1)/sqrt(x^2+exp(x^2))",
		"3*(x-1)/(2*sqrt((x+1)^2+exp(x)))",
		"((x-2)+(2*x-2)*exp(x))/((1+exp(x))*sqrt(x^2+exp(x)+exp(2*x)))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := mlcIntegrate(t, expr)
			if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary ||
				o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField || !strings.Contains(o.Formatted, "log(") {
				t.Fatalf("want an exactly certified logarithm, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}

// In degree four the display pipeline can rewrite the log trace into
// an arctangent. Its separate branch review must not be mistaken for
// the exact certificate on the original function-field result.
func TestMixedExponentialFibreTraceInOriginalField(t *testing.T) {
	for _, expr := range []string{
		"(x-4)/(x^4+exp(x))^(1/4)",
		// Coordinates of order four and two on the same curve.
		"(x-4)*((x^4+exp(x))^(1/4)+x)/((x^4+exp(x))^(1/4))^2",
	} {
		o := mlcIntegrate(t, expr)
		if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary || o.ExactResult == nil || !o.ExactResult.IsElementary || !o.ExactResult.CertifiedInFunctionField || !strings.Contains(o.Formatted, "log(") {
			t.Errorf("%s: no exact logarithmic derivative certificate in the input field (%s, %s)", expr, o.Status, o.Formatted)
		}
	}
}

func TestMixedExponentialNormalResidueProof(t *testing.T) {
	// The residue at θ=a is 1/(D(θ−a)·y) there. For θ=e^x and a=1 it is
	// ±1/sqrt(x²+1), so the monic residue polynomial has a nonconstant coefficient.
	for _, expr := range []string{
		"1/((exp(x)-1)*sqrt(x^2+exp(x)))",
		"1/((exp(exp(x))-1)*sqrt(x^2+exp(exp(x))))",
		"1/((exp(exp(x))-2)*sqrt(x^2+exp(exp(x))))",
		"1/((exp(x)-2)*sqrt(x^2+exp(x)))",
		"1/((exp(x^2)-1)*sqrt(x^2+exp(x^2)))",
		"1/((exp(x)-1)*(x^2+exp(x))^(1/3))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := mlcIntegrate(t, expr)
			if o.Status != polynomial.IntegrationStatusNonElementary || o.Semantics != polynomial.IntegrationSemanticProvedNonElementary ||
				o.ExactResult == nil || !strings.Contains(o.ExactResult.NonElementaryReason, "exponential mixed resultant criterion") {
				t.Fatalf("want a proved exponential resultant verdict, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}

func TestMixedExponentialResultantChecksNormality(t *testing.T) {
	x, theta := sfVar("x"), sfVar("theta")
	one := polynomial.NewRationalOne()
	field := polynomial.NewDifferentialField("x")
	if err := field.AddExpExtension(x, "theta"); err != nil {
		t.Fatal(err)
	}
	// On y² = x² + θ − 1, the normal place θ=1 splits as y=±x. The polar
	// numerator x at θ=1 makes the normal residues ±1, so the resultant cannot prove
	// non-elementarity. A separate case verifies that θ=0 is special despite being squarefree.
	radicand := x.Mul(x).Add(theta).Sub(one)
	ext := sfQuadraticExtension(radicand, "theta", "y")
	if err := field.AddAlgebraicExtension(ext.MinimalPoly, ext.ExtVar); err != nil {
		t.Fatal(err)
	}
	D := field.DerivOp
	for _, tc := range []struct {
		name, why                string
		coefficient, denominator *polynomial.RationalFunc
	}{
		{"constant normal residues", "constant", x.Div(theta.Sub(one).Mul(radicand)), radicand.Mul(theta.Sub(one))},
		{"special fibre", "not certified normal", one.Div(theta), theta},
		{"multiple normal pole", "squarefree", one.Div(theta.Sub(one).Mul(theta.Sub(one))), theta.Sub(one).Mul(theta.Sub(one))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := sfCoeffTimesY(tc.coefficient, ext)
			cert, why := certifyMixedResultantCriterion(f, mrcPolyInT(t, tc.denominator, "theta"), D, field)
			if cert != nil || !strings.Contains(why, tc.why) {
				t.Fatalf("got %v (%s), want a decline mentioning %q", cert, why, tc.why)
			}
		})
	}
}

func TestMixedExponentialAlgebraicLowerFibre(t *testing.T) {
	x, s, theta := sfVar("x"), sfVar("s"), sfVar("theta")
	one := polynomial.NewRationalOne()
	x2 := x.Mul(x)
	g := x2.Add(theta)
	ext := sfQuadraticExtension(g, "theta", "y")
	tower := func(r *polynomial.RationalFunc) *polynomial.DifferentialField {
		field := polynomial.NewDifferentialField("x")
		if err := field.AddAlgebraicExtension(sfQuadraticExtension(r, "x", "s").MinimalPoly, "s"); err != nil {
			t.Fatal(err)
		}
		if err := field.AddExpExtension(s, "theta"); err != nil {
			t.Fatal(err)
		}
		if err := field.AddAlgebraicExtension(ext.MinimalPoly, ext.ExtVar); err != nil {
			t.Fatal(err)
		}
		return field
	}
	field := tower(x2.Add(one))
	D := field.DerivOp
	if mixedExponentialMonomial(ext, D, field) {
		t.Fatal("a construction must not enable the resultant obstruction")
	}
	// The same differential in two presentations: 1/s = s/(x²+1).
	for _, inv := range []*polynomial.RationalFunc{one.Div(s), s.Div(x2.Add(one))} {
		a := x2.Mul(inv).Sub(sfConst(2, 1)).Div(g)
		f := sfCoeffTimesY(a, ext)
		res, ok := mixedZeroFibreLog(f, mirBasis(ext), D, field)
		if !ok || !res.VerifiedExactly || len(res.LogTerms) != 2 {
			t.Errorf("missed the certified logarithm with 1/s = %s", inv)
		}
		if _, ok := mixedZeroFibreLog(f.Scale(s), mirBasis(ext), D, field); ok {
			t.Error("accepted a nonconstant logarithmic weight")
		}
	}
	// A polynomial nonzero in the presentation may vanish on one component.
	split := tower(x2)
	for _, den := range []*polynomial.RationalFunc{s.Sub(x), s.Add(x), s.Mul(s).Sub(x2)} {
		if mixedAlgebraicFibreDefined(ext, split.DerivOp, split, g, x2, []*polynomial.RationalFunc{one.Div(den)}) {
			t.Errorf("accepted division by %s on s²=x²", den)
		}
	}
	// A second relation can turn a nonzero first norm into zero.
	u := sfVar("u")
	lower := []*polynomial.Extension{
		field.GetExtension("s"),
		{Var: "u", Type: polynomial.ExtensionAlgebraic, MinimalPoly: sfQuadraticExtension(x2.Add(one), "x", "u").MinimalPoly},
	}
	if mixedFibreUnit(u.Sub(s).Num, lower) || !mixedFibreUnit(u.Sub(x).Num, lower) {
		t.Fatal("wrong unit test for u² = s² = x²+1")
	}
}

func TestMixedExponentialSpecialFibreRejectsNonconstantScale(t *testing.T) {
	x, theta := sfVar("x"), sfVar("theta")
	one := polynomial.NewRationalOne()
	g := x.Mul(x).Add(theta)
	ext := sfQuadraticExtension(g, "theta", "y")
	field := polynomial.NewDifferentialField("x")
	if err := field.AddExpExtension(x, "theta"); err != nil {
		t.Fatal(err)
	}
	if err := field.AddAlgebraicExtension(ext.MinimalPoly, ext.ExtVar); err != nil {
		t.Fatal(err)
	}
	// The fibre is still split, but (x−1)/y is not a constant multiple of Dlog((y−x)/(y+x)).
	f := sfCoeffTimesY(x.Sub(one).Div(g), ext)
	if res, ok := mixedZeroFibreLog(f, mirBasis(ext), field.DerivOp, field); ok || res != nil {
		t.Fatalf("nonconstant scale was accepted: %v", res)
	}
}

func TestMixedExponentialConjugatesRejectVariableWeights(t *testing.T) {
	for _, n := range []int{3, 4, 5} {
		s := newMRTestSetting(t, false, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return powRationalFunc(x, n).Add(th)
		})
		// With g=x^n+θ the weight for (x−1)/y differs from
		// the constant one by (x−1)/(x−n).
		f := s.inv(s.y()).Scale(s.x.Sub(polynomial.NewRationalOne()))
		if res, ok := mixedZeroFibreLog(f, mirBasis(f.Extension), s.D, s.field); ok || res != nil {
			t.Fatalf("degree %d: accepted nonconstant weights", n)
		}
	}
}

func TestMixedExponentialFinitePoleCriterion(t *testing.T) {
	x, s := sfVar("x"), sfVar("s")
	one := polynomial.NewRationalOne()
	for _, exp := range []bool{false, true} {
		field := polynomial.NewDifferentialField("x")
		var err error
		if exp {
			err = field.AddExpExtension(x, "s")
		} else {
			err = field.AddLogExtension(x, "s")
		}
		if err != nil {
			t.Fatal(err)
		}
		if err = field.AddExpExtension(s.Add(one).Inv(), "theta"); err != nil {
			t.Fatal(err)
		}
		ext := sfQuadraticExtension(x.Add(sfVar("theta")), "theta", "y")
		if !mixedExponentialMonomial(ext, field.DerivOp, field) {
			t.Fatalf("double pole over exp=%t", exp)
		}
	}
}
