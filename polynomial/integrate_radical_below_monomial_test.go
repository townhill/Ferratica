package polynomial

import (
	"strings"
	"testing"
)

// radicalBelowTower builds Q(x)(t1 = exp(x²))(t2 = exp(x))(y), y² = radicand.
func radicalBelowTower(t *testing.T, radicand *RationalFunc) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(x.Mul(x), "t1"); err != nil {
		t.Fatalf("adding t1: %v", err)
	}
	if err := field.AddExpExtension(x, "t2"); err != nil {
		t.Fatalf("adding t2: %v", err)
	}
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).Sub(NewPolyOverFieldConst(radicand))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("adding y: %v", err)
	}
	return field
}

// TestRadicalBelowMonomialTowerShape: the exponential moved to the top is the highest one that no
// generator above it depends on, and no exponential is moved when the radical depends on all.
func TestRadicalBelowMonomialTowerShape(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	t1 := NewRationalFunc(NewPolyVar("t1"), polyOne)
	t2 := NewRationalFunc(NewPolyVar("t2"), polyOne)
	cases := []struct {
		name     string
		radicand *RationalFunc
		wantTop  string // "" = declined
	}{
		{"y over exp(x) only", t2.Add(x.Mul(x)), "t1"},
		{"y over exp(x^2) only", t1.Add(x), "t2"},
		{"y over Q(x)", x.Mul(x).Add(rationalOne), "t2"},
		{"y over both exponentials", t1.Add(t2), ""},
		{"y over the product", t1.Mul(t2).Add(x), ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			field := radicalBelowTower(t, tc.radicand)
			reordered, yExt, tExt, ok := radicalBelowMonomialTower(field)
			if tc.wantTop == "" {
				if ok {
					t.Fatalf("claimed a tower with %s on top; the radical depends on every exponential", tExt.Var)
				}
				return
			}
			if !ok {
				t.Fatalf("declined; want %s moved to the top", tc.wantTop)
			}
			if tExt.Var != tc.wantTop || yExt.Var != "y" {
				t.Fatalf("moved %s (y = %s), want %s", tExt.Var, yExt.Var, tc.wantTop)
			}
			if got := reordered.GetTopExtension().Var; got != tc.wantTop {
				t.Fatalf("top of the re-presented tower is %s, want %s", got, tc.wantTop)
			}
			if len(reordered.Extensions) != len(field.Extensions) {
				t.Fatalf("re-presented tower has %d generators, want %d", len(reordered.Extensions), len(field.Extensions))
			}
			// Same generators, same derivations: only the order changes.
			for _, ext := range field.Extensions {
				d := reordered.DerivOp.VarDeriv[ext.Var]
				if d == nil || !d.Sub(ext.Deriv).Simplify().IsZero() {
					t.Fatalf("derivation of %s changed in the re-presented tower", ext.Var)
				}
			}
			if field.GetTopExtension().Var != "y" {
				t.Fatalf("the original field was modified")
			}
		})
	}
}

// TestRadicalBelowMonomialDeclinesOutsideItsScope: a logarithm on top of nothing eligible, a
// transcendental top, and an integrand with a pole in t off zero are all "not handled".
func TestRadicalBelowMonomialDeclinesOutsideItsScope(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	t.Run("only a logarithm below the radical", func(t *testing.T) {
		field := uncertifiedNegativeField(t, true, x.Add(NewRationalFunc(NewPolyVar("theta"), polyOne)))
		if _, _, _, ok := radicalBelowMonomialTower(field); ok {
			t.Fatal("claimed a tower with no exponential to move")
		}
	})
	t.Run("transcendental top", func(t *testing.T) {
		field := NewDifferentialField("x")
		if err := field.AddExpExtension(x, "t1"); err != nil {
			t.Fatal(err)
		}
		if _, _, _, ok := radicalBelowMonomialTower(field); ok {
			t.Fatal("claimed a tower without an algebraic top generator")
		}
	})
	t.Run("integrand with a pole in t off zero", func(t *testing.T) {
		field := radicalBelowTower(t, NewRationalFunc(NewPolyVar("t2"), polyOne).Add(x.Mul(x)))
		_, yExt, tExt, ok := radicalBelowMonomialTower(field)
		if !ok {
			t.Fatal("tower declined")
		}
		y := NewRationalFunc(NewPolyVar("y"), polyOne)
		t1 := NewRationalFunc(NewPolyVar("t1"), polyOne)
		f := y.Div(t1.Add(rationalOne))
		num := NewPolyOverFieldConst(f)
		if _, _, ok := integrandAsLaurentPolynomialOverRadical(num, NewPolyOverFieldConst(rationalOne), yExt, tExt); ok {
			t.Fatal("y/(t1+1) was read as a Laurent polynomial in t1")
		}
	})
}

// TestLaurentCoefficientsInVar: exact splitting of an element of F(t) by powers of t.
func TestLaurentCoefficientsInVar(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	tv := NewRationalFunc(NewPolyVar("t"), polyOne)
	// (x·t³ + 2·t + 1/x)/(x·t²) = t + (2/x)·t⁻¹ + x⁻²·t⁻².
	two := NewRationalFuncFromInt(2)
	c := x.Mul(tv).Mul(tv).Mul(tv).Add(two.Mul(tv)).Add(rationalOne.Div(x)).Div(x.Mul(tv).Mul(tv))
	got, ok := laurentCoefficientsInVar(c, "t")
	if !ok {
		t.Fatal("declined a Laurent polynomial")
	}
	want := map[int]*RationalFunc{1: rationalOne, -1: two.Div(x), -2: rationalOne.Div(x.Mul(x))}
	if len(got) != len(want) {
		t.Fatalf("got %d coefficients, want %d", len(got), len(want))
	}
	sum := NewRationalFuncFromInt(0)
	for e, w := range want {
		g := got[e]
		if g == nil || !g.Sub(w).Simplify().IsZero() {
			t.Fatalf("coefficient of t^%d = %v, want %v", e, g, w)
		}
		term := g
		for i := 0; i < e; i++ {
			term = term.Mul(tv)
		}
		for i := 0; i < -e; i++ {
			term = term.Div(tv)
		}
		sum = sum.Add(term)
	}
	if !sum.Sub(c).Simplify().IsZero() {
		t.Fatal("the coefficients do not sum back to the input")
	}
	if _, ok := laurentCoefficientsInVar(rationalOne.Div(tv.Add(x)), "t"); ok {
		t.Fatal("1/(t+x) was read as a Laurent polynomial")
	}
}

// TestRadicalBelowExponentialProvedNonElementary: exp(±x²)·R(x, e^x, y) with y a square root over
// Q(x, e^x). Over K = Q(x)(e^x)(y) the generator exp(x²) is a hyperexponential monomial, and
// Theorem 5.9.1 reduces the integral to Dv ± 2x·v = a over K, which splits by powers of y into
// Risch equations over Q(x)(e^x) with certified negatives.
//
// The exponential mixed case (Bronstein 1990) also proves these rows, over the certified lower
// tower Q(x)(exp(x²)) (Ferratica-fk3ju), and it runs first in the pipeline. So the verdict
// is checked end to end with a certificate from either, and the route on its own, on the tower the
// builder makes, with its own certificate.
func TestRadicalBelowExponentialProvedNonElementary(t *testing.T) {
	for _, expr := range []string{
		"exp(x^2)*sqrt(x^2+exp(x))",
		"exp(x^2)/sqrt(x^2+exp(x))",
		"exp(-x^2)*sqrt(1+exp(x))",
		"exp(x^2)*sqrt(x^2+exp(x))+(x-2)/sqrt(x^2+exp(x))*exp(-x^2)",
		// index 3: the split of rde_radical_split_certificate.go (Ferratica-3txny)
		"exp(x^2)*(x+exp(x))^(1/3)",
		"exp(x^2)/(x+exp(x))^(1/3)",
	} {
		t.Run(expr, func(t *testing.T) {
			o, err := IntegrateExpr(expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if o.Status != IntegrationStatusNonElementary {
				t.Fatalf("status = %v (%q), want proved non-elementary", o.Status, o.Formatted)
			}
			const mixedCase = "certified non-elementary (exponential mixed case, Bronstein 1990)"
			if o.ExactResult == nil || !strings.HasPrefix(o.ExactResult.NonElementaryReason, mixedCase) &&
				!strings.HasPrefix(o.ExactResult.NonElementaryReason, radicalBelowMonomialProofPrefix) {
				t.Fatalf("the proof came from neither the exponential mixed case nor the re-presented tower: %+v", o.ExactResult)
			}

			res, handled := radicalBelowRouteAlone(t, expr)
			if !handled || res == nil || res.IsElementary {
				t.Fatalf("the re-presented tower gave no proof: handled = %v, result = %+v", handled, res)
			}
			if !strings.HasPrefix(res.NonElementaryReason, radicalBelowMonomialProofPrefix) {
				t.Fatalf("the proof did not come from the re-presented tower: %q", res.NonElementaryReason)
			}
			if cert := res.NonElementaryCertificate; cert == nil || cert.Inner == nil {
				t.Fatalf("no certified Risch-equation negative behind the route's proof: %v", cert)
			}
		})
	}
}

// radicalBelowRouteAlone builds the tower of expr as the pipeline does and runs only the route.
func radicalBelowRouteAlone(t *testing.T, expr string) (*IntegrationResult, bool) {
	t.Helper()
	builder := NewFieldBuilder("x")
	num, den, err := builder.BuildFraction(mustParseExpr(t, expr))
	if err != nil {
		t.Fatalf("BuildFraction: %v", err)
	}
	return integrateRadicalBelowTopMonomial(num, den, builder.Field, nil)
}

// TestRadicalBelowExponentialElementarySiblings: the same towers with integrands that ARE exact
// derivatives of v·exp(±x²), v ∈ K, must never be reported non-elementary. They are the siblings
// whose Risch equations have solutions in K.
func TestRadicalBelowExponentialElementarySiblings(t *testing.T) {
	for _, expr := range []string{
		// d/dx[(1/2)·y·exp(x²)], y = sqrt(x²+e^x)
		"x*exp(x^2)*sqrt(x^2+exp(x))+exp(x^2)*(2*x+exp(x))/(4*sqrt(x^2+exp(x)))",
		// d/dx[exp(x²)/y]
		"2*x*exp(x^2)/sqrt(x^2+exp(x))-exp(x^2)*(2*x+exp(x))/(2*(x^2+exp(x))*sqrt(x^2+exp(x)))",
		// d/dx[x·y·exp(−x²)], y = sqrt(1+e^x)
		"exp(-x^2)*sqrt(1+exp(x))*(1-2*x^2)+x*exp(-x^2)*exp(x)/(2*sqrt(1+exp(x)))",
		// d/dx[y·exp(x²)], y = (x+e^x)^(1/3)
		"2*x*exp(x^2)*(x+exp(x))^(1/3)+exp(x^2)*(1+exp(x))/(3*(x+exp(x))^(2/3))",
	} {
		t.Run(expr, func(t *testing.T) {
			o, err := IntegrateExpr(expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if o.Status == IntegrationStatusNonElementary {
				t.Fatalf("an exact derivative was reported non-elementary: %+v", o.ExactResult)
			}
			if o.Status != IntegrationStatusSuccess {
				t.Fatalf("status = %v (%q), want the antiderivative", o.Status, o.Formatted)
			}
		})
	}
}

// TestRadicalBelowExponentialNotClaimed: an integrand with a pole in t off zero is outside the
// documented scope, and the route must leave no verdict of its own.
func TestRadicalBelowExponentialNotClaimed(t *testing.T) {
	o, err := IntegrateExpr("exp(x^2)*sqrt(x^2+exp(x))/(exp(x^2)+1)", "x", nil)
	if err != nil || o == nil || o.ExactResult == nil {
		return
	}
	if strings.HasPrefix(o.ExactResult.NonElementaryReason, radicalBelowMonomialProofPrefix) {
		t.Fatalf("the route claimed an integrand with a pole in t: %q", o.ExactResult.NonElementaryReason)
	}
}

// TestRadicalBelowExponentialLocallyConstantTermNotProved: log(x^2) − 2·log(x) is a builder
// constant that is 0 on Re x > 0. A proof that treats it as an indeterminate does not hold there,
// so no integrand carrying it may be reported non-elementary by this route. The first rows are
// exact derivatives on Re x > 0 plus the locally constant term times a non-elementary integrand:
// before the constants guard they printed "Non-elementary integral".
func TestRadicalBelowExponentialLocallyConstantTermNotProved(t *testing.T) {
	const zero = "(log(x^2)-2*log(x))"
	rows := []string{
		"exp(x^2)*(2*x*sqrt(x^2+exp(x)) + (2*x+exp(x))/(2*sqrt(x^2+exp(x)))) + " + zero + "*exp(x^2)*sqrt(x^2+exp(x))",
		"exp(x^2)*(2*x*sqrt(1+exp(x)) + exp(x)/(2*sqrt(1+exp(x)))) + " + zero + "*exp(x^2)*sqrt(1+exp(x))",
		"exp(x^2)*(2*x*(x+exp(x))^(1/3) + (1+exp(x))/(3*(x+exp(x))^(2/3))) + " + zero + "*exp(x^2)*(x+exp(x))^(1/3)",
		"exp(x^2)*sqrt(" + zero + "+exp(x))",
		"exp(x^2)*sqrt(x^2+exp(x))*(1+" + zero + ")",
	}
	for _, in := range rows {
		o, err := IntegrateExpr(in, "x", nil)
		if err != nil || o == nil {
			continue // a decline is not a verdict
		}
		if o.Status == IntegrationStatusNonElementary || o.Semantics == IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: reported non-elementary (status %v, semantics %v)", in, o.Status, o.Semantics)
		}
		if o.ExactResult != nil && strings.HasPrefix(o.ExactResult.NonElementaryReason, radicalBelowMonomialProofPrefix) {
			t.Errorf("%s: the route shipped a proof over a builder constant: %q", in, o.ExactResult.NonElementaryReason)
		}
	}
}
