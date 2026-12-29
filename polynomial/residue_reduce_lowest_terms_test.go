package polynomial

import (
	"testing"
)

// Ferratica-zm7jq. ResidueReduce (Bronstein p.153) reads d = denominator(f), the denominator of f in
// lowest terms. A pole that Hermite reduction removed can stay as a common factor.
func TestCancelCommonFactor(t *testing.T) {
	fb := NewFieldBuilder("x")
	poly := func(src string) *PolyOverField {
		return normalizePolyOverFieldInput(convertPolyMVToPolyOverField(rjcsr3RF(t, fb, src).Num, "u"))
	}
	for _, c := range []struct {
		a, d, common string
	}{
		{"u+1", "u^2+x", "x*u^2+2*u+x"},
		{"x*u-3", "u^3+u+x", "u+x"},
		{"c*u+x", "u^2+c", "u^2+c*u+1"},
		{"u+1", "u^2+x", "1"},
	} {
		a, d, g := poly(c.a), poly(c.d), poly(c.common)
		gotA, gotD := cancelCommonFactor(a.Mul(g), d.Mul(g))
		if gotD.Degree() != d.Degree() {
			t.Errorf("(%s)/(%s) times (%s): denominator %v", c.a, c.d, c.common, gotD)
		}
		if !gotA.Mul(d).Sub(gotD.Mul(a)).IsZero() {
			t.Errorf("(%s)/(%s) times (%s): the fraction changed to (%v)/(%v)", c.a, c.d, c.common, gotA, gotD)
		}
	}
}

func TestResidueReduceIgnoresACancelledPole(t *testing.T) {
	fb := NewFieldBuilder("x")
	if err := fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x"), "u"); err != nil {
		t.Fatal(err)
	}
	D := fb.Field.DerivOp
	v := rjcsr3RF(t, fb, "u^2+x")
	h := D.DerivRationalFunc(v).Mul(rjcsr3RF(t, fb, "3")).Simplify()
	common := rjcsr3RF(t, fb, "u^2+3*x*u+1").Num
	num := convertPolyMVToPolyOverField(h.Num.Mul(common), "u")
	den := convertPolyMVToPolyOverField(h.Den.Mul(v.Num).Mul(common), "u")
	parts, elementary, err := ResidueReduce(num, den, D)
	if err != nil || !elementary || len(parts) != 1 {
		t.Fatalf("parts %v, elementary %v, error %v", parts, elementary, err)
	}
	if parts[0].ArgPoly.Degree() != 2 || parts[0].CoeffPoly.Degree() > 1 {
		t.Errorf("3*log(u^2+x) expected, got residues of %v with argument %v", parts[0].CoeffPoly, parts[0].ArgPoly)
	}
}

func TestFactorMonicOverRationalFunctions(t *testing.T) {
	fb := NewFieldBuilder("x")
	for src, degrees := range map[string][]int{
		"z^2-c^2":                         {1, 1},
		"z^2-2*c*z+5*c^2":                 {2},
		"(z-a)*(z-b)*(z^2+a)":             {1, 1, 2},
		"(z-a/b)^2*(z+1)":                 {1, 1, 1},
		"z^3-c^3":                         {1, 2},
		"z^2-c":                           {2},
		"(z^2+c/x)*(z-1/(x+c))":           {1, 2},
		"z^4+4*b^4":                       {2, 2},
		"(z+c)":                           {1},
		"z^2+(a+b)*z+a*b":                 {1, 1},
		"(z^2-a)*(z^2-b)*(z-c)":           {1, 2, 2},
		"z^3+a*z^2+b*z+c":                 {3},
		"(z-a)*(z-b)*(z-c)*(z-d)":         {1, 1, 1, 1},
		"(z^2-a*z+c)*(z^2-b)":             {2, 2},
		"(z^2-a*b*z+c^2)*(z^2-c*z+d)":     {2, 2},
		"(z^2+1)*(z^2+a^2)*(z-1)":         {1, 2, 2},
		"(z^3-a)*(z^3+b)":                 {3, 3},
		"(z^2-a/b)^2*(z-1/(c+d))^3":       {1, 1, 1, 2, 2},
		"z^4+a*z^3+b*z^2+c*z+1":           {4},
		"z^4-2*(a+b)*z^2+(a-b)^2":         {4},
		"z^4-2*(a^2+b^2)*z^2+(a^2-b^2)^2": {1, 1, 1, 1},
		"z^6-a^6":                         {1, 1, 2, 2},
		"z^5+a*z+b":                       {5},
		"(z-2)*(z-3)*(z^2+z+1)":           {1, 1, 2},
	} {
		r := rjcsr3RF(t, fb, src)
		p := convertPolyMVToPolyOverField(r.Num, "z")
		p = polyOverFieldScaled(p, p.LeadingCoeff().Inv())
		factors := factorMonicOverRationalFunctions(p)
		product, count := NewPolyOverFieldConst(rationalOne), map[int]int{}
		for _, q := range factors {
			product = product.Mul(q)
			count[q.Degree()]++
		}
		if !polyOverFieldCoefficientsEqual(product, p) {
			t.Errorf("%s: the factors %v do not multiply to it", src, factors)
		}
		for _, d := range degrees {
			count[d]--
		}
		for d, n := range count {
			if n != 0 {
				t.Errorf("%s: factors %v, wrong number of degree %d", src, factors, d)
			}
		}
	}
}

// With several denominators the scaling to a polynomial with coefficients in Q[p] can take lead^(n-1) with
// millions of terms. The work is bounded, and past the bound the polynomial is not factored.
func TestFactorMonicOverRationalFunctionsStopsAtItsWorkLimit(t *testing.T) {
	fb := NewFieldBuilder("x")
	for _, src := range []string{
		"(z^2+a/(b^2+c)*z+d/(a^2+b))*(z^2+d/(a*b+1)*z+a/(a*d+5))*(z^2+c/(d^2+a)*z+b/(c*d+3))*(z^2-a*b*c*d)",
		"(z^4+a/(b^2+c)*z^3+b/(c^2+d)*z^2+c/(d^2+a)*z+d/(a^2+b))*(z^4+d/(a*b+1)*z^3+c/(b*c+2)*z^2+b/(c*d+3)*z+a/(a*d+5))",
	} {
		p := convertPolyMVToPolyOverField(rjcsr3RF(t, fb, src).Num, "z")
		p = polyOverFieldScaled(p, p.LeadingCoeff().Inv())
		factors := factorMonicOverRationalFunctions(p)
		if len(factors) == 1 {
			t.Errorf("%s: reported irreducible", src)
		}
		if len(factors) > 1 && !productIs(factors, p) {
			t.Errorf("%s: the factors %v do not multiply to it", src, factors)
		}
	}
}

// The residues of a derivative may be free parameters. Constants that may be dependent are declined.
func TestFactorResiduePolynomialTakesFreeParametersOnly(t *testing.T) {
	fb := functionRelationField(t, functionRelationTowers[0])
	field := fb.Field
	field.FreeParameters = NewParameterRegistry("a", "b")
	field.FreeParameters.noteBuilderConstant("c1")
	field.FreeParameters.noteBuilderConstant("c2")
	free := NewFieldBuilder("x") // the symbols below are not generators of a tower here
	for src, n := range map[string]int{
		"z-3": 1, "z^2-4": 2, "z^2+1": 1, "z-a": 1, "z^2-a^2": 2, "(z-a)*(z^2+b)": 2,
		"z-c1": 0, "z^2-c1*c2": 0, "z-x": 0, "z-s": 0, "z^2-a*t": 0,
	} {
		char := convertPolyMVToPolyOverField(rjcsr3RF(t, free, src).Num, "z")
		factors, err := factorResiduePolynomial(char, field)
		if len(factors) != n || (err == nil) != (n > 0) {
			t.Errorf("%s: factors %v, error %v", src, factors, err)
		}
	}
}
