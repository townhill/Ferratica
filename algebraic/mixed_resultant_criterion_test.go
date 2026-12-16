package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the mixed-case residue polynomial (Bronstein 1990, JSC 9, Prop 2.6 p.136) and the
// resultant criterion of Prop 2.9 (p.138), mixed_resultant_criterion.go. The towers are built by
// hand with the split-fibre helpers: k = Q(x) (or Q(x)(t1)), t a logarithm over k, y^n = g(t).

// mrcMonicCoeffs returns the coefficients of p/lc(p), keyed by degree, simplified.
func mrcMonicCoeffs(t *testing.T, p *polynomial.PolyOverField) map[int]*polynomial.RationalFunc {
	t.Helper()
	if p == nil || p.IsZero() {
		t.Fatal("zero polynomial")
	}
	lc := p.LeadingCoeff()
	out := map[int]*polynomial.RationalFunc{}
	if p.Const != nil && !p.Const.IsZero() {
		out[0] = p.Const.Div(lc).Simplify()
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && !term.Coeff.IsZero() {
			out[term.Exp] = term.Coeff.Div(lc).Simplify()
		}
	}
	return out
}

// mrcAssertSameUpToK checks that got and want agree after each is divided by its leading
// coefficient: R(z) is defined up to a factor in k (Prop 2.6), and only R/lc(R) is meaningful.
func mrcAssertSameUpToK(t *testing.T, label string, got, want *polynomial.PolyOverField) {
	t.Helper()
	g, w := mrcMonicCoeffs(t, got), mrcMonicCoeffs(t, want)
	if len(g) != len(w) {
		t.Fatalf("%s: R/lc has %d terms, want %d\n got  %v\n want %v", label, len(g), len(w), got, want)
	}
	for i, wc := range w {
		gc, ok := g[i]
		if !ok || !gc.Sub(wc).Simplify().IsZero() {
			t.Fatalf("%s: coefficient of z^%d in R/lc is %v, want %v\n got  %v\n want %v", label, i, gc, wc, got, want)
		}
	}
}

// mrcZPoly builds Σ coeffs[i]·z^i.
func mrcZPoly(coeffs map[int]*polynomial.RationalFunc) *polynomial.PolyOverField {
	p := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffs {
		p = p.Add(polynomial.NewPolyOverFieldMonomial("z", c, i))
	}
	return p
}

// mrcPolyInT reads r as a polynomial in t.
func mrcPolyInT(t *testing.T, r *polynomial.RationalFunc, v string) *polynomial.PolyOverField {
	t.Helper()
	p, ok := rationalFuncAsPolyInVar(r, v)
	if !ok {
		t.Fatalf("%v is not a polynomial in %s", r, v)
	}
	return p
}

// mrcLogField is the field k(t)(y) with t of the given type over k.
func mrcLogField(D *polynomial.DiffOperator, ext *AlgebraicExtension, tType polynomial.ExtensionType) *polynomial.DifferentialField {
	return &polynomial.DifferentialField{BaseVar: "x", DerivOp: D, Extensions: []*polynomial.Extension{
		{Var: ext.BaseVar, Type: tType},
		{Var: ext.ExtVar, Type: polynomial.ExtensionAlgebraic, MinimalPoly: ext.MinimalPoly},
	}}
}

// mrcCoreR is the log part's interpolated R(z) for f = A/T.
func mrcCoreR(t *testing.T, f *AlgebraicFunction, T *polynomial.PolyOverField, D *polynomial.DiffOperator) *polynomial.PolyOverField {
	t.Helper()
	Tr, err := polyOverFieldToRationalFuncExact(T)
	if err != nil {
		t.Fatal(err)
	}
	A := f.Scale(Tr)
	_, Rz, _, err := computeResiduePolynomialWithRamification(A, T, sfBasis(t, f.Extension), D, nil)
	if err != nil {
		t.Fatalf("computeResiduePolynomialWithRamification: %v", err)
	}
	return Rz
}

// mrcDirectR is R(z) computed directly by the certificate's two resultants, renamed to z.
func mrcDirectR(t *testing.T, f *AlgebraicFunction, T *polynomial.PolyOverField, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) *polynomial.PolyOverField {
	t.Helper()
	in, why := newMixedResultantInput(f, T, D, field)
	if in == nil {
		t.Fatalf("certificate input declined: %s", why)
	}
	R, why := in.residuePolynomial()
	if R == nil {
		t.Fatalf("direct resultant declined: %s", why)
	}
	coeffs := map[int]*polynomial.RationalFunc{}
	if R.Const != nil {
		coeffs[0] = R.Const
	}
	for term := R.Head; term != nil; term = term.Next {
		coeffs[term.Exp] = term.Coeff
	}
	return mrcZPoly(coeffs)
}

// The node norms of the main example have denominators 1 (z = 0) and x² (z ≠ 0): taking the bare
// numerators scaled the nodes differently and R(z) came out with non-constant ratios. The correct
// R(z) is x⁸(2x² + 1)²·(z⁴ − z²): residues ±1 at (t1, y) = (0, ±x) and 0 at the ramified t1 = −x².
func TestMixedResiduePolynomial_MainExampleNodeScaling(t *testing.T) {
	x, t1 := sfVar("x"), sfVar("t1")
	h, _ := sfMainExample(sfConst(1, 1).Sub(sfConst(2, 1).Mul(t1)))
	T := mrcPolyInT(t, t1.Mul(t1.Add(x.Mul(x))), "t1")
	got := mrcCoreR(t, h, T, logOverQx())
	want := mrcZPoly(map[int]*polynomial.RationalFunc{4: sfConst(1, 1), 2: sfConst(-1, 1)})
	mrcAssertSameUpToK(t, "core R(z)", got, want)
}

// Variation: y² = t1 + x. For f = y/t1 (A = y, T = t1, D(T) = 1/x) the only pole is t1 = 0, where
// y² = x is irreducible over Q(x): one place of degree 2, and the roots of R are A/D(T) = ±x·√x,
// so R/lc = z² − x³.
func TestMixedResiduePolynomial_ThetaPlusXVariation(t *testing.T) {
	x, t1 := sfVar("x"), sfVar("t1")
	ext := sfQuadraticExtension(t1.Add(x), "t1", "y2")
	D := logOverQx()
	f := sfCoeffTimesY(sfConst(1, 1).Div(t1), ext)
	T := mrcPolyInT(t, t1, "t1")
	want := mrcZPoly(map[int]*polynomial.RationalFunc{2: sfConst(1, 1), 0: x.Mul(x).Mul(x).Neg()})
	mrcAssertSameUpToK(t, "core R(z)", mrcCoreR(t, f, T, D), want)
	mrcAssertSameUpToK(t, "direct R(z)", mrcDirectR(t, f, T, D, mrcLogField(D, ext, polynomial.ExtensionLog)), want)

	// Two poles, one of them ramified, with x in the numerator: the interpolated and the direct R(z)
	// are independent computations and must agree up to k.
	for _, num := range []*polynomial.RationalFunc{
		sfConst(1, 1).Sub(sfConst(2, 1).Mul(t1)),
		x.Add(t1),
		x.Mul(x).Sub(t1.Mul(x)).Add(sfConst(3, 1)),
	} {
		g := sfCoeffTimesY(num.Div(t1.Mul(t1.Add(x))), ext)
		T2 := mrcPolyInT(t, t1.Mul(t1.Add(x)), "t1")
		mrcAssertSameUpToK(t, "core vs direct for "+num.String(), mrcCoreR(t, g, T2, D),
			mrcDirectR(t, g, T2, D, mrcLogField(D, ext, polynomial.ExtensionLog)))
	}
}

// Control, d/dx only: over Q(x) with D(x) = 1 every node norm has the same denominator, so the
// common-denominator step returns the numerators unchanged and R(z) is Trager's. For f = 1/(x·y)
// on y² = x² + 1: residues ±1 at x = 0 and 0 at the ramified x = ±i, so R/lc = z⁶ − z⁴.
func TestMixedResiduePolynomial_DxOnlyControlUnchanged(t *testing.T) {
	x := sfVar("x")
	ext := sfQuadraticExtension(x.Mul(x).Add(sfConst(1, 1)), "x", "y")
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"x": polynomial.NewRationalOne()}}
	T := mrcPolyInT(t, x.Mul(x).Mul(x).Add(x), "x")
	f := sfCoeffTimesY(sfConst(1, 1).Div(x.Mul(x).Mul(x).Add(x)), ext)

	Tr, err := polyOverFieldToRationalFuncExact(T)
	if err != nil {
		t.Fatal(err)
	}
	A := f.Scale(Tr)
	DPrime, err := D.DerivPolyOverField(T)
	if err != nil {
		t.Fatal(err)
	}
	dPrime := NewAlgebraicFunction(DPrime, ext)
	var norms []*polynomial.RationalFunc
	for k := int64(0); k <= int64(2*T.Degree()); k++ {
		n, err := A.Add(dPrime.Scale(sfConst(-k, 1))).Norm()
		if err != nil {
			t.Fatal(err)
		}
		norms = append(norms, n)
	}
	cleared, err := residueNormNumeratorsOverCommonDenominator(norms)
	if err != nil {
		t.Fatal(err)
	}
	for k, n := range norms {
		if !n.Den.Sub(norms[0].Den).IsZero() {
			t.Fatalf("node %d has denominator %v, node 0 has %v: the control is not a d/dx control", k, n.Den, norms[0].Den)
		}
		if cleared[k] != n.Num {
			t.Fatalf("node %d: the common-denominator step changed a uniform node: %v -> %v", k, n.Num, cleared[k])
		}
	}
	want := mrcZPoly(map[int]*polynomial.RationalFunc{6: sfConst(1, 1), 4: sfConst(-1, 1)})
	_, Rz, _, err := computeResiduePolynomialWithRamification(A, T, sfBasis(t, ext), D, nil)
	if err != nil {
		t.Fatal(err)
	}
	mrcAssertSameUpToK(t, "d/dx R(z)", Rz, want)
}

func TestResidueNormNumeratorsOverCommonDenominator(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	a := polynomial.NewPolyVar("t1").Add(one)
	b := polynomial.NewPolyVar("t1").Sub(one)
	t.Run("non-uniform denominators are brought to one multiple", func(t *testing.T) {
		x2 := x.Mul(x)
		norms := []*polynomial.RationalFunc{
			polynomial.NewRationalFunc(a, one),
			polynomial.NewRationalFunc(b, x2),
			nil,
		}
		out, err := residueNormNumeratorsOverCommonDenominator(norms)
		if err != nil {
			t.Fatal(err)
		}
		// c = x², so c·N_0 = x²·a and c·N_1 = b.
		if !out[0].Sub(a.Mul(x2)).IsZero() || !out[1].Sub(b).IsZero() || !out[2].IsZero() {
			t.Fatalf("got %v, %v, %v", out[0], out[1], out[2])
		}
	})
	t.Run("uniform denominators leave the numerators untouched", func(t *testing.T) {
		norms := []*polynomial.RationalFunc{polynomial.NewRationalFunc(a, x), polynomial.NewRationalFunc(b, x)}
		out, err := residueNormNumeratorsOverCommonDenominator(norms)
		if err != nil {
			t.Fatal(err)
		}
		if out[0] != norms[0].Num || out[1] != norms[1].Num {
			t.Fatalf("uniform nodes were rescaled: %v, %v", out[0], out[1])
		}
	})
}

// The certificate on hand-built towers: it fires exactly when R/lc(R) has a non-constant
// coefficient, and declines outside its scope.
func TestMixedResultantCriterion_Unit(t *testing.T) {
	x, t1 := sfVar("x"), sfVar("t1")
	D := logOverQx()
	extX2 := sfQuadraticExtension(t1.Add(x.Mul(x)), "t1", "y2")
	field := mrcLogField(D, extX2, polynomial.ExtensionLog)

	t.Run("fires: sqrt(x^2 + log x)/log x has residues ±x^2", func(t *testing.T) {
		f := sfCoeffTimesY(sfConst(1, 1).Div(t1), extX2)
		cert, why := certifyMixedResultantCriterion(f, mrcPolyInT(t, t1, "t1"), D, field)
		if cert == nil {
			t.Fatalf("certificate declined: %s", why)
		}
		if cert.ZDegree != 0 || !strings.Contains(cert.Coefficient, "x^4") || cert.Proof == "" ||
			!strings.Contains(cert.Proof, "Prop 2.9") || !strings.Contains(cert.Proof, "Lemma 1.5") {
			t.Fatalf("unexpected witness: %+v", cert)
		}
	})
	t.Run("fires: a cube root with residues x·y_j", func(t *testing.T) {
		F := polynomial.NewPolyOverFieldMonomial("y3", polynomial.NewRationalOne(), 3).Sub(polynomial.NewPolyOverFieldConst(t1))
		ext := NewAlgebraicExtension(F, "t1", "y3")
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y3", sfConst(1, 1).Div(t1.Add(sfConst(1, 1))), 1), ext)
		cert, why := certifyMixedResultantCriterion(f, mrcPolyInT(t, t1.Add(sfConst(1, 1)), "t1"), D,
			mrcLogField(D, ext, polynomial.ExtensionLog))
		if cert == nil {
			t.Fatalf("certificate declined: %s", why)
		}
	})
	t.Run("silent: the elementary main example has constant residues", func(t *testing.T) {
		h, _ := sfMainExample(sfConst(1, 1).Sub(sfConst(2, 1).Mul(t1)))
		cert, why := certifyMixedResultantCriterion(h, mrcPolyInT(t, t1.Mul(t1.Add(x.Mul(x))), "t1"), D, field)
		if cert != nil || !strings.Contains(why, "constant") {
			t.Fatalf("certificate fired on an elementary integrand: %+v (%s)", cert, why)
		}
	})
	t.Run("silent: (1/x)·log(x)^(1/3)/(1+log x) is elementary", func(t *testing.T) {
		F := polynomial.NewPolyOverFieldMonomial("y3", polynomial.NewRationalOne(), 3).Sub(polynomial.NewPolyOverFieldConst(t1))
		ext := NewAlgebraicExtension(F, "t1", "y3")
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y3", sfConst(1, 1).Div(x.Mul(t1.Add(sfConst(1, 1)))), 1), ext)
		cert, why := certifyMixedResultantCriterion(f, mrcPolyInT(t, t1.Add(sfConst(1, 1)), "t1"), D,
			mrcLogField(D, ext, polynomial.ExtensionLog))
		if cert != nil || !strings.Contains(why, "constant") {
			t.Fatalf("certificate fired on an elementary integrand: %+v (%s)", cert, why)
		}
	})
	declines := []struct {
		name  string
		f     *AlgebraicFunction
		T     *polynomial.RationalFunc
		field *polynomial.DifferentialField
		want  string
	}{
		{"exponential base", sfCoeffTimesY(sfConst(1, 1).Div(t1), extX2), t1,
			mrcLogField(D, extX2, polynomial.ExtensionExp), "not a logarithmic monomial"},
		{"repeated pole", sfCoeffTimesY(sfConst(1, 1).Div(t1.Mul(t1)), extX2), t1.Mul(t1), field, "squarefree"},
		{"non-squarefree radicand", sfCoeffTimesY(sfConst(1, 1).Div(t1.Add(sfConst(1, 1))),
			sfQuadraticExtension(t1.Mul(t1).Mul(t1.Add(x)), "t1", "y2")), t1.Add(sfConst(1, 1)),
			mrcLogField(D, sfQuadraticExtension(t1.Mul(t1).Mul(t1.Add(x)), "t1", "y2"), polynomial.ExtensionLog), "radicand"},
		{"pole off the denominator", sfCoeffTimesY(sfConst(1, 1).Div(t1.Mul(t1.Add(sfConst(1, 1)))), extX2), t1, field, "k[θ][y]"},
	}
	for _, c := range declines {
		t.Run("declines: "+c.name, func(t *testing.T) {
			cert, why := certifyMixedResultantCriterion(c.f, mrcPolyInT(t, c.T, "t1"), D, c.field)
			if cert != nil || !strings.Contains(why, c.want) {
				t.Fatalf("got cert=%v why=%q, want a decline mentioning %q", cert, why, c.want)
			}
		})
	}
	t.Run("declines: an algebraic generator in k", func(t *testing.T) {
		y1 := sfVar("y1")
		Dy := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
			"x": polynomial.NewRationalOne(), "t1": sfConst(1, 1).Div(x),
			"y1": sfConst(1, 2).Div(y1),
		}}
		ext := sfQuadraticExtension(t1.Add(y1), "t1", "y2")
		fld := mrcLogField(Dy, ext, polynomial.ExtensionLog)
		fld.Extensions = append([]*polynomial.Extension{{Var: "y1", Type: polynomial.ExtensionAlgebraic}}, fld.Extensions...)
		f := sfCoeffTimesY(sfConst(1, 1).Div(t1), ext)
		cert, why := certifyMixedResultantCriterion(f, mrcPolyInT(t, t1, "t1"), Dy, fld)
		if cert != nil || !strings.Contains(why, "y1") {
			t.Fatalf("got cert=%v why=%q, want a decline naming y1", cert, why)
		}
	})
}

// End to end through the public string API: the certificate must reach "Non-elementary integral"
// with proved semantics, and must never fire on an elementary integrand.
func TestMixedResultantCriterion_EndToEnd(t *testing.T) {
	proved := []string{
		// Bronstein 1990 p.139 (§7 of the reading notes): R = θ³z³ + (θ + 1)³ over Q(x)(e^x).
		"log(1+exp(x))^(1/3)/(1+log(1+exp(x)))",
		// The p.147 example as PRINTED, numerator (x²+x+1)·sqrt(x+log x): a residue
		// (4x² − 2)/(2x² − x − 1) is not constant (checked independently with sympy).
		"((x^2+x+1)*sqrt(x+log(x))+(3*x+1)*log(x)+3*x^2+x)/((x*log(x)+x^2)*sqrt(x+log(x))+x^2*log(x)+x^3)",
		"sqrt(x^2+log(x))/log(x)",
		"log(x)^(1/3)/(1+log(x))",
		"sqrt(log(1+exp(x)))/(1+log(1+exp(x)))",
		"sqrt(x+log(x))/(x*log(x))",
	}
	// The public text prints "Non-elementary integral" only for a proved verdict
	// (publicIntegrationText); an undecided outcome prints "Undecided: ...".
	for _, expr := range proved {
		text, err := polynomial.IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if strings.TrimSpace(text) != "Non-elementary integral" {
			t.Errorf("%s: got %q, want the proved verdict \"Non-elementary integral\"", expr, text)
		}
	}
	// Elementary integrands of the same shapes. The first four are derivatives of
	// c·log((y − β)/(y + β)) or 2·log(y + x); proved_elementary is required for those, and only
	// "not proved non-elementary" for the rest, whose answers the engine does not yet verify or find.
	verified := []string{
		"(1-2*log(x))/(log(x)*sqrt(x^2+log(x)))",
		"(-2*x*log(x)+x+1)/(x*sqrt(x^2+2*x+log(x)+1)*log(x))",
		"(2*log(x)+1)/(x*sqrt(x^2*log(x)+1)*log(x))",
		"(2*x*sqrt(x+log(x))+x+1)/(x*(x*sqrt(x+log(x))+x+log(x)))",
	}
	for _, expr := range verified {
		out, err := polynomial.IntegrateExpr(expr, "x", nil)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if out.Semantics != polynomial.IntegrationSemanticProvedElementary || strings.Contains(out.Formatted, "Non-elementary") {
			t.Errorf("%s: got %q (%s), want a proved elementary answer", expr, out.Formatted, out.Semantics)
		}
	}
	notNonElementary := []string{
		// Bronstein 1990 p.134: -2/sqrt(x + log x).
		"(x+1)/((x*log(x)+x^2)*sqrt(x+log(x)))",
		// The p.147 example CORRECTED to (x+1)²·sqrt(x+log x): R = P·z³(z − 2), constant ratios.
		"((x^2+2*x+1)*sqrt(x+log(x))+(3*x+1)*log(x)+3*x^2+x)/((x*log(x)+x^2)*sqrt(x+log(x))+x^2*log(x)+x^3)",
		"log(x)^(1/3)/(x*(1+log(x)))",
		"exp(x)*sqrt(log(1+exp(x)))/((1+exp(x))*(1+log(1+exp(x))))",
		"1/(3*x*(log(x)-log(x)^(2/3)))",
	}
	for _, expr := range notNonElementary {
		text, err := polynomial.IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if strings.Contains(text, "Non-elementary") {
			t.Errorf("%s: got %q on an elementary integrand", expr, text)
		}
	}
}
