package algebraic

// Unit tests for the five gaps behind int((c+d/x)^3/(a+b/x)^(5/2), x) hanging and
// int(1/(2+5/x)^(5/2), x) answering "Non-elementary integral". The end-to-end pins live in
// polynomial/rational_radicand_quadratic_family_test.go and
// rational_radicand_quadratic_rendered_test.go. Sources (Raab-Singer, "Integration in Finite
// Terms: Fundamental Sources", Trager's thesis), read off the page images in Trager/images:
//
//	Ch.2 printed p.245-246  integral iff the monic minimal polynomial is over K[x]; start the
//	                        integral-basis iteration from [1, ŷ, ..., ŷ^(n-1)], ŷ = d·y integral
//	Ch.2 §2.3 pp.253-254    normalising at infinity must not disturb the global basis
//	Ch.4 p.266, Cor 4.6     Hermite works with sum A_i w_i / D, D ∈ K[x]; remainder has simple poles
//	Ch.5 Thm 5.2, p.275     residues r·g/D' at SIMPLE roots of D

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// rrmRat builds a K(x) element from an expression without radicals; free symbols other than x
// become symbolic constants.
func rrmRat(t *testing.T, src string) *polynomial.RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs[0])
	}
	num, den, err := polynomial.NewFieldBuilder("x").BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	n, err := polynomial.PolyOverFieldToRationalFuncMultivariate(num)
	if err != nil {
		t.Fatalf("convert %q: %v", src, err)
	}
	d, err := polynomial.PolyOverFieldToRationalFuncMultivariate(den)
	if err != nil {
		t.Fatalf("convert %q: %v", src, err)
	}
	return n.Div(d)
}

// rrmRadicalExt is y^n = R(x) with R given as an expression.
func rrmRadicalExt(t *testing.T, n int, radicand string) *AlgebraicExtension {
	t.Helper()
	yn := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n)
	return NewAlgebraicExtension(yn.Add(polynomial.NewPolyOverFieldConst(rrmRat(t, radicand).Neg())), "x", "y")
}

func rrmMonomial(ext *AlgebraicExtension, c *polynomial.RationalFunc, exp int) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, c, exp), ext)
}

// rrmFreeOfX reports that r does not involve x at all (a nonzero constant of K).
func rrmFreeOfX(r *polynomial.RationalFunc) bool {
	return r != nil && !r.IsZero() && !polyMVContainsVar(r.Num, "x") && !polyMVContainsVar(r.Den, "x")
}

// rrmIsElementIntegral checks integrality directly from the characteristic data: for the
// degree-2 and degree-3 radicals used here, norm and trace (and, for n=3, the norm of the
// square) having no x in their denominators is necessary; together with the explicit
// d·y / y membership checks below it pins the basis.
func rrmIsElementIntegral(t *testing.T, ext *AlgebraicExtension, g *AlgebraicFunction) bool {
	t.Helper()
	norm, err := g.Norm()
	if err != nil {
		t.Fatalf("norm of %v: %v", g, err)
	}
	tr, err := ext.Trace(g)
	if err != nil {
		t.Fatalf("trace of %v: %v", g, err)
	}
	return !polyMVContainsVar(norm.Den, "x") && !polyMVContainsVar(tr.Den, "x")
}

func TestIntegralGeneratorScaleIsLeastIntegralMultiplier(t *testing.T) {
	for _, tc := range []struct {
		n        int
		radicand string
		want     string
	}{
		{2, "(2*x+5)/x", "x"},
		{2, "(a*x+b)/x", "x"},
		{2, "1/x^3", "x^2"},
		{2, "(x+1)/(x^2*(x-1))", "x*(x-1)"},
		{3, "(x+1)/x^2", "x"},
		{3, "1/x^4", "x^2"},
		{2, "x^2+1", "1"},
	} {
		ext := rrmRadicalExt(t, tc.n, tc.radicand)
		d, err := integralGeneratorScale(ext)
		if err != nil {
			t.Fatalf("y^%d = %s: %v", tc.n, tc.radicand, err)
		}
		if ratio := d.Div(rrmRat(t, tc.want)); !rrmFreeOfX(ratio) {
			t.Fatalf("y^%d = %s: least integral multiplier = %v, want %s (up to a constant)", tc.n, tc.radicand, d, tc.want)
		}
	}
}

// Before the fix the basis for y^2 = (2x+5)/x was {1, y}: y itself (not integral, it has a
// pole over x = 0) counted as integral and x·y was the second element's multiple x²·y.
func TestComputeIntegralBasisRationalRadicandSpansIntegralClosure(t *testing.T) {
	for _, tc := range []struct {
		n        int
		radicand string
		scale    string // least d with d·y integral
	}{
		{2, "(2*x+5)/x", "x"},
		{2, "(a*x+b)/x", "x"},
		{2, "1/x^3", "x^2"},
		{3, "(x+1)/x^2", "x"},
		{3, "1/x^4", "x^2"},
		{3, "(2*x+3)/x", "x"},
		{3, "(a*x+b)/x", "x"},
		{3, "(x^2+1)/x", "x"},
	} {
		ext := rrmRadicalExt(t, tc.n, tc.radicand)
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("y^%d = %s: %v", tc.n, tc.radicand, err)
		}
		for i, w := range basis.Elements {
			if !rrmIsElementIntegral(t, ext, w) {
				t.Fatalf("y^%d = %s: basis element %d = %v is not integral", tc.n, tc.radicand, i, w)
			}
		}
		yHat := rrmMonomial(ext, rrmRat(t, tc.scale), 1)
		if ok, err := IsIntegral(basis, yHat); err != nil || !ok {
			t.Fatalf("y^%d = %s: the integral element (%s)·y is not in the basis span (ok=%v err=%v); basis=%v",
				tc.n, tc.radicand, tc.scale, ok, err, basis.Elements)
		}
		y := rrmMonomial(ext, polynomial.NewRationalOne(), 1)
		if ok, err := IsIntegral(basis, y); err != nil || ok {
			t.Fatalf("y^%d = %s: y has a pole over x = 0 but is reported integral (ok=%v err=%v)", tc.n, tc.radicand, ok, err)
		}
	}
}

func TestNormalizeIntegralBasisAtInfinityKeepsTheGlobalModule(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "(2*x+5)/x")
	in := []*AlgebraicFunction{
		rrmMonomial(ext, polynomial.NewRationalOne(), 0),
		rrmMonomial(ext, rrmRat(t, "x"), 1),
	}
	out, orders, _, err := NormalizeIntegralBasisAtInfinity(ext, in, false)
	if err != nil {
		t.Fatalf("normalize: %v", err)
	}
	for i := range in {
		if out[i].Rep.String() != in[i].Rep.String() {
			t.Fatalf("element %d was rescaled from %v to %v; a global integral basis may only change unimodularly (Trager §2.3)", i, in[i], out[i])
		}
	}
	if orders[0].Cmp(big.NewRat(0, 1)) != 0 || orders[1].Cmp(big.NewRat(-1, 1)) != 0 {
		t.Fatalf("infinity orders = %v, want [0 -1] (x·y ~ sqrt(2)·x at both places over ∞)", orders)
	}
}

func TestQuadraticMultipleOfGeneratorIsIntegral(t *testing.T) {
	for _, tc := range []struct {
		radicand, coeff string
		want            bool
	}{
		{"x^2+1", "x/2", true},
		{"x^2+1", "x^2/(2*(x+1))", false},
		{"(2*x+5)/x", "x", true},
		{"(2*x+5)/x", "1", false},
		{"(2*x+5)/x", "x*(x-5)/(8*(2*x+5))", false},
		{"(a*x+b)/x", "x/a", true},
	} {
		ext := rrmRadicalExt(t, 2, tc.radicand)
		if got := quadraticMultipleOfGeneratorIsIntegral(rrmRat(t, tc.coeff), ext); got != tc.want {
			t.Fatalf("(%s)·y with y^2 = %s: integral = %v, want %v", tc.coeff, tc.radicand, got, tc.want)
		}
	}
}

// The post-Hermite smoothing step may only subtract derivatives of INTEGRAL functions, so the
// finite polar part of the Hermite remainder (simple poles, Trager Cor 4.6) is preserved.
func TestReduceQuadraticPolynomialRemainderOnlySubtractsIntegralCorrections(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")
	declines := []struct{ radicand, coeff string }{
		// The false-non-elementary instance: Hermite remainder of ∫(2+5/x)^(-5/2) dx.
		{"(2*x+5)/x", "(x-5)/(8*x+20)"},
		// Rational B with a simple pole at an unramified place.
		{"x^2+1", "x/(x+1)"},
	}
	for _, tc := range declines {
		ext := rrmRadicalExt(t, 2, tc.radicand)
		h := rrmMonomial(ext, rrmRat(t, tc.coeff), 1)
		if _, _, ok := reduceQuadraticPolynomialRemainder(h, ext, D); ok {
			t.Fatalf("h = (%s)·y, y^2 = %s: smoothing applied although (x/2)·B·y is not integral", tc.coeff, tc.radicand)
		}
	}

	// A polynomial remainder, where (x/2)·y is integral: h = y on y^2 = x^3+1 is still split as
	// D((x/2)·y) + (2Z − xZ')/(4y). (Quadratic radicands never reach this step: isArcsinhPattern
	// claims every A(x)·y there.)
	ext := rrmRadicalExt(t, 2, "x^3+1")
	h := rrmMonomial(ext, polynomial.NewRationalOne(), 1)
	g, newH, ok := reduceQuadraticPolynomialRemainder(h, ext, D)
	if !ok {
		t.Fatal("h = y, y^2 = x^3+1: smoothing no longer applied to a polynomial remainder")
	}
	gd, err := g.Deriv(D)
	if err != nil {
		t.Fatal(err)
	}
	if diff := gd.Add(newH).Add(h.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))); diff.Rep != nil && !diff.Rep.IsZero() {
		t.Fatalf("D(g) + h' != h: residual %v", diff)
	}
}

func TestNormalizeQuadraticSquarefreeMakesTheRadicandAPolynomial(t *testing.T) {
	constantsOnly := polynomial.CreateBaseDiffOperator("x")
	bVaries := polynomial.CreateBaseDiffOperator("x")
	bVaries.VarDeriv["b"] = polynomial.NewRationalOne()

	type want int
	const (
		declined want = iota
		normalised
	)
	for _, tc := range []struct {
		radicand string
		D        *polynomial.DiffOperator
		want     want
		scale    string // y_old = scale · y_new
	}{
		{"(2*x+5)/x", nil, normalised, "1/x"},
		{"(a*x+b)/x", constantsOnly, normalised, "1/x"},
		{"(x+1)/(x^2*(x-1))", nil, normalised, "1/(x*(x-1))"},
		{"x^2*(x+1)", nil, normalised, "x"},  // the original square-extraction case
		{"(a*x+b)/x", nil, declined, ""},     // no derivation: parameters cannot be told from generators
		{"(a*x+b)/x", bVaries, declined, ""}, // b is a generator of the tower, not a constant
		{"x^2+1", nil, declined, ""},         // already squarefree and polynomial
	} {
		ext := rrmRadicalExt(t, 2, tc.radicand)
		scale, newExt, ok, err := normalizeQuadraticSquarefree(ext, tc.D)
		if err != nil {
			t.Fatalf("y^2 = %s: %v", tc.radicand, err)
		}
		if (tc.want == normalised) != ok {
			t.Fatalf("y^2 = %s: normalised = %v, want %v", tc.radicand, ok, tc.want == normalised)
		}
		if !ok {
			continue
		}
		if ratio := scale.Div(rrmRat(t, tc.scale)); !rrmFreeOfX(ratio) {
			t.Fatalf("y^2 = %s: scale = %v, want %s (up to a constant)", tc.radicand, scale, tc.scale)
		}
		newRad := newExt.MinimalPoly.Const.Neg()
		if polyMVContainsVar(newRad.Den, "x") {
			t.Fatalf("y^2 = %s: normalised radicand %v still has a denominator in x", tc.radicand, newRad)
		}
		// y_old^2 = scale^2 · y_new^2 must reproduce the original radicand exactly.
		if back := scale.Mul(scale).Mul(newRad).Sub(rrmRat(t, tc.radicand)); !back.IsZero() {
			t.Fatalf("y^2 = %s: scale^2 · %v != radicand (difference %v)", tc.radicand, newRad, back)
		}
	}
}

// Over a parametric K the coordinates must be cancelled in K[x]; before, one step on these
// left (a·x+b)^9 over a numerator divisible by (a·x+b)^6 and Hermite declared a stall.
func TestHermiteReduceCancelsCoordinatesOverParametricK(t *testing.T) {
	for _, src := range []string{
		"(c*x+2)^3*sqrt(a*x^2+b*x)/(a*x+b)^4",
		"(c*x+d)^3*sqrt(a*x^2+b*x)/(a*x+b)^4",
		"(c*x+d)^3*sqrt(a*x^2+b*x)/(a*x+b)^5",
		"(3*x+2)^3*sqrt(2*x^2+5*x)/(2*x+5)^4",
	} {
		parsed, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatal(errs[0])
		}
		builder := polynomial.NewFieldBuilder("x")
		num, den, err := builder.BuildFraction(parsed)
		if err != nil {
			t.Fatalf("%s: %v", src, err)
		}
		top := builder.Field.GetTopExtension()
		ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("%s: %v", src, err)
		}
		f, err := rationalToAlgebraicFunction(num, den, ext)
		if err != nil {
			t.Fatalf("%s: %v", src, err)
		}
		// HermiteReduceWithField re-verifies f = D(v) + h exactly before returning.
		_, h, err := HermiteReduceWithField(f, basis, builder.Field.DerivOp, builder.Field)
		if err != nil {
			t.Fatalf("%s: Hermite reduction failed: %v", src, err)
		}
		coords, err := getCoordinates(h, basis, nil)
		if err != nil {
			t.Fatal(err)
		}
		hDen, _, err := prepareHermiteData(coords, "x", builder.Field)
		if err != nil {
			t.Fatal(err)
		}
		sq, err := polynomial.Squarefree(hDen)
		if err != nil {
			t.Fatal(err)
		}
		if m := multiplicityMeasureFromSquarefreeFactors(sq); m != 0 {
			t.Fatalf("%s: Hermite remainder denominator %v is not squarefree (measure %d)", src, hDen, m)
		}
	}
}

func TestComposeBaseVarRationalAgreesWithGenericSubstitution(t *testing.T) {
	sub := rrmRat(t, "b/(t^2-a)")
	for _, src := range []string{
		"(c*x^2+d*x+1)/(a*x+b)",
		"(c*x+d)^3/(a*x+b)^2",
		"x/(a*x^3+b)",
		"c/(x+1)",
		"c*d",
	} {
		r := rrmRat(t, src)
		fast, ok := composeBaseVarRational(r, "x", sub)
		if !ok {
			t.Fatalf("%s: composition declined", src)
		}
		slow, err := substituteRationalWithMap(r, map[string]*polynomial.RationalFunc{"x": sub})
		if err != nil {
			t.Fatal(err)
		}
		if diff := fast.Sub(slow); !diff.IsZero() {
			t.Fatalf("%s at x = b/(t^2-a): composition %v differs from substitution %v", src, fast, slow)
		}
	}
	// A substitution that still mentions x is not a composition in K[x].
	if _, ok := composeBaseVarRational(rrmRat(t, "x+1"), "x", rrmRat(t, "x^2")); ok {
		t.Fatal("composition accepted a substitution that mentions the base variable")
	}
}

// Cubic models need more than d·y: ŷ = d·y has ŷ³ = d³·R with a square factor, and the
// Ford-Zassenhaus iteration must find ŷ²/p. Before, y³ = (x+1)/x² made the iteration mark
// progress with nothing new and fail with "cycled without discriminant descent".
func TestComputeIntegralBasisCubicRationalRadicandFindsTheFullClosure(t *testing.T) {
	for _, tc := range []struct {
		radicand string
		extra    string // coefficient c with c·y² integral but not in the K[x]-span of 1, ŷ, ŷ²
	}{
		{"1/x^4", "x^3"},   // ŷ = x²y, ŷ³ = x², ŷ²/x = x³y²
		{"(2*x+3)/x", "x"}, // ŷ = xy, ŷ³ = x²(2x+3), ŷ²/x = xy²
		{"(x^2+1)/x", "x"}, // ŷ = xy, ŷ³ = x²(x²+1)
		{"(a*x+b)/x", "x"}, // parametric; needed exact multivariate division (polyMVQuoRem)
	} {
		ext := rrmRadicalExt(t, 3, tc.radicand)
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("y^3 = %s: %v", tc.radicand, err)
		}
		g := rrmMonomial(ext, rrmRat(t, tc.extra), 2)
		if ok, err := IsIntegral(basis, g); err != nil || !ok {
			t.Fatalf("y^3 = %s: the integral element (%s)·y^2 is not in the basis span (ok=%v err=%v); basis=%v",
				tc.radicand, tc.extra, ok, err, basis.Elements)
		}
	}
}

// Trager Ch.2 (printed p.245): integral iff the whole characteristic polynomial is over K[x].
// (1+y)/x on y^2 = 1-x^2 has norm 1 but trace 2/x; the old norm-only test accepted it.
func TestElementIntegralityNeedsEveryPowerTrace(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "1-x^2")
	sums, err := NewtonSums(ext.MinimalPoly, 4)
	if err != nil {
		t.Fatal(err)
	}
	g := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(rrmRat(t, "1/x")).Add(
			polynomial.NewPolyOverFieldMonomial(ext.ExtVar, rrmRat(t, "1/x"), 1)), ext)
	if norm, err := g.Norm(); err != nil || polyMVContainsVar(norm.Den, "x") {
		t.Fatalf("precondition: Norm((1+y)/x) = %v should be a polynomial (err %v)", norm, err)
	}
	if ok, err := elementIsIntegralByPowerTraces(g, sums, 2, "x"); err != nil || ok {
		t.Fatalf("(1+y)/x on y^2 = 1-x^2 reported integral (ok=%v err=%v)", ok, err)
	}
	h := rrmMonomial(ext, rrmRat(t, "x+1"), 1)
	if ok, err := elementIsIntegralByPowerTraces(h, sums, 2, "x"); err != nil || !ok {
		t.Fatalf("(x+1)·y reported non-integral (ok=%v err=%v)", ok, err)
	}
}

// The norm of a nonzero element must not vanish. Over Q(a,b), Norm((1/a^2)·y) on y^3 = ax+b
// came back 0: polyMVQuoRem dropped non-numeric coefficients and reported (ax+b) ÷ a^6 as an
// exact division with quotient 0.
func TestNormOverParametricDenominatorsIsNonzero(t *testing.T) {
	for _, radicand := range []string{"a*x+b", "(a*x+b)/x"} {
		ext := rrmRadicalExt(t, 3, radicand)
		for _, c := range []string{"1/a^2", "x/a^2", "b/(a*c)"} {
			g := rrmMonomial(ext, rrmRat(t, c), 1)
			norm, err := g.Norm()
			if err != nil {
				t.Fatal(err)
			}
			// Norm(c·y) = c^3·R for y^3 = R.
			want := rrmRat(t, "("+c+")^3*("+radicand+")")
			if diff := norm.Sub(want); !diff.IsZero() {
				t.Fatalf("y^3 = %s: Norm((%s)·y) = %v, want %v", radicand, c, norm, want)
			}
		}
	}
}

// Residues at infinity do not depend on the generator; for a rational-coefficient model they
// are computed through ŷ = d·y. Before, the missing monic reciprocal model returned "no
// residues" (nil, nil). y/x on y^2 = (2x+5)/x tends to sqrt(2)/x at the two places over ∞, so
// its residues there are ∓sqrt(2): R_inf(z) is a multiple of z^2 − 2.
func TestResiduesAtInfinityForRationalCoefficientModel(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "(2*x+5)/x")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	h := rrmMonomial(ext, rrmRat(t, "1/x"), 1)
	rz, err := computeResiduePolynomialAtInfinity(h, basis, D, nil)
	if err != nil {
		t.Fatalf("residues at infinity not computed: %v", err)
	}
	if rz == nil || rz.Degree() != 2 || rz.Const == nil {
		t.Fatalf("R_inf(z) = %v; want a multiple of z^2 − 2", rz)
	}
	if ratio := rz.Const.Div(rz.LeadingCoeff()); !ratio.Sub(polynomial.NewRationalConst(big.NewRat(-2, 1))).IsZero() {
		t.Fatalf("R_inf(z) = %v; want a multiple of z^2 − 2", rz)
	}
	for term := rz.Head; term != nil; term = term.Next {
		if term.Exp == 1 && term.Coeff != nil && !term.Coeff.IsZero() {
			t.Fatalf("R_inf(z) = %v: the residues at the two places over ∞ must be opposite", rz)
		}
	}

	// The Hermite remainder of ∫(2+5/x)^(-5/2) dx tends to sqrt(2)/8 at ∞: f dx has DOUBLE
	// poles there, residues are not values of x·f, and the answer must be "undecided" — the
	// Eq. 4.11 samples used to interpolate a constant and report no residues (the true ones
	// are ±25·sqrt(2)/32).
	double := rrmMonomial(ext, rrmRat(t, "(x-5)/(8*x+20)"), 1)
	if rz, err := computeResiduePolynomialAtInfinity(double, basis, D, nil); err == nil {
		t.Fatalf("double pole at ∞: got R_inf = %v with no error; want an undecided error", rz)
	}
}

// Trager Ch.5 Thm 5.2 needs simple roots of the pole denominator. A remainder with a double
// pole at a ramified place makes R(z) vanish identically; that must be a typed decline, not an
// empty log part (which the caller reads as "non-elementary").
func TestIdenticallyZeroResiduePolynomialDeclines(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "(2*x+5)/x")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	// The remainder the unguarded smoothing step produced: double pole over x = -5/2.
	bad := rrmMonomial(ext, rrmRat(t, "(4*x^2-35*x-75)/(64*x^2+320*x+400)"), 1)
	_, err = integrateLogPartCore(bad, basis, polynomial.CreateBaseDiffOperator("x"), nil, nil, nil, false)
	if !errors.Is(err, ErrResiduePolynomialDegenerate) {
		t.Fatalf("log part on a non-simple-pole remainder: err = %v, want ErrResiduePolynomialDegenerate", err)
	}
	if errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatal("a degenerate residue polynomial must not be reported as a non-elementary log part")
	}
}

// The normalised-model branch must hand the whole outcome back, not only the rational and
// log parts: ∫dx/sqrt(x(x^3+1)) (elliptic) written on y^2 = (x^3+1)/x used to come back as
// IsElementary=false with no remainder and no certificate.
func TestNormalisedModelBranchKeepsTheOutcome(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "(x^3+1)/x")
	f := rrmMonomial(ext, rrmRat(t, "1/(x^3+1)"), 1) // = 1/(x·y) = 1/sqrt(x(x^3+1))
	res, err := IntegrateWithField(f, nil, polynomial.CreateBaseDiffOperator("x"), nil)
	if err != nil {
		t.Skipf("integration declined with an error (acceptable): %v", err)
	}
	if res == nil {
		t.Fatal("nil result")
	}
	if res.IsElementary {
		t.Fatalf("∫dx/sqrt(x(x^3+1)) reported elementary: %+v", res)
	}
	if res.NonElementaryRemainder == nil && res.Certificate == nil {
		t.Fatal("non-elementary outcome lost its remainder and certificate across the normalisation")
	}
	if res.NonElementaryRemainder != nil && res.NonElementaryRemainder.Extension != ext {
		t.Fatal("remainder was not mapped back to the original model")
	}
}

// Exact Laurent residues of y-free differentials, used at any pole order (the branch-series
// route reads a finite window and declined dx on y^2 = x^3+x at infinity).
func TestRationalLaurentResidue(t *testing.T) {
	for _, tc := range []struct {
		r    string
		a    int64
		want *big.Rat
	}{
		{"1/x", 0, big.NewRat(1, 1)},
		{"1/x^2", 0, big.NewRat(0, 1)},
		{"(x+1)/x^2", 0, big.NewRat(1, 1)},
		{"1/(x*(x-1))", 1, big.NewRat(1, 1)},
		{"1/(x*(x-1))", 0, big.NewRat(-1, 1)},
		{"3/(x-2)^3+5/(x-2)", 2, big.NewRat(5, 1)},
		{"x^2/(x-1)^2", 1, big.NewRat(2, 1)},
		{"x^3+1", 0, big.NewRat(0, 1)},
	} {
		got, ok := rationalLaurentResidue(rrmRat(t, tc.r), "x", big.NewRat(tc.a, 1))
		if !ok || got.Cmp(tc.want) != 0 {
			t.Fatalf("Res_{x=%d} %s = %v (ok=%v), want %v", tc.a, tc.r, got, ok, tc.want)
		}
	}
}
