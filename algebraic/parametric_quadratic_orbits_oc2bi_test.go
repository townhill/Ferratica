package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-oc2bi. On a conic y^2 = M(x) over K = Q(params), Trager's residue polynomial
// R(z) can split into several INDEPENDENT quadratic orbits. Three gaps made the exact core decline
// such integrals (all three sources: Trager Ch.5 §5.2-5.3, printed pp.276-278):
//
//  1. Merged tangents. Two places of one orbit over two linear poles were each globalized as a
//     tangent line and merged by their product, whose divisor is 2·D_z, while the coefficient stayed
//     z (the repro y^2 = (a-b)x^2 + b, f = -y/(x^3-x), orbit 4z^2 = a at (±1, -2z)). Now the local
//     blocks are used when they are lucky generators (quadraticLocalBlocksAreGenerators), and a
//     merged tangent product gets the coefficient z/m (quadraticMergedTangentRootCoefficient).
//  2. Unsplit orbits. Over Q(params) R(z) = (z^2-a)(z^2-(a+1)) came back as one "irreducible"
//     quartic; it is now split by the per-pole factors of formula (7)
//     (splitParametricResidueOrbitsByPoles).
//  3. Residues at infinity. The finite terms' poles at infinity cancel between conjugates, so the
//     residues of h·dx at the two places over x = ∞ need their own block
//     (completeQuadraticLogPartAtInfinity).
//
// Every elementary result below is re-verified here independently of the core's own gate:
// D(rational part) + Σ dlog(log terms) must equal the integrand exactly in K(x,y).

type oc2biConic struct {
	ext   *AlgebraicExtension
	basis *IntegralBasis
	D     *polynomial.DiffOperator
	field *polynomial.DifferentialField
}

func oc2biVar(name string) *polynomial.PolyMV { return polynomial.NewPolyVar(name) }

func oc2biInt(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }

// oc2biCurve builds y^2 = m(x) over K = Q(params) with d/dx, the parameters marked constant the
// way the pipeline marks them (DiffOperator.ConstantVars).
func oc2biCurve(t *testing.T, m *polynomial.PolyMV, params ...string) oc2biConic {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(m, oc2biInt(1)).Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	field := polynomial.NewDifferentialField("x")
	D := polynomial.CreateBaseDiffOperator("x")
	if D.ConstantVars == nil {
		D.ConstantVars = map[string]bool{}
	}
	for _, p := range params {
		field.DerivOp.VarDeriv[p] = polynomial.NewRationalZero()
		D.VarDeriv[p] = polynomial.NewRationalZero()
		D.ConstantVars[p] = true
	}
	mPoly := polynomial.PolyMVToPolyOverField(m, "x")
	mPrime, err := polynomial.PolyOverFieldToRationalFuncMultivariate(formalDerivativePolyOverField(mPoly))
	if err != nil {
		t.Fatalf("m': %v", err)
	}
	D.VarDeriv["y"] = mPrime.Div(polynomial.NewRationalFunc(oc2biInt(2).Mul(oc2biVar("y")), oc2biInt(1)))
	return oc2biConic{ext: ext, basis: basis, D: D, field: field}
}

// oc2biYOver is (num/den)·y.
func oc2biYOver(c oc2biConic, num, den *polynomial.PolyMV) *AlgebraicFunction {
	return NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(num, den), 1), c.ext)
}

// oc2biIntegrateElementary runs the core and re-verifies D(g) + Σ dlog(terms) = f exactly.
func oc2biIntegrateElementary(t *testing.T, c oc2biConic, f *AlgebraicFunction) *IntegrationResult {
	t.Helper()
	res, err := IntegrateWithField(f, c.basis, c.D, c.field)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if res == nil || !res.IsElementary {
		reason := ""
		if res != nil && res.Certificate != nil {
			reason = res.Certificate.Reason
		}
		t.Fatalf("expected an elementary result, got non-elementary (%s)", reason)
	}
	if len(res.LogTerms) == 0 {
		t.Fatal("expected a logarithmic part")
	}
	remainder, ok := logPartRemainderAfterTerms(f, res.LogTerms, c.basis, c.D, c.field)
	if !ok || remainder == nil {
		t.Fatal("could not differentiate the returned log terms")
	}
	if res.RationalPart != nil && res.RationalPart.Rep != nil && !res.RationalPart.Rep.IsZero() {
		dg, err := res.RationalPart.Deriv(c.D)
		if err != nil {
			t.Fatalf("D(rational part): %v", err)
		}
		remainder = remainder.Add(dg.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	}
	if !algebraicFunctionIsZeroInField(remainder, c.field) {
		t.Fatalf("D(g) + Σ dlog(terms) != f; remainder %v; terms %+v", remainder, res.LogTerms)
	}
	return res
}

// oc2biRootSumTerms returns the RootSum terms keyed by their residue polynomial's string.
func oc2biRootSumTerms(res *IntegrationResult) map[string]LogTerm {
	out := map[string]LogTerm{}
	for _, lt := range res.LogTerms {
		if lt.CoeffPoly != nil && lt.CoeffPoly.Degree() >= 1 {
			out[lt.CoeffPoly.String()] = lt
		}
	}
	return out
}

func oc2biCoeffString(lt LogTerm) string {
	if lt.RootCoeffPoly == nil {
		return "z"
	}
	return lt.RootCoeffPoly.String()
}

// The reproduction from the bead: the two orbits z^2 = b (place (0, z), tangent y - z, divisor
// 2·(0,z) - ∞1 - ∞2, coefficient z/2) and 4z^2 = a (places (±1, -2z), secant y + 2z, divisor
// (1,-2z) + (-1,-2z) - ∞1 - ∞2, coefficient z).
func TestOc2bi_TwoIndependentParametricOrbits(t *testing.T) {
	a, b, x := oc2biVar("a"), oc2biVar("b"), oc2biVar("x")
	c := oc2biCurve(t, a.Sub(b).Mul(x.Mul(x)).Add(b), "a", "b")
	f := oc2biYOver(c, oc2biInt(-1), x.Mul(x).Mul(x).Sub(x))
	res := oc2biIntegrateElementary(t, c, f)
	terms := oc2biRootSumTerms(res)
	if len(terms) != 2 {
		t.Fatalf("expected one RootSum per orbit, got %d: %+v", len(terms), res.LogTerms)
	}
	for key, lt := range terms {
		arg := lt.AlgArgument.String()
		switch {
		case strings.Contains(key, "b"):
			if oc2biCoeffString(lt) != "(1/2)*z" || arg != "y - z" {
				t.Fatalf("orbit %s: want (z/2)·log(y - z), got %s·log(%s)", key, oc2biCoeffString(lt), arg)
			}
		case strings.Contains(key, "a"):
			if oc2biCoeffString(lt) != "z" || arg != "y + 2*z" {
				t.Fatalf("orbit %s: want z·log(y + 2z), got %s·log(%s)", key, oc2biCoeffString(lt), arg)
			}
		default:
			t.Fatalf("unexpected orbit %s", key)
		}
	}
}

// Variations of the family: an extra parameter in the numerator, other poles (x = 0, ±2 on the same
// conic, again a lucky secant y - 8z through (±2, 8z)), three independent orbits on y^2 = x^2 + a,
// and the orbits whose finite terms need the infinity block (the two Euler examples of the bead).
func TestOc2bi_FamilyVariations(t *testing.T) {
	a, b, cc, x := oc2biVar("a"), oc2biVar("b"), oc2biVar("c"), oc2biVar("x")
	xx := x.Mul(x)
	cases := []struct {
		name     string
		m        *polynomial.PolyMV
		num, den *polynomial.PolyMV
		params   []string
		orbits   int
	}{
		{"numerator parameter", a.Sub(b).Mul(xx).Add(b), cc.Neg(), xx.Mul(x).Sub(x), []string{"a", "b", "c"}, 2},
		{"poles 0 and ±2", a.Sub(b).Mul(xx).Add(b), oc2biInt(1), x.Mul(xx.Sub(oc2biInt(4))), []string{"a", "b"}, 2},
		{"three orbits", xx.Add(a), oc2biInt(1), x.Mul(x.Sub(oc2biInt(1))).Mul(x.Add(oc2biInt(2))), []string{"a"}, 3},
		{"euler: sqrt(x^2+a)/(x(x-1))", xx.Add(a), oc2biInt(1), xx.Sub(x), []string{"a"}, 2},
		{"euler: sqrt(c x^2+b x+a)/(x(x-1))", cc.Mul(xx).Add(b.Mul(x)).Add(a), oc2biInt(1), xx.Sub(x), []string{"a", "b", "c"}, 2},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			c := oc2biCurve(t, tc.m, tc.params...)
			res := oc2biIntegrateElementary(t, c, oc2biYOver(c, tc.num, tc.den))
			finite := 0
			for _, lt := range res.LogTerms {
				// The infinity block is the conic's ExplicitQuadratic term; every other RootSum is
				// a finite orbit.
				if lt.CoeffPoly != nil && lt.CoeffPoly.Degree() >= 1 && !lt.ExplicitQuadratic {
					finite++
				}
			}
			if finite != tc.orbits {
				t.Fatalf("expected %d finite RootSum orbits, got %d: %+v", tc.orbits, finite, res.LogTerms)
			}
		})
	}
}

// One orbit whose two places are NOT on a common horizontal secant: on y^2 = x^2 - 3x + a the
// residues of y/((x-1)(x-2)) at (1, -z) and (2, z) form the orbit z^2 = a - 2, and y + z meets the
// conic at (2, -z), whose residue is -z. The tangent globalization stays, and the merged product of
// the two tangents carries the coefficient z/2. The places over x = ∞ carry the residues ∓1.
func TestOc2bi_MergedTangentProductGetsHalfCoefficient(t *testing.T) {
	a, x := oc2biVar("a"), oc2biVar("x")
	c := oc2biCurve(t, x.Mul(x).Sub(oc2biInt(3).Mul(x)).Add(a), "a")
	res := oc2biIntegrateElementary(t, c, oc2biYOver(c, oc2biInt(1), x.Mul(x).Sub(oc2biInt(3).Mul(x)).Add(oc2biInt(2))))
	var found bool
	for _, lt := range res.LogTerms {
		if lt.CoeffPoly == nil || lt.AlgArgument == nil || lt.AlgArgument.Degree() != 2 {
			continue
		}
		found = true
		// The completion prints quadratic orbits in bare-root form (explicitQuadraticOrbitDisplay):
		// z/2 over z² − (a−2) is the same sum as z over 4z² − (a−2), so the half coefficient shows
		// up as the leading coefficient 4 of the rescaled orbit.
		four := polynomial.NewRationalConst(big.NewRat(4, 1))
		bareHalf := oc2biCoeffString(lt) == "z" && lt.CoeffPoly.Degree() == 2 &&
			lt.CoeffPoly.LeadingCoeff() != nil && lt.CoeffPoly.LeadingCoeff().Sub(four).IsZero()
		if oc2biCoeffString(lt) != "(1/2)*z" && !bareHalf {
			t.Fatalf("merged tangent product must carry z/2 (or z over the orbit rescaled by 4), got %s over %v",
				oc2biCoeffString(lt), lt.CoeffPoly)
		}
	}
	if !found {
		t.Fatalf("expected the merged tangent product (y-degree 2) among %+v", res.LogTerms)
	}
}

// Numeric controls: the same shapes over Q keep integrating (the Q[z] orbits never enter the new
// parametric code paths).
func TestOc2bi_NumericControls(t *testing.T) {
	x := oc2biVar("x")
	xx := x.Mul(x)
	cases := []struct {
		name     string
		m        *polynomial.PolyMV
		num, den *polynomial.PolyMV
	}{
		{"repro at a=7, b=2", oc2biInt(5).Mul(xx).Add(oc2biInt(2)), oc2biInt(-1), xx.Mul(x).Sub(x)},
		{"three orbits at a=3", xx.Add(oc2biInt(3)), oc2biInt(1), x.Mul(x.Sub(oc2biInt(1))).Mul(x.Add(oc2biInt(2)))},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			c := oc2biCurve(t, tc.m)
			oc2biIntegrateElementary(t, c, oc2biYOver(c, tc.num, tc.den))
		})
	}
}

// splitParametricResidueOrbitsByPoles splits the unsplit quartic layer, and leaves an irreducible
// layer and a Q[z] layer exactly as they were.
func TestOc2bi_ResidueLayerSplitByPoles(t *testing.T) {
	a, x := oc2biVar("a"), oc2biVar("x")
	c := oc2biCurve(t, x.Mul(x).Add(a), "a")
	den := x.Mul(x).Sub(x)
	f := oc2biYOver(c, oc2biInt(1), den)
	Dpoly := polynomial.PolyMVToPolyOverField(den, "x")
	DPrime := formalDerivativePolyOverField(Dpoly)
	A := f.Scale(polynomial.NewRationalFunc(den, oc2biInt(1)))
	zPoly := func(coeffs ...*polynomial.RationalFunc) *polynomial.PolyOverField {
		p := polynomial.NewPolyOverFieldZero()
		for i, cf := range coeffs {
			if cf == nil || cf.IsZero() {
				continue
			}
			if i == 0 {
				p = p.Add(polynomial.NewPolyOverFieldConst(cf))
			} else {
				p = p.Add(polynomial.NewPolyOverFieldMonomial("z", cf, i))
			}
		}
		return p
	}
	rf := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, oc2biInt(1)) }
	// z^4 - (2a+1) z^2 + a^2 + a
	quartic := zPoly(rf(a.Mul(a).Add(a)), nil, rf(oc2biInt(2).Mul(a).Add(oc2biInt(1)).Neg()), nil, rf(oc2biInt(1)))
	got := splitParametricResidueOrbitsByPoles([]*polynomial.PolyOverField{quartic}, A, DPrime, Dpoly, c.basis, c.field)
	if len(got) != 2 {
		t.Fatalf("the quartic must split into two quadratic orbits, got %v", got)
	}
	prod := got[0].Mul(got[1])
	if !prod.Sub(quartic).IsZero() {
		t.Fatalf("the orbits %v do not multiply back to %v", got, quartic)
	}
	for _, q := range got {
		if q.Degree() != 2 {
			t.Fatalf("orbit %v is not quadratic", q)
		}
	}
	// An irreducible layer is returned unchanged (the same object).
	irreducible := zPoly(rf(a.Neg()), nil, rf(oc2biInt(1)))
	if out := splitParametricResidueOrbitsByPoles([]*polynomial.PolyOverField{irreducible}, A, DPrime, Dpoly, c.basis, c.field); len(out) != 1 || out[0] != irreducible {
		t.Fatalf("an irreducible orbit must be left alone, got %v", out)
	}
	// A layer in Q[z] is never touched.
	rational := zPoly(rf(oc2biInt(2)), nil, rf(oc2biInt(-3)), nil, rf(oc2biInt(1)))
	if out := splitParametricResidueOrbitsByPoles([]*polynomial.PolyOverField{rational}, A, DPrime, Dpoly, c.basis, c.field); len(out) != 1 || out[0] != rational {
		t.Fatalf("a Q[z] layer must be left alone, got %v", out)
	}
}

// quadraticLocalBlocksAreGenerators: the secant y + 2z through (±1, -2z) is lucky; the block y + z
// of the merged-tangent case is not (it also vanishes at (2, -z), a place of residue -z).
func TestOc2bi_LocalBlockLuckyTest(t *testing.T) {
	a, b, x := oc2biVar("a"), oc2biVar("b"), oc2biVar("x")
	one := polynomial.NewRationalOne()
	rf := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, oc2biInt(1)) }
	zrf := rf(oc2biVar("z"))
	block := func(c *polynomial.RationalFunc) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial("y", one, 1).Add(polynomial.NewPolyOverFieldConst(c))
	}

	lucky := oc2biCurve(t, a.Sub(b).Mul(x.Mul(x)).Add(b), "a", "b")
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).Add(polynomial.NewPolyOverFieldConst(rf(a).Div(rf(oc2biInt(4))).Neg()))
	twoZ := zrf.Mul(rf(oc2biInt(2)))
	blocks := []linearSupportBlock{
		{rho: rf(oc2biInt(1)), local: block(twoZ)},
		{rho: rf(oc2biInt(-1)), local: block(twoZ)},
	}
	if !quadraticLocalBlocksAreGenerators(P, blocks, lucky.ext, lucky.field) {
		t.Fatal("y + 2z through (±1, -2z) must be accepted as a lucky generator")
	}
	if quadraticLocalBlocksAreGenerators(P, blocks[:1], lucky.ext, lucky.field) {
		t.Fatal("with only one of its two zeros among the blocks, y + 2z must be rejected")
	}

	unlucky := oc2biCurve(t, x.Mul(x).Sub(oc2biInt(3).Mul(x)).Add(a), "a")
	P2 := polynomial.NewPolyOverFieldMonomial("z", one, 2).Add(polynomial.NewPolyOverFieldConst(rf(a.Sub(oc2biInt(2))).Neg()))
	blocks2 := []linearSupportBlock{
		{rho: rf(oc2biInt(1)), local: block(zrf)},
		{rho: rf(oc2biInt(2)), local: block(zrf.Neg())},
	}
	if quadraticLocalBlocksAreGenerators(P2, blocks2, unlucky.ext, unlucky.field) {
		t.Fatal("y + z also vanishes at (2, -z), whose residue is -z: it must be rejected")
	}
}

// quadraticMergedTangentRootCoefficient: the product of the two tangents of the merged case has
// norm c·((x-1)(x-2))^2, so z/2; a product of two multiplicity-one secants has a squarefree norm
// and keeps the coefficient z (nil); a degree-1 argument is not its business (nil).
func TestOc2bi_MergedTangentCoefficientReader(t *testing.T) {
	a, x := oc2biVar("a"), oc2biVar("x")
	one := polynomial.NewRationalOne()
	rf := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, oc2biInt(1)) }
	c := oc2biCurve(t, x.Mul(x).Sub(oc2biInt(3).Mul(x)).Add(a), "a")
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).Add(polynomial.NewPolyOverFieldConst(rf(a.Sub(oc2biInt(2))).Neg()))
	z := rf(oc2biVar("z"))
	xr := rf(x)
	// Tangent at (1, -z): y = -z + M'(1)/(2·(-z))·(x-1) = -z + (x-1)/(2z); at (2, z): y = z + (x-2)/(2z).
	// With 1/z = z/(a-2): the blocks are y + z - z(x-1)/(2(a-2)) and y - z - z(x-2)/(2(a-2)).
	am2 := rf(a.Sub(oc2biInt(2)))
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	t1 := polynomial.NewPolyOverFieldMonomial("y", one, 1).Add(polynomial.NewPolyOverFieldConst(
		z.Sub(half.Mul(z).Mul(xr.Sub(rf(oc2biInt(1)))).Div(am2)).Simplify()))
	t2 := polynomial.NewPolyOverFieldMonomial("y", one, 1).Add(polynomial.NewPolyOverFieldConst(
		z.Neg().Sub(half.Mul(z).Mul(xr.Sub(rf(oc2biInt(2)))).Div(am2)).Simplify()))
	got := quadraticMergedTangentRootCoefficient(P, t1.Mul(t2), c.ext, c.field)
	if got == nil || got.String() != "(1/2)*z" {
		t.Fatalf("two merged tangents: want z/2, got %v", got)
	}
	if quadraticMergedTangentRootCoefficient(P, t1, c.ext, c.field) != nil {
		t.Fatal("a degree-1 argument must be left to quadraticTangentRootCoefficient")
	}
	// Two secants y ± z of the repro conic: squarefree norms, so the coefficient stays z.
	b := oc2biVar("b")
	c2 := oc2biCurve(t, a.Sub(b).Mul(x.Mul(x)).Add(b), "a", "b")
	P2 := polynomial.NewPolyOverFieldMonomial("z", one, 2).Add(polynomial.NewPolyOverFieldConst(rf(a).Div(rf(oc2biInt(4))).Neg()))
	s1 := polynomial.NewPolyOverFieldMonomial("y", one, 1).Add(polynomial.NewPolyOverFieldConst(z.Mul(rf(oc2biInt(2)))))
	s2 := polynomial.NewPolyOverFieldMonomial("y", one, 1).Add(polynomial.NewPolyOverFieldConst(rf(b)))
	if got := quadraticMergedTangentRootCoefficient(P2, s1.Mul(s2), c2.ext, c2.field); got != nil {
		t.Fatalf("a product with a squarefree norm must keep z, got %v", got)
	}
}

// The infinity completion is accepted only by the exact check: with a deliberately wrong finite
// term (coefficient doubled) it declines, and it declines when nothing is missing at infinity.
func TestOc2bi_InfinityCompletionDeclinesOnWrongTerms(t *testing.T) {
	a, x := oc2biVar("a"), oc2biVar("x")
	c := oc2biCurve(t, x.Mul(x).Add(a), "a")
	f := oc2biYOver(c, oc2biInt(1), x.Mul(x).Sub(x))
	res := oc2biIntegrateElementary(t, c, f)
	var finite []LogTerm
	for _, lt := range res.LogTerms {
		if lt.CoeffPoly != nil && lt.CoeffPoly.Degree() >= 1 && !lt.ExplicitQuadratic {
			finite = append(finite, lt)
		}
	}
	if len(finite) != 2 {
		t.Fatalf("expected the two finite orbits, got %+v", res.LogTerms)
	}
	if _, _, ok := completeQuadraticLogPartAtInfinity(f, finite, c.basis, c.D, c.field); !ok {
		t.Fatal("the correct finite terms must be completed at infinity")
	}
	// Double the first term's coefficient, whatever form it carries: the shipped terms are in
	// bare-root form (coefficient z over the rescaled orbit), so "coefficient z" would be no change.
	wrong := append([]LogTerm(nil), finite...)
	doubled := polynomial.NewPolyOverFieldMonomial(wrong[0].CoeffPoly.Var, polynomial.NewRationalConst(big.NewRat(2, 1)), 1)
	if wrong[0].RootCoeffPoly != nil {
		doubled = wrong[0].RootCoeffPoly.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	}
	wrong[0].RootCoeffPoly = doubled
	if _, _, ok := completeQuadraticLogPartAtInfinity(f, wrong, c.basis, c.D, c.field); ok {
		t.Fatal("a wrong finite coefficient must not be completed")
	}
	// The repro has no residue at infinity: the completion has nothing to add and declines.
	b := oc2biVar("b")
	c2 := oc2biCurve(t, a.Sub(b).Mul(x.Mul(x)).Add(b), "a", "b")
	f2 := oc2biYOver(c2, oc2biInt(-1), x.Mul(x).Mul(x).Sub(x))
	res2 := oc2biIntegrateElementary(t, c2, f2)
	if _, _, ok := completeQuadraticLogPartAtInfinity(f2, res2.LogTerms, c2.basis, c2.D, c2.field); ok {
		t.Fatal("with no residue at infinity the completion must decline")
	}
}
