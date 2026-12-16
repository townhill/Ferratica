package algebraic

import (
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// Ferratica-89ww. The finite-place orbit certificate used to call an orbit "isolated" when no
// other orbit had the same degree. That is false: residues ±√2 next to the four roots ±√2±√3 of
// z⁴ − 10z² + 1 are ℚ-linearly coupled although the degrees differ (2 vs 4). The replacement is a
// local Hensel witness (p, a); these tests pin which residue polynomials get one.

// zPolyInts builds Σ coeffs[e]·z^e over ℚ (coefficients low to high).
func zPolyInts(coeffs ...int64) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldZero()
	for e, c := range coeffs {
		if c == 0 {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(c, 1)), e))
	}
	return out
}

// sqrt5ConstantField builds the differential field Q(x) with the single algebraic constant √5, the
// same way the production pipeline does (numeric radicals promoted to the constant field).
func sqrt5ConstantField(t *testing.T) *polynomial.DifferentialField {
	t.Helper()
	parsed, errs := parser.Parse("x/((x+sqrt(5))*sqrt(1+x^4))")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	if _, _, err := builder.BuildFraction(parsed); err != nil {
		t.Fatalf("build: %v", err)
	}
	field := builder.Field
	if field == nil || field.ConstField == nil || len(field.ConstField.AlgebraicConstants) != 1 {
		t.Fatalf("expected exactly one algebraic constant (sqrt 5), got %+v", field.ConstField)
	}
	return field
}

// TestHenselIsolationSimpleRoots pins the simple-root scan of the constant's minimal polynomial.
// For K = Q(√5): at p = 5 the polynomial t² − 5 has the double root 0, so there is NO simple root
// and Hensel's lemma does not apply; at p = 11 it has the two simple roots ±4.
func TestHenselIsolationSimpleRoots(t *testing.T) {
	field := sqrt5ConstantField(t)

	if roots, _, ok := constantFieldSimpleRootsModP(field, 5); ok {
		t.Fatalf("p=5: t^2-5 has only the double root 0, got simple roots %v", roots)
	}
	if roots, _, ok := constantFieldSimpleRootsModP(field, 7); ok {
		t.Fatalf("p=7: 5 is a non-residue, expected no roots, got %v", roots)
	}
	roots, constVar, ok := constantFieldSimpleRootsModP(field, 11)
	if !ok || constVar == "" {
		t.Fatalf("p=11: expected simple roots, got ok=%v constVar=%q", ok, constVar)
	}
	if len(roots) != 2 || roots[0] != 4 || roots[1] != 7 {
		t.Fatalf("p=11: simple roots of t^2-5 = %v, want [4 7] (ascending)", roots)
	}
	// constantFieldRootModP keeps returning the FIRST root, simple or not.
	if r, _, okR := constantFieldRootModP(field, 5); !okR || r != 0 {
		t.Fatalf("p=5: constantFieldRootModP = (%d, ok=%v), want the first root 0", r, okR)
	}
}

// TestHenselIsolationReduceConstantDivisibleByP: a rational constant coefficient that is divisible
// by p reduces to 0 (reduceRatCoeffsModP trims it to an empty slice). It once indexed that slice
// and panicked; residue polynomials such as (z2-2)(z4-18z2+25) = z6-20z4+61z2-50 hit it at p = 61.
func TestHenselIsolationReduceConstantDivisibleByP(t *testing.T) {
	for _, tc := range []struct {
		c, p int64
	}{{13, 13}, {61, 61}, {-61, 61}, {122, 61}, {0, 7}} {
		got, ok := evalPolyMVAtConstantModP(polynomial.NewPolyConst(big.NewRat(tc.c, 1)), "c1", 3, tc.p)
		if !ok || got != 0 {
			t.Fatalf("constant %d mod %d: got (%d, ok=%v), want (0, true)", tc.c, tc.p, got, ok)
		}
	}
	got, ok := evalPolyMVAtConstantModP(polynomial.NewPolyConst(big.NewRat(5, 3)), "c1", 0, 7)
	if !ok || got != 4 { // 5/3 = 5*5 = 25 = 4 mod 7
		t.Fatalf("5/3 mod 7: got (%d, ok=%v), want (4, true)", got, ok)
	}
}

// TestHenselIsolationWitnessTable runs the witness over K = Q(√5) on q = z² − 2. The expected
// results were computed independently (plain Python, same prime and root order).
func TestHenselIsolationWitnessTable(t *testing.T) {
	field := sqrt5ConstantField(t)
	q := zPolyInts(-2, 0, 1)

	mul := func(ps ...*polynomial.PolyOverField) *polynomial.PolyOverField {
		out := ps[0]
		for _, p := range ps[1:] {
			out = out.Mul(p)
		}
		return out
	}
	zCubed := zPolyInts(0, 0, 0, 1)

	type tc struct {
		name  string
		q     *polynomial.PolyOverField
		S     *polynomial.PolyOverField
		ok    bool
		prime int64
	}
	cases := []tc{
		// MUST DECLINE.
		{"bead counterexample (z2-2)(z4-10z2+1)", q, mul(q, zPolyInts(1, 0, -10, 0, 1)), false, 0},
		{"quartic partner z4-18z2+25", q, mul(q, zPolyInts(25, 0, -18, 0, 1)), false, 0},
		{"quartic partner z4-26z2+81", q, mul(q, zPolyInts(81, 0, -26, 0, 1)), false, 0},
		{"sextic partner", q, mul(q, zPolyInts(1, -36, 12, -6, -6, 0, 1)), false, 0},
		{"Q-scaled partner (z2-2)(z2-18)", q, mul(q, zPolyInts(-18, 0, 1)), false, 0},
		{"multiplicity 2: (z2-2)^2", q, mul(q, q), false, 0},
		{"multiplicity 2: (z2-2)^2 (z2-3)", q, mul(q, q, zPolyInts(-3, 0, 1)), false, 0},
		{"K-multiple partner (z2-2)(z2-10): documented conservative decline", q, mul(q, zPolyInts(-10, 0, 1)), false, 0},
		{"orbit reducible over K: q = S = z2-5", zPolyInts(-5, 0, 1), zPolyInts(-5, 0, 1), false, 0},
		{"q not a factor of S: S = z4-10z2+1", q, zPolyInts(1, 0, -10, 0, 1), false, 0},
		// MUST ACCEPT, with exactly this prime.
		{"single orbit S = z2-2", q, q, true, 11},
		{"independent partner (z2-2)(z2-3)", q, mul(q, zPolyInts(-3, 0, 1)), true, 11},
		{"independent quartic partner (z2-2)(z4-20z2+16)", q, mul(q, zPolyInts(16, 0, -20, 0, 1)), true, 59},
		// R carries a power of z (the zero residues at branch places): same witness.
		{"Rz = z^3 (z2-2)(z2-3)", q, mul(zCubed, q, zPolyInts(-3, 0, 1)), true, 11},
		{"Rz = z^3 (z2-2)(z4-20z2+16)", q, mul(zCubed, q, zPolyInts(16, 0, -20, 0, 1)), true, 59},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			p, a, ok := henselIsolationWitness(c.S, c.q, field)
			if ok != c.ok {
				t.Fatalf("ok = %v (p=%d, a=%d), want %v", ok, p, a, c.ok)
			}
			if !ok {
				return
			}
			if p != c.prime {
				t.Fatalf("witness prime = %d (a=%d), want %d", p, a, c.prime)
			}
			if a*a%p != 5%p {
				t.Fatalf("witness root a = %d is not a root of t^2-5 mod %d", a, p)
			}
		})
	}
}

// zPolyProduct multiplies the given polynomials in z over Q.
func zPolyProduct(ps ...*polynomial.PolyOverField) *polynomial.PolyOverField {
	out := ps[0]
	for _, p := range ps[1:] {
		out = out.Mul(p)
	}
	return out
}

// TestHenselIsolationWitnessRepeatedResidues (Ferratica-zcw62): another nonzero residue may
// be repeated in R. The witness then runs on the verified squarefree part T of S, and q̄² ∤ S̄ keeps
// the multiplicity of q at exactly 1. The expected primes were computed independently (plain
// Python, same search order). Over K = Q(√5), q = z² − 2.
func TestHenselIsolationWitnessRepeatedResidues(t *testing.T) {
	field := sqrt5ConstantField(t)
	q := zPolyInts(-2, 0, 1)
	q3 := zPolyInts(-3, 0, 1)
	q7 := zPolyInts(-7, 0, 1)
	quartic := zPolyInts(16, 0, -20, 0, 1)
	zCubed := zPolyInts(0, 0, 0, 1)
	sq := func(p *polynomial.PolyOverField) *polynomial.PolyOverField { return p.Mul(p) }
	cube := func(p *polynomial.PolyOverField) *polynomial.PolyOverField { return p.Mul(p).Mul(p) }

	cases := []struct {
		name  string
		Rz    *polynomial.PolyOverField
		ok    bool
		prime int64
	}{
		// MUST ACCEPT, with exactly this prime.
		{"(z2-2)(z2-3)^2", zPolyProduct(q, sq(q3)), true, 11},
		{"(z2-2)(z4-20z2+16)^3", zPolyProduct(q, cube(quartic)), true, 59},
		{"(z2-2)(z2-3)^2(z2-7)^3", zPolyProduct(q, sq(q3), cube(q7)), true, 59},
		{"Rz = z^3 (z2-2)(z2-3)^2", zPolyProduct(zCubed, q, sq(q3)), true, 11},
		// MUST DECLINE.
		{"orbit repeated with a repeated partner (z2-2)^2 (z2-3)^2", zPolyProduct(sq(q), sq(q3)), false, 0},
		{"orbit cubed (z2-2)^3", cube(q), false, 0},
		{"coupled partner, repeated (z2-2)(z4-10z2+1)^2", zPolyProduct(q, sq(zPolyInts(1, 0, -10, 0, 1))), false, 0},
		{"Q-scaled partner, repeated (z2-2)(z2-18)^2", zPolyProduct(q, sq(zPolyInts(-18, 0, 1))), false, 0},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			p, a, ok := henselIsolationWitness(c.Rz, q, field)
			if ok != c.ok {
				t.Fatalf("ok = %v (p=%d, a=%d), want %v", ok, p, a, c.ok)
			}
			if !ok {
				return
			}
			if p != c.prime {
				t.Fatalf("witness prime = %d (a=%d), want %d", p, a, c.prime)
			}
			if a*a%p != 5%p {
				t.Fatalf("witness root a = %d is not a root of t^2-5 mod %d", a, p)
			}
		})
	}
}

// TestHenselIsolationSquarefreePartOverK pins the verified squarefree part over K = Q(√5).
func TestHenselIsolationSquarefreePartOverK(t *testing.T) {
	field := sqrt5ConstantField(t)
	q := zPolyInts(-2, 0, 1)
	q3 := zPolyInts(-3, 0, 1)

	// Squarefree: no repeated part, T is S itself.
	sf := q.Mul(q3)
	if T, repeated, ok := squarefreePartOverKVerified(sf, field); !ok || repeated || T.Degree() != 4 {
		t.Fatalf("(z2-2)(z2-3): got (deg %d, repeated=%v, ok=%v), want (4, false, true)", T.Degree(), repeated, ok)
	}

	// (z2-2)(z2-3)^2: T = (z2-2)(z2-3), and it divides S exactly.
	S := q.Mul(q3).Mul(q3)
	T, repeated, ok := squarefreePartOverKVerified(S, field)
	if !ok || !repeated || T == nil || T.Degree() != 4 {
		t.Fatalf("(z2-2)(z2-3)^2: got ok=%v repeated=%v T=%v, want a repeated part with deg T = 4", ok, repeated, T)
	}
	if _, rem, err := polynomial.PolyDivideModuloField(S, T, field); err != nil || rem == nil || !rem.IsZero() {
		t.Fatalf("T must divide S exactly: rem=%v err=%v", rem, err)
	}

	// (z2-3)^3: T = z2-3.
	cubed := q3.Mul(q3).Mul(q3)
	if T, repeated, ok := squarefreePartOverKVerified(cubed, field); !ok || !repeated || T.Degree() != 2 {
		t.Fatalf("(z2-3)^3: got (deg %d, repeated=%v, ok=%v), want (2, true, true)", T.Degree(), repeated, ok)
	}

	// A nil, zero or constant input is a decline.
	if _, _, ok := squarefreePartOverKVerified(nil, field); ok {
		t.Fatal("a nil polynomial must decline")
	}
	if _, _, ok := squarefreePartOverKVerified(polynomial.NewPolyOverFieldZero(), field); ok {
		t.Fatal("the zero polynomial must decline")
	}
}

// TestDivideByEvenQuadraticModP checks the synthetic division by z² + c̄ over F_p.
func TestDivideByEvenQuadraticModP(t *testing.T) {
	eq := func(a, b []int64) bool {
		if len(a) != len(b) {
			return false
		}
		for i := range a {
			if a[i] != b[i] {
				return false
			}
		}
		return true
	}

	// Exact: (z²+3)(z+2) = z³ + 2z² + 3z + 6 over F_7.
	quot, r0, r1 := divideByEvenQuadraticModP([]int64{6, 3, 2, 1}, 3, 7)
	if !eq(quot, []int64{2, 1}) || r0 != 0 || r1 != 0 {
		t.Fatalf("exact division: got quot=%v rem=(%d,%d), want [2 1] and (0,0)", quot, r0, r1)
	}
	// Nonzero remainder, with an unreduced coefficient (10 ≡ 3): z³ + 2z² + 4z + 10 minus the
	// product above leaves 4 + z.
	quot, r0, r1 = divideByEvenQuadraticModP([]int64{10, 4, 2, 1}, 3, 7)
	if !eq(quot, []int64{2, 1}) || r0 != 4 || r1 != 1 {
		t.Fatalf("nonzero remainder: got quot=%v rem=(%d,%d), want [2 1] and (4,1)", quot, r0, r1)
	}
	// A negative coefficient reduces first: z² − 1 ≡ z² + 4 mod 5.
	quot, r0, r1 = divideByEvenQuadraticModP([]int64{-1, 0, 1}, 4, 5)
	if !eq(quot, []int64{1}) || r0 != 0 || r1 != 0 {
		t.Fatalf("z^2-1 by z^2+4 mod 5: got quot=%v rem=(%d,%d), want [1] and (0,0)", quot, r0, r1)
	}
	// Degree below 2: no quotient, the input is the remainder.
	for _, tc := range []struct {
		in     []int64
		r0, r1 int64
	}{{[]int64{5, 3}, 5, 3}, {[]int64{4}, 4, 0}, {nil, 0, 0}} {
		quot, r0, r1 = divideByEvenQuadraticModP(tc.in, 3, 7)
		if len(quot) != 0 || r0 != tc.r0 || r1 != tc.r1 {
			t.Fatalf("input %v: got quot=%v rem=(%d,%d), want no quotient and (%d,%d)", tc.in, quot, r0, r1, tc.r0, tc.r1)
		}
	}
	// The input slice is not modified.
	in := []int64{10, 4, 2, 1}
	divideByEvenQuadraticModP(in, 3, 7)
	if !eq(in, []int64{10, 4, 2, 1}) {
		t.Fatalf("input modified: %v", in)
	}

	// Family: (z²+c̄)·u + (r₀ + r₁z) over F_p divides back to u and (r₀, r₁).
	for _, p := range []int64{5, 7, 11, 13, 59} {
		for cbar := int64(0); cbar < p; cbar += 2 {
			u := []int64{1, p - 1, 3 % p, 0, 2}
			r := [2]int64{(cbar + 1) % p, (2*cbar + 3) % p}
			full := make([]int64, len(u)+2)
			for i, c := range u {
				full[i+2] = c
				full[i] = modFp(full[i]+c*cbar, p)
			}
			full[0] = modFp(full[0]+r[0], p)
			full[1] = modFp(full[1]+r[1], p)
			gotQ, g0, g1 := divideByEvenQuadraticModP(full, cbar, p)
			if !eq(gotQ, u) || g0 != r[0] || g1 != r[1] {
				t.Fatalf("p=%d cbar=%d: got quot=%v rem=(%d,%d), want %v and (%d,%d)", p, cbar, gotQ, g0, g1, u, r[0], r[1])
			}
		}
	}
}

// TestHenselIsolationWitnessRejectsNonEvenOrbit: only z² + c can be a ±r pair.
func TestHenselIsolationWitnessRejectsNonEvenOrbit(t *testing.T) {
	field := sqrt5ConstantField(t)
	q := zPolyInts(-2, 1, 1) // z² + z − 2: has a z-term
	if evenQuadraticOrbit(q) {
		t.Fatal("z^2+z-2 must not count as an even quadratic orbit")
	}
	if _, _, ok := henselIsolationWitness(q, q, field); ok {
		t.Fatal("a z-term orbit must never get a witness")
	}
	if evenQuadraticOrbit(zPolyInts(1, 0, 0, 1)) {
		t.Fatal("a cubic is not an even quadratic orbit")
	}
	if !evenQuadraticOrbit(zPolyInts(-2, 0, 1)) {
		t.Fatal("z^2-2 is an even quadratic orbit")
	}
}

// TestConstantFieldRootModPLeadingCoefficientGuard: the minimal polynomial 3t² + t − 1 is
// irreducible over Q (discriminant 13) and non-monic. At p = 3 it reduces to t − 1, which has the
// root 1, but alpha is NOT integral at 3 (Lang, Algebra, VII Prop 1.10), so p = 3 must be unusable.
func TestConstantFieldRootModPLeadingCoefficientGuard(t *testing.T) {
	tVar := polynomial.NewPolyVar("c1")
	minPoly := polynomial.NewPolyConst(big.NewRat(3, 1)).Mul(tVar.Mul(tVar)).
		Add(tVar).Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))
	field := polynomial.NewDifferentialField("x")
	if err := field.AddAlgebraicConstant(minPoly, "c1", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}

	// p = 3: without the guard the reduction t - 1 would hand back the root 1.
	if r, _, ok := constantFieldRootModP(field, 3); ok {
		t.Fatalf("p=3 divides lc(m)=3: want ok=false, got root %d", r)
	}
	if roots, _, ok := constantFieldSimpleRootsModP(field, 3); ok {
		t.Fatalf("p=3 divides lc(m)=3: want ok=false for simple roots, got %v", roots)
	}

	// p = 17: 13 is a residue mod 17, so 3t²+t-1 has roots there and 17 does not divide 3.
	r, constVar, ok := constantFieldRootModP(field, 17)
	if !ok || constVar != "c1" {
		t.Fatalf("p=17: expected a root, got ok=%v constVar=%q", ok, constVar)
	}
	if (3*r*r+r-1)%17 != 0 {
		t.Fatalf("p=17: returned %d is not a root of 3t^2+t-1", r)
	}
	// A prime where the polynomial is inert still reports ok=false (unchanged behaviour).
	if _, _, ok := constantFieldRootModP(field, 5); ok {
		t.Fatal("p=5: 13 is a non-residue mod 5, expected no root")
	}
}

// TestConstantFieldRootModPNonIntegralCoefficient: a coefficient with p in its denominator makes m
// non-integral at p, which was already a decline and must stay one. m = t² + t/7 − 1 is irreducible
// over Q (discriminant 197/49).
func TestConstantFieldRootModPNonIntegralCoefficient(t *testing.T) {
	tVar := polynomial.NewPolyVar("c1")
	minPoly := tVar.Mul(tVar).
		Add(polynomial.NewPolyConst(big.NewRat(1, 7)).Mul(tVar)).
		Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))
	field := polynomial.NewDifferentialField("x")
	if err := field.AddAlgebraicConstant(minPoly, "c1", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	if r, _, ok := constantFieldRootModP(field, 7); ok {
		t.Fatalf("p=7 is in a denominator of m: want ok=false, got root %d", r)
	}
}

// quarticTargetInputs is the production input set of the finite-place orbit certificate for
// int(num/((10+x^3+6*sqrt(3))*sqrt(1+x^4))): Rz, the nonzero K-orbits, the Trager numerator A, the
// pole polynomial, the extension and the field, obtained exactly as IntegrateLogPart and
// TryMixedResidueLatticeCertificateOutcome obtain them.
type quarticTargetInputs struct {
	Rz     *polynomial.PolyOverField
	orbits []*polynomial.PolyOverField
	A      *AlgebraicFunction
	pole   *polynomial.PolyOverField
	denom  *polynomial.PolyOverField
	ext    *AlgebraicExtension
	field  *polynomial.DifferentialField
}

func quarticTargetResidueInputs(t *testing.T, integrand string) quarticTargetInputs {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	top := builder.Field.GetTopExtension()
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("convert: %v", err)
	}
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		t.Fatalf("coords: %v", err)
	}
	coords, err = normalizeCoordinatesOverField(coords, "x", builder.Field)
	if err != nil {
		t.Fatalf("normalize: %v", err)
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c == nil || c.IsZero() {
			continue
		}
		if c.Den.IsOne() {
			continue
		}
		// integrateLogPartCore's order: the K[x]-cancelled denominator, else the coordinate's own
		// (the K = Q rows of Ferratica-xffvm take the fallback).
		d, ok, derr := polynomial.CancelledDenominatorModuloField(c, "x", builder.Field)
		if derr != nil || !ok || d == nil || d.IsZero() {
			d, derr = polyMVToPolyOverField(c.Den, "x")
			if derr != nil {
				t.Fatalf("coordinate denominator: %v", derr)
			}
		}
		denoms = append(denoms, d)
	}
	poleDenom, err := polynomial.PolyLCMList(denoms)
	if err != nil {
		t.Fatalf("pole denominator: %v", err)
	}
	// As integrateLogPartCore forms A = f·D: the reduced integral-basis reconstruction when the
	// field carries an algebraic constant, else (K = Q, Ferratica-xffvm) the plain scaling.
	var A *AlgebraicFunction
	if builder.Field.HasAlgebraicConstants() {
		A, err = scaledIntegralBasisNumerator(coords, basis, poleDenom, builder.Field)
		if err != nil {
			t.Fatalf("Trager numerator: %v", err)
		}
	} else {
		dMV, okD := poleDenom.ToPolyMVOK()
		if !okD {
			t.Fatalf("pole denominator %s is not a polynomial over the constants", poleDenom)
		}
		A = f.Scale(polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1))))
	}
	DPrime, Rz, _, err := computeResiduePolynomialWithRamification(
		A, poleDenom, basis, builder.Field.DerivOp, builder.Field)
	if err != nil {
		t.Fatalf("residue polynomial: %v", err)
	}
	orbits, err := nonzeroResidueOrbitsOverK(Rz, builder.Field)
	if err != nil {
		t.Fatalf("residue orbits: %v", err)
	}
	pole := reducedResidueEliminationTarget(A, poleDenom, DPrime, basis.Extension, builder.Field)
	return quarticTargetInputs{Rz: Rz, orbits: orbits, A: A, pole: pole, denom: poleDenom, ext: basis.Extension, field: builder.Field}
}

// TestCertifyFinitePlaceOrbitNonElementaryTarget is the verdict the reported target needs, with the
// production inputs, and the two gates that guard it: the numerator must be odd in y, and the
// chosen orbit must divide R exactly once.
func TestCertifyFinitePlaceOrbitNonElementaryTarget(t *testing.T) {
	in := quarticTargetResidueInputs(t, "x/((10+x^3+6*sqrt(3))*sqrt(1+x^4))")
	t.Logf("Rz degree %d, %d nonzero orbit(s), pole %s", in.Rz.Degree(), len(in.orbits), in.pole)
	if len(in.orbits) == 0 {
		t.Fatal("expected nonzero residue orbits")
	}

	cert, ok := certifyFinitePlaceOrbitNonElementary(in.Rz, in.orbits, in.A, in.pole, in.denom, in.ext, in.field)
	if !ok || cert == nil {
		t.Fatal("expected a certified non-elementary verdict for the reported target")
	}
	if cert.IsolationPrime != 13 {
		t.Fatalf("isolation prime = %d (alpha = %d), want 13", cert.IsolationPrime, cert.IsolationConstRoot)
	}
	if cert.OrbitDegree != 2 {
		t.Fatalf("certified orbit degree = %d, want 2", cert.OrbitDegree)
	}
	if cert.PrimeP == cert.PrimeQ || cert.Description == "" || len(cert.SourceCitations) == 0 {
		t.Fatalf("malformed certificate: %+v", cert)
	}

	// (2) A numerator with a nonzero y^0 component is not odd: y -> -y no longer negates f dx.
	withConst := &AlgebraicFunction{
		Rep:       in.A.Rep.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())),
		Extension: in.A.Extension,
	}
	if withConst.Rep.Const == nil || withConst.Rep.Const.IsZero() {
		t.Fatal("test setup: the modified numerator must have a nonzero y^0 component")
	}
	if c, okC := certifyFinitePlaceOrbitNonElementary(in.Rz, in.orbits, withConst, in.pole, in.denom, in.ext, in.field); okC {
		t.Fatalf("a numerator with a y^0 part must decline, got %+v", c)
	}
	// A constant (degree-0) numerator and a nil one decline too.
	if _, okC := certifyFinitePlaceOrbitNonElementary(in.Rz, in.orbits, nil, in.pole, in.denom, in.ext, in.field); okC {
		t.Fatal("a nil numerator must decline")
	}

	// (3) Multiplicity 2: the chosen quadratic orbit appearing twice in R means two places carry
	// the residue r, so P+ - P- is not the whole divisor of r. It must decline.
	var chosen *polynomial.PolyOverField
	for _, o := range in.orbits {
		if evenQuadraticOrbit(o) {
			if _, _, okW := henselIsolationWitness(in.Rz, o, in.field); okW {
				chosen = o
				break
			}
		}
	}
	if chosen == nil {
		t.Fatal("the target must have an even quadratic orbit with a witness")
	}
	doubled := in.Rz.Mul(chosen)
	if c, okC := certifyFinitePlaceOrbitNonElementary(doubled, in.orbits, in.A, in.pole, in.denom, in.ext, in.field); okC {
		t.Fatalf("an orbit of multiplicity 2 in R must decline, got %+v", c)
	}

	// (4) Ferratica-zcw62: a REPEATED residue elsewhere does not matter. Multiplying R by the
	// other (non-chosen) orbit repeats its residues, so S is not squarefree; the witness runs on the
	// verified squarefree part and still isolates the chosen orbit, at the same prime.
	var other *polynomial.PolyOverField
	for _, o := range in.orbits {
		if o != chosen && !evenQuadraticOrbit(o) {
			other = o
			break
		}
	}
	if other == nil {
		t.Fatal("the target must have a second, non-quadratic orbit")
	}
	repeatedOther := in.Rz.Mul(other)
	t.Logf("repeated orbit degree %d, Rz degree %d -> %d", other.Degree(), in.Rz.Degree(), repeatedOther.Degree())
	cert2, ok2 := certifyFinitePlaceOrbitNonElementary(repeatedOther, in.orbits, in.A, in.pole, in.denom, in.ext, in.field)
	if !ok2 || cert2 == nil {
		t.Fatal("a repeated residue of the other orbit must not block the certificate")
	}
	if cert2.IsolationPrime != 13 {
		t.Fatalf("isolation prime with a repeated other orbit = %d (alpha = %d), want 13", cert2.IsolationPrime, cert2.IsolationConstRoot)
	}
}
