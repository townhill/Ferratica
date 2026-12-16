package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-zoqh1 (review finding A1): the first/second-kind obstruction used candidate
// classes xˡ·ηᵢ as "second-kind" representatives without removing their residues at the places
// over x = ∞. Schultz (Trager's Algorithm Revisited) defines Ω₂ by residue 0 at EVERY place
// (printed p.17) and ends Lemma 5.5 (p.20) with "the residues at the infinite places need to be
// removed via Lemma 5.2". On y² = x⁴+2x the candidate y·dx has residues ∓1 at ∞± — a third-kind
// class — and elementary integrands whose logarithm lives on the infinity divisor were certified
// non-elementary (status non_elementary, semantics certified_abelian_integral).
//
// Ground truth used below is independent of the obstruction:
//   - the residues are checked against hand expansions and against Schultz Example 6.2
//     (pp.23-25), where x·dx/y spans Ω₃^∞/Ω₁, (x²−x)·dx/y is second kind and (18x+5)·y/q·dx
//     has residues ±18;
//   - the elementary witnesses are CONSTRUCTED as D(G) + κ·dlog(A + B·y) with A² − q·B² a
//     nonzero constant, and every returned primitive is re-differentiated exactly modulo the curve;
//   - the genuine negatives are Chebyshev binomials (non-elementary by Chebyshev's theorem) and a
//     nonzero holomorphic differential (never exact on genus ≥ 1).

// zoqh1Poly builds Σ coeffs[i]·x^i.
func zoqh1Poly(coeffs ...int64) *polynomial.PolyMV {
	out := polynomial.NewPolyConst(big.NewRat(0, 1))
	x := polynomial.NewPolyVar("x")
	pow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for _, c := range coeffs {
		if c != 0 {
			out = out.Add(polynomial.NewPolyConst(big.NewRat(c, 1)).Mul(pow))
		}
		pow = pow.Mul(x)
	}
	return out
}

func zoqh1Curve(t *testing.T, q *polynomial.PolyMV) (*AlgebraicExtension, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	qRF := polynomial.NewRationalFunc(q, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(qRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis for y² = %s: %v", q.String(), err)
	}
	return ext, basis, polynomial.CreateBaseDiffOperator("x")
}

// zoqh1Elem is num/den + (ynum/yden)·y.
func zoqh1Elem(ext *AlgebraicExtension, num, den, ynum, yden *polynomial.PolyMV) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldZero()
	if num != nil {
		rep = rep.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(num, den)))
	}
	if ynum != nil {
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(ynum, yden), 1))
	}
	return NewAlgebraicFunction(rep, ext)
}

func zoqh1One() *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(1, 1)) }

// zoqh1Coords returns residueCoordinates(w) for y² = q, failing the test on a decline.
func zoqh1Coords(t *testing.T, ext *AlgebraicExtension, w *AlgebraicFunction) []*big.Rat {
	t.Helper()
	model, why := newInfinityResidueModel(ext)
	if why != "" {
		t.Fatalf("no residue model: %s", why)
	}
	coords, ok := model.residueCoordinates(w)
	if !ok {
		t.Fatalf("residue coordinates declined for %s", w.Rep.String())
	}
	return coords
}

func zoqh1WantCoords(t *testing.T, label string, got []*big.Rat, want ...*big.Rat) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("%s: %d residue coordinates, want %d", label, len(got), len(want))
	}
	for i := range want {
		if got[i].Cmp(want[i]) != 0 {
			t.Fatalf("%s: residue coordinate %d = %s, want %s", label, i, got[i].RatString(), want[i].RatString())
		}
	}
}

func zr(a, b int64) *big.Rat { return big.NewRat(a, b) }

// TestInfinityResidueCoordinates_HandExpansions pins res_{∞±}(w dx) = R_A ± √lc·ρ_B on expansions
// done by hand: on y² = x⁴+2x, y = x² + x⁻¹ + O(x⁻⁴), so y·dx has residue −1 at ∞₊ (ρ_B = −1);
// on y² = x⁴+1, x·y = x³ + 1/(2x) + …, so x·y·dx has ρ_B = −1/2; y·dx there has none; x·dx/y has
// ρ_B = −1 (x/y = 1/x + …) and x²·dx/y has 0 (x²/y = 1 − 1/(2x⁴) + …); dx/x has R_A = −1.
func TestInfinityResidueCoordinates_HandExpansions(t *testing.T) {
	q1 := zoqh1Poly(0, 2, 0, 0, 1) // x⁴ + 2x
	ext1, _, _ := zoqh1Curve(t, q1)
	zoqh1WantCoords(t, "y dx on y²=x⁴+2x", zoqh1Coords(t, ext1, zoqh1Elem(ext1, nil, nil, zoqh1One(), zoqh1One())), zr(0, 1), zr(-1, 1))
	zoqh1WantCoords(t, "x·y dx on y²=x⁴+2x", zoqh1Coords(t, ext1, zoqh1Elem(ext1, nil, nil, zoqh1Poly(0, 1), zoqh1One())), zr(0, 1), zr(0, 1))
	// The first witness itself: (3x⁴+4x)/y·dx = d(x·y) + (1/3)·dlog(x³+1+x·y); dlog(v) has
	// residue ord_{∞₊}(v) = −3, so the integrand has residue −1 at ∞₊.
	zoqh1WantCoords(t, "(3x⁴+4x)/y dx", zoqh1Coords(t, ext1, zoqh1Elem(ext1, nil, nil, zoqh1Poly(0, 4, 0, 0, 3), q1)), zr(0, 1), zr(-1, 1))

	q2 := zoqh1Poly(1, 0, 0, 0, 1) // x⁴ + 1
	ext2, _, _ := zoqh1Curve(t, q2)
	zoqh1WantCoords(t, "x·y dx on y²=x⁴+1", zoqh1Coords(t, ext2, zoqh1Elem(ext2, nil, nil, zoqh1Poly(0, 1), zoqh1One())), zr(0, 1), zr(-1, 2))
	zoqh1WantCoords(t, "y dx on y²=x⁴+1", zoqh1Coords(t, ext2, zoqh1Elem(ext2, nil, nil, zoqh1One(), zoqh1One())), zr(0, 1), zr(0, 1))
	zoqh1WantCoords(t, "x dx/y on y²=x⁴+1", zoqh1Coords(t, ext2, zoqh1Elem(ext2, nil, nil, zoqh1Poly(0, 1), q2)), zr(0, 1), zr(-1, 1))
	zoqh1WantCoords(t, "x² dx/y on y²=x⁴+1", zoqh1Coords(t, ext2, zoqh1Elem(ext2, nil, nil, zoqh1Poly(0, 0, 1), q2)), zr(0, 1), zr(0, 1))
	zoqh1WantCoords(t, "dx/x on y²=x⁴+1", zoqh1Coords(t, ext2, zoqh1Elem(ext2, zoqh1One(), zoqh1Poly(0, 1), nil, nil)), zr(-1, 1), zr(0, 1))

	// Non-square leading coefficient: y² = 1 − x⁴, y = ±i·x²·(1 − x⁻⁴)^(1/2); x·dx/y has residues
	// ∓1/i, i.e. ρ_B = −1/lc = 1 with lc = −1 (−1/(√lc) = √lc·(−1/lc)).
	q3 := zoqh1Poly(1, 0, 0, 0, -1)
	ext3, _, _ := zoqh1Curve(t, q3)
	zoqh1WantCoords(t, "x dx/y on y²=1−x⁴", zoqh1Coords(t, ext3, zoqh1Elem(ext3, nil, nil, zoqh1Poly(0, 1), q3)), zr(0, 1), zr(1, 1))
	zoqh1WantCoords(t, "dx/y on y²=1−x⁴", zoqh1Coords(t, ext3, zoqh1Elem(ext3, nil, nil, zoqh1One(), q3)), zr(0, 1), zr(0, 1))

	// Odd degree: one ramified place; only the R_A coordinate exists and it vanishes on
	// finite-regular differentials such as x·dx/y on y² = x³+1.
	q4 := zoqh1Poly(1, 0, 0, 1)
	ext4, _, _ := zoqh1Curve(t, q4)
	zoqh1WantCoords(t, "x dx/y on y²=x³+1", zoqh1Coords(t, ext4, zoqh1Elem(ext4, nil, nil, zoqh1Poly(0, 1), q4)), zr(0, 1))
	model4, _ := newInfinityResidueModel(ext4)
	if model4.places != 1 || len(model4.freeCoordinates()) != 0 {
		t.Fatalf("y² = x³+1 must have one place over ∞ and no free residue coordinate, got %d places", model4.places)
	}
}

// TestInfinityResidueCoordinates_SchultzExample62 checks the residue model against the printed
// Example 6.2 (Schultz pp.23-25) on y² = x(x+5)(x−4)(x−3): x·dx/y is the Ω₃^∞/Ω₁ class (nonzero
// residue), (x²−x)·dx/y is the second-kind class (zero residue), and (18x+5)·y/q·dx has residues
// ±18 at the two infinite places (the norm z² − 324 of p.24).
func TestInfinityResidueCoordinates_SchultzExample62(t *testing.T) {
	q := zoqh1Poly(0, 60, -23, -2, 1) // x(x+5)(x−4)(x−3) = x⁴ − 2x³ − 23x² + 60x
	ext, _, _ := zoqh1Curve(t, q)
	zoqh1WantCoords(t, "x dx/y", zoqh1Coords(t, ext, zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 1), q)), zr(0, 1), zr(-1, 1))
	zoqh1WantCoords(t, "(x²−x) dx/y", zoqh1Coords(t, ext, zoqh1Elem(ext, nil, nil, zoqh1Poly(0, -1, 1), q)), zr(0, 1), zr(0, 1))
	zoqh1WantCoords(t, "(18x+5)y/q dx", zoqh1Coords(t, ext, zoqh1Elem(ext, nil, nil, zoqh1Poly(5, 18), q)), zr(0, 1), zr(-18, 1))
}

// TestSplitSecondAndThirdKind_RemovesInfinityResidues: Lemma 5.2(3) on two-element candidate sets.
// Every returned second-kind representative is residue-free at ∞± (recomputed), and the third-kind
// pivot carries the nonzero residue.
func TestSplitSecondAndThirdKind_RemovesInfinityResidues(t *testing.T) {
	for _, tc := range []struct {
		name string
		q    *polynomial.PolyMV
	}{
		{"x^4+2x", zoqh1Poly(0, 2, 0, 0, 1)},
		{"x^4+1", zoqh1Poly(1, 0, 0, 0, 1)},
		{"Schultz 6.2", zoqh1Poly(0, 60, -23, -2, 1)},
		{"1-x^4", zoqh1Poly(1, 0, 0, 0, -1)},
		{"x^6+2x^5+x^4-1", zoqh1Poly(-1, 0, 0, 0, 1, 2, 1)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ext, _, _ := zoqh1Curve(t, tc.q)
			model, why := newInfinityResidueModel(ext)
			if why != "" || model.places != 2 {
				t.Fatalf("expected two places over ∞, got %+v (%s)", model, why)
			}
			cands := []*AlgebraicFunction{
				zoqh1Elem(ext, nil, nil, zoqh1One(), zoqh1One()),      // y
				zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 1), zoqh1One()), // x·y
				zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 0, 1), zoqh1One()),
			}
			second, third, ok := model.splitSecondAndThirdKind(cands)
			if !ok || len(third) != 1 || len(second) != 2 {
				t.Fatalf("split failed: ok=%v second=%d third=%d", ok, len(second), len(third))
			}
			for i, w := range second {
				free, okR := model.residueFreeAtInfinity(w)
				if !okR || !free {
					t.Fatalf("second-kind representative %d has residues at ∞: %v", i, zoqh1Coords(t, ext, w))
				}
			}
			if c := zoqh1Coords(t, ext, third[0]); c[1].Sign() == 0 {
				t.Fatalf("third-kind pivot has zero residue: %v", c)
			}
		})
	}
}

// zoqh1PellWitness builds f = D(G) + κ·dlog(A + B·y) on y² = q with q = (A² − c)/B², so that
// v = A + B·y has v·(A − B·y) = c and is a unit at every finite place: f is ELEMENTARY with the
// primitive G + κ·log(v), whatever the third-kind residues at ∞± are.
func zoqh1PellWitness(t *testing.T, q *polynomial.PolyMV, A, B *polynomial.PolyMV, c int64,
	G *AlgebraicFunction, kappa *big.Rat, ext *AlgebraicExtension, D *polynomial.DiffOperator) *AlgebraicFunction {
	t.Helper()
	// The construction is valid only when A² − q·B² is the nonzero constant c.
	norm := A.Mul(A).Sub(q.Mul(B).Mul(B))
	if !norm.Sub(polynomial.NewPolyConst(big.NewRat(c, 1))).IsZero() {
		t.Fatalf("A² − q·B² = %s, want the constant %d", norm.String(), c)
	}
	v := zoqh1Elem(ext, A, zoqh1One(), B, zoqh1One())
	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("D(v): %v", err)
	}
	vInv, err := v.Inv()
	if err != nil {
		t.Fatalf("1/v: %v", err)
	}
	f := dv.Mul(vInv).Scale(polynomial.NewRationalConst(kappa))
	if G != nil {
		dG, err := G.Deriv(D)
		if err != nil {
			t.Fatalf("D(G): %v", err)
		}
		f = f.Add(dG)
	}
	return f
}

// zoqh1AssertVerifiedElementary runs IntegrateWithField and re-differentiates the primitive
// EXACTLY in the function field (modulo the curve).
func zoqh1AssertVerifiedElementary(t *testing.T, label string, f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) *IntegrationResult {
	t.Helper()
	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("%s: elementary by construction, but IntegrateWithField failed: %v", label, err)
	}
	if res == nil || !res.IsElementary {
		reason := ""
		if res != nil && res.Certificate != nil {
			reason = res.Certificate.Reason
			if res.Certificate.FirstSecondKindObstruction != nil || res.Certificate.AbelianClassification != nil {
				t.Fatalf("%s: FALSE first/second-kind certificate on an elementary integrand: %s", label, reason)
			}
		}
		t.Fatalf("%s: elementary by construction, got non-elementary result (%s)", label, reason)
	}
	if len(res.ArctanTerms) != 0 {
		t.Fatalf("%s: unexpected arctan terms in an algebraic primitive", label)
	}
	total := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	if res.RationalPart != nil {
		d, derr := res.RationalPart.Deriv(D)
		if derr != nil {
			t.Fatalf("%s: D(rational part): %v", label, derr)
		}
		total = total.Add(d)
	}
	for i := range res.LogTerms {
		d, ok, lerr := logTermDerivative(res.LogTerms[i], basis, D)
		if lerr != nil || !ok || d == nil {
			t.Fatalf("%s: log term %d not differentiable: ok=%v err=%v", label, i, ok, lerr)
		}
		total = total.Add(d)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(total.Add(f.Scale(minusOne))) {
		t.Fatalf("%s: the primitive does not differentiate back to the integrand modulo the curve", label)
	}
	return res
}

func zoqh1AssertObstructionDeclines(t *testing.T, label string, omega *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) {
	t.Helper()
	cert, ok, err := CertifyFirstSecondKindObstruction(omega, basis, D)
	if err != nil {
		t.Fatalf("%s: obstruction error: %v", label, err)
	}
	if ok || cert != nil {
		t.Fatalf("%s: the integral is elementary (or not decidable by this certificate), so the obstruction must DECLINE; got %s", label, cert.Description)
	}
}

// TestFirstSecondKindObstruction_DeclinesInfinityResidueWitnesses: the six A1 witnesses (built as
// field elements) and their sign / shift / genus-2 / higher-order-pole variants. Each is
// elementary by construction; the obstruction must decline on every finite-regular one, and
// IntegrateWithField must return a primitive that differentiates back exactly.
func TestFirstSecondKindObstruction_DeclinesInfinityResidueWitnesses(t *testing.T) {
	type witness struct {
		name    string
		q       *polynomial.PolyMV
		A, B    *polynomial.PolyMV
		c       int64
		G       func(ext *AlgebraicExtension) *AlgebraicFunction
		kappa   *big.Rat
		regular bool // f·dx has no finite pole, so the obstruction can be called on f directly
	}
	xy := func(ext *AlgebraicExtension) *AlgebraicFunction {
		return zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 1), zoqh1One())
	}
	cases := []witness{
		// A1a: ∫(3x⁴+4x)/√(x⁴+2x) = x·y + log(x³+1+x·y)/3.
		{"A1a (3x^4+4x)/sqrt(x^4+2x)", zoqh1Poly(0, 2, 0, 0, 1), zoqh1Poly(1, 0, 0, 1), zoqh1Poly(0, 1), 1, xy, zr(1, 3), true},
		// A1b: y/(x+1) + log(x³+1+x·y)/3 — a double pole at x = −1.
		{"A1b y/(x+1) + log/3", zoqh1Poly(0, 2, 0, 0, 1), zoqh1Poly(1, 0, 0, 1), zoqh1Poly(0, 1), 1,
			func(ext *AlgebraicExtension) *AlgebraicFunction {
				return zoqh1Elem(ext, nil, nil, zoqh1One(), zoqh1Poly(1, 1))
			}, zr(1, 3), false},
		// A1c (sign): y² = x⁴ − 2x, v = x³ − 1 + x·y, (x³−1)² − (x⁴−2x)x² = 1.
		{"A1c (3x^4-2x)/sqrt(x^4-2x)", zoqh1Poly(0, -2, 0, 0, 1), zoqh1Poly(-1, 0, 0, 1), zoqh1Poly(0, 1), 1, xy, zr(1, 3), true},
		// A1shift: y² = (x+1)⁴ + 2(x+1), v = (x+1)³ + 1 + (x+1)·y, κ = 1 (the corrected witness).
		{"A1shift", zoqh1Poly(3, 6, 6, 4, 1), zoqh1Poly(2, 3, 3, 1), zoqh1Poly(1, 1), 1, xy, zr(1, 1), true},
		// A1genus2: y² = (x³+x²)² − 1, v = x³ + x² + y, κ = 1.
		{"A1genus2", zoqh1Poly(-1, 0, 0, 0, 1, 2, 1), zoqh1Poly(0, 0, 1, 1), zoqh1One(), 1, xy, zr(1, 1), true},
		// A1x4plus1: x²·y/(x−1) + log(x²+y) on y² = x⁴+1, (x²)² − (x⁴+1) = −1.
		{"A1x4plus1", zoqh1Poly(1, 0, 0, 0, 1), zoqh1Poly(0, 0, 1), zoqh1One(), -1,
			func(ext *AlgebraicExtension) *AlgebraicFunction {
				return zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 0, 1), zoqh1Poly(-1, 1))
			}, zr(1, 1), false},
		// Variants beyond the review's list.
		// Sign of κ and of the algebraic part flipped.
		{"negated A1a", zoqh1Poly(0, 2, 0, 0, 1), zoqh1Poly(1, 0, 0, 1), zoqh1Poly(0, 1), 1,
			func(ext *AlgebraicExtension) *AlgebraicFunction {
				return zoqh1Elem(ext, nil, nil, zoqh1Poly(0, -1), zoqh1One())
			}, zr(-1, 3), true},
		// Pure third-kind member: ∫x/√(x⁴+2x) = log(x³+1+x·y)/3 (no algebraic part).
		{"pure log x/sqrt(x^4+2x)", zoqh1Poly(0, 2, 0, 0, 1), zoqh1Poly(1, 0, 0, 1), zoqh1Poly(0, 1), 1, nil, zr(1, 3), true},
		// A different torsion quartic: A = x² + x, B = 1, c = 3, y² = (x²+x)² − 3; κ = 2.
		{"quartic (x^2+x)^2-3", zoqh1Poly(-3, 0, 1, 2, 1), zoqh1Poly(0, 1, 1), zoqh1One(), 3, xy, zr(2, 1), true},
		// Order-3 torsion with B = x: A = x³ + 2x² + 1, q = (A² − 1)/x² = x⁴+4x³+4x²+2x+4.
		{"quartic x^4+4x^3+4x^2+2x+4", zoqh1Poly(4, 2, 4, 4, 1), zoqh1Poly(1, 0, 2, 1), zoqh1Poly(0, 1), 1, xy, zr(-1, 2), true},
		// Shift x → x − 2 of A1a: y² = (x−2)⁴ + 2(x−2) = x⁴ − 8x³ + 24x² − 30x + 12.
		{"A1a shifted by -2", zoqh1Poly(12, -30, 24, -8, 1), zoqh1Poly(-7, 12, -6, 1), zoqh1Poly(-2, 1), 1, xy, zr(1, 3), true},
		// Higher-order poles at infinity: G = x³·y (pole order 5 at ∞±) plus the log.
		{"x^3*y + log/3", zoqh1Poly(0, 2, 0, 0, 1), zoqh1Poly(1, 0, 0, 1), zoqh1Poly(0, 1), 1,
			func(ext *AlgebraicExtension) *AlgebraicFunction {
				return zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 0, 0, 1), zoqh1One())
			}, zr(1, 3), true},
		// Higher-order FINITE pole: G = y/(x−2)³.
		{"y/(x-2)^3 + log/3", zoqh1Poly(0, 2, 0, 0, 1), zoqh1Poly(1, 0, 0, 1), zoqh1Poly(0, 1), 1,
			func(ext *AlgebraicExtension) *AlgebraicFunction {
				return zoqh1Elem(ext, nil, nil, zoqh1One(), zoqh1Poly(-8, 12, -6, 1))
			}, zr(1, 3), false},
		// Genus 2, another Pell unit: y² = (x³+2x)² + 4, v = x³ + 2x + y, c = −4, G = x²·y.
		{"genus2 (x^3+2x)^2+4", zoqh1Poly(4, 0, 4, 0, 4, 0, 1), zoqh1Poly(0, 2, 0, 1), zoqh1One(), -4,
			func(ext *AlgebraicExtension) *AlgebraicFunction {
				return zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 0, 1), zoqh1One())
			}, zr(1, 2), true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			ext, basis, D := zoqh1Curve(t, tc.q)
			var G *AlgebraicFunction
			if tc.G != nil {
				G = tc.G(ext)
			}
			f := zoqh1PellWitness(t, tc.q, tc.A, tc.B, tc.c, G, tc.kappa, ext, D)
			if tc.regular {
				// f·dx is finite-regular with residues ±κ·deg(A)·… at ∞± — never second kind.
				model, _ := newInfinityResidueModel(ext)
				if free, ok := model.residueFreeAtInfinity(f); !ok || free {
					t.Fatalf("witness should carry a nonzero residue at ∞ (ok=%v free=%v)", ok, free)
				}
				zoqh1AssertObstructionDeclines(t, tc.name, f, basis, D)
			}
			zoqh1AssertVerifiedElementary(t, tc.name, f, basis, D)
		})
	}
}

// TestFirstSecondKindObstruction_DeclinesThirdKindClasses: the bare third-kind classes the old
// greedy selection used as "second-kind" representatives (y·dx on y² = x⁴+2x and x·y·dx on
// y² = x⁴+1, residues ∓1 and ∓1/2) must not be certified. Both integrals are elementary.
func TestFirstSecondKindObstruction_DeclinesThirdKindClasses(t *testing.T) {
	ext1, basis1, D1 := zoqh1Curve(t, zoqh1Poly(0, 2, 0, 0, 1))
	zoqh1AssertObstructionDeclines(t, "y dx on y²=x⁴+2x", zoqh1Elem(ext1, nil, nil, zoqh1One(), zoqh1One()), basis1, D1)
	ext2, basis2, D2 := zoqh1Curve(t, zoqh1Poly(1, 0, 0, 0, 1))
	xy := zoqh1Elem(ext2, nil, nil, zoqh1Poly(0, 1), zoqh1One())
	zoqh1AssertObstructionDeclines(t, "x·y dx on y²=x⁴+1", xy, basis2, D2)
	// ∫x·√(x⁴+1) dx = x²·y/4 + log(x² + y)/4 — elementary; whatever the pipeline returns, it must
	// not be a first/second-kind certificate, and an elementary answer must verify exactly.
	if res, err := IntegrateWithField(xy, basis2, D2, nil); err == nil && res != nil {
		if res.Certificate != nil && res.Certificate.FirstSecondKindObstruction != nil {
			t.Fatalf("∫x·√(x⁴+1) is elementary, got a first/second-kind certificate: %s", res.Certificate.Reason)
		}
		if res.IsElementary {
			zoqh1AssertVerifiedElementary(t, "x·√(x⁴+1)", xy, basis2, D2)
		}
	}
}

// TestFirstSecondKindObstruction_NonSquareLeadingCoefficient: on y² = 2x⁴+4x the witness
// (3x⁴+4x)/y is elementary only over Q(√2) (= x·y/2 + log(x³+1+x·y/√2)/(3√2)), so no rational
// Pell unit exists and the pipeline may decline — but it must never certify non-elementarity.
// The residues at ∞± are ∓√2·(1/2)… with √lc ∉ Q; ρ_B ≠ 0 must still be detected exactly.
func TestFirstSecondKindObstruction_NonSquareLeadingCoefficient(t *testing.T) {
	q := zoqh1Poly(0, 4, 0, 0, 2)
	ext, basis, D := zoqh1Curve(t, q)
	f := zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 4, 0, 0, 3), q)
	model, _ := newInfinityResidueModel(ext)
	if free, ok := model.residueFreeAtInfinity(f); !ok || free {
		t.Fatalf("(3x⁴+4x)/y on y² = 2x⁴+4x has nonzero residues at ∞± (ok=%v free=%v)", ok, free)
	}
	zoqh1AssertObstructionDeclines(t, "(3x⁴+4x)/√(2x⁴+4x)", f, basis, D)
	res, err := IntegrateWithField(f, basis, D, nil)
	if err == nil && res != nil && !res.IsElementary && res.Certificate != nil &&
		(res.Certificate.FirstSecondKindObstruction != nil || res.Certificate.AbelianClassification != nil) {
		t.Fatalf("elementary over Q(√2), got a first/second-kind certificate: %s", res.Certificate.Reason)
	}
}

// TestFirstSecondKindObstruction_NonSquarefreeRadicandDeclines: on y² = x²·(x³+1) the "first-kind"
// differential dx/y = dx/(x·√(x³+1)) has residues at x = 0 and ∫dx/(x√(x³+1)) =
// (1/3)·log((√(x³+1)−1)/(√(x³+1)+1)) is elementary. The holomorphic basis {xʲ·dx/y} and Genus'
// closed form are theorems only for a squarefree radicand, so the certificate must decline.
func TestFirstSecondKindObstruction_NonSquarefreeRadicandDeclines(t *testing.T) {
	q := zoqh1Poly(0, 0, 1, 0, 0, 1) // x² (x³ + 1)
	ext, basis, D := zoqh1Curve(t, q)
	zoqh1AssertObstructionDeclines(t, "dx/y on y²=x²(x³+1)", zoqh1Elem(ext, nil, nil, zoqh1One(), q), basis, D)
}

// zoqh1AssertCertified checks a genuine negative keeps a FULLY verified certificate.
func zoqh1AssertCertified(t *testing.T, label string, f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, wantPlaces int) *FirstSecondKindObstructionCertificate {
	t.Helper()
	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("%s: %v", label, err)
	}
	if res == nil || res.IsElementary || res.Certificate == nil || res.Certificate.FirstSecondKindObstruction == nil {
		t.Fatalf("%s is non-elementary (independent ground truth) and must keep its certificate, got %+v", label, res)
	}
	obs := res.Certificate.FirstSecondKindObstruction
	if !obs.IdentityVerified || !obs.IndependenceVerified || !obs.ResidueFreeVerified {
		t.Fatalf("%s: certificate not fully verified: %+v", label, obs)
	}
	if obs.InfinitePlaces != wantPlaces || len(obs.ThirdKindRepresentatives) != wantPlaces-1 {
		t.Fatalf("%s: infinite places %d / third-kind reps %d, want %d / %d", label,
			obs.InfinitePlaces, len(obs.ThirdKindRepresentatives), wantPlaces, wantPlaces-1)
	}
	model, why := newInfinityResidueModel(basis.Extension)
	if why != "" {
		t.Fatalf("%s: residue model: %s", label, why)
	}
	for i, w := range obs.ClassRepresentatives {
		if free, ok := model.residueFreeAtInfinity(w); !ok || !free {
			t.Fatalf("%s: second-kind representative %d has a residue at ∞", label, i)
		}
	}
	return obs
}

// TestFirstSecondKindObstruction_GenuineNegativesKeepCertificates: independently known
// non-elementary integrals keep a verified certificate, now with residues at every place proved.
//   - dx/√(1−x⁴) (lemniscatic) and dx/√(x⁴+x+1): nonzero holomorphic differentials, never exact;
//   - x²dx/√(x⁴+1): Chebyshev (m=2, n=4, p=−1/2: (m+1)/n = 3/4, (m+1)/n + p = 1/4 ∉ ℤ) — a
//     second-kind class (residues 0 at ∞±, see the hand expansion above);
//   - dx/√(1−x⁶) (genus 2, Chebyshev 1/6, −1/3 ∉ ℤ) and dx/√(x³+1) (odd degree, one place).
func TestFirstSecondKindObstruction_GenuineNegativesKeepCertificates(t *testing.T) {
	ext, basis, D := zoqh1Curve(t, zoqh1Poly(1, 0, 0, 0, -1))
	obs := zoqh1AssertCertified(t, "dx/√(1−x⁴)", zoqh1Elem(ext, nil, nil, zoqh1One(), zoqh1Poly(1, 0, 0, 0, -1)), basis, D, 2)
	if obs.FirstKindCoefficient == nil || obs.FirstKindCoefficient.Sign() == 0 {
		t.Fatalf("dx/√(1−x⁴) is a pure first-kind class, got c = %v", obs.FirstKindCoefficient)
	}

	q2 := zoqh1Poly(1, 1, 0, 0, 1)
	ext2, basis2, D2 := zoqh1Curve(t, q2)
	zoqh1AssertCertified(t, "dx/√(x⁴+x+1)", zoqh1Elem(ext2, nil, nil, zoqh1One(), q2), basis2, D2, 2)

	q3 := zoqh1Poly(1, 0, 0, 0, 1)
	ext3, basis3, D3 := zoqh1Curve(t, q3)
	obs3 := zoqh1AssertCertified(t, "x²dx/√(x⁴+1)", zoqh1Elem(ext3, nil, nil, zoqh1Poly(0, 0, 1), q3), basis3, D3, 2)
	nonzeroB := false
	for _, b := range obs3.SecondKindCoefficients {
		if b != nil && b.Sign() != 0 {
			nonzeroB = true
		}
	}
	if !nonzeroB {
		t.Fatalf("x²dx/√(x⁴+1) is a second-kind class; its certificate must carry a nonzero b, got %+v", obs3.SecondKindCoefficients)
	}

	q4 := zoqh1Poly(1, 0, 0, 0, 0, 0, -1)
	ext4, basis4, D4 := zoqh1Curve(t, q4)
	zoqh1AssertCertified(t, "dx/√(1−x⁶)", zoqh1Elem(ext4, nil, nil, zoqh1One(), q4), basis4, D4, 2)

	q5 := zoqh1Poly(1, 0, 0, 1)
	ext5, basis5, D5 := zoqh1Curve(t, q5)
	zoqh1AssertCertified(t, "dx/√(x³+1)", zoqh1Elem(ext5, nil, nil, zoqh1One(), q5), basis5, D5, 1)
}

// TestPellRoute_SchultzExample62: ∫√(x(x+5)(x−4)(x−3)) dx (Schultz Example 6.2, pp.23-25) is
// NOT elementary: y·dx = d((2x−1)y/6) − (49/6)·(x²−x)dx/y + 6·dlog(x³+2x²−15x−18+(x+3)y) +
// 35·dx/y. The Pell route must find exactly the residue-matched κ = 6 of p.25 (possible only
// with a residue-free second-kind representative) and a remainder class that agrees with the
// printed one modulo exact differentials.
func TestPellRoute_SchultzExample62(t *testing.T) {
	q := zoqh1Poly(0, 60, -23, -2, 1)
	ext, basis, D := zoqh1Curve(t, q)
	f := zoqh1Elem(ext, nil, nil, zoqh1One(), zoqh1One()) // y
	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("Schultz Example 6.2: %v", err)
	}
	if res == nil || res.IsElementary || res.Certificate == nil || res.Certificate.FirstSecondKindObstruction == nil {
		t.Fatalf("Schultz Example 6.2 is non-elementary with a certified log part; got %+v", res)
	}
	if len(res.LogTerms) != 1 {
		t.Fatalf("expected the single infinity log term, got %d", len(res.LogTerms))
	}
	kappa, ok := ratFromConstRationalFunc(res.LogTerms[0].Coeff)
	if !ok {
		t.Fatalf("log coefficient is not a rational constant: %v", res.LogTerms[0].Coeff)
	}
	// Schultz's argument is x³+2x²−15x−18+(x+3)y with div = 3(∞₊−∞₋)·(±1); the Pell route may use
	// the same unit or its inverse, so compare |κ|·(degree of the unit) with the residue 18.
	arg := res.LogTerms[0].Argument
	if arg == nil || arg.Rep == nil {
		t.Fatalf("missing log argument")
	}
	if !strings.Contains(arg.Rep.String(), "y") {
		t.Fatalf("log argument should involve y: %s", arg.Rep.String())
	}
	absK := new(big.Rat).Abs(kappa)
	if absK.Cmp(big.NewRat(6, 1)) != 0 {
		t.Fatalf("κ = %s, want ±6 (residues ±18 over the order-3 divisor, Schultz p.25)", kappa.RatString())
	}
	obs := res.Certificate.FirstSecondKindObstruction
	if !obs.ResidueFreeVerified || len(obs.ClassRepresentatives) != 1 {
		t.Fatalf("Pell certificate must carry one verified residue-free representative: %+v", obs)
	}
	model, _ := newInfinityResidueModel(ext)
	if free, okR := model.residueFreeAtInfinity(obs.ClassRepresentatives[0]); !okR || !free {
		t.Fatalf("Pell representative has residues at ∞±")
	}
	// The class c·ω₁ + b·w2 must equal the printed −(49/6)(x²−x)dx/y + 35dx/y modulo exact
	// differentials (both are h minus the same residue-matched log part, up to exact terms).
	w1 := obs.FirstKindDifferential
	ours := w1.Scale(polynomial.NewRationalConst(obs.FirstKindCoefficient)).
		Add(obs.ClassRepresentatives[0].Scale(polynomial.NewRationalConst(obs.SecondKindCoefficients[0])))
	printed := zoqh1Elem(ext, nil, nil, zoqh1Poly(0, 49, -49), q).Scale(polynomial.NewRationalConst(big.NewRat(1, 6))).
		Add(zoqh1Elem(ext, nil, nil, zoqh1Poly(35), q))
	diff := ours.Add(printed.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if algebraicFunctionIsZero(diff) {
		return
	}
	r, okR := obstructionExactSpanBound(diff, basis)
	if !okR {
		t.Fatalf("span bound")
	}
	exactGens, _, err := buildExactSpanGenerators(basis, D, r)
	if err != nil {
		t.Fatalf("exact span: %v", err)
	}
	inSpan, serr := inConstantSpanModuloBasis(diff, exactGens, basis)
	if serr != nil || !inSpan {
		t.Fatalf("remainder class differs from Schultz's printed −(49/6)(x²−x)dx/y + 35dx/y by a NON-exact differential (err=%v)", serr)
	}
}

// TestComputeSecondKindDifferentials_EvenDegreeResidueFree: the descriptive Lemma 5.5 selection
// now removes the residues at ∞± too.
func TestComputeSecondKindDifferentials_EvenDegreeResidueFree(t *testing.T) {
	for _, q := range []*polynomial.PolyMV{
		zoqh1Poly(0, 2, 0, 0, 1),
		zoqh1Poly(1, 0, 0, 0, 1),
		zoqh1Poly(-1, 0, 0, 0, 1, 2, 1),
	} {
		ext, basis, D := zoqh1Curve(t, q)
		reps, err := ComputeSecondKindDifferentials(basis, D)
		if err != nil || len(reps) != Genus(basis) {
			t.Fatalf("y²=%s: selection n=%d err=%v", q.String(), len(reps), err)
		}
		model, _ := newInfinityResidueModel(ext)
		for i, w := range reps {
			if free, ok := model.residueFreeAtInfinity(w); !ok || !free {
				t.Fatalf("y²=%s: representative %d has residues at ∞±", q.String(), i)
			}
		}
	}
}
