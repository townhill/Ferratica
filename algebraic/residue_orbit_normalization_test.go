package algebraic

import (
	"fmt"
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// A residue orbit is determined by its ROOTS. Trager Ch.5 (printed pp.275-276) builds
// R(Z) = prod(Z*D' - g) and then reads off only the splitting field of R and a Q-basis of its
// roots, so multiplying an orbit by a unit of K changes nothing mathematically -- but it
// changes everything about the cost of the constructions that consume it, because that unit
// rides along in every coefficient of the log term built from the orbit.
//
// factorResiduePolynomial used to get the monic representative by accident.
// polynomial.Squarefree runs each factor produced inside Yun's loop through
// normalizeGCDForExactDivision (which monicizes) but appends the leftover cofactor S*
// unnormalized, so whether an orbit arrived monic depended on which branch of Yun's algorithm
// happened to produce it. For
//
//	int((-a+x-sqrt(1+a^2))/((-a+x+sqrt(1+a^2))*sqrt((-a+x)*(1+x^2))), x)
//
// over K = Q(a)[c1]/(c1^2-a^2-1), R(z) is z^6 times a quadratic; taking the whole degree-8
// polynomial into Squarefree put the orbit on the gcd branch and it came back monic as
// z^2 + 2*a + 2*c1, while splitting the z^6 off first put the same orbit on the leftover
// branch and it came back as
//
//	(-8*a^4+8*c1*a^3-8*a^2+4*c1*a-1)*z^2 + 8*a^3-8*c1*a^2+6*a-2*c1
//
// whose degree-4 leading coefficient then propagated into the Bareiss dlog solve inside
// constructAlgebraicLogTerm and turned a 6.3-second integral into an unbounded grind.
//
// These tests pin the property directly rather than through that integrand: whatever K-unit
// an orbit arrives scaled by, and whatever power of z pads it, factorResiduePolynomial must
// return the same monic power-basis representative.

// residueNormalizationField builds a DifferentialField whose constant field is
// K = Q(sqrt(3)) = Q(c1)/(c1^2-3), the shape factorResiduePolynomial's relative-factorization
// branch requires (exactly one algebraic constant).
func residueNormalizationField(t *testing.T) (*polynomial.DifferentialField, string) {
	t.Helper()
	parsed, errs := parser.Parse("x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	if _, _, err := builder.BuildFraction(parsed); err != nil {
		t.Fatalf("build: %v", err)
	}
	field := builder.Field
	if field == nil || !field.HasAlgebraicConstants() ||
		field.ConstField == nil || len(field.ConstField.AlgebraicConstants) != 1 {
		t.Fatalf("expected exactly one algebraic constant in the constant field, got %#v", field)
	}
	return field, "c1"
}

// residueKElement returns the element (p + q*c1) of K as a coefficient.
func residueKElement(constVar string, p, q *big.Rat) *polynomial.RationalFunc {
	c := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(constVar),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	return c.Mul(polynomial.NewRationalConst(q)).Add(polynomial.NewRationalConst(p))
}

// welzQuadraticOrbit is z^2 + (7/162)*c1 - 2/27, the hand-verified degree-2 residue orbit of
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) over K = Q(sqrt(3)). It is irreducible over K: its
// roots are square roots of 2/27 - (7/162)*sqrt(3), which is not a square in Q(sqrt(3)).
func welzQuadraticOrbit(constVar string) *polynomial.PolyOverField {
	z := polynomial.NewPolyOverFieldVar("z")
	return z.Mul(z).Add(polynomial.NewPolyOverFieldConst(
		residueKElement(constVar, big.NewRat(-2, 27), big.NewRat(7, 162))))
}

// timesMonomial returns z^m * p.
func timesMonomial(p *polynomial.PolyOverField, m int) *polynomial.PolyOverField {
	if m <= 0 {
		return p
	}
	return p.Mul(polynomial.NewPolyOverFieldMonomial(
		p.Var, polynomial.NewRationalConst(big.NewRat(1, 1)), m))
}

// nonzeroOrbitsOf drops the bare-z factors, mirroring what every consumer of
// factorResiduePolynomial does with the zero residues.
func nonzeroOrbitsOf(factors []*polynomial.PolyOverField) []*polynomial.PolyOverField {
	var out []*polynomial.PolyOverField
	for _, f := range factors {
		if f == nil || f.Degree() < 1 {
			continue
		}
		if f.Degree() == 1 && (f.Const == nil || f.Const.IsZero()) {
			continue
		}
		out = append(out, f)
	}
	return out
}

func assertMonic(t *testing.T, label string, p *polynomial.PolyOverField) {
	t.Helper()
	lc := p.LeadingCoeff()
	if lc == nil || !lc.IsOne() {
		t.Fatalf("%s: residue orbit must be returned as its monic associate, got leading coefficient %v in %s",
			label, lc, p.String())
	}
}

// TestResidueOrbitIsMonicWhateverUnitScalesIt is the targeted regression: a residue polynomial
// that is already squarefree of degree 2 goes down Squarefree's unnormalized leftover branch,
// so before the fix the K-unit it was scaled by survived into the returned orbit.
func TestResidueOrbitIsMonicWhateverUnitScalesIt(t *testing.T) {
	field, constVar := residueNormalizationField(t)
	want := welzQuadraticOrbit(constVar).String()

	units := []struct {
		name string
		p, q *big.Rat
	}{
		{"1", big.NewRat(1, 1), big.NewRat(0, 1)},
		{"5", big.NewRat(5, 1), big.NewRat(0, 1)},
		{"-3/7", big.NewRat(-3, 7), big.NewRat(0, 1)},
		{"2*c1", big.NewRat(0, 1), big.NewRat(2, 1)},
		{"5+2*c1", big.NewRat(5, 1), big.NewRat(2, 1)},
		{"-1/4-9*c1", big.NewRat(-1, 4), big.NewRat(-9, 1)},
	}
	for _, u := range units {
		t.Run("unit="+u.name, func(t *testing.T) {
			scaled := welzQuadraticOrbit(constVar).Mul(
				polynomial.NewPolyOverFieldConst(residueKElement(constVar, u.p, u.q)))
			factors, err := factorResiduePolynomial(scaled, field)
			if err != nil {
				t.Fatalf("factorResiduePolynomial: %v", err)
			}
			orbits := nonzeroOrbitsOf(factors)
			if len(orbits) != 1 {
				t.Fatalf("expected one nonzero orbit, got %d: %v", len(orbits), factorStrings(factors))
			}
			assertMonic(t, "unit="+u.name, orbits[0])
			if got := orbits[0].String(); got != want {
				t.Fatalf("orbit depends on the unit it arrived scaled by:\n got  %s\n want %s", got, want)
			}
		})
	}
}

// TestResidueOrbitIsIndependentOfZeroResiduePadding is the general family the bug belongs to:
// padding R with z^m routes the SAME orbit through a different branch of Yun's algorithm
// (gcd-normalized rather than leftover), and the returned orbit must not be able to tell.
// m = 6 with a K-unit is the exact shape of the Welz parametric integrand.
func TestResidueOrbitIsIndependentOfZeroResiduePadding(t *testing.T) {
	field, constVar := residueNormalizationField(t)
	want := welzQuadraticOrbit(constVar).String()

	for _, m := range []int{0, 1, 2, 3, 6, 8} {
		for _, scale := range []bool{false, true} {
			name := fmt.Sprintf("m=%d/scaled=%v", m, scale)
			t.Run(name, func(t *testing.T) {
				R := welzQuadraticOrbit(constVar)
				if scale {
					// -1/4 - 9*c1 is a unit of K that the unpadded path demonstrably does
					// not strip on its own, so scaled=true/m=0 is the leftover-branch case
					// and the m>0 rows are the gcd-branch case: the assertion below is that
					// the two agree.
					R = R.Mul(polynomial.NewPolyOverFieldConst(
						residueKElement(constVar, big.NewRat(-1, 4), big.NewRat(-9, 1))))
				}
				R = timesMonomial(R, m)

				factors, err := factorResiduePolynomial(R, field)
				if err != nil {
					t.Fatalf("factorResiduePolynomial: %v", err)
				}
				orbits := nonzeroOrbitsOf(factors)
				if len(orbits) != 1 {
					t.Fatalf("expected one nonzero orbit, got %d: %v", len(orbits), factorStrings(factors))
				}
				assertMonic(t, name, orbits[0])
				if got := orbits[0].String(); got != want {
					t.Fatalf("orbit depends on the z^%d padding:\n got  %s\n want %s", m, got, want)
				}
				// The zero residues must still be reported exactly once, as they were before
				// the monomial split: consumers filter on "degree 1 with zero constant term".
				zeroFactors := len(factors) - len(orbits)
				if m > 0 && zeroFactors != 1 {
					t.Fatalf("expected exactly one bare-z factor for z^%d, got %d: %v",
						m, zeroFactors, factorStrings(factors))
				}
				if m == 0 && zeroFactors != 0 {
					t.Fatalf("unpadded R must produce no bare-z factor, got %d: %v",
						zeroFactors, factorStrings(factors))
				}
			})
		}
	}
}

// TestResidueOrbitNormalizationStillSplitsReducibleOrbits guards the other direction:
// monicizing must not cost the relative factorization its ability to split. Over
// K = Q(sqrt(3)) the polynomial z^2 - 3 is reducible -- it is (z-c1)(z+c1) -- so a unit
// multiple of it must come back as two monic linear factors with roots +-c1, not as one
// quadratic. A monicization that silently failed would leave the product unsplit.
func TestResidueOrbitNormalizationStillSplitsReducibleOrbits(t *testing.T) {
	field, constVar := residueNormalizationField(t)
	z := polynomial.NewPolyOverFieldVar("z")
	reducible := z.Mul(z).Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalConst(big.NewRat(-3, 1))))

	for _, scale := range []bool{false, true} {
		t.Run(fmt.Sprintf("scaled=%v", scale), func(t *testing.T) {
			R := reducible
			if scale {
				R = R.Mul(polynomial.NewPolyOverFieldConst(
					residueKElement(constVar, big.NewRat(-1, 4), big.NewRat(9, 1))))
			}
			factors, err := factorResiduePolynomial(R, field)
			if err != nil {
				t.Fatalf("factorResiduePolynomial: %v", err)
			}
			orbits := nonzeroOrbitsOf(factors)
			if len(orbits) != 2 {
				t.Fatalf("z^2-3 splits over Q(sqrt(3)); expected 2 linear orbits, got %d: %v",
					len(orbits), factorStrings(factors))
			}
			for i, o := range orbits {
				if o.Degree() != 1 {
					t.Fatalf("orbit %d: expected a linear factor, got %s", i, o.String())
				}
				assertMonic(t, fmt.Sprintf("orbit %d", i), o)
			}
			// The two roots are +c1 and -c1, so the constant terms are -c1 and +c1 and their
			// sum is zero. Checking the sum rather than the order keeps the test independent
			// of the factorization's output ordering.
			sum := orbits[0].Const.Add(orbits[1].Const)
			if sum == nil || !sum.IsZero() {
				t.Fatalf("roots of z^2-3 must be +-sqrt(3): constant terms %s and %s do not cancel",
					orbits[0].Const.String(), orbits[1].Const.String())
			}
		})
	}
}

func factorStrings(factors []*polynomial.PolyOverField) []string {
	out := make([]string, 0, len(factors))
	for _, f := range factors {
		if f == nil {
			out = append(out, "<nil>")
			continue
		}
		out = append(out, f.String())
	}
	return out
}
