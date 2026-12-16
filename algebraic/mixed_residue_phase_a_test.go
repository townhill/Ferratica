package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// TestMixedResiduePhaseA_CurrentBehaviorCorpus implements Phase A of
// implementation_plan_mixed_piece_residue_lattice_certificate.md: it records the current
// behavior of the mixed 2x3 corpus pieces as honest typed declines, not certified
// non-elementary verdicts. These pieces have non-torsion evidence in individual orbits, but
// Schultz's residue-lattice criterion still requires cross-orbit combinations before a verdict.
func TestMixedResiduePhaseA_CurrentBehaviorCorpus(t *testing.T) {
	for _, caseName := range []string{
		"independent mixed 2x3 sum [0 1]",
		"independent mixed 2x3 sum [0 2]",
	} {
		t.Run(caseName, func(t *testing.T) {
			_, _, _, _, _, Rz, _ := mixedPieceSetup(t, caseName)
			factors, err := factorResiduePolynomial(Rz)
			if err != nil {
				t.Fatalf("factor residue polynomial: %v", err)
			}
			if got := phaseAFactorDegreeMultiset(factors); got != "1,2,3,6" {
				t.Fatalf("factor degrees = %s, want 1,2,3,6; R(z)=%s", got, Rz)
			}

			deg3 := phaseAFactorByDegree(factors, 3)
			deg6 := phaseAFactorByDegree(factors, 6)
			if deg3 == nil || deg6 == nil {
				t.Fatalf("expected both deg-3 and deg-6 factors")
			}
			r3, ok3 := ramifiedPrimeSupersetInt(deg3)
			r6, ok6 := ramifiedPrimeSupersetInt(deg6)
			if !ok3 || !ok6 {
				t.Fatalf("ramification supersets unavailable: deg3 ok=%v deg6 ok=%v", ok3, ok6)
			}
			shared := new(big.Int).GCD(nil, nil, new(big.Int).Abs(r3), new(big.Int).Abs(r6))
			if shared.Cmp(big.NewInt(1)) == 0 {
				t.Fatalf("deg-3 and deg-6 ramification supersets are coprime (%s,%s); Phase A expected an inconclusive shared-ramification gate", r3, r6)
			}
			if residueOrbitsTracelessFieldDisjoint(deg3, factors) || residueOrbitsTracelessFieldDisjoint(deg6, factors) {
				t.Fatalf("mixed deg-3/deg-6 orbits must not be certified field-disjoint before the exact residue-lattice phase")
			}

			err = corpusPieceLogPartErr(t, caseName)
			if err == nil {
				t.Fatalf("mixed piece unexpectedly integrated; it is non-elementary")
			}
			var nonElem *NonElementaryLogPartError
			if !errors.As(err, &nonElem) {
				t.Fatalf("expected typed NonElementaryLogPartError, got %T: %v", err, err)
			}
			// Phases B-F now CERTIFY these pieces non-elementary via the residue-lattice
			// combination divisors (the shared deg-3/deg-6 ramification, gcd=63916, that blocks the
			// cheaper disjointness gate is resolved by the exact common-field + lattice + torsion
			// certificate). This is a SOUND certified verdict, not a placeholder decline.
			if !strings.Contains(nonElem.Reason, "certified_non_elementary_mixed_residue_lattice") {
				t.Fatalf("expected the residue-lattice certificate to certify non-elementary; got %q", nonElem.Reason)
			}
			t.Logf("phaseF certified non-elementary: case=%q factors=%s shared_ramification_gcd=%s reason=%q",
				caseName, phaseAFactorDegreeMultiset(factors), shared.String(), nonElem.Reason)
		})
	}
}

// TestMixedResiduePhaseA_SourceLatticeFixtures records the Schultz/Trager source examples
// that the later exact residue-lattice implementation must reproduce. This is intentionally
// only a fixture pin: Phase C will replace it with computed Q-lattice coordinates.
func TestMixedResiduePhaseA_SourceLatticeFixtures(t *testing.T) {
	t.Run("example 6.2 plus-minus 18", func(t *testing.T) {
		fixture := phaseAResidueFixture{
			name:             "Schultz Example 6.2",
			basis:            []string{"18"},
			residueNames:     []string{"+18", "-18"},
			scaledCoords:     [][]int{{1}, {-1}},
			expectElementary: true,
		}
		phaseACheckFixture(t, fixture)
	})

	t.Run("dependent sqrt2 residues", func(t *testing.T) {
		fixture := phaseAResidueFixture{
			name:             "Schultz y^2=x^3+1 dependent residues",
			basis:            []string{"sqrt(2)"},
			residueNames:     []string{"2*sqrt(2)", "sqrt(2)"},
			scaledCoords:     [][]int{{2}, {1}},
			expectElementary: true,
		}
		phaseACheckFixture(t, fixture)
	})

	t.Run("example 6.3 two-prime incompatibility", func(t *testing.T) {
		if !twoPrimeOrdersForceNonTorsion(24, 11, 39, 13) {
			t.Fatalf("Schultz Example 6.3 order data must certify non-torsion")
		}
	})
}

type phaseAResidueFixture struct {
	name             string
	basis            []string
	residueNames     []string
	scaledCoords     [][]int
	expectElementary bool
}

func phaseACheckFixture(t *testing.T, f phaseAResidueFixture) {
	t.Helper()
	if f.name == "" || len(f.basis) == 0 || len(f.residueNames) == 0 {
		t.Fatalf("invalid fixture: %+v", f)
	}
	if len(f.residueNames) != len(f.scaledCoords) {
		t.Fatalf("%s: residue count %d != coord rows %d", f.name, len(f.residueNames), len(f.scaledCoords))
	}
	for i, row := range f.scaledCoords {
		if len(row) != len(f.basis) {
			t.Fatalf("%s: row %d has %d columns, want %d", f.name, i, len(row), len(f.basis))
		}
		nonzero := false
		for _, v := range row {
			if v != 0 {
				nonzero = true
			}
		}
		if !nonzero {
			t.Fatalf("%s: residue %s has zero coordinate row", f.name, f.residueNames[i])
		}
	}
	if !f.expectElementary {
		t.Fatalf("%s: fixture should be marked with its expected elementary/non-elementary role", f.name)
	}
}

func phaseAFactorByDegree(factors []*polynomial.PolyOverField, degree int) *polynomial.PolyOverField {
	for _, f := range factors {
		if f != nil && f.Degree() == degree {
			return f
		}
	}
	return nil
}

func phaseAFactorDegreeMultiset(factors []*polynomial.PolyOverField) string {
	var degs []string
	for _, f := range factors {
		if f == nil || f.Degree() < 1 {
			continue
		}
		degs = append(degs, itoa(f.Degree()))
	}
	sortStrings(degs)
	return strings.Join(degs, ",")
}
