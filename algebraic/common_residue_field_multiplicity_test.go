package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-d4r5: polynomial.FactorUnivariateQ returns one entry PER MULTIPLICITY
// (z^2*(108z^3-1)^3 -> [z, z, c, c, c]). A residue value taken at several places is the ordinary
// case in Trager's Ch.5 §5.3 (printed p.278: the multiplicity of a residue r in R is the number
// of places where the integrand has residue r), so BuildCommonResidueField must reduce the
// factor list to the DISTINCT orbits instead of reporting that every root "satisfies two
// factors".

// crfMultPoly is c*z^d + k as a PolyOverField.
func crfMultPoly(c int64, d int, k int64) *polynomial.PolyOverField {
	p := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(c, 1)), d)
	if k != 0 {
		p = p.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(k, 1))))
	}
	return p
}

// crfMultFactor is one factor of a residue polynomial together with its multiplicity.
type crfMultFactor struct {
	p    *polynomial.PolyOverField
	mult int
}

func crfMultProduct(fs []crfMultFactor, useMult bool) *polynomial.PolyOverField {
	acc := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for _, f := range fs {
		m := 1
		if useMult {
			m = f.mult
		}
		acc = acc.Mul(polynomial.PolyPow(f.p, m))
	}
	return acc
}

func crfMultBuild(t *testing.T, R *polynomial.PolyOverField) *CommonResidueField {
	t.Helper()
	crf, ok, err := BuildCommonResidueField(R, 200, 0)
	if err != nil || !ok || crf == nil {
		t.Fatalf("BuildCommonResidueField(%v): ok=%v err=%v", R, ok, err)
	}
	// Every residue must satisfy its assigned orbit factor exactly in K.
	for k, r := range crf.Roots {
		val, vok := crf.SF.EvalRationalPolyAtRoot(r.OrbitFactor, r.Coords)
		if !vok || !crf.SF.IsZeroVec(val) {
			t.Errorf("residue %d does not satisfy its orbit factor in K", k)
		}
	}
	return crf
}

func crfMultOrbitRootCounts(crf *CommonResidueField) []int {
	counts := make([]int, len(crf.Factors))
	for _, r := range crf.Roots {
		counts[r.OrbitIndex]++
	}
	return counts
}

// TestBuildCommonResidueField_RepeatedFactorsIssue is the reported case verbatim.
func TestBuildCommonResidueField_RepeatedFactorsIssue(t *testing.T) {
	c := crfMultPoly(108, 3, -1)
	z := polynomial.NewPolyOverFieldVar("z")
	repeated := polynomial.PolyPow(z, 2).Mul(polynomial.PolyPow(c, 3))
	squarefree := z.Mul(c)

	// Guard the premise: FactorUnivariateQ really does return one entry per multiplicity. Only
	// the NON-CONSTANT entries count: the list may also start with a constant factor carrying the
	// sign and scalar of R (Ferratica-4r0j; here 1/1586874322944 = 1/108^6, the scalar of
	// the multiplicity-3 layer 1259712*z^3 - 11664 = 108^2 * (108*z^3 - 1) cubed, which is also
	// Squarefree's own element 0 since Ferratica-ol8n made its product identity exact).
	facs, err := polynomial.FactorUnivariateQ(repeated)
	if err != nil {
		t.Fatalf("FactorUnivariateQ: %v", err)
	}
	nonConst := 0
	for _, f := range facs {
		if f.Degree() >= 1 {
			nonConst++
		}
	}
	if nonConst != 5 {
		t.Fatalf("premise changed: FactorUnivariateQ returned %d non-constant entries, want 5 (z, z, c, c, c)", nonConst)
	}

	rep := crfMultBuild(t, repeated)
	sq := crfMultBuild(t, squarefree)
	if len(rep.Factors) != 1 || len(sq.Factors) != 1 {
		t.Fatalf("distinct orbit factors: repeated=%d squarefree=%d, want 1 and 1", len(rep.Factors), len(sq.Factors))
	}
	if len(rep.Roots) != 3 || len(sq.Roots) != 3 {
		t.Fatalf("nonzero roots: repeated=%d squarefree=%d, want 3 and 3", len(rep.Roots), len(sq.Roots))
	}
	if rep.SF.Dim != sq.SF.Dim {
		t.Fatalf("splitting field dimension differs: repeated=%d squarefree=%d", rep.SF.Dim, sq.SF.Dim)
	}

	// The whole certificate pipeline must now get past the field (it used to die with
	// "residue satisfies two factors" inside CertifyCommonResidueLattice).
	cert, status, ok, cerr := CertifyCommonResidueLattice(repeated, 100000, 0)
	if cerr != nil || !ok || cert == nil {
		t.Fatalf("CertifyCommonResidueLattice: ok=%v status=%q err=%v", ok, status, cerr)
	}
}

// TestBuildCommonResidueField_MultiplicityFamily varies the multiplicity pattern, the number of
// orbits, dependent vs independent orbits, a rational orbit, a scalar content and a repeated
// zero residue. In every case the multiplicity form must give the same orbits, the same nonzero
// roots, the same field and the same residue lattice as its squarefree part.
func TestBuildCommonResidueField_MultiplicityFamily(t *testing.T) {
	z := crfMultPoly(1, 1, 0)
	cases := []struct {
		name      string
		factors   []crfMultFactor
		orbits    int
		roots     int
		scalarMul int64 // extra rational content on the repeated form only (0 = none)
	}{
		{"mult(1,2,3)_two_orbits", []crfMultFactor{{crfMultPoly(1, 2, -2), 2}, {crfMultPoly(1, 3, -3), 1}, {z, 4}}, 2, 5, 0},
		{"mult(3,2)_dependent_orbits", []crfMultFactor{{crfMultPoly(1, 2, -2), 3}, {crfMultPoly(1, 2, -8), 2}}, 2, 4, 0},
		{"mult(1,1,1)_three_orbits", []crfMultFactor{{crfMultPoly(1, 2, -2), 1}, {crfMultPoly(1, 2, -3), 1}, {crfMultPoly(1, 2, -5), 1}}, 3, 6, 0},
		{"single_rational_orbit_cubed", []crfMultFactor{{crfMultPoly(1, 1, -1), 3}}, 1, 1, 0},
		{"rational_orbits_mult(2,3)_with_z", []crfMultFactor{{crfMultPoly(1, 1, -1), 2}, {crfMultPoly(1, 1, 2), 3}, {z, 1}}, 2, 2, 0},
		{"scalar_content", []crfMultFactor{{crfMultPoly(1, 2, -2), 2}, {z, 2}}, 1, 2, 7},
		{"only_zero_residue_repeated", []crfMultFactor{{crfMultPoly(1, 2, -2), 1}, {z, 3}}, 1, 2, 0},
		{"cubic_orbit_mult(2)_and_quadratic", []crfMultFactor{{crfMultPoly(1, 3, -3), 2}, {crfMultPoly(1, 2, -2), 1}}, 2, 5, 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			repeated := crfMultProduct(tc.factors, true)
			if tc.scalarMul != 0 {
				repeated = repeated.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(tc.scalarMul, 1))))
			}
			squarefree := crfMultProduct(tc.factors, false)

			rep := crfMultBuild(t, repeated)
			sq := crfMultBuild(t, squarefree)

			if len(rep.Factors) != tc.orbits || len(sq.Factors) != tc.orbits {
				t.Errorf("distinct orbit factors: repeated=%d squarefree=%d, want %d", len(rep.Factors), len(sq.Factors), tc.orbits)
			}
			if len(rep.Roots) != tc.roots || len(sq.Roots) != tc.roots {
				t.Errorf("nonzero roots: repeated=%d squarefree=%d, want %d", len(rep.Roots), len(sq.Roots), tc.roots)
			}
			if rep.SF.Dim != sq.SF.Dim {
				t.Errorf("field dimension: repeated=%d squarefree=%d", rep.SF.Dim, sq.SF.Dim)
			}
			// Each orbit keeps exactly deg(orbit) roots: no root is attributed twice or dropped.
			for i, n := range crfMultOrbitRootCounts(rep) {
				if n != rep.Factors[i].Degree() {
					t.Errorf("orbit %d (%v) has %d roots, want its degree %d", i, rep.Factors[i], n, rep.Factors[i].Degree())
				}
			}
			latRep, err := rep.ResidueLattice()
			if err != nil {
				t.Fatalf("repeated ResidueLattice: %v", err)
			}
			latSq, err := sq.ResidueLattice()
			if err != nil {
				t.Fatalf("squarefree ResidueLattice: %v", err)
			}
			if latRep.Rank != latSq.Rank {
				t.Errorf("residue lattice rank: repeated=%d squarefree=%d", latRep.Rank, latSq.Rank)
			}
		})
	}
}

// TestContainsAssociate pins the exact dedup relation: equal up to a nonzero rational scalar,
// and nothing coarser (distinct irreducibles of equal degree stay distinct).
func TestContainsAssociate(t *testing.T) {
	a := crfMultPoly(1, 2, -2)
	scaled := a.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-5, 3))))
	other := crfMultPoly(1, 2, -3)
	if !containsAssociate([]*polynomial.PolyOverField{a}, scaled) {
		t.Errorf("z^2-2 and -5/3*(z^2-2) must be the same orbit")
	}
	if containsAssociate([]*polynomial.PolyOverField{a}, other) {
		t.Errorf("z^2-2 and z^2-3 must stay distinct orbits")
	}
	if containsAssociate(nil, a) {
		t.Errorf("empty list contains nothing")
	}
}

// TestBuildCommonResidueField_InconsistentFactorsStillRejected: the "residue satisfies two
// factors" guard is kept, but a genuinely inconsistent input cannot be built through the public
// API. BuildCommonResidueField derives its orbits from FactorUnivariateQ, whose factors are
// pairwise coprime (they come from distinct squarefree classes or from a factorization of one
// squarefree part), so no root can lie on two distinct orbits; the only way to reach the guard
// is a factorizer bug. What IS testable, and is the point of Ferratica-d4r5, is that the
// guard no longer fires on repeated factors, and that an empty orbit set is still an error.
func TestBuildCommonResidueField_InconsistentFactorsStillRejected(t *testing.T) {
	// Only the zero residue, however often repeated: no nonzero orbit, still a decline-by-error.
	zsq := polynomial.PolyPow(polynomial.NewPolyOverFieldVar("z"), 4)
	if _, ok, err := BuildCommonResidueField(zsq, 200, 0); err == nil || ok {
		t.Fatalf("z^4 has no nonzero residue orbit: want an error, got ok=%v err=%v", ok, err)
	}
}
