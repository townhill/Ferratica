package algebraic

import (
	"fmt"
	"math/big"
	"time"

	"ferratica/polynomial"
)

const (
	CommonResidueLatticeStatusCertified              = "certified_common_residue_lattice"
	CommonResidueLatticeStatusUnsupportedCommonField = "unsupported_common_residue_field"
	CommonResidueLatticeStatusUnsupportedLattice     = "unsupported_residue_lattice_budget"
)

// CommonResidueLatticeCertification is the checked Phase-4 artifact consumed by later
// divisor-principality phases: all nonzero residue roots live in one exact common field, and the
// Q-span of those residues has a denominator-cleared lattice with exact reconstruction checks.
type CommonResidueLatticeCertification struct {
	Field       *CommonResidueField
	Lattice     *ResidueLattice
	Certificate *CommonResidueLatticeCertificate
}

// CommonResidueLatticeCertificate records the auditable invariants behind Trager Ch.5 page 275's
// "extract a Q-basis of residues" step. It is metadata plus proof flags; the exact field and
// lattice are carried by CommonResidueLatticeCertification.
type CommonResidueLatticeCertificate struct {
	Status                     string
	FieldDimension             int
	OrbitCount                 int
	RootCount                  int
	ResidueRank                int
	OrbitDegrees               []int
	OrbitRootCounts            []int
	BasisResidue               []int
	Scales                     []*big.Int
	OrbitAssignmentChecked     bool
	ReconstructionChecked      bool
	DenominatorClearingChecked bool
	SourceCitations            []string
}

// CertifyCommonResidueLattice builds and verifies the exact common residue field plus Q-lattice.
// ok=false is a typed, correctness-preserving decline; ok=true means every root assignment,
// residue-basis reconstruction, and integer denominator clearing was checked exactly over Q.
func CertifyCommonResidueLattice(
	Rz *polynomial.PolyOverField,
	dimBudget int,
	timeBudget time.Duration,
) (*CommonResidueLatticeCertification, string, bool, error) {
	crf, ok, err := BuildCommonResidueField(Rz, dimBudget, timeBudget)
	if err != nil {
		return nil, "", false, fmt.Errorf("CertifyCommonResidueLattice: common field: %w", err)
	}
	if !ok || crf == nil {
		return nil, CommonResidueLatticeStatusUnsupportedCommonField, false, nil
	}

	lat, err := crf.ResidueLattice()
	if err != nil {
		return nil, CommonResidueLatticeStatusUnsupportedLattice, false, fmt.Errorf("CertifyCommonResidueLattice: residue lattice: %w", err)
	}
	if lat == nil {
		return nil, CommonResidueLatticeStatusUnsupportedLattice, false, fmt.Errorf("CertifyCommonResidueLattice: nil residue lattice")
	}

	cert, err := verifyCommonResidueLatticeCertificate(crf, lat)
	if err != nil {
		return nil, "", false, err
	}
	return &CommonResidueLatticeCertification{
		Field:       crf,
		Lattice:     lat,
		Certificate: cert,
	}, CommonResidueLatticeStatusCertified, true, nil
}

func verifyCommonResidueLatticeCertificate(crf *CommonResidueField, lat *ResidueLattice) (*CommonResidueLatticeCertificate, error) {
	if crf == nil || crf.SF == nil {
		return nil, fmt.Errorf("CertifyCommonResidueLattice: missing common residue field")
	}
	if lat == nil {
		return nil, fmt.Errorf("CertifyCommonResidueLattice: missing residue lattice")
	}
	dim := crf.SF.Dim
	if dim < 1 {
		return nil, fmt.Errorf("CertifyCommonResidueLattice: invalid field dimension %d", dim)
	}
	if len(crf.Factors) == 0 {
		return nil, fmt.Errorf("CertifyCommonResidueLattice: no residue orbit factors")
	}
	if len(crf.Roots) == 0 {
		return nil, fmt.Errorf("CertifyCommonResidueLattice: no nonzero residue roots")
	}
	if lat.Rank < 1 || lat.Rank > len(crf.Roots) {
		return nil, fmt.Errorf("CertifyCommonResidueLattice: residue rank %d outside 1..%d", lat.Rank, len(crf.Roots))
	}
	if len(lat.BasisResidue) != lat.Rank || len(lat.Scale) != lat.Rank {
		return nil, fmt.Errorf("CertifyCommonResidueLattice: lattice shape mismatch")
	}
	if len(lat.Coords) != len(crf.Roots) || len(lat.IntCoords) != len(crf.Roots) {
		return nil, fmt.Errorf("CertifyCommonResidueLattice: coordinate row count mismatch")
	}

	orbitDegrees := make([]int, len(crf.Factors))
	orbitRootCounts := make([]int, len(crf.Factors))
	for i, factor := range crf.Factors {
		if factor == nil || factor.Degree() < 1 {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: invalid orbit factor %d", i)
		}
		orbitDegrees[i] = factor.Degree()
	}

	for k, root := range crf.Roots {
		if root.OrbitIndex < 0 || root.OrbitIndex >= len(crf.Factors) {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: residue %d has invalid orbit index %d", k, root.OrbitIndex)
		}
		if len(root.Coords) != dim {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: residue %d coordinate length %d != field dimension %d", k, len(root.Coords), dim)
		}
		if crf.SF.IsZeroVec(root.Coords) {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: residue %d is zero but should have been excluded", k)
		}
		for j, factor := range crf.Factors {
			// Orbit factors over a nontrivial coefficient field carry the algebraic constant, so
			// they cannot be evaluated as RATIONAL polynomials. Use the embedding recorded on the
			// field — the one the residues themselves were selected under — so that the check
			// stays exact and, crucially, stays consistent with that choice.
			val, vok := evalOrbitFactorAtResidue(crf, factor, root.Coords)
			if !vok {
				return nil, fmt.Errorf("CertifyCommonResidueLattice: could not evaluate orbit factor %d at residue %d", j, k)
			}
			isRoot := crf.SF.IsZeroVec(val)
			if j == root.OrbitIndex && !isRoot {
				return nil, fmt.Errorf("CertifyCommonResidueLattice: residue %d does not satisfy assigned orbit factor", k)
			}
			if j != root.OrbitIndex && isRoot {
				return nil, fmt.Errorf("CertifyCommonResidueLattice: residue %d satisfies two orbit factors", k)
			}
		}
		orbitRootCounts[root.OrbitIndex]++
	}
	for i, count := range orbitRootCounts {
		if count == 0 {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: orbit factor %d has no represented roots", i)
		}
	}

	seenBasis := make(map[int]bool, lat.Rank)
	for j, bIdx := range lat.BasisResidue {
		if bIdx < 0 || bIdx >= len(crf.Roots) {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: basis residue index %d out of range", bIdx)
		}
		if seenBasis[bIdx] {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: duplicate basis residue index %d", bIdx)
		}
		seenBasis[bIdx] = true
		if len(lat.Coords[bIdx]) != lat.Rank {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: basis coordinate row width mismatch")
		}
		for col := 0; col < lat.Rank; col++ {
			want := big.NewRat(0, 1)
			if col == j {
				want = big.NewRat(1, 1)
			}
			if lat.Coords[bIdx][col].Cmp(want) != 0 {
				return nil, fmt.Errorf("CertifyCommonResidueLattice: basis residue %d is not unit vector in column %d", bIdx, j)
			}
		}
	}

	for k := range crf.Roots {
		if len(lat.Coords[k]) != lat.Rank || len(lat.IntCoords[k]) != lat.Rank {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: residue %d lattice row width mismatch", k)
		}
		relation := zeroRats(len(crf.Roots))
		relation[k].SetInt64(1)
		for j, bIdx := range lat.BasisResidue {
			relation[bIdx].Sub(relation[bIdx], lat.Coords[k][j])
		}
		if !crf.IsZeroResidueForm(relation) {
			return nil, fmt.Errorf("CertifyCommonResidueLattice: residue %d failed exact basis reconstruction", k)
		}

		for j := 0; j < lat.Rank; j++ {
			if lat.Scale[j] == nil || lat.Scale[j].Sign() <= 0 {
				return nil, fmt.Errorf("CertifyCommonResidueLattice: invalid denominator scale for column %d", j)
			}
			if lat.IntCoords[k][j] == nil {
				return nil, fmt.Errorf("CertifyCommonResidueLattice: nil integer coordinate at (%d,%d)", k, j)
			}
			cleared := new(big.Rat).SetFrac(lat.IntCoords[k][j], lat.Scale[j])
			if cleared.Cmp(lat.Coords[k][j]) != 0 {
				return nil, fmt.Errorf("CertifyCommonResidueLattice: denominator-cleared coordinate mismatch at (%d,%d)", k, j)
			}
		}
	}

	return &CommonResidueLatticeCertificate{
		Status:                     CommonResidueLatticeStatusCertified,
		FieldDimension:             dim,
		OrbitCount:                 len(crf.Factors),
		RootCount:                  len(crf.Roots),
		ResidueRank:                lat.Rank,
		OrbitDegrees:               append([]int(nil), orbitDegrees...),
		OrbitRootCounts:            append([]int(nil), orbitRootCounts...),
		BasisResidue:               append([]int(nil), lat.BasisResidue...),
		Scales:                     cloneBigInts(lat.Scale),
		OrbitAssignmentChecked:     true,
		ReconstructionChecked:      true,
		DenominatorClearingChecked: true,
		SourceCitations: []string{
			"Trager/images/Chapter 5/page_275.png: formula (7) and Q-basis extraction for residues",
			"implementation_plan_mixed_piece_residue_lattice_certificate.md: Phase B/B' common residue field and Phase C residue lattice",
		},
	}, nil
}

func zeroRats(n int) []*big.Rat {
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = new(big.Rat)
	}
	return out
}

func cloneBigInts(xs []*big.Int) []*big.Int {
	out := make([]*big.Int, len(xs))
	for i, x := range xs {
		if x == nil {
			continue
		}
		out[i] = new(big.Int).Set(x)
	}
	return out
}

// CertifyCommonResidueLatticeOverK is the K != Q entry point: it builds the common residue
// field with the single-generator machinery (BuildCommonResidueFieldOverK) and then applies the
// SAME lattice construction and verification as the rational path.
//
// The rational entry point cannot be used here — BuildCommonResidueField opens with
// FactorUnivariateQ, which fails outright on a residue polynomial whose coefficients lie in a
// nontrivial coefficient field ("constant term must be constant"). Everything after the field
// construction is shared, because Trager's Q-basis step (p.275) operates on coordinate vectors
// and is indifferent to where they came from.
func CertifyCommonResidueLatticeOverK(
	Rz *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
	orbits []*polynomial.PolyOverField,
	branch int,
	dimBudget int,
) (*CommonResidueLatticeCertification, string, bool, error) {
	crf, _, ok, err := BuildCommonResidueFieldOverK(Rz, field, orbits, branch, dimBudget)
	if err != nil {
		return nil, "", false, fmt.Errorf("CertifyCommonResidueLatticeOverK: common field: %w", err)
	}
	if !ok || crf == nil {
		return nil, CommonResidueLatticeStatusUnsupportedCommonField, false, nil
	}
	return certifyFromCommonResidueField(crf)
}

// certifyFromCommonResidueField performs the lattice construction and verification shared by the
// rational and coefficient-field entry points.
func certifyFromCommonResidueField(
	crf *CommonResidueField,
) (*CommonResidueLatticeCertification, string, bool, error) {
	lat, err := crf.ResidueLattice()
	if err != nil {
		return nil, CommonResidueLatticeStatusUnsupportedLattice, false, fmt.Errorf("CertifyCommonResidueLattice: residue lattice: %w", err)
	}
	if lat == nil {
		return nil, CommonResidueLatticeStatusUnsupportedLattice, false, fmt.Errorf("CertifyCommonResidueLattice: nil residue lattice")
	}
	cert, err := verifyCommonResidueLatticeCertificate(crf, lat)
	if err != nil {
		return nil, "", false, err
	}
	return &CommonResidueLatticeCertification{
		Field:       crf,
		Lattice:     lat,
		Certificate: cert,
	}, CommonResidueLatticeStatusCertified, true, nil
}


// evalOrbitFactorAtResidue evaluates an orbit factor at a residue, using the coefficient-field
// embedding when the factor is not rational. Returns ok=false rather than guessing.
func evalOrbitFactorAtResidue(
	crf *CommonResidueField,
	factor *polynomial.PolyOverField,
	coords []*big.Rat,
) ([]*big.Rat, bool) {
	if crf == nil || crf.SF == nil || factor == nil {
		return nil, false
	}
	if val, ok := crf.SF.EvalRationalPolyAtRoot(factor, coords); ok {
		return val, true
	}
	if crf.Emb == nil {
		return nil, false
	}
	embedded, ok := crf.Emb.EmbedPoly(factor)
	if !ok {
		return nil, false
	}
	return crf.SF.EvalEmbeddedPolyAtRoot(embedded, coords)
}
