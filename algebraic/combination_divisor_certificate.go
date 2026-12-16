package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

const (
	CombinationDivisorStatusCertified   = "certified_combination_divisors"
	CombinationDivisorStatusUnsupported = "unsupported_combination_divisors"
)

// CombinationDivisorCertification is the checked Phase-5A artifact connecting
// the common residue lattice to Trager's divisor blocks. It carries both the
// exact constructed divisors and an auditable certificate that the integer
// residue-coordinate matrix was faithfully translated into divisor data.
type CombinationDivisorCertification struct {
	System      *CombinationDivisorSystem
	Certificate *CombinationDivisorCertificate
}

// CombinationDivisorCertificate records the source-backed invariants needed
// before a divisor-principality or finite-field torsion test can consume the
// mixed residue-lattice divisor system.
type CombinationDivisorCertificate struct {
	Status                    string
	Rank                      int
	OrbitCount                int
	RootCount                 int
	InfinityPlaceCount        int
	CombinationCount          int
	CrossOrbitCount           int
	OrbitDegrees              []int
	OrbitRootCounts           []int
	Scales                    []*big.Int
	DegreeZeroChecked         bool
	ConjugateCountsChecked    bool
	PlacesOnCurveChecked      bool
	IntegerCoordinatesChecked bool
	OrbitSupportsChecked      bool
	SourceCitations           []string
}

// CertifyCombinationDivisors builds and verifies the exact divisor system
// associated with a certified common residue lattice. ok=false is a typed,
// correctness-preserving decline; ok=true means every combination divisor C_j
// has checked degree-zero, conjugate-count, on-curve, integer-coordinate, and
// orbit-support invariants.
func CertifyCombinationDivisors(
	latticeBundle *CommonResidueLatticeCertification,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) (*CombinationDivisorCertification, string, bool, error) {
	return CertifyCombinationDivisorsOverK(latticeBundle, A, DPrime, den, f, basis, D, nil)
}

// CertifyCombinationDivisorsOverK is CertifyCombinationDivisors with the represented coefficient
// field threaded through, so that residue place-finding can descend to a single-generator
// presentation. Passing nil reproduces the historic Q-only behaviour exactly.
func CertifyCombinationDivisorsOverK(
	latticeBundle *CommonResidueLatticeCertification,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*CombinationDivisorCertification, string, bool, error) {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Lattice == nil || latticeBundle.Certificate == nil {
		return nil, "", false, fmt.Errorf("CertifyCombinationDivisors: missing certified common residue lattice")
	}
	sys, ok, err := BuildCombinationDivisorsOverK(latticeBundle.Field, latticeBundle.Lattice, A, DPrime, den, f, basis, D, field)
	if err != nil {
		return nil, "", false, fmt.Errorf("CertifyCombinationDivisors: build: %w", err)
	}
	if !ok || sys == nil {
		return nil, CombinationDivisorStatusUnsupported, false, nil
	}
	cert, ok, err := verifyCombinationDivisorCertificate(latticeBundle, sys)
	if err != nil {
		return nil, "", false, err
	}
	if !ok {
		return nil, CombinationDivisorStatusUnsupported, false, nil
	}
	return &CombinationDivisorCertification{
		System:      sys,
		Certificate: cert,
	}, CombinationDivisorStatusCertified, true, nil
}

func verifyCombinationDivisorCertificate(
	latticeBundle *CommonResidueLatticeCertification,
	sys *CombinationDivisorSystem,
) (*CombinationDivisorCertificate, bool, error) {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Lattice == nil || latticeBundle.Certificate == nil {
		return nil, false, fmt.Errorf("CertifyCombinationDivisors: missing input")
	}
	if sys == nil {
		return nil, false, fmt.Errorf("CertifyCombinationDivisors: missing divisor system")
	}
	crf := latticeBundle.Field
	lat := latticeBundle.Lattice
	if sys.Rank < lat.Rank {
		return nil, false, fmt.Errorf("CertifyCombinationDivisors: completed rank %d below finite rank %d", sys.Rank, lat.Rank)
	}
	if len(sys.Places) != len(crf.Factors) {
		return nil, false, fmt.Errorf("CertifyCombinationDivisors: place count mismatch")
	}
	if len(sys.Combinations) != sys.Rank {
		return nil, false, fmt.Errorf("CertifyCombinationDivisors: combination count mismatch")
	}
	if len(sys.FiniteResidueCoords) != len(crf.Roots) {
		return nil, false, fmt.Errorf("CertifyCombinationDivisors: integer-coordinate row mismatch")
	}
	if len(sys.ResidueBasis) != sys.Rank {
		return nil, false, fmt.Errorf("CertifyCombinationDivisors: residue basis count mismatch")
	}
	for j, value := range sys.ResidueBasis {
		if len(value) != crf.SF.Dim {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: residue basis %d dimension mismatch", j)
		}
	}
	if !sys.DegreeZero || !sys.ConjugateCountsOK || !sys.AllPlacesOnCurve {
		return nil, false, nil
	}

	orbitDegrees := make([]int, len(crf.Factors))
	orbitRootCounts := make([]int, len(crf.Factors))
	for i, factor := range crf.Factors {
		if factor == nil || factor.Degree() < 1 {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: invalid orbit factor %d", i)
		}
		orbitDegrees[i] = factor.Degree()
	}
	for k, root := range crf.Roots {
		if root.OrbitIndex < 0 || root.OrbitIndex >= len(crf.Factors) {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: residue %d invalid orbit %d", k, root.OrbitIndex)
		}
		orbitRootCounts[root.OrbitIndex]++
	}

	for i, pd := range sys.Places {
		if pd.OrbitIndex != i {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: place %d has orbit index %d", i, pd.OrbitIndex)
		}
		if pd.Factor == nil {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: place %d missing factor", i)
		}
		if !pd.Built || !pd.OnCurve || pd.Rho == nil || pd.R == nil {
			return nil, false, nil
		}
	}
	for i, pd := range sys.InfinityPlaces {
		if !pd.OnCurve || len(pd.Residue) != crf.SF.Dim || len(pd.BasisCoord) != sys.Rank {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: invalid infinity place %d", i)
		}
		for row := 0; row < crf.SF.Dim; row++ {
			reconstructed := new(big.Rat)
			for j := range sys.ResidueBasis {
				reconstructed.Add(reconstructed,
					new(big.Rat).Mul(pd.BasisCoord[j], sys.ResidueBasis[j][row]))
			}
			if reconstructed.Cmp(pd.Residue[row]) != 0 {
				return nil, false, fmt.Errorf("CertifyCombinationDivisors: infinity residue %d basis reconstruction failed", i)
			}
		}
	}

	crossOrbitCount := 0
	certScales := make([]*big.Int, len(sys.Combinations))
	for j, cd := range sys.Combinations {
		if cd.Direction != j {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d has direction %d", j, cd.Direction)
		}
		if cd.Scale == nil || cd.Scale.Sign() <= 0 {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d scale mismatch", j)
		}
		certScales[j] = new(big.Int).Set(cd.Scale)
		if len(cd.Coeffs) != len(crf.Roots) {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d coefficient count mismatch", j)
		}
		orbitSet := make(map[int]bool)
		for k := range crf.Roots {
			if len(sys.FiniteResidueCoords[k]) != sys.Rank {
				return nil, false, fmt.Errorf("CertifyCombinationDivisors: completed lattice row %d width mismatch", k)
			}
			if cd.Coeffs[k] == nil {
				return nil, false, fmt.Errorf("CertifyCombinationDivisors: nil coefficient at (%d,%d)", k, j)
			}
			wantCoeff := new(big.Rat).Mul(
				sys.FiniteResidueCoords[k][j],
				new(big.Rat).SetInt(cd.Scale),
			)
			if wantCoeff.Denom().Cmp(big.NewInt(1)) != 0 || cd.Coeffs[k].Cmp(wantCoeff.Num()) != 0 {
				return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d coefficient %d mismatch", j, k)
			}
			if cd.Coeffs[k].Sign() != 0 {
				orbitSet[crf.Roots[k].OrbitIndex] = true
			}
		}
		wantOrbits := sortedOrbitSet(orbitSet)
		if !sameIntSlice(wantOrbits, cd.OrbitsInvolved) {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d orbit-support mismatch", j)
		}
		if cd.CrossOrbit != (len(wantOrbits) > 1) {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d cross-orbit flag mismatch", j)
		}
		if cd.CrossOrbit {
			crossOrbitCount++
		}
		if len(cd.InfinityCoeffs) != len(sys.InfinityPlaces) {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d infinity coefficient count mismatch", j)
		}
		total := new(big.Int)
		for _, coeff := range cd.Coeffs {
			total.Add(total, coeff)
		}
		for i, place := range sys.InfinityPlaces {
			if cd.InfinityCoeffs[i] == nil {
				return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d nil infinity coefficient %d", j, i)
			}
			want := new(big.Rat).Mul(place.BasisCoord[j], new(big.Rat).SetInt(cd.Scale))
			if want.Denom().Cmp(big.NewInt(1)) != 0 || cd.InfinityCoeffs[i].Cmp(want.Num()) != 0 {
				return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d infinity coefficient %d mismatch", j, i)
			}
			total.Add(total, cd.InfinityCoeffs[i])
		}
		if len(sys.InfinityPlaces) > 0 && total.Sign() != 0 {
			return nil, false, fmt.Errorf("CertifyCombinationDivisors: C_%d completed divisor is not degree zero", j)
		}
	}

	return &CombinationDivisorCertificate{
		Status:                    CombinationDivisorStatusCertified,
		Rank:                      sys.Rank,
		OrbitCount:                len(crf.Factors),
		RootCount:                 len(crf.Roots),
		InfinityPlaceCount:        len(sys.InfinityPlaces),
		CombinationCount:          len(sys.Combinations),
		CrossOrbitCount:           crossOrbitCount,
		OrbitDegrees:              append([]int(nil), orbitDegrees...),
		OrbitRootCounts:           append([]int(nil), orbitRootCounts...),
		Scales:                    certScales,
		DegreeZeroChecked:         true,
		ConjugateCountsChecked:    true,
		PlacesOnCurveChecked:      true,
		IntegerCoordinatesChecked: true,
		OrbitSupportsChecked:      true,
		SourceCitations: []string{
			"Trager/images/Chapter 5/page_276.png: divisor blocks from B(x)=D/gcd(D,D') and G-rD'",
			"Trager/images/Chapter 5/page_277.png: residue Q-basis divisors as products and quotients of place blocks",
			"Trager/images/Chapter 6/page_279.png: principal-divisor decision consumes degree-zero divisor descriptions",
		},
	}, true, nil
}

func sortedOrbitSet(set map[int]bool) []int {
	out := make([]int, 0, len(set))
	for v := range set {
		out = append(out, v)
	}
	sortIntsAsc(out)
	return out
}

func sameIntSlice(a, b []int) bool {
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
