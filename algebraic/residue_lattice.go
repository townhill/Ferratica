package algebraic

import (
	"fmt"
	"math/big"
)

// Phase C of implementation_plan_mixed_piece_residue_lattice_certificate.md: the exact residue
// ℚ-lattice. Given all nonzero residues as exact coordinate vectors in the common field K
// (Phase B/B′), compute a ℚ-basis b_1,…,b_r of the residue span and the exact coordinate matrix
//
//	z_k = Σ_j m_kj b_j
//
// then clear denominators per basis direction (recording the scale) for the integer divisor
// combinations C_j of Phase D. Everything is exact rational linear algebra over the K-basis; no
// modular labels are involved (soundness rules §2, §4).

// ResidueLattice is the exact ℚ-lattice of the residue span.
type ResidueLattice struct {
	Rank         int          // dimension of the ℚ-span of the residues
	BasisResidue []int        // indices into CommonResidueField.Roots of the chosen basis residues b_j
	Coords       [][]*big.Rat // m[k][j]: z_k = Σ_j m[k][j]·b_j  (len(Roots) × Rank)
	IntCoords    [][]*big.Int // per-direction denominator-cleared coordinates: IntCoords[k][j] = m[k][j]·Scale[j]
	Scale        []*big.Int   // Scale[j] = lcm of denominators in column j (the basis direction j scale)
}

// ResidueLattice computes the exact residue ℚ-lattice of the common residue field.
func (c *CommonResidueField) ResidueLattice() (*ResidueLattice, error) {
	n := len(c.Roots)
	if n == 0 {
		return nil, fmt.Errorf("ResidueLattice: no residues")
	}
	dim := c.SF.Dim
	// A is dim × n: column k is residue z_k as a coordinate vector in the K-basis.
	A := make([][]*big.Rat, dim)
	for i := 0; i < dim; i++ {
		A[i] = make([]*big.Rat, n)
		for k := 0; k < n; k++ {
			v := c.Roots[k].Coords[i]
			if v == nil {
				A[i][k] = new(big.Rat)
			} else {
				A[i][k] = new(big.Rat).Set(v)
			}
		}
	}
	rref, pivotCols := ratRREF(A)
	rank := len(pivotCols)

	lat := &ResidueLattice{
		Rank:         rank,
		BasisResidue: append([]int(nil), pivotCols...),
		Coords:       make([][]*big.Rat, n),
	}
	for k := 0; k < n; k++ {
		row := make([]*big.Rat, rank)
		for j := 0; j < rank; j++ {
			// coefficient of basis residue j (pivot row j) in residue k
			row[j] = new(big.Rat).Set(rref[j][k])
		}
		lat.Coords[k] = row
	}

	// Soundness: reconstruct every residue from the basis and check exact equality in K.
	for k := 0; k < n; k++ {
		acc := make([]*big.Rat, dim)
		for i := range acc {
			acc[i] = new(big.Rat)
		}
		for j := 0; j < rank; j++ {
			if lat.Coords[k][j].Sign() == 0 {
				continue
			}
			bIdx := pivotCols[j]
			for i := 0; i < dim; i++ {
				bv := c.Roots[bIdx].Coords[i]
				if bv == nil || bv.Sign() == 0 {
					continue
				}
				acc[i].Add(acc[i], new(big.Rat).Mul(lat.Coords[k][j], bv))
			}
		}
		for i := 0; i < dim; i++ {
			want := c.Roots[k].Coords[i]
			if want == nil {
				want = new(big.Rat)
			}
			if acc[i].Cmp(want) != 0 {
				return nil, fmt.Errorf("ResidueLattice: residue %d not reconstructed from basis (linear-algebra bug)", k)
			}
		}
	}

	// Clear denominators per basis direction j (the scale carried into Phase D / torsion checks).
	lat.Scale = make([]*big.Int, rank)
	lat.IntCoords = make([][]*big.Int, n)
	for k := range lat.IntCoords {
		lat.IntCoords[k] = make([]*big.Int, rank)
		for j := 0; j < rank; j++ {
			lat.IntCoords[k][j] = new(big.Int)
		}
	}
	for j := 0; j < rank; j++ {
		scale := big.NewInt(1)
		for k := 0; k < n; k++ {
			scale = lcmBigInt(scale, lat.Coords[k][j].Denom())
		}
		lat.Scale[j] = scale
		for k := 0; k < n; k++ {
			v := new(big.Rat).Mul(lat.Coords[k][j], new(big.Rat).SetInt(scale))
			if v.Denom().Cmp(big.NewInt(1)) != 0 {
				return nil, fmt.Errorf("ResidueLattice: denominator clearing failed at (%d,%d)", k, j)
			}
			lat.IntCoords[k][j] = new(big.Int).Set(v.Num())
		}
	}
	return lat, nil
}

// ratRREF returns the reduced row-echelon form of A over ℚ together with the list of pivot
// column indices.
func ratRREF(A [][]*big.Rat) ([][]*big.Rat, []int) {
	rows := len(A)
	if rows == 0 {
		return A, nil
	}
	cols := len(A[0])
	M := make([][]*big.Rat, rows)
	for i := range A {
		M[i] = make([]*big.Rat, cols)
		for j := range A[i] {
			if A[i][j] == nil {
				M[i][j] = new(big.Rat)
			} else {
				M[i][j] = new(big.Rat).Set(A[i][j])
			}
		}
	}
	var pivots []int
	r := 0
	for col := 0; col < cols && r < rows; col++ {
		piv := -1
		for i := r; i < rows; i++ {
			if M[i][col].Sign() != 0 {
				piv = i
				break
			}
		}
		if piv < 0 {
			continue
		}
		M[r], M[piv] = M[piv], M[r]
		inv := new(big.Rat).Inv(M[r][col])
		for j := 0; j < cols; j++ {
			M[r][j].Mul(M[r][j], inv)
		}
		for i := 0; i < rows; i++ {
			if i == r || M[i][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(M[i][col])
			for j := 0; j < cols; j++ {
				M[i][j].Sub(M[i][j], new(big.Rat).Mul(f, M[r][j]))
			}
		}
		pivots = append(pivots, col)
		r++
	}
	return M, pivots
}
