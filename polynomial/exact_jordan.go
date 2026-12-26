package polynomial

import (
	"fmt"
	"slices"
)

// The Jordan form over the tower of the entries (exact_functions.go).
//
// For an irreducible factor of the characteristic polynomial with the root x, let N = A - x*I over the
// tower with x adjoined. The null spaces of N, N^2, ... grow until their dimension is the multiplicity
// m of x, at N^d. A chain is v_1 = N^(k-1)*v, ..., v_(k-1) = N*v, v_k = v with N*v_1 = 0: it is one
// block of size k. Chains are chosen from the longest down: for k = d, ..., 1 their ends v extend a
// basis of
//
//	ker N^(k-1) + the k-th vectors of the longer chains
//
// to one of ker N^k. All m vectors together are then a basis of ker N^d. The form itself is
// Lang, Algebra, Ch. XIV Sec 2, Corollary 2.5 (p. 559); Lang puts the 1 below the diagonal. As for eigenvectors, one computation serves every root of the factor.

// ExactJordanBlock is one block of the Jordan form, in the order of the diagonal.
type ExactJordanBlock struct {
	Eigenvalue string
	Size       int
}

// ExactJordan is A = S*J*S^(-1), valid wherever Conditions hold. J has the eigenvalues on the diagonal
// and 1 above it inside a block.
type ExactJordan struct {
	S, J       [][]string
	Blocks     []ExactJordanBlock
	Conditions []string
}

// MatrixJordanExact returns the Jordan form with its basis. Every column s_k of S is checked in exact
// arithmetic by A*s_k = x*s_k, or x*s_k + s_(k-1) inside a block; the columns of one eigenvalue are
// checked to be independent, and those of different ones are independent of each other, so S has an
// inverse. The printed form of roots of an equation is checked numerically as well. An eigenvalue
// without a closed form declines the matrix.
func MatrixJordanExact(matrixRaw string) (*ExactJordan, error) {
	f, A, _, err := readFunctions(matrixRaw, "")
	if err != nil {
		return nil, err
	}
	if err := exNeedSquareTower(A, "jordan"); err != nil {
		return nil, err
	}
	spaces, err := f.spaces(A)
	if err != nil {
		return nil, err
	}
	n := len(A)
	res := &ExactJordan{S: make([][]string, n), J: make([][]string, n)}
	for i := range res.S {
		res.S[i] = make([]string, n)
		res.J[i] = make([]string, n)
		for j := range res.J[i] {
			res.J[i][j] = "0"
		}
	}
	column := 0
	for i := range spaces {
		s := &spaces[i]
		chains, err := s.chains()
		if err != nil {
			return nil, err
		}
		if len(s.factor.lower) == 1 {
			for k := range chains {
				chains[k] = f.primitive(chains[k]...)
			}
		}
		for which, root := range s.roots {
			for _, chain := range chains {
				vectors := f.vectorTexts(s, which, chain)
				res.Blocks = append(res.Blocks, ExactJordanBlock{Eigenvalue: root, Size: len(chain)})
				for k, v := range vectors {
					var previous []string
					if k > 0 {
						previous = vectors[k-1]
						res.J[column-1][column] = "1"
					}
					if err := f.checkVector(A, root, v, previous); err != nil {
						return nil, err
					}
					for r := range v {
						res.S[r][column] = v[r]
					}
					res.J[column][column] = root
					column++
				}
			}
		}
	}
	if column != n {
		return nil, fmt.Errorf("the Jordan chains have %d vectors, not %d", column, n)
	}
	res.Conditions, err = f.conditions()
	return res, err
}

// chains returns the Jordan chains of the root, the longest first, each from the eigenvector on.
func (s *exSpace) chains() ([][][]exElem, error) {
	t, n := s.t, len(s.shift)
	kernels := [][][]exElem{{}} // kernels[k] is a basis of ker N^k
	power := s.shift
	for k := 1; len(kernels[k-1]) < s.factor.mult; k++ {
		if k > n {
			return nil, fmt.Errorf("the generalized eigenvectors have dimension %d, not the multiplicity %d", len(kernels[k-1]), s.factor.mult)
		}
		if k > 1 {
			power = t.matMul(power, s.shift)
		}
		basis, _, err := t.nullspace(power)
		if err != nil {
			return nil, err
		}
		kernels = append(kernels, basis)
	}
	var chains [][][]exElem
	for k := len(kernels) - 1; k >= 1; k-- {
		have := slices.Clone(kernels[k-1])
		for _, chain := range chains {
			have = append(have, chain[k-1])
		}
		pivots, err := t.independent(append(slices.Clone(have), kernels[k]...))
		if err != nil {
			return nil, err
		}
		for _, p := range pivots {
			if p < len(have) {
				continue
			}
			chain := make([][]exElem, k)
			chain[k-1] = kernels[k][p-len(have)]
			for j := k - 1; j > 0; j-- {
				chain[j-1] = t.matVec(s.shift, chain[j])
			}
			chains = append(chains, chain)
		}
	}
	var all [][]exElem
	for _, chain := range chains {
		for _, u := range t.matVec(s.shift, chain[0]) {
			if !exIsZero(u) {
				return nil, fmt.Errorf("a Jordan chain failed the check that it begins with an eigenvector")
			}
		}
		all = append(all, chain...)
	}
	if pivots, err := t.independent(all); err != nil {
		return nil, err
	} else if len(pivots) != len(all) || len(all) != s.factor.mult {
		return nil, fmt.Errorf("the Jordan chains have %d independent vectors of %d, and the multiplicity is %d", len(pivots), len(all), s.factor.mult)
	}
	return chains, nil
}

// independent returns the indices of the vectors that do not depend on the ones before them.
func (t *exTower) independent(vectors [][]exElem) ([]int, error) {
	if len(vectors) == 0 {
		return nil, nil
	}
	M := make([][]exElem, len(vectors[0]))
	for i := range M {
		M[i] = make([]exElem, len(vectors))
		for j, v := range vectors {
			M[i][j] = t.pad(v[i])
		}
	}
	return t.rref(M)
}
