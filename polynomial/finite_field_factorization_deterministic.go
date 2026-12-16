package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

const (
	FactorModPMethodCantorZassenhaus = "cantor_zassenhaus"
	FactorModPMethodBerlekamp        = "berlekamp"
	FactorModPMethodKaltofenLobo     = "kaltofen_lobo"
)

// FactorModPWithMethod factors a squarefree polynomial over F_p using a
// selectable backend.
func FactorModPWithMethod(f *PolyModP, method string) ([]*PolyModP, error) {
	if f == nil {
		return nil, fmt.Errorf("factor mod p: polynomial must not be nil")
	}
	if f.IsZero() {
		return nil, fmt.Errorf("factor mod p: zero polynomial")
	}
	fMonic := NewPolyModP(cloneBigIntSlice(f.Coeffs), f.P).Monic()
	if fMonic.Degree() <= 0 {
		return []*PolyModP{fMonic}, nil
	}

	switch method {
	case "", FactorModPMethodCantorZassenhaus:
		return CantorZassenhaus(fMonic, fMonic.P)
	case FactorModPMethodBerlekamp:
		return BerlekampFactorizationModP(fMonic)
	case FactorModPMethodKaltofenLobo:
		return KaltofenLoboFactorizationModP(fMonic)
	default:
		return nil, fmt.Errorf("factor mod p: unknown method %q", method)
	}
}

// BerlekampFactorizationModP factors a squarefree polynomial over F_p using
// Berlekamp's deterministic algorithm (MCA 14.31).
func BerlekampFactorizationModP(f *PolyModP) ([]*PolyModP, error) {
	if f == nil {
		return nil, fmt.Errorf("berlekamp: polynomial must not be nil")
	}
	f = NewPolyModP(cloneBigIntSlice(f.Coeffs), f.P).Monic()
	if f.Degree() <= 1 {
		return []*PolyModP{f}, nil
	}

	df := derivModP(f)
	g, err := f.GCD(df)
	if err != nil {
		return nil, err
	}
	if !g.IsOne() {
		return nil, fmt.Errorf("berlekamp: polynomial must be squarefree")
	}

	factors, err := berlekampFactorSquarefree(f)
	if err != nil {
		return nil, err
	}
	sort.Slice(factors, func(i, j int) bool {
		if factors[i].Degree() != factors[j].Degree() {
			return factors[i].Degree() < factors[j].Degree()
		}
		return polyModPSortKey(factors[i]) < polyModPSortKey(factors[j])
	})
	return factors, nil
}

// KaltofenLoboFactorizationModP performs deterministic finite-field
// factorization via a deterministic distinct-degree split followed by
// deterministic squarefree splitting on each block.
//
// This provides a deterministic backend complementary to Cantor-Zassenhaus.
func KaltofenLoboFactorizationModP(f *PolyModP) ([]*PolyModP, error) {
	if f == nil {
		return nil, fmt.Errorf("kaltofen-lobo: polynomial must not be nil")
	}
	f = NewPolyModP(cloneBigIntSlice(f.Coeffs), f.P).Monic()
	if f.Degree() <= 1 {
		return []*PolyModP{f}, nil
	}

	df := derivModP(f)
	g, err := f.GCD(df)
	if err != nil {
		return nil, err
	}
	if !g.IsOne() {
		return nil, fmt.Errorf("kaltofen-lobo: polynomial must be squarefree")
	}

	blocks, err := distinctDegreeFactorizationDeterministic(f)
	if err != nil {
		return nil, err
	}
	all := make([]*PolyModP, 0)
	for _, blk := range blocks {
		split, splitErr := berlekampFactorSquarefree(blk)
		if splitErr != nil {
			return nil, splitErr
		}
		all = append(all, split...)
	}
	sort.Slice(all, func(i, j int) bool {
		if all[i].Degree() != all[j].Degree() {
			return all[i].Degree() < all[j].Degree()
		}
		return polyModPSortKey(all[i]) < polyModPSortKey(all[j])
	})
	return all, nil
}

func distinctDegreeFactorizationDeterministic(f *PolyModP) ([]*PolyModP, error) {
	f = f.Monic()
	if f.Degree() <= 1 {
		return []*PolyModP{f}, nil
	}

	res := make([]*PolyModP, 0)
	remaining := f
	x := NewPolyModP([]*big.Int{big.NewInt(0), big.NewInt(1)}, f.P)
	h := x
	frobeniusBase, err := x.PowMod(f.P, remaining)
	if err != nil {
		return nil, err
	}

	for i := 1; 2*i <= remaining.Degree(); i++ {
		h, err = h.ComposeMod(frobeniusBase, remaining)
		if err != nil {
			return nil, err
		}
		diff, err := h.Sub(x)
		if err != nil {
			return nil, err
		}
		g, err := diff.GCD(remaining)
		if err != nil {
			return nil, err
		}
		if !g.IsOne() {
			res = append(res, g.Monic())
			q, _, divErr := remaining.Div(g)
			if divErr != nil {
				return nil, divErr
			}
			remaining = q.Monic()
			frobeniusBase, err = x.PowMod(remaining.P, remaining)
			if err != nil {
				return nil, err
			}
		}
	}
	if !remaining.IsOne() {
		res = append(res, remaining.Monic())
	}
	return res, nil
}

func berlekampFactorSquarefree(f *PolyModP) ([]*PolyModP, error) {
	f = f.Monic()
	if f.Degree() <= 1 {
		return []*PolyModP{f}, nil
	}

	basis, err := berlekampNullspaceBasis(f)
	if err != nil {
		return nil, err
	}
	if len(basis) <= 1 {
		return []*PolyModP{f}, nil
	}

	factors := []*PolyModP{f}
	for i := 1; i < len(basis); i++ {
		bPoly := vectorToPolyModP(basis[i], f.P)
		next := make([]*PolyModP, 0, len(factors)+1)
		for _, u := range factors {
			if u.Degree() <= 1 {
				next = append(next, u)
				continue
			}
			split, splitErr := berlekampSplitWithVector(u, bPoly)
			if splitErr != nil {
				return nil, splitErr
			}
			next = append(next, split...)
		}
		factors = next
		allLinear := true
		for _, fac := range factors {
			if fac.Degree() > 1 {
				allLinear = false
				break
			}
		}
		if allLinear {
			break
		}
	}

	result := make([]*PolyModP, 0, len(factors))
	for _, fac := range factors {
		fac = fac.Monic()
		if fac.Degree() <= 1 {
			result = append(result, fac)
			continue
		}
		recurse, err := berlekampFactorSquarefree(fac)
		if err != nil {
			return nil, err
		}
		result = append(result, recurse...)
	}
	return result, nil
}

func berlekampSplitWithVector(f, b *PolyModP) ([]*PolyModP, error) {
	f = f.Monic()
	if f.Degree() <= 1 {
		return []*PolyModP{f}, nil
	}
	_, bMod, err := b.Div(f)
	if err != nil {
		return nil, err
	}
	if !f.P.IsInt64() {
		return []*PolyModP{f}, nil
	}
	pInt := f.P.Int64()
	for a := int64(0); a < pInt; a++ {
		bMinusA, subErr := bMod.Sub(NewPolyModP([]*big.Int{big.NewInt(a)}, f.P))
		if subErr != nil {
			return nil, subErr
		}
		g, gcdErr := f.GCD(bMinusA)
		if gcdErr != nil {
			return nil, gcdErr
		}
		if g.IsOne() || g.Degree() == f.Degree() {
			continue
		}
		q, _, divErr := f.Div(g)
		if divErr != nil {
			return nil, divErr
		}
		return []*PolyModP{g.Monic(), q.Monic()}, nil
	}
	return []*PolyModP{f}, nil
}

func berlekampNullspaceBasis(f *PolyModP) ([][]*big.Int, error) {
	n := f.Degree()
	if n <= 0 {
		return nil, fmt.Errorf("berlekamp: degree must be positive")
	}
	x := NewPolyModP([]*big.Int{big.NewInt(0), big.NewInt(1)}, f.P)
	qCols := make([][]*big.Int, n)
	xPowJ := NewPolyModP([]*big.Int{big.NewInt(1)}, f.P) // x^j mod f
	for j := 0; j < n; j++ {
		xPowJP, err := xPowJ.PowMod(f.P, f) // (x^j)^p = x^(pj) mod f
		if err != nil {
			return nil, err
		}
		col := make([]*big.Int, n)
		for i := 0; i < n; i++ {
			col[i] = polyModPCoeffAt(xPowJP, i)
		}
		qCols[j] = col
		next, err := xPowJ.Mul(x)
		if err != nil {
			return nil, err
		}
		_, xPowJ, err = next.Div(f)
		if err != nil {
			return nil, err
		}
	}

	bMat := make([][]*big.Int, n)
	for i := 0; i < n; i++ {
		bMat[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			v := modP(qCols[j][i], f.P)
			if i == j {
				v.Sub(v, big.NewInt(1))
				v.Mod(v, f.P)
				if v.Sign() < 0 {
					v.Add(v, f.P)
				}
			}
			bMat[i][j] = v
		}
	}
	return nullspaceBasisModP(bMat, f.P)
}

func nullspaceBasisModP(mat [][]*big.Int, p *big.Int) ([][]*big.Int, error) {
	m := len(mat)
	if m == 0 {
		return nil, nil
	}
	n := len(mat[0])
	A := make([][]*big.Int, m)
	for i := 0; i < m; i++ {
		if len(mat[i]) != n {
			return nil, fmt.Errorf("nullspace mod p: ragged matrix")
		}
		A[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			A[i][j] = modP(mat[i][j], p)
		}
	}

	pivots := make([]int, 0)
	row := 0
	for col := 0; col < n && row < m; col++ {
		pivot := -1
		for r := row; r < m; r++ {
			if A[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot == -1 {
			continue
		}
		A[row], A[pivot] = A[pivot], A[row]
		inv := new(big.Int).ModInverse(A[row][col], p)
		if inv == nil {
			return nil, fmt.Errorf("nullspace mod p: non-invertible pivot")
		}
		for j := col; j < n; j++ {
			A[row][j].Mul(A[row][j], inv)
			A[row][j].Mod(A[row][j], p)
		}
		for r := 0; r < m; r++ {
			if r == row || A[r][col].Sign() == 0 {
				continue
			}
			factor := modP(A[r][col], p)
			for j := col; j < n; j++ {
				term := new(big.Int).Mul(factor, A[row][j])
				A[r][j].Sub(A[r][j], term)
				A[r][j].Mod(A[r][j], p)
				if A[r][j].Sign() < 0 {
					A[r][j].Add(A[r][j], p)
				}
			}
		}
		pivots = append(pivots, col)
		row++
	}

	pivotSet := make(map[int]int, len(pivots))
	for i, c := range pivots {
		pivotSet[c] = i
	}
	freeCols := make([]int, 0)
	for c := 0; c < n; c++ {
		if _, ok := pivotSet[c]; !ok {
			freeCols = append(freeCols, c)
		}
	}
	if len(freeCols) == 0 {
		return [][]*big.Int{make([]*big.Int, n)}, nil
	}

	basis := make([][]*big.Int, 0, len(freeCols))
	for _, fc := range freeCols {
		v := make([]*big.Int, n)
		for i := 0; i < n; i++ {
			v[i] = big.NewInt(0)
		}
		v[fc] = big.NewInt(1)
		for i, pc := range pivots {
			val := new(big.Int).Neg(A[i][fc])
			val.Mod(val, p)
			if val.Sign() < 0 {
				val.Add(val, p)
			}
			v[pc] = val
		}
		basis = append(basis, v)
	}
	return basis, nil
}

func vectorToPolyModP(v []*big.Int, p *big.Int) *PolyModP {
	coeffs := make([]*big.Int, len(v))
	for i := range v {
		coeffs[i] = modP(v[i], p)
	}
	return NewPolyModP(coeffs, p)
}

func polyModPSortKey(f *PolyModP) string {
	if f == nil {
		return ""
	}
	b := make([]byte, 0, len(f.Coeffs)*8)
	for i := len(f.Coeffs) - 1; i >= 0; i-- {
		b = append(b, f.Coeffs[i].String()...)
		b = append(b, '|')
	}
	return string(b)
}
