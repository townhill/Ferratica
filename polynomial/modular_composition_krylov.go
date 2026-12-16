package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/rand"
)

const fastModularCompositionThreshold = 16

// ComposeMod computes g(h) mod modPoly over Z_p[x].
//
// For larger moduli this uses MCA Algorithm 12.3 (baby-step/giant-step modular
// composition). Small inputs fall back to Horner composition.
func (g *PolyModP) ComposeMod(h, modPoly *PolyModP) (*PolyModP, error) {
	return FastModularCompositionModP(g, h, modPoly)
}

// FastModularCompositionModP computes g(h) mod f over Z_p[x].
//
// Source: Modern Computer Algebra, Algorithm 12.3.
func FastModularCompositionModP(g, h, f *PolyModP) (*PolyModP, error) {
	if g == nil || h == nil || f == nil {
		return nil, fmt.Errorf("fast modular composition: inputs must be non-nil")
	}
	if f.IsZero() || f.Degree() <= 0 {
		return nil, fmt.Errorf("fast modular composition: modulus must have positive degree")
	}
	if g.P.Cmp(h.P) != 0 || g.P.Cmp(f.P) != 0 {
		return nil, fmt.Errorf("fast modular composition: moduli mismatch")
	}

	gRed, err := reducePolyModP(g, f)
	if err != nil {
		return nil, err
	}
	hRed, err := reducePolyModP(h, f)
	if err != nil {
		return nil, err
	}
	if gRed.IsZero() {
		return NewPolyModP(nil, f.P), nil
	}

	n := f.Degree()
	if n <= fastModularCompositionThreshold || gRed.Degree() <= 1 || hRed.Degree() <= 1 {
		return composeModPHorner(gRed, hRed, f)
	}

	// MCA 12.3: m = ceil(sqrt(n)).
	m := int(math.Ceil(math.Sqrt(float64(n))))

	// Step 2: precompute h^i mod f for 0 <= i <= m.
	hPows := make([]*PolyModP, m+1)
	hPows[0] = NewPolyModP([]*big.Int{big.NewInt(1)}, f.P)
	for i := 1; i <= m; i++ {
		next, mulErr := mulModP(hPows[i-1], hRed, f)
		if mulErr != nil {
			return nil, mulErr
		}
		hPows[i] = next
	}

	// Step 3: Build A (rows are coefficients of h^j mod f, j=0..m-1)
	// and B (rows are coefficient vectors of g_j blocks).
	A := make([][]*big.Int, m)
	for row := 0; row < m; row++ {
		A[row] = make([]*big.Int, n)
		for col := 0; col < n; col++ {
			A[row][col] = polyModPCoeffAt(hPows[row], col)
		}
	}

	B := make([][]*big.Int, m)
	for row := 0; row < m; row++ {
		B[row] = make([]*big.Int, m)
		for col := 0; col < m; col++ {
			B[row][col] = big.NewInt(0)
		}
	}
	for deg, coeff := range gRed.Coeffs {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		block := deg / m
		offset := deg % m
		if block >= m {
			continue
		}
		B[block][offset] = new(big.Int).Set(coeff)
	}

	// Compute C = B*A over Z_p.
	C := make([][]*big.Int, m)
	for i := 0; i < m; i++ {
		C[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			C[i][j] = big.NewInt(0)
		}
		for k := 0; k < m; k++ {
			if B[i][k].Sign() == 0 {
				continue
			}
			for j := 0; j < n; j++ {
				if A[k][j].Sign() == 0 {
					continue
				}
				term := new(big.Int).Mul(B[i][k], A[k][j])
				C[i][j].Add(C[i][j], term)
				C[i][j].Mod(C[i][j], f.P)
			}
		}
	}

	// Convert rows of C into polynomials r_i.
	rRows := make([]*PolyModP, m)
	for i := 0; i < m; i++ {
		rowCoeffs := make([]*big.Int, n)
		for j := 0; j < n; j++ {
			rowCoeffs[j] = new(big.Int).Set(C[i][j])
		}
		rRows[i] = NewPolyModP(rowCoeffs, f.P)
	}

	// Step 4: Horner reconstruction in powers of h^m.
	hm := hPows[m]
	acc := NewPolyModP(nil, f.P)
	for i := m - 1; i >= 0; i-- {
		mul, mulErr := mulModP(acc, hm, f)
		if mulErr != nil {
			return nil, mulErr
		}
		sum, addErr := mul.Add(rRows[i])
		if addErr != nil {
			return nil, addErr
		}
		acc, err = reducePolyModP(sum, f)
		if err != nil {
			return nil, err
		}
	}
	return acc, nil
}

func composeModPHorner(g, h, f *PolyModP) (*PolyModP, error) {
	if g == nil || h == nil || f == nil {
		return nil, fmt.Errorf("compose horner: inputs must be non-nil")
	}
	if g.P.Cmp(h.P) != 0 || g.P.Cmp(f.P) != 0 {
		return nil, fmt.Errorf("compose horner: moduli mismatch")
	}
	acc := NewPolyModP(nil, f.P)
	for i := g.Degree(); i >= 0; i-- {
		next, err := mulModP(acc, h, f)
		if err != nil {
			return nil, err
		}
		if i < len(g.Coeffs) && g.Coeffs[i] != nil && g.Coeffs[i].Sign() != 0 {
			c := NewPolyModP([]*big.Int{new(big.Int).Set(g.Coeffs[i])}, f.P)
			next, err = next.Add(c)
			if err != nil {
				return nil, err
			}
		}
		acc = next
	}
	return acc, nil
}

func mulModP(a, b, f *PolyModP) (*PolyModP, error) {
	prod, err := a.Mul(b)
	if err != nil {
		return nil, err
	}
	return reducePolyModP(prod, f)
}

func reducePolyModP(a, f *PolyModP) (*PolyModP, error) {
	if a.P.Cmp(f.P) != 0 {
		return nil, fmt.Errorf("reduce mod p: moduli mismatch")
	}
	_, rem, err := a.Div(f)
	if err != nil {
		return nil, err
	}
	return rem, nil
}

func polyModPCoeffAt(f *PolyModP, deg int) *big.Int {
	if f == nil || deg < 0 || deg >= len(f.Coeffs) || f.Coeffs[deg] == nil {
		return big.NewInt(0)
	}
	return new(big.Int).Set(f.Coeffs[deg])
}

// MinimalPolynomialSequenceModP computes the minimal polynomial of a scalar
// linearly recurrent sequence over Z_p.
//
// This is the sequence-level primitive used by Algorithm 12.13.
func MinimalPolynomialSequenceModP(sequence []*big.Int, orderBound int, p *big.Int) (*PolyModP, error) {
	if p == nil || p.Cmp(big.NewInt(2)) < 0 {
		return nil, fmt.Errorf("minimal polynomial sequence: invalid modulus")
	}
	if orderBound < 0 {
		return nil, fmt.Errorf("minimal polynomial sequence: negative order bound")
	}
	if len(sequence) == 0 {
		return NewPolyModP([]*big.Int{big.NewInt(1)}, p), nil
	}
	if orderBound > 0 && len(sequence) < 2*orderBound {
		return nil, fmt.Errorf("minimal polynomial sequence: need at least 2*orderBound samples")
	}

	// Berlekamp-Massey over F_p. Complexity is O(n^2), matching MCA 12.9 bounds.
	C := []*big.Int{big.NewInt(1)}
	B := []*big.Int{big.NewInt(1)}
	L := 0
	m := 1
	b := big.NewInt(1)

	for n := 0; n < len(sequence); n++ {
		d := modP(sequence[n], p)
		for i := 1; i <= L; i++ {
			if n-i < 0 {
				break
			}
			term := new(big.Int).Mul(C[i], modP(sequence[n-i], p))
			d.Add(d, term)
			d.Mod(d, p)
		}
		d.Mod(d, p)
		if d.Sign() == 0 {
			m++
			continue
		}

		invB := new(big.Int).ModInverse(b, p)
		if invB == nil {
			return nil, fmt.Errorf("minimal polynomial sequence: non-invertible discrepancy")
		}
		coef := new(big.Int).Mul(d, invB)
		coef.Mod(coef, p)

		T := cloneBigIntSlice(C)
		for len(C) < len(B)+m {
			C = append(C, big.NewInt(0))
		}
		for i := 0; i < len(B); i++ {
			term := new(big.Int).Mul(coef, B[i])
			term.Mod(term, p)
			C[i+m].Sub(C[i+m], term)
			C[i+m].Mod(C[i+m], p)
			if C[i+m].Sign() < 0 {
				C[i+m].Add(C[i+m], p)
			}
		}

		if 2*L <= n {
			L = n + 1 - L
			B = T
			b = d
			m = 1
		} else {
			m++
		}
	}

	if orderBound > 0 && L > orderBound {
		return nil, fmt.Errorf("minimal polynomial sequence: order %d exceeds bound %d", L, orderBound)
	}

	C = C[:L+1]
	// Convert connection polynomial C to characteristic polynomial in ascending
	// coefficient order: x^L + C1*x^(L-1)+...+CL.
	coeffs := make([]*big.Int, L+1)
	for j := 0; j <= L; j++ {
		coeffs[j] = modP(C[L-j], p)
	}
	return NewPolyModP(coeffs, p).Monic(), nil
}

// MinimalPolynomialKrylovModP computes the minimal polynomial of the vector
// sequence (A^i b) over Z_p.
//
// Source: Modern Computer Algebra, Algorithm 12.13.
func MinimalPolynomialKrylovModP(A [][]*big.Int, b []*big.Int, p *big.Int) (*PolyModP, error) {
	if p == nil || p.Cmp(big.NewInt(2)) < 0 {
		return nil, fmt.Errorf("krylov minimal polynomial: invalid modulus")
	}
	n := len(A)
	if n == 0 {
		return nil, fmt.Errorf("krylov minimal polynomial: empty matrix")
	}
	if len(b) != n {
		return nil, fmt.Errorf("krylov minimal polynomial: dimension mismatch")
	}
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("krylov minimal polynomial: matrix must be square")
		}
	}

	bRed := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		bRed[i] = modP(b[i], p)
	}
	if isZeroVectorModP(bRed) {
		return NewPolyModP([]*big.Int{big.NewInt(1)}, p), nil
	}

	tryCandidate := func(u []*big.Int) (*PolyModP, bool, error) {
		seq, seqErr := krylovProjectedSequenceModP(A, bRed, u, 2*n, p)
		if seqErr != nil {
			return nil, false, seqErr
		}
		m, mpErr := MinimalPolynomialSequenceModP(seq, n, p)
		if mpErr != nil {
			return nil, false, mpErr
		}
		v, evalErr := EvaluatePolynomialAtMatrixVectorModP(m, A, bRed, p)
		if evalErr != nil {
			return nil, false, evalErr
		}
		return m, isZeroVectorModP(v), nil
	}

	// Deterministic seed candidates first.
	for i := 0; i < n; i++ {
		u := make([]*big.Int, n)
		for j := 0; j < n; j++ {
			u[j] = big.NewInt(0)
		}
		u[i] = big.NewInt(1)
		m, ok, err := tryCandidate(u)
		if err == nil && ok {
			return m.Monic(), nil
		}
	}

	ones := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		ones[i] = big.NewInt(1)
	}
	if m, ok, err := tryCandidate(ones); err == nil && ok {
		return m.Monic(), nil
	}

	// Random retries (Algorithm 12.13 step 5 loop).
	rng := rand.New(rand.NewSource(1))
	randomTrials := max(8, 4*n)
	for trial := 0; trial < randomTrials; trial++ {
		u := make([]*big.Int, n)
		for i := 0; i < n; i++ {
			u[i] = new(big.Int).Rand(rng, p)
		}
		m, ok, err := tryCandidate(u)
		if err == nil && ok {
			return m.Monic(), nil
		}
	}
	return nil, fmt.Errorf("krylov minimal polynomial: failed to find validating projection")
}

// EvaluatePolynomialAtMatrixVectorModP returns m(A)b for polynomial m.
func EvaluatePolynomialAtMatrixVectorModP(m *PolyModP, A [][]*big.Int, b []*big.Int, p *big.Int) ([]*big.Int, error) {
	if m == nil || p == nil {
		return nil, fmt.Errorf("matrix polynomial evaluation: invalid input")
	}
	n := len(A)
	if n == 0 || len(b) != n {
		return nil, fmt.Errorf("matrix polynomial evaluation: dimension mismatch")
	}
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix polynomial evaluation: matrix must be square")
		}
	}

	acc := make([]*big.Int, n)
	pow := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		acc[i] = big.NewInt(0)
		pow[i] = modP(b[i], p)
	}

	for i := 0; i < len(m.Coeffs); i++ {
		coeff := modP(m.Coeffs[i], p)
		if coeff.Sign() != 0 {
			for j := 0; j < n; j++ {
				term := new(big.Int).Mul(coeff, pow[j])
				acc[j].Add(acc[j], term)
				acc[j].Mod(acc[j], p)
			}
		}
		if i+1 < len(m.Coeffs) {
			next, err := matVecMulModP(A, pow, p)
			if err != nil {
				return nil, err
			}
			pow = next
		}
	}
	return acc, nil
}

func krylovProjectedSequenceModP(A [][]*big.Int, b, u []*big.Int, terms int, p *big.Int) ([]*big.Int, error) {
	if len(A) == 0 || len(A) != len(b) || len(u) != len(b) {
		return nil, fmt.Errorf("krylov projected sequence: dimension mismatch")
	}
	v := cloneBigIntSlice(b)
	seq := make([]*big.Int, terms)
	for i := 0; i < terms; i++ {
		dot := big.NewInt(0)
		for j := 0; j < len(u); j++ {
			term := new(big.Int).Mul(modP(u[j], p), modP(v[j], p))
			dot.Add(dot, term)
			dot.Mod(dot, p)
		}
		seq[i] = dot

		next, err := matVecMulModP(A, v, p)
		if err != nil {
			return nil, err
		}
		v = next
	}
	return seq, nil
}

func matVecMulModP(A [][]*big.Int, v []*big.Int, p *big.Int) ([]*big.Int, error) {
	n := len(A)
	if n == 0 || len(v) != n {
		return nil, fmt.Errorf("matrix-vector multiply: dimension mismatch")
	}
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix-vector multiply: matrix must be square")
		}
		sum := big.NewInt(0)
		for j := 0; j < n; j++ {
			term := new(big.Int).Mul(modP(A[i][j], p), modP(v[j], p))
			sum.Add(sum, term)
			sum.Mod(sum, p)
		}
		out[i] = sum
	}
	return out, nil
}

func isZeroVectorModP(v []*big.Int) bool {
	for _, x := range v {
		if x != nil && x.Sign() != 0 {
			return false
		}
	}
	return true
}

func cloneBigIntSlice(v []*big.Int) []*big.Int {
	out := make([]*big.Int, len(v))
	for i := range v {
		if v[i] == nil {
			out[i] = big.NewInt(0)
			continue
		}
		out[i] = new(big.Int).Set(v[i])
	}
	return out
}

func modP(x, p *big.Int) *big.Int {
	if x == nil {
		return big.NewInt(0)
	}
	out := new(big.Int).Mod(new(big.Int).Set(x), p)
	if out.Sign() < 0 {
		out.Add(out, p)
	}
	return out
}
