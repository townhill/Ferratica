package polynomial

import "math/big"

// integralLLL reduces the rows, which must be independent, with the factor 3/4 (Lenstra, Lenstra, Lovasz 1982; Modern Computer Algebra,
// Ch. 16) and changes them in place.
//
// It is the algorithm of LLLReduceIntBasis without fractions, for bases with entries of some hundred bits, where the gcds of
// the rational Gram-Schmidt coefficients take nearly all the time. With d_i the determinant of the Gram matrix of the first i
// rows, d_0 = 1, the numbers lambda_ij = d_(j+1)*mu_ij are integers, and so are all quotients below: they are the minors of the
// Gram matrix (de Weger 1987).
func integralLLL(b [][]*big.Int) [][]*big.Int {
	n := len(b)
	if n < 2 {
		return b
	}
	dot := func(x, y []*big.Int) *big.Int {
		sum, t := new(big.Int), new(big.Int)
		for i := range x {
			sum.Add(sum, t.Mul(x[i], y[i]))
		}
		return sum
	}
	d := make([]*big.Int, n+1) // d[i] belongs to the first i rows
	d[0] = big.NewInt(1)
	lambda := make([][]*big.Int, n)
	for i := range lambda {
		lambda[i] = make([]*big.Int, n)
		for j := 0; j <= i; j++ {
			u := dot(b[i], b[j])
			for k := range j {
				u.Mul(u, d[k+1])
				u.Sub(u, new(big.Int).Mul(lambda[i][k], lambda[j][k]))
				u.Quo(u, d[k])
			}
			lambda[i][j] = u
		}
		d[i+1] = lambda[i][i]
		if d[i+1].Sign() == 0 {
			return b // dependent rows: not a basis
		}
	}
	reduce := func(k, l int) {
		twice := new(big.Int).Lsh(lambda[k][l], 1)
		if twice.CmpAbs(d[l+1]) <= 0 {
			return
		}
		// q is the integer nearest to lambda/d.
		q := new(big.Int).Div(twice.Add(twice, d[l+1]), new(big.Int).Lsh(d[l+1], 1))
		t := new(big.Int)
		for i := range b[k] {
			b[k][i].Sub(b[k][i], t.Mul(q, b[l][i]))
		}
		lambda[k][l].Sub(lambda[k][l], t.Mul(q, d[l+1]))
		for i := range l {
			lambda[k][i].Sub(lambda[k][i], t.Mul(q, lambda[l][i]))
		}
	}
	for k := 1; k < n; {
		reduce(k, k-1)
		// Swap when d_(k+1)*d_(k-1) < 3/4*d_k^2 - lambda^2.
		m := lambda[k][k-1]
		left := new(big.Int).Mul(d[k+1], d[k-1])
		left.Add(left, new(big.Int).Mul(m, m))
		right := new(big.Int).Mul(d[k], d[k])
		if new(big.Int).Lsh(left, 2).Cmp(right.Mul(right, big.NewInt(3))) >= 0 {
			for l := k - 2; l >= 0; l-- {
				reduce(k, l)
			}
			k++
			continue
		}
		b[k], b[k-1] = b[k-1], b[k]
		for j := range k - 1 {
			lambda[k][j], lambda[k-1][j] = lambda[k-1][j], lambda[k][j]
		}
		next := left.Quo(left, d[k]) // the new d_k
		for i := k + 1; i < n; i++ {
			t := lambda[i][k]
			u := new(big.Int).Mul(d[k+1], lambda[i][k-1])
			u.Sub(u, new(big.Int).Mul(m, t))
			u.Quo(u, d[k])
			v := new(big.Int).Mul(next, t)
			v.Add(v, new(big.Int).Mul(m, u))
			lambda[i][k], lambda[i][k-1] = u, v.Quo(v, d[k+1])
		}
		d[k] = next
		lambda[k-1][k-1] = next
		k = max(k-1, 1)
	}
	return b
}
