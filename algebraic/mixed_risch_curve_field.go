package algebraic

// certifyByEncoding covers curves for which none of the quick
// specializations is irreducible. Clear both sets of denominators to
// obtain G in Q[x,θ,y]. By Gauss's lemma a factorization in y over
// Q(x,θ) would give polynomial factors of G. Their degrees in EACH
// variable are bounded by those of G. Kronecker substitution with
// radices deg_x(G)+1 and deg_θ(G)+1 is therefore injective on G and
// on every possible factor. The encoded polynomial may have extra
// factors. Try all products up to degree floor(n/2) in y, checking
// actual divisibility after decoding, never just the univariate split.
func (cv *mrCurve) certifyByEncoding(coeff mxPoly) bool {
	rows, ok := mrClearTheta(coeff, cv.theta)
	if !ok || len(rows) != cv.n+1 || mxIsZero(rows[cv.n]) {
		return false
	}
	nt := 1
	for _, r := range rows {
		nt = max(nt, len(r))
	}
	if nt > int(^uint(0)>>1)/len(rows) {
		return false
	}
	flat := make(mxPoly, 0, nt*len(rows))
	for _, r := range rows {
		for i := 0; i < nt; i++ {
			flat = append(flat, mxAt(r, i))
		}
	}
	dense, ok := mrClearRow(flat, cv.x)
	if !ok {
		return false
	}
	nx := 1
	for _, c := range dense {
		nx = max(nx, len(c))
	}
	if len(dense) > int(^uint(0)>>1)/nx {
		return false
	}
	block := nx * nt
	encoded := make(hzPoly, len(dense)*nx)
	for i, c := range dense {
		copy(encoded[i*nx:], c)
	}
	encoded = hzMonic(encoded)
	if hzDeg(encoded)/block != cv.n {
		return false
	}
	factors, cert, err := factorUnivariateQCertifiedFn(hzToPOF(encoded, "z"))
	if !cert || err != nil {
		return false
	}
	// Collect equal factors so a high power requires only one choice
	// of multiplicity, including powers of z from the substitution.
	type power struct {
		p     hzPoly
		count int
	}
	var powers []power
	product := hzInt(1)
	for _, p := range factors {
		if p == nil || p.Degree() < 1 {
			continue
		}
		h, ok := hessPOFToDense(p)
		if !ok || hzDeg(h) < 1 {
			return false
		}
		h = hzMonic(h)
		product = hzMul(product, h)
		i := 0
		for i < len(powers) && !hzEq(powers[i].p, h) {
			i++
		}
		if i == len(powers) {
			powers = append(powers, power{p: h})
		}
		powers[i].count++
	}
	if !hzEq(product, encoded) {
		return false
	}
	var excludes func(int, hzPoly) bool
	excludes = func(i int, h hzPoly) bool {
		degree := (len(h) - 1) / block
		if degree > cv.n/2 {
			return true
		}
		if i < len(powers) {
			for j := 0; ; j++ {
				if !excludes(i+1, h) {
					return false
				}
				if j == powers[i].count {
					return true
				}
				h = hzMul(h, powers[i].p)
				if (len(h)-1)/block > cv.n/2 {
					return true
				}
			}
		}
		if degree == 0 {
			return true
		}
		decoded := make(mxPoly, degree+1)
		for j := range decoded {
			row := make(mxPoly, nt)
			for k := range row {
				start := j*block + k*nx
				if start >= len(h) {
					break
				}
				row[k] = hzToRF(h[start:min(start+nx, len(h))], hzInt(1), cv.x)
			}
			decoded[j] = mxToRF(row, cv.theta)
		}
		if mxDeg(decoded) != degree {
			return false
		}
		_, r, err := mxDivMod(coeff, decoded)
		return err == nil && !mxIsZero(r)
	}
	return excludes(0, hzInt(1))
}
