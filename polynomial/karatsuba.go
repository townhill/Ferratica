package polynomial

import "math/big"

const karatsubaThreshold = 32

func mulIntCoeffAdaptive(a, b []*big.Int) []*big.Int {
	a = trimCoeffZeros(a)
	b = trimCoeffZeros(b)
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	if len(a) >= fftMulThreshold && len(b) >= fftMulThreshold {
		if out, ok := mulIntCoeffSchonhage(a, b); ok {
			return out
		}
	}
	if len(a) <= karatsubaThreshold || len(b) <= karatsubaThreshold {
		return mulIntCoeffSchoolbook(a, b)
	}
	return mulIntCoeffKaratsuba(a, b)
}

func mulIntCoeffSchoolbook(a, b []*big.Int) []*big.Int {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]*big.Int, len(a)+len(b)-1)
	for i := range out {
		out[i] = big.NewInt(0)
	}
	for i := 0; i < len(a); i++ {
		if a[i] == nil || a[i].Sign() == 0 {
			continue
		}
		for j := 0; j < len(b); j++ {
			if b[j] == nil || b[j].Sign() == 0 {
				continue
			}
			out[i+j].Add(out[i+j], new(big.Int).Mul(a[i], b[j]))
		}
	}
	return trimCoeffZeros(out)
}

func mulIntCoeffKaratsuba(a, b []*big.Int) []*big.Int {
	a = trimCoeffZeros(a)
	b = trimCoeffZeros(b)
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	if len(a) <= karatsubaThreshold || len(b) <= karatsubaThreshold {
		return mulIntCoeffSchoolbook(a, b)
	}

	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	m := n / 2
	if m == 0 {
		return mulIntCoeffSchoolbook(a, b)
	}

	a0 := coeffSliceRange(a, 0, m)
	a1 := coeffSliceRange(a, m, len(a))
	b0 := coeffSliceRange(b, 0, m)
	b1 := coeffSliceRange(b, m, len(b))

	z0 := mulIntCoeffKaratsuba(a0, b0)
	z2 := mulIntCoeffKaratsuba(a1, b1)
	sumA := addIntCoeff(a0, a1)
	sumB := addIntCoeff(b0, b1)
	z1 := mulIntCoeffKaratsuba(sumA, sumB)
	z1 = subIntCoeff(subIntCoeff(z1, z0), z2)

	res := addIntCoeff(addIntCoeff(z0, shiftIntCoeff(z1, m)), shiftIntCoeff(z2, 2*m))
	return trimCoeffZeros(res)
}

func mulModPCoeffAdaptive(a, b []*big.Int, p *big.Int) []*big.Int {
	a = trimCoeffZerosModP(a, p)
	b = trimCoeffZerosModP(b, p)
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	if len(a) >= fftMulThreshold && len(b) >= fftMulThreshold {
		if out, ok := mulModPCoeffFFT(a, b, p); ok {
			return out
		}
	}
	if len(a) <= karatsubaThreshold || len(b) <= karatsubaThreshold {
		return mulModPCoeffSchoolbook(a, b, p)
	}
	return mulModPCoeffKaratsuba(a, b, p)
}

func mulModPCoeffSchoolbook(a, b []*big.Int, p *big.Int) []*big.Int {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]*big.Int, len(a)+len(b)-1)
	for i := range out {
		out[i] = big.NewInt(0)
	}
	for i := 0; i < len(a); i++ {
		if a[i] == nil || a[i].Sign() == 0 {
			continue
		}
		for j := 0; j < len(b); j++ {
			if b[j] == nil || b[j].Sign() == 0 {
				continue
			}
			term := new(big.Int).Mul(a[i], b[j])
			out[i+j].Add(out[i+j], term)
			out[i+j].Mod(out[i+j], p)
		}
	}
	return trimCoeffZerosModP(out, p)
}

func mulModPCoeffKaratsuba(a, b []*big.Int, p *big.Int) []*big.Int {
	a = trimCoeffZerosModP(a, p)
	b = trimCoeffZerosModP(b, p)
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	if len(a) <= karatsubaThreshold || len(b) <= karatsubaThreshold {
		return mulModPCoeffSchoolbook(a, b, p)
	}

	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	m := n / 2
	if m == 0 {
		return mulModPCoeffSchoolbook(a, b, p)
	}

	a0 := coeffSliceRange(a, 0, m)
	a1 := coeffSliceRange(a, m, len(a))
	b0 := coeffSliceRange(b, 0, m)
	b1 := coeffSliceRange(b, m, len(b))

	z0 := mulModPCoeffKaratsuba(a0, b0, p)
	z2 := mulModPCoeffKaratsuba(a1, b1, p)
	sumA := addModPCoeff(a0, a1, p)
	sumB := addModPCoeff(b0, b1, p)
	z1 := mulModPCoeffKaratsuba(sumA, sumB, p)
	z1 = subModPCoeff(subModPCoeff(z1, z0, p), z2, p)

	res := addModPCoeff(addModPCoeff(z0, shiftIntCoeff(z1, m), p), shiftIntCoeff(z2, 2*m), p)
	return trimCoeffZerosModP(res, p)
}

func coeffSliceRange(src []*big.Int, start, end int) []*big.Int {
	if start >= len(src) || start >= end {
		return nil
	}
	if end > len(src) {
		end = len(src)
	}
	out := make([]*big.Int, end-start)
	for i := start; i < end; i++ {
		if src[i] == nil {
			out[i-start] = big.NewInt(0)
		} else {
			out[i-start] = new(big.Int).Set(src[i])
		}
	}
	return trimCoeffZeros(out)
}

func addIntCoeff(a, b []*big.Int) []*big.Int {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewInt(0)
		if i < len(a) && a[i] != nil {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) && b[i] != nil {
			out[i].Add(out[i], b[i])
		}
	}
	return trimCoeffZeros(out)
}

func subIntCoeff(a, b []*big.Int) []*big.Int {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewInt(0)
		if i < len(a) && a[i] != nil {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) && b[i] != nil {
			out[i].Sub(out[i], b[i])
		}
	}
	return trimCoeffZeros(out)
}

func addModPCoeff(a, b []*big.Int, p *big.Int) []*big.Int {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewInt(0)
		if i < len(a) && a[i] != nil {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) && b[i] != nil {
			out[i].Add(out[i], b[i])
		}
		out[i].Mod(out[i], p)
	}
	return trimCoeffZerosModP(out, p)
}

func subModPCoeff(a, b []*big.Int, p *big.Int) []*big.Int {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewInt(0)
		if i < len(a) && a[i] != nil {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) && b[i] != nil {
			out[i].Sub(out[i], b[i])
		}
		out[i].Mod(out[i], p)
	}
	return trimCoeffZerosModP(out, p)
}

func shiftIntCoeff(a []*big.Int, k int) []*big.Int {
	if len(a) == 0 {
		return nil
	}
	if k <= 0 {
		out := make([]*big.Int, len(a))
		for i := range a {
			out[i] = new(big.Int).Set(a[i])
		}
		return out
	}
	out := make([]*big.Int, len(a)+k)
	for i := 0; i < k; i++ {
		out[i] = big.NewInt(0)
	}
	for i := 0; i < len(a); i++ {
		if a[i] == nil {
			out[i+k] = big.NewInt(0)
		} else {
			out[i+k] = new(big.Int).Set(a[i])
		}
	}
	return out
}

func trimCoeffZeros(coeffs []*big.Int) []*big.Int {
	for len(coeffs) > 0 {
		last := coeffs[len(coeffs)-1]
		if last != nil && last.Sign() != 0 {
			break
		}
		coeffs = coeffs[:len(coeffs)-1]
	}
	return coeffs
}

func trimCoeffZerosModP(coeffs []*big.Int, p *big.Int) []*big.Int {
	for i := range coeffs {
		if coeffs[i] == nil {
			coeffs[i] = big.NewInt(0)
			continue
		}
		coeffs[i].Mod(coeffs[i], p)
	}
	return trimCoeffZeros(coeffs)
}
