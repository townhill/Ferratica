package polynomial

import "math/big"

const fftMulThreshold = 128

var nttFriendlyPrimes = []*big.Int{
	big.NewInt(2013265921),
	big.NewInt(1811939329),
	big.NewInt(469762049),
	big.NewInt(167772161),
	big.NewInt(1224736769),
	big.NewInt(998244353),
	big.NewInt(1004535809),
}

func mulModPCoeffFFT(a, b []*big.Int, p *big.Int) ([]*big.Int, bool) {
	conv, ok := nttConvolutionModP(a, b, p)
	if !ok {
		return nil, false
	}
	return trimCoeffZerosModP(conv, p), true
}

// mulIntCoeffSchonhage is the high-degree exact integer multiplication backend.
// It uses multimodular FFT/NTT convolution with CRT reconstruction.
func mulIntCoeffSchonhage(a, b []*big.Int) ([]*big.Int, bool) {
	return mulIntCoeffFFTCRT(a, b)
}

func mulIntCoeffFFTCRT(a, b []*big.Int) ([]*big.Int, bool) {
	a = trimCoeffZeros(a)
	b = trimCoeffZeros(b)
	if len(a) == 0 || len(b) == 0 {
		return nil, true
	}

	outLen := len(a) + len(b) - 1
	n := nextPow2(outLen)
	if n <= 0 {
		return nil, false
	}

	bound := integerConvolutionBound(a, b)
	if bound.Sign() == 0 {
		return nil, true
	}
	twoBound := new(big.Int).Lsh(bound, 1)

	mods := make([]*big.Int, 0, len(nttFriendlyPrimes))
	convs := make([][]*big.Int, 0, len(nttFriendlyPrimes))
	modProduct := big.NewInt(1)

	for _, p := range nttFriendlyPrimes {
		if !supportsNTTLength(p, n) {
			continue
		}
		aMod := reduceCoeffSliceModP(a, p)
		bMod := reduceCoeffSliceModP(b, p)
		conv, ok := nttConvolutionModP(aMod, bMod, p)
		if !ok {
			continue
		}
		mods = append(mods, new(big.Int).Set(p))
		convs = append(convs, conv)
		modProduct.Mul(modProduct, p)
		if modProduct.Cmp(twoBound) > 0 {
			break
		}
	}

	if len(mods) == 0 || modProduct.Cmp(twoBound) <= 0 {
		return nil, false
	}

	res := make([]*big.Int, outLen)
	for i := 0; i < outLen; i++ {
		residues := make([]*big.Int, len(mods))
		for j := range mods {
			if i < len(convs[j]) && convs[j][i] != nil {
				residues[j] = new(big.Int).Set(convs[j][i])
			} else {
				residues[j] = big.NewInt(0)
			}
		}
		x, ok := crtReconstruct(residues, mods)
		if !ok {
			return nil, false
		}
		res[i] = centerLift(x, modProduct)
	}
	return trimCoeffZeros(res), true
}

// Algorithm 8.16 style fast convolution over Z_p via FFT/NTT.
func nttConvolutionModP(a, b []*big.Int, p *big.Int) ([]*big.Int, bool) {
	a = trimCoeffZerosModP(cloneCoeffSliceModP(a, p), p)
	b = trimCoeffZerosModP(cloneCoeffSliceModP(b, p), p)
	if len(a) == 0 || len(b) == 0 {
		return nil, true
	}

	need := len(a) + len(b) - 1
	n := nextPow2(need)
	if !supportsNTTLength(p, n) {
		return nil, false
	}
	root, ok := primitiveNthRootOfUnity(p, n)
	if !ok {
		return nil, false
	}

	fa := make([]*big.Int, n)
	fb := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		fa[i] = big.NewInt(0)
		fb[i] = big.NewInt(0)
	}
	for i := 0; i < len(a); i++ {
		fa[i].Set(a[i])
	}
	for i := 0; i < len(b); i++ {
		fb[i].Set(b[i])
	}

	if !nttInPlace(fa, root, p, false) {
		return nil, false
	}
	if !nttInPlace(fb, root, p, false) {
		return nil, false
	}

	for i := 0; i < n; i++ {
		fa[i].Mul(fa[i], fb[i])
		fa[i].Mod(fa[i], p)
	}

	if !nttInPlace(fa, root, p, true) {
		return nil, false
	}

	out := make([]*big.Int, need)
	for i := 0; i < need; i++ {
		out[i] = new(big.Int).Set(fa[i])
	}
	return trimCoeffZerosModP(out, p), true
}

// Algorithm 8.20 style negative wrapped convolution (mod x^n + 1).
func negativeWrappedConvolutionModP(a, b []*big.Int, n int, p *big.Int) ([]*big.Int, bool) {
	if n <= 0 {
		return nil, false
	}
	if len(a) > n {
		a = a[:n]
	}
	if len(b) > n {
		b = b[:n]
	}

	aPad := make([]*big.Int, n)
	bPad := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		aPad[i] = big.NewInt(0)
		bPad[i] = big.NewInt(0)
		if i < len(a) && a[i] != nil {
			aPad[i].Mod(new(big.Int).Set(a[i]), p)
		}
		if i < len(b) && b[i] != nil {
			bPad[i].Mod(new(big.Int).Set(b[i]), p)
		}
	}

	full, ok := nttConvolutionModP(aPad, bPad, p)
	if !ok {
		return nil, false
	}

	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewInt(0)
		if i < len(full) && full[i] != nil {
			out[i].Add(out[i], full[i])
		}
		if i+n < len(full) && full[i+n] != nil {
			out[i].Sub(out[i], full[i+n])
		}
		out[i].Mod(out[i], p)
	}
	return trimCoeffZerosModP(out, p), true
}

// Algorithm 8.29 style wrapped cyclic convolution (mod x^n - 1).
func cyclicConvolutionModP(a, b []*big.Int, n int, p *big.Int) ([]*big.Int, bool) {
	if n <= 0 {
		return nil, false
	}
	if len(a) > n {
		a = a[:n]
	}
	if len(b) > n {
		b = b[:n]
	}

	aPad := make([]*big.Int, n)
	bPad := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		aPad[i] = big.NewInt(0)
		bPad[i] = big.NewInt(0)
		if i < len(a) && a[i] != nil {
			aPad[i].Mod(new(big.Int).Set(a[i]), p)
		}
		if i < len(b) && b[i] != nil {
			bPad[i].Mod(new(big.Int).Set(b[i]), p)
		}
	}

	full, ok := nttConvolutionModP(aPad, bPad, p)
	if !ok {
		return nil, false
	}

	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewInt(0)
		if i < len(full) && full[i] != nil {
			out[i].Add(out[i], full[i])
		}
		if i+n < len(full) && full[i+n] != nil {
			out[i].Add(out[i], full[i+n])
		}
		out[i].Mod(out[i], p)
	}
	return trimCoeffZerosModP(out, p), true
}

func nextPow2(n int) int {
	if n <= 1 {
		return 1
	}
	p := 1
	for p < n {
		p <<= 1
	}
	return p
}

func supportsNTTLength(p *big.Int, n int) bool {
	if p == nil || p.Sign() <= 0 || n <= 0 {
		return false
	}
	if n&(n-1) != 0 {
		return false
	}
	phi := new(big.Int).Sub(p, big.NewInt(1))
	return new(big.Int).Mod(phi, big.NewInt(int64(n))).Sign() == 0
}

func primitiveNthRootOfUnity(p *big.Int, n int) (*big.Int, bool) {
	if !supportsNTTLength(p, n) {
		return nil, false
	}
	g, ok := primitiveRootModPrimeBig(p)
	if !ok {
		return nil, false
	}
	exp := new(big.Int).Div(new(big.Int).Sub(p, big.NewInt(1)), big.NewInt(int64(n)))
	root := new(big.Int).Exp(g, exp, p)
	if root.Sign() == 0 {
		return nil, false
	}
	return root, true
}

func primitiveRootModPrimeBig(p *big.Int) (*big.Int, bool) {
	if p == nil || !p.IsInt64() {
		return nil, false
	}
	pv := p.Int64()
	if pv <= 2 {
		return big.NewInt(1), true
	}
	phi := pv - 1
	factors := factorDistinctInt64(phi)
	for g := int64(2); g < pv; g++ {
		cand := big.NewInt(g)
		ok := true
		for _, q := range factors {
			exp := big.NewInt(phi / q)
			if new(big.Int).Exp(cand, exp, p).Cmp(big.NewInt(1)) == 0 {
				ok = false
				break
			}
		}
		if ok {
			return cand, true
		}
	}
	return nil, false
}

func factorDistinctInt64(n int64) []int64 {
	if n < 2 {
		return nil
	}
	factors := make([]int64, 0)
	for d := int64(2); d*d <= n; d++ {
		if n%d != 0 {
			continue
		}
		factors = append(factors, d)
		for n%d == 0 {
			n /= d
		}
	}
	if n > 1 {
		factors = append(factors, n)
	}
	return factors
}

func nttInPlace(a []*big.Int, root, p *big.Int, invert bool) bool {
	n := len(a)
	if n == 0 || (n&(n-1)) != 0 {
		return false
	}
	if root == nil || p == nil {
		return false
	}
	mc, ok := NewMontgomeryContext(p)
	if !ok {
		return false
	}
	for i := range a {
		if a[i] == nil {
			a[i] = big.NewInt(0)
		}
		a[i].Mod(a[i], p)
		a[i] = mc.ToMont(a[i])
	}

	for i, j := 1, 0; i < n; i++ {
		bit := n >> 1
		for ; j&bit != 0; bit >>= 1 {
			j ^= bit
		}
		j ^= bit
		if i < j {
			a[i], a[j] = a[j], a[i]
		}
	}

	usedRoot := new(big.Int).Set(root)
	if invert {
		inv := new(big.Int).ModInverse(usedRoot, p)
		if inv == nil {
			return false
		}
		usedRoot = inv
	}
	for length := 2; length <= n; length <<= 1 {
		step := n / length
		wlen := new(big.Int).Exp(usedRoot, big.NewInt(int64(step)), p)
		wlenMont := mc.ToMont(wlen)
		half := length >> 1
		for i := 0; i < n; i += length {
			w := mc.OneMont()
			for j := 0; j < half; j++ {
				u := new(big.Int).Set(a[i+j])
				v := mc.mulMontDomain(a[i+j+half], w)

				a[i+j] = new(big.Int).Add(u, v)
				a[i+j].Mod(a[i+j], p)

				a[i+j+half] = new(big.Int).Sub(u, v)
				a[i+j+half].Mod(a[i+j+half], p)

				w = mc.mulMontDomain(w, wlenMont)
			}
		}
	}

	if invert {
		nInv := new(big.Int).ModInverse(big.NewInt(int64(n)), p)
		if nInv == nil {
			return false
		}
		nInvMont := mc.ToMont(nInv)
		for i := 0; i < n; i++ {
			a[i] = mc.mulMontDomain(a[i], nInvMont)
		}
	}

	for i := 0; i < n; i++ {
		a[i] = mc.FromMont(a[i])
	}

	return true
}

func reduceCoeffSliceModP(coeffs []*big.Int, p *big.Int) []*big.Int {
	out := make([]*big.Int, len(coeffs))
	for i := range coeffs {
		out[i] = big.NewInt(0)
		if coeffs[i] != nil {
			out[i].Mod(new(big.Int).Set(coeffs[i]), p)
		}
	}
	return out
}

func cloneCoeffSliceModP(coeffs []*big.Int, p *big.Int) []*big.Int {
	out := make([]*big.Int, len(coeffs))
	for i := range coeffs {
		out[i] = big.NewInt(0)
		if coeffs[i] != nil {
			out[i].Set(coeffs[i])
			if p != nil {
				out[i].Mod(out[i], p)
			}
		}
	}
	return out
}

func integerConvolutionBound(a, b []*big.Int) *big.Int {
	maxA := maxAbsCoeff(a)
	maxB := maxAbsCoeff(b)
	if maxA.Sign() == 0 || maxB.Sign() == 0 {
		return big.NewInt(0)
	}
	bound := new(big.Int).Mul(maxA, maxB)
	bound.Mul(bound, big.NewInt(int64(maxInt(len(a), len(b)))))
	return bound
}

func maxAbsCoeff(coeffs []*big.Int) *big.Int {
	best := big.NewInt(0)
	for _, c := range coeffs {
		if c == nil {
			continue
		}
		abs := new(big.Int).Abs(c)
		if abs.Cmp(best) > 0 {
			best = abs
		}
	}
	return best
}

func crtReconstruct(residues, moduli []*big.Int) (*big.Int, bool) {
	if len(residues) == 0 || len(residues) != len(moduli) {
		return nil, false
	}
	x := new(big.Int).Set(residues[0])
	m := new(big.Int).Set(moduli[0])

	for i := 1; i < len(moduli); i++ {
		mi := moduli[i]
		ri := residues[i]

		xModMi := new(big.Int).Mod(new(big.Int).Set(x), mi)
		delta := new(big.Int).Sub(ri, xModMi)
		delta.Mod(delta, mi)

		mModMi := new(big.Int).Mod(new(big.Int).Set(m), mi)
		inv := new(big.Int).ModInverse(mModMi, mi)
		if inv == nil {
			return nil, false
		}
		delta.Mul(delta, inv)
		delta.Mod(delta, mi)

		x.Add(x, new(big.Int).Mul(m, delta))
		m.Mul(m, mi)
	}

	return x, true
}

func centerLift(x, modulus *big.Int) *big.Int {
	if x == nil {
		return big.NewInt(0)
	}
	if modulus == nil || modulus.Sign() <= 0 {
		return new(big.Int).Set(x)
	}
	x = new(big.Int).Mod(new(big.Int).Set(x), modulus)
	half := new(big.Int).Rsh(new(big.Int).Set(modulus), 1)
	if x.Cmp(half) > 0 {
		x.Sub(x, modulus)
	}
	return x
}
