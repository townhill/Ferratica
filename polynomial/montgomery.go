package polynomial

import "math/big"

// MontgomeryContext stores precomputed constants for modular multiplication
// with an odd modulus.
type MontgomeryContext struct {
	mod     *big.Int
	r       *big.Int
	rMask   *big.Int
	nPrime  *big.Int
	k       uint
	oneMont *big.Int
}

func NewMontgomeryContext(mod *big.Int) (*MontgomeryContext, bool) {
	if mod == nil || mod.Sign() <= 0 || mod.Bit(0) == 0 {
		return nil, false
	}
	k := uint(mod.BitLen())
	r := new(big.Int).Lsh(big.NewInt(1), k)
	rMask := new(big.Int).Sub(r, big.NewInt(1))

	inv := new(big.Int).ModInverse(mod, r)
	if inv == nil {
		return nil, false
	}
	nPrime := new(big.Int).Neg(inv)
	nPrime.Mod(nPrime, r)

	oneMont := new(big.Int).Mod(new(big.Int).Set(r), mod)
	return &MontgomeryContext{
		mod:     new(big.Int).Set(mod),
		r:       r,
		rMask:   rMask,
		nPrime:  nPrime,
		k:       k,
		oneMont: oneMont,
	}, true
}

func (mc *MontgomeryContext) ToMont(x *big.Int) *big.Int {
	if mc == nil || x == nil {
		return big.NewInt(0)
	}
	z := new(big.Int).Mod(new(big.Int).Set(x), mc.mod)
	z.Mul(z, mc.r)
	z.Mod(z, mc.mod)
	return z
}

func (mc *MontgomeryContext) FromMont(xMont *big.Int) *big.Int {
	if mc == nil || xMont == nil {
		return big.NewInt(0)
	}
	return mc.mulMontDomain(xMont, big.NewInt(1))
}

func (mc *MontgomeryContext) Mul(a, b *big.Int) *big.Int {
	if mc == nil {
		return big.NewInt(0)
	}
	aMont := mc.ToMont(a)
	bMont := mc.ToMont(b)
	cMont := mc.mulMontDomain(aMont, bMont)
	return mc.FromMont(cMont)
}

func (mc *MontgomeryContext) OneMont() *big.Int {
	if mc == nil {
		return big.NewInt(0)
	}
	return new(big.Int).Set(mc.oneMont)
}

// mulMontDomain multiplies two Montgomery-domain values and returns a
// Montgomery-domain result.
func (mc *MontgomeryContext) mulMontDomain(aMont, bMont *big.Int) *big.Int {
	if mc == nil {
		return big.NewInt(0)
	}
	if aMont == nil || bMont == nil {
		return big.NewInt(0)
	}
	// t = a*b
	t := new(big.Int).Mul(aMont, bMont)
	// m = (t * n') mod R
	m := new(big.Int).Mul(t, mc.nPrime)
	m.And(m, mc.rMask)
	// u = (t + m*n) / R
	u := new(big.Int).Mul(m, mc.mod)
	u.Add(u, t)
	u.Rsh(u, mc.k)
	if u.Cmp(mc.mod) >= 0 {
		u.Sub(u, mc.mod)
	}
	return u
}
