package polynomial

import (
	"math/big"
	"math/bits"
)

// Arithmetic of GF(p)[z] for residue_reduce_by_points.go: p is a prime below 2^62, a polynomial is the slice
// of its coefficients, constant first, with a nonzero last entry.

func mulModWord(a, b, p uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, r := bits.Div64(hi, lo, p)
	return r
}

func subModWord(a, b, p uint64) uint64 {
	if a >= b {
		return a - b
	}
	return a + p - b
}

func addModWord(a, b, p uint64) uint64 { return (a + b) % p } // p < 2^62: no overflow

func powModWord(a, e, p uint64) uint64 {
	r := uint64(1)
	for a %= p; e > 0; e >>= 1 {
		if e&1 == 1 {
			r = mulModWord(r, a, p)
		}
		a = mulModWord(a, a, p)
	}
	return r
}

func invModWord(a, p uint64) uint64 { return powModWord(a, p-2, p) }

func trimModWord(f []uint64) []uint64 {
	for len(f) > 0 && f[len(f)-1] == 0 {
		f = f[:len(f)-1]
	}
	return f
}

// divModWord returns the quotient and the remainder of f by g, g nonzero.
func divModWord(f, g []uint64, p uint64) (q, r []uint64) {
	r = append([]uint64{}, f...)
	if len(f) < len(g) {
		return nil, trimModWord(r)
	}
	inv := invModWord(g[len(g)-1], p)
	q = make([]uint64, len(f)-len(g)+1)
	for i := len(q) - 1; i >= 0; i-- {
		c := mulModWord(r[i+len(g)-1], inv, p)
		q[i] = c
		for j, gj := range g {
			r[i+j] = subModWord(r[i+j], mulModWord(c, gj, p), p)
		}
	}
	return trimModWord(q), trimModWord(r)
}

func mulPolyModWord(f, g []uint64, p uint64) []uint64 {
	if len(f) == 0 || len(g) == 0 {
		return nil
	}
	out := make([]uint64, len(f)+len(g)-1)
	for i, a := range f {
		for j, b := range g {
			out[i+j] = addModWord(out[i+j], mulModWord(a, b, p), p)
		}
	}
	return trimModWord(out)
}

func subPolyModWord(f, g []uint64, p uint64) []uint64 {
	out := make([]uint64, max(len(f), len(g)))
	copy(out, f)
	for i, b := range g {
		out[i] = subModWord(out[i], b, p)
	}
	return trimModWord(out)
}

// residueCharPolyModWord is the characteristic polynomial of multiplication by a/b in GF(p)[t]/(d), monic,
// constant first. ok = false when b is not invertible modulo d.
func residueCharPolyModWord(a, b, d []uint64, p uint64) (char []uint64, ok bool) {
	n := len(d) - 1
	if n < 1 || uint64(n) >= p {
		return nil, false
	}
	// u*b = g (mod d) with g a nonzero constant, by the half-extended Euclidean algorithm.
	r0, r1 := d, func() []uint64 { _, r := divModWord(b, d, p); return r }()
	u0, u1 := []uint64(nil), []uint64{1}
	for len(r1) > 1 {
		q, r := divModWord(r0, r1, p)
		r0, r1 = r1, r
		u0, u1 = u1, subPolyModWord(u0, mulPolyModWord(q, u1, p), p)
	}
	if len(r1) == 0 {
		return nil, false
	}
	inv := invModWord(r1[0], p)
	rho := mulPolyModWord(a, mulPolyModWord(u1, []uint64{inv}, p), p)
	_, rho = divModWord(rho, d, p)
	// The matrix of multiplication by rho, and its characteristic polynomial by Newton's identities on
	// the traces of the powers of rho: Trace(v) is the coefficient of t^(n-1) in v*d' mod d, d monic.
	lcInv := invModWord(d[n], p)
	prime := make([]uint64, n)
	for i := 1; i <= n; i++ {
		prime[i-1] = mulModWord(mulModWord(uint64(i), d[i], p), lcInv, p)
	}
	v := trimModWord(prime)
	traces, e := make([]uint64, n+1), make([]uint64, n+1)
	e[0] = 1
	for i := 1; i <= n; i++ {
		_, v = divModWord(mulPolyModWord(v, rho, p), d, p)
		if len(v) == n {
			traces[i] = v[n-1]
		}
		sum := uint64(0)
		for j := 1; j <= i; j++ {
			sum = addModWord(sum, mulModWord(traces[j], e[i-j], p), p)
		}
		e[i] = mulModWord(subModWord(0, sum, p), invModWord(uint64(i), p), p)
	}
	char = make([]uint64, n+1)
	for i, c := range e {
		char[n-i] = c
	}
	return char, true
}

// evalPolyMVModWord evaluates p at the values; ok = false when a symbol has no value or the prime divides a
// denominator.
func evalPolyMVModWord(f *PolyMV, values map[string]uint64, p uint64) (uint64, bool) {
	if f == nil {
		return 0, true
	}
	out := uint64(0)
	if f.Const != nil {
		den := new(big.Int).Mod(f.Const.Denom(), new(big.Int).SetUint64(p)).Uint64()
		if den == 0 {
			return 0, false
		}
		num := new(big.Int).Mod(f.Const.Num(), new(big.Int).SetUint64(p)).Uint64()
		out = mulModWord(num, invModWord(den, p), p)
	}
	if f.Head == nil {
		return out, true
	}
	x, ok := values[f.Var]
	if !ok {
		return 0, false
	}
	for term := f.Head; term != nil; term = term.Next {
		c, ok := evalPolyMVModWord(term.Coeff, values, p)
		if !ok || term.Exp < 0 {
			return 0, false
		}
		out = addModWord(out, mulModWord(c, powModWord(x, uint64(term.Exp), p), p), p)
	}
	return out, true
}

func evalRationalFuncModWord(r *RationalFunc, values map[string]uint64, p uint64) (uint64, bool) {
	if r == nil {
		return 0, true
	}
	num, okN := evalPolyMVModWord(r.Num, values, p)
	den, okD := evalPolyMVModWord(r.Den, values, p)
	if !okN || !okD || den == 0 {
		return 0, false
	}
	return mulModWord(num, invModWord(den, p), p), true
}

func evalPolyOverFieldModWord(f *PolyOverField, values map[string]uint64, p uint64) ([]uint64, bool) {
	f = normalizePolyOverFieldInput(f)
	out := make([]uint64, f.Degree()+1)
	var ok bool
	if out[0], ok = evalRationalFuncModWord(f.Const, values, p); !ok {
		return nil, false
	}
	for term := f.Head; term != nil; term = term.Next {
		c, ok := evalRationalFuncModWord(term.Coeff, values, p)
		if !ok {
			return nil, false
		}
		out[term.Exp] = addModWord(out[term.Exp], c, p)
	}
	return trimModWord(out), true
}

// rootOfModWord returns an n-th root of a in GF(p) for a prime p = 3 (mod 4) such that n and p-1 have no odd
// common factor. Then x -> x^m is a bijection of the squares for the odd part m of n, every square is a
// 2^k-th power, and the root is a power of a. ok = false when a has none.
func rootOfModWord(a uint64, n int, p uint64) (uint64, bool) {
	if a == 0 {
		return 0, false // a ramified point
	}
	order := (p - 1) / 2 // of the group of squares, odd
	if n%2 == 1 {
		order = p - 1
	} else if powModWord(a, order, p) != 1 {
		return 0, false
	}
	e := new(big.Int).ModInverse(big.NewInt(int64(n)), new(big.Int).SetUint64(order))
	if e == nil {
		return 0, false
	}
	r := powModWord(a, e.Uint64(), p)
	return r, powModWord(r, uint64(n), p) == a
}

// residuePrimes returns count primes just below 2^61 with the property rootOfModWord needs for the indices.
func residuePrimes(indices []int, count int) []uint64 {
	var out []uint64
	for p := uint64(1)<<61 - 1; len(out) < count && p > 1<<60; p -= 4 { // 2^61-1 = 3 (mod 4)
		good := true
		for _, n := range indices {
			for n%2 == 0 {
				n /= 2
			}
			g := new(big.Int).GCD(nil, nil, big.NewInt(int64(n)), new(big.Int).SetUint64(p-1))
			good = good && g.IsInt64() && g.Int64() == 1
		}
		if good && new(big.Int).SetUint64(p).ProbablyPrime(0) {
			out = append(out, p)
		}
	}
	return out
}

// rationalFromResidue returns the rational u/v with |u|, v <= sqrt(m/2) and u = c*v (mod m), or nil
// (Modern Computer Algebra, Sect. 5.10).
func rationalFromResidue(c, m *big.Int) *big.Rat {
	bound := new(big.Int).Sqrt(new(big.Int).Rsh(m, 1))
	r0, r1 := new(big.Int).Set(m), new(big.Int).Mod(c, m)
	v0, v1 := new(big.Int), big.NewInt(1)
	for r1.CmpAbs(bound) > 0 {
		q, r := new(big.Int).QuoRem(r0, r1, new(big.Int))
		r0, r1 = r1, r
		v0, v1 = v1, new(big.Int).Sub(v0, new(big.Int).Mul(q, v1))
	}
	if v1.Sign() == 0 || v1.CmpAbs(bound) > 0 || new(big.Int).GCD(nil, nil, new(big.Int).Abs(r1), new(big.Int).Abs(v1)).Cmp(big.NewInt(1)) != 0 {
		return nil
	}
	return new(big.Rat).SetFrac(r1, v1)
}
