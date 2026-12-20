package polynomial

import "math/big"

// Roots of unity in the simplify certificate (Ferratica-3cyz1).
//
// The certificate writes sin and cos through E = exp(i*u) and treated every exp kernel as an
// independent indeterminate, so no exact value at a rational multiple of pi could be certified:
// 1 + cos(pi) = 0 and tan(pi/4) = 1 were refused, while tan(pi/2) = sin(pi)/(1 + cos(pi)), an
// identity of rational functions in E whose right side is 0/0, was accepted. The kernel
// K = exp(i*pi/c) satisfies exact relations:
//
//	c = 1: K = -1          c = 2: K = i
//	c even: K^(c/2) = i    c odd: K^c = -1
//
// They are true, so the certificate stays sound. It stays incomplete too: for c not a power of 2
// the relation is not the minimal polynomial of K over Q(i) (K^3 = i has the factor K + i), so
// sin(pi/6) = 1/2 is still not certified.

// unitRootKernel returns what the certificate uses for exp(i*pi/c), given the kernel generator
// already interned for it: -1 or i when the value is one of those, and otherwise the kernel
// itself, with its relation recorded. For an exp monomial other than i*pi the kernel is returned
// unchanged.
func (c *simplifyCertifier) unitRootKernel(key string, common int64, kernel *spFraction, kernelGen int) *spFraction {
	gi, okI := c.g.index["i"]
	gpi, okPi := c.g.index["pi"]
	idx, exps := spKeyPairs(key)
	if !okI || !okPi || len(idx) != 2 || exps[0] != 1 || exps[1] != 1 {
		return kernel
	}
	if !(idx[0] == gi && idx[1] == gpi) && !(idx[0] == gpi && idx[1] == gi) {
		return kernel
	}
	minusOne := c.rational(big.NewRat(-1, 1))
	imaginary := &spFraction{spGen(gi), simplifyOne()}
	switch {
	case common == 1:
		return minusOne
	case common == 2:
		return imaginary
	case common%2 == 0:
		c.radicals[kernelGen] = simplifyRadical{q: int(common / 2), u: imaginary}
	default:
		c.radicals[kernelGen] = simplifyRadical{q: int(common), u: minusOne}
	}
	return kernel
}

// denominatorNotZero reports that the denominator of f does not reduce to zero modulo the
// relations of the certificate. With relations between kernels a denominator can vanish, and
// 0/0 = anything would then pass the cross-multiplied test.
func (c *simplifyCertifier) denominatorNotZero(f *spFraction) bool {
	d, ok := c.reduce(f.den)
	return ok && !d.isZero()
}
