package polynomial

import "math/big"

// Polynomials of degree 1 in one of their variables, for spFactorize.
//
// Let f = A*v + B with A and B free of v. In a product of f one factor has degree 1 in v and the others are free of v, so they divide A and B. By
// Gauss's lemma f is therefore irreducible over the rational numbers when A and B have no common factor but constants. The
// factorizer comes to the same end by way of a polynomial in one variable of very high degree: for e^40 + u*e^32, which systems
// with exponential functions are full of, it took most of a second.
//
// NO COMMON FACTOR is proved by images. Let G be a primitive integer polynomial that divides A and B and has positive degree in w. Its leading
// coefficient in w divides that of A. Modulo a prime, with integers for the other variables such that the leading
// coefficient of A in w does not vanish, the image of G keeps its degree in w and divides the images of A and B. So G does not
// exist when these are coprime. That is tried for every w in A and B; values that happen to be bad only leave f to the factorizer.

// linearIrreducible reports that f, an integer polynomial that no variable divides, is proved irreducible in this way.
func linearIrreducible(f *spPoly, vars, degs []int) bool {
	for i, v := range vars {
		if degs[i] != 1 {
			continue
		}
		a, b := spZero(), spZero()
		for k, c := range f.terms {
			idx, exp := spKeyPairs(k)
			with := false
			var restIdx, restExp []int
			for j, gi := range idx {
				if gi == v {
					with = true
				} else {
					restIdx, restExp = append(restIdx, gi), append(restExp, exp[j])
				}
			}
			if with {
				a.terms[spKey(restIdx, restExp)] = c
			} else {
				b.terms[spKey(restIdx, restExp)] = c
			}
		}
		if spCoprime(a, b) {
			return true
		}
	}
	return false
}

// spCoprime reports that a and b are proved to have no common factor but constants.
func spCoprime(a, b *spPoly) bool {
	if a.isZero() || b.isZero() {
		return false
	}
	varsA, _ := spVarDegrees(a)
	varsB, _ := spVarDegrees(b)
	inB := map[int]bool{}
	for _, w := range varsB {
		inB[w] = true
	}
	for _, w := range varsA {
		if inB[w] && !coprimeIn(a, b, w) {
			return false
		}
	}
	return true
}

// imagePrime is 2^31 - 1, so that a product of two residues is below 2^62.
const imagePrime = 1<<31 - 1

// coprimeIn reports that a common factor of a and b is proved to be free of w.
func coprimeIn(a, b *spPoly, w int) bool {
	const attempts = 3
	for seed := range uint64(attempts) {
		imageA, kept := univariateImage(a, w, seed)
		imageB, _ := univariateImage(b, w, seed)
		if kept && len(imageB) > 0 && len(residueGCD(imageA, imageB)) == 1 {
			return true
		}
	}
	return false
}

// univariateImage is p modulo the prime with fixed values for every variable but w, as coefficients by degree without leading zeros.
// kept reports that the degree in w is that of p.
func univariateImage(p *spPoly, w int, seed uint64) (image []uint64, kept bool) {
	prime := big.NewInt(imagePrime)
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		value, degree := new(big.Int).Mod(c, prime).Uint64(), 0
		for j, gi := range idx {
			if gi == w {
				degree = exp[j]
			} else {
				at := (uint64(gi)+1)*1103515245 + seed*987654321 + 12345
				value = value * residuePower(at%imagePrime, uint64(exp[j])) % imagePrime
			}
		}
		for len(image) <= degree {
			image = append(image, 0)
		}
		image[degree] = (image[degree] + value) % imagePrime
	}
	size := len(image)
	image = residueTrim(image)
	return image, len(image) == size && size > 0
}

func residuePower(x, n uint64) uint64 {
	out := uint64(1)
	for ; n > 0; n >>= 1 {
		if n&1 == 1 {
			out = out * x % imagePrime
		}
		x = x * x % imagePrime
	}
	return out
}

func residueTrim(p []uint64) []uint64 {
	for len(p) > 0 && p[len(p)-1] == 0 {
		p = p[:len(p)-1]
	}
	return p
}

// residueGCD is a greatest common divisor of two polynomials modulo the prime that are not 0. It overwrites them.
func residueGCD(a, b []uint64) []uint64 {
	for len(b) > 0 {
		inverse := residuePower(b[len(b)-1], imagePrime-2)
		for len(a) >= len(b) {
			q := a[len(a)-1] * inverse % imagePrime
			for i, c := range b {
				at := len(a) - len(b) + i
				a[at] = (a[at] + imagePrime - q*c%imagePrime) % imagePrime
			}
			a = residueTrim(a)
		}
		a, b = b, a
	}
	return a
}
