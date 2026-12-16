// algebraic/modp_roots.go
//
// Roots of a univariate polynomial over F_p without scanning F_p.
//
// firstUnivariateRootModP (residue_lattice_torsion.go) needs the SMALLEST root in [0, p) of a tower
// level's minimal polynomial reduced modulo p. It used to evaluate the polynomial at every residue,
// O(deg * p) per prime; the non-torsion certificate tries every prime up to 60000 when the residue
// divisors turn out to be torsion (nothing ends the search early), and on
// x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)) those scans were 2.5 s of an 18 s run.
//
// The roots of f in F_p are the roots of g = gcd(x^p - x, f), a product of distinct linear factors
// (x^p - x = prod_{a in F_p} (x - a), Lidl-Niederreiter, Finite Fields, Thm 2.12; Lang, Algebra,
// GTM 211, Ch. V Cor. 5.4). Cantor-Zassenhaus equal-degree splitting separates them: for odd p and
// a in F_p, (x + a)^((p-1)/2) - 1 is divisible exactly by the factors x - r with r + a a nonzero
// square, so its gcd with g splits g unless every root falls on the same side. The shifts a = 0, 1,
// 2, ... are tried in order, which makes the whole procedure deterministic; and the SMALLEST root
// is a function of (f, p) alone, so the answer cannot depend on how the splitting went.
package algebraic

// smallestRootModPCantorZassenhaus returns the smallest root in [0, p) of the polynomial whose
// coefficients are coeffs (indexed by degree, reduced mod p here), over F_p.
//
// done = false means this routine did not decide (p is not an odd prime, or the splitting loop
// did not finish, which cannot happen for a prime p); the caller then uses the scan. done = true
// carries the answer: (root, true) or (0, false) for "no root". The zero polynomial has every
// residue as a root and answers 0, exactly as the scan does.
func smallestRootModPCantorZassenhaus(coeffs []int64, p int64) (root int64, ok bool, done bool) {
	// p < 2^31 keeps every product of two residues below 2^62 in the int64 toolkit (modpMul, modpDivMod).
	if p < 3 || p%2 == 0 || p >= rootSearchMaxPrime || !isPrimeInt64(p) {
		return 0, false, false
	}
	f := make([]int64, len(coeffs))
	for i, c := range coeffs {
		f[i] = modFp(c, p)
	}
	f = modpTrim(f)
	switch len(f) {
	case 0:
		return 0, true, true
	case 1:
		return 0, false, true // a nonzero constant has no root
	}

	x := []int64{0, 1}
	// g = gcd(x^p - x, f): the distinct roots of f, one linear factor each.
	g := modpTrim(modpGCD(modpSub(modpPowMod(x, p, f, p), x, p), f, p))
	if len(g) <= 1 {
		return 0, false, true
	}
	var roots []int64
	if !modpLinearFactorRoots(g, p, &roots) || len(roots) != len(g)-1 {
		return 0, false, false
	}
	best := roots[0]
	for _, r := range roots[1:] {
		if r < best {
			best = r
		}
	}
	// The root must satisfy f; a miss here would mean the factorization above is wrong, so decline
	// to the scan rather than return it.
	if modpEvalAt(f, best, p) != 0 {
		return 0, false, false
	}
	return best, true, true
}

// modpPowMod returns base^e mod m in F_p[x] by square-and-multiply, for e >= 0 and a nonzero m.
func modpPowMod(base []int64, e int64, m []int64, p int64) []int64 {
	result := []int64{1}
	_, b, _ := modpDivMod(base, m, p)
	for e > 0 {
		if e&1 == 1 {
			result = modpMulMod(result, b, m, p)
		}
		e >>= 1
		if e > 0 {
			b = modpMulMod(b, b, m, p)
		}
	}
	_, r, _ := modpDivMod(result, m, p)
	return r
}

// modpLinearFactorRoots appends to out every root of g, a product of DISTINCT linear factors over
// F_p (g | x^p - x), by equal-degree splitting with the shifts a = 0, 1, 2, .... It reports false
// when no shift splits a factor of degree >= 2, which for a prime p would need all its roots to
// be on the same side of every one of the p shifts, i.e. never.
func modpLinearFactorRoots(g []int64, p int64, out *[]int64) bool {
	g = modpTrim(g)
	switch d := len(g) - 1; {
	case d < 1:
		return true
	case d == 1:
		inv, ok := modpInv(g[1], p)
		if !ok {
			return false
		}
		*out = append(*out, modFp(-modFp(g[0], p)*inv, p))
		return true
	}
	half := (p - 1) / 2
	for a := int64(0); a < p; a++ {
		w := modpPowMod([]int64{a, 1}, half, g, p)
		h := modpTrim(modpGCD(modpSub(w, []int64{1}, p), g, p))
		if len(h) <= 1 || len(h) >= len(g) {
			continue
		}
		quo, rem, ok := modpDivMod(g, h, p)
		if !ok || len(modpTrim(rem)) != 0 {
			return false
		}
		return modpLinearFactorRoots(h, p, out) && modpLinearFactorRoots(quo, p, out)
	}
	return false
}
