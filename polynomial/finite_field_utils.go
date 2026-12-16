package polynomial

import (
	"fmt"
	"math/big"
	"math/rand"
	"sort"
)

// FindRootsModP returns the distinct roots of f in F_p.
//
// It expects a fully split polynomial over F_p and returns an error when
// non-linear irreducible factors remain.
//
// Source: MCA 14.15 (root finding over finite fields).
func FindRootsModP(f *PolyModP) ([]*big.Int, error) {
	if f == nil {
		return nil, fmt.Errorf("root finding mod p: polynomial must not be nil")
	}
	if f.IsZero() {
		return nil, fmt.Errorf("root finding mod p: zero polynomial has infinitely many roots")
	}

	fMonic := NewPolyModP(cloneBigIntSlice(f.Coeffs), f.P).Monic()
	if fMonic.Degree() <= 0 {
		return []*big.Int{}, nil
	}

	factors, err := CantorZassenhaus(fMonic, f.P)
	if err != nil {
		return nil, err
	}
	rootsMap := make(map[string]*big.Int)
	for _, fac := range factors {
		fac = fac.Monic()
		if fac.Degree() != 1 {
			return nil, fmt.Errorf("root finding mod p: polynomial is not fully split over F_%s", f.P.String())
		}
		root, err := linearRootModP(fac)
		if err != nil {
			return nil, err
		}
		rootsMap[root.String()] = root
	}

	roots := make([]*big.Int, 0, len(rootsMap))
	for _, r := range rootsMap {
		roots = append(roots, new(big.Int).Set(r))
	}
	sort.Slice(roots, func(i, j int) bool { return roots[i].Cmp(roots[j]) < 0 })
	return roots, nil
}

// IsIrreducibleModP tests irreducibility over F_p using the classic
// Frobenius/GCD criterion (MCA 14.36).
func IsIrreducibleModP(f *PolyModP) (bool, error) {
	if f == nil {
		return false, fmt.Errorf("irreducibility mod p: polynomial must not be nil")
	}
	if f.IsZero() {
		return false, nil
	}
	fMonic := NewPolyModP(cloneBigIntSlice(f.Coeffs), f.P).Monic()
	n := fMonic.Degree()
	if n <= 0 {
		return false, nil
	}
	if n == 1 {
		return true, nil
	}

	x := NewPolyModP([]*big.Int{big.NewInt(0), big.NewInt(1)}, f.P)
	for _, q := range primeDivisors(n) {
		exp := new(big.Int).Exp(f.P, big.NewInt(int64(n/q)), nil)
		xExp, err := x.PowMod(exp, fMonic)
		if err != nil {
			return false, err
		}
		diff, err := xExp.Sub(x)
		if err != nil {
			return false, err
		}
		g, err := fMonic.GCD(diff)
		if err != nil {
			return false, err
		}
		if g.Degree() > 0 {
			return false, nil
		}
	}

	expN := new(big.Int).Exp(f.P, big.NewInt(int64(n)), nil)
	xExpN, err := x.PowMod(expN, fMonic)
	if err != nil {
		return false, err
	}
	diff, err := xExpN.Sub(x)
	if err != nil {
		return false, err
	}
	return diff.IsZero(), nil
}

// GenerateIrreducibleModP generates a monic irreducible polynomial of the given
// degree over F_p.
//
// Source: Ben-Or style irreducible generation (MCA 14.40).
func GenerateIrreducibleModP(p *big.Int, degree int) (*PolyModP, error) {
	if p == nil || p.Cmp(big.NewInt(2)) < 0 {
		return nil, fmt.Errorf("irreducible generation mod p: invalid prime modulus")
	}
	if degree <= 0 {
		return nil, fmt.Errorf("irreducible generation mod p: degree must be positive")
	}
	if degree == 1 {
		return NewPolyModP([]*big.Int{big.NewInt(0), big.NewInt(1)}, p), nil
	}

	if candidate, ok, err := generateIrreducibleModPExhaustive(p, degree); err != nil {
		return nil, err
	} else if ok {
		return candidate, nil
	}

	seed := int64(degree) + int64(p.Bits()[0])
	rng := rand.New(rand.NewSource(seed))
	for attempts := 0; attempts < 5000; attempts++ {
		cand := randomMonicPolyModP(rng, p, degree)
		irr, err := IsIrreducibleModP(cand)
		if err != nil {
			return nil, err
		}
		if irr {
			return cand, nil
		}
	}
	return nil, fmt.Errorf("irreducible generation mod p: failed to find irreducible polynomial of degree %d", degree)
}

func linearRootModP(f *PolyModP) (*big.Int, error) {
	if f == nil || f.Degree() != 1 {
		return nil, fmt.Errorf("linear root mod p: expected degree-1 polynomial")
	}
	a1 := polyModPCoeffAt(f, 1)
	if a1.Sign() == 0 {
		return nil, fmt.Errorf("linear root mod p: leading coefficient is zero")
	}
	invA1 := new(big.Int).ModInverse(a1, f.P)
	if invA1 == nil {
		return nil, fmt.Errorf("linear root mod p: non-invertible leading coefficient")
	}
	a0 := polyModPCoeffAt(f, 0)
	root := new(big.Int).Neg(a0)
	root.Mul(root, invA1)
	root.Mod(root, f.P)
	if root.Sign() < 0 {
		root.Add(root, f.P)
	}
	return root, nil
}

func primeDivisors(n int) []int {
	if n <= 1 {
		return nil
	}
	m := n
	divs := make([]int, 0)
	for d := 2; d*d <= m; d++ {
		if m%d != 0 {
			continue
		}
		divs = append(divs, d)
		for m%d == 0 {
			m /= d
		}
	}
	if m > 1 {
		divs = append(divs, m)
	}
	sort.Ints(divs)
	return divs
}

func generateIrreducibleModPExhaustive(p *big.Int, degree int) (*PolyModP, bool, error) {
	if !p.IsInt64() {
		return nil, false, nil
	}
	base := p.Int64()
	if base <= 0 {
		return nil, false, nil
	}
	// Keep exhaustive search bounded.
	space := big.NewInt(1)
	space.Exp(big.NewInt(base), big.NewInt(int64(degree)), nil)
	if space.Cmp(big.NewInt(1_000_000)) > 0 {
		return nil, false, nil
	}

	coeffs := make([]*big.Int, degree+1)
	for i := 0; i < degree; i++ {
		coeffs[i] = big.NewInt(0)
	}
	coeffs[degree] = big.NewInt(1)

	var search func(pos int) (*PolyModP, bool, error)
	search = func(pos int) (*PolyModP, bool, error) {
		if pos == degree {
			cand := NewPolyModP(cloneBigIntSlice(coeffs), p)
			irr, err := IsIrreducibleModP(cand)
			if err != nil {
				return nil, false, err
			}
			if irr {
				return cand, true, nil
			}
			return nil, false, nil
		}
		// A polynomial of degree > 1 with zero constant term is divisible
		// by X. Skip that entire reducible subtree in the exhaustive search.
		start := int64(0)
		if pos == 0 && degree > 1 {
			start = 1
		}
		for v := start; v < base; v++ {
			coeffs[pos] = big.NewInt(v)
			found, ok, err := search(pos + 1)
			if err != nil {
				return nil, false, err
			}
			if ok {
				return found, true, nil
			}
		}
		return nil, false, nil
	}

	cand, ok, err := search(0)
	if err != nil {
		return nil, false, err
	}
	return cand, ok, nil
}

func randomMonicPolyModP(rng *rand.Rand, p *big.Int, degree int) *PolyModP {
	coeffs := make([]*big.Int, degree+1)
	for i := 0; i < degree; i++ {
		coeffs[i] = new(big.Int).Rand(rng, p)
	}
	coeffs[degree] = big.NewInt(1)
	return NewPolyModP(coeffs, p)
}
