package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// IntFactor stores one prime-power factor p^e.
type IntFactor struct {
	Prime *big.Int
	Exp   int
}

// FactorIntMCA factors an integer. The cheap methods come first, so a number with small prime
// factors costs what it always did: trial division, a perfect-power test, Pollard p-1, Pollard
// rho (Floyd cycle detection) and Fermat's difference of squares (MCA chapter 19). A composite
// that survives them has only large prime factors and goes to the self-initialising quadratic
// sieve of factorint_qs.go, whose cost depends on the size of the number and not on that of its
// smallest factor.
//
// Every factor returned passed IsPrimeMCAWithMethod: a proof below 2^63, and above it a strong
// probable-prime test (Fermat, Miller-Rabin, Lehmann and the Baillie-PSW test of math/big). The
// product of the factors is checked against n before it is returned.
func FactorIntMCA(n *big.Int) ([]IntFactor, error) {
	if n == nil {
		return nil, fmt.Errorf("factorint: nil input")
	}
	if n.Sign() == 0 {
		return nil, fmt.Errorf("factorint: zero has no finite prime factorization")
	}

	x := new(big.Int).Set(n)
	factors := make(map[string]*IntFactor)

	if x.Sign() < 0 {
		addIntFactor(factors, big.NewInt(-1))
		x.Abs(x)
	}
	if x.Cmp(big.NewInt(1)) == 0 {
		return sortedIntFactors(factors), nil
	}

	if err := factorIntRec(x, factors); err != nil {
		return nil, err
	}
	sorted := sortedIntFactors(factors)
	product := big.NewInt(1)
	for _, f := range sorted {
		product.Mul(product, new(big.Int).Exp(f.Prime, big.NewInt(int64(f.Exp)), nil))
	}
	if product.Cmp(n) != 0 {
		return nil, fmt.Errorf("factorint: internal error: the factors of %s multiply to %s", n.String(), product.String())
	}
	return sorted, nil
}

func factorIntRec(n *big.Int, out map[string]*IntFactor) error {
	n = new(big.Int).Set(n)
	if n.Cmp(big.NewInt(1)) == 0 {
		return nil
	}

	if prime, _, _ := IsPrimeMCAWithMethod(n); prime {
		addIntFactor(out, n)
		return nil
	}

	split := func(d *big.Int) error {
		if err := factorIntRec(d, out); err != nil {
			return err
		}
		return factorIntRec(new(big.Int).Quo(n, d), out)
	}

	if d := trialDivisionFactor(n, 20000); d != nil {
		return split(d)
	}

	// n = r^k: the sieve cannot split a prime power, and the others only by luck.
	if r, k := bigPerfectPower(n); r != nil {
		for i := 0; i < k; i++ {
			if err := factorIntRec(r, out); err != nil {
				return err
			}
		}
		return nil
	}

	if d := pollardPMinusOneFactor(n, 20000); d != nil {
		return split(d)
	}

	// One full run of rho (200000 steps) finds a prime factor up to about 10^10. When the sieve
	// can take over, the 31 further runs are not worth their time: they cost more than the sieve
	// does at 60 digits.
	sieve := n.BitLen() >= qsMinBits && n.BitLen() <= qsMaxBits
	rhoRuns := 32
	if sieve {
		rhoRuns = 1
	}
	if d := pollardRhoFactor(n, rhoRuns); d != nil {
		return split(d)
	}

	if d := fermatDifferenceFactor(n, 200000); d != nil {
		return split(d)
	}

	if sieve {
		if d := quadraticSieveFactor(n); d != nil {
			return split(d)
		}
	}

	return fmt.Errorf("factorint: failed to split composite %s", n.String())
}

func addIntFactor(out map[string]*IntFactor, p *big.Int) {
	key := p.String()
	if existing, ok := out[key]; ok {
		existing.Exp++
		return
	}
	out[key] = &IntFactor{Prime: new(big.Int).Set(p), Exp: 1}
}

func sortedIntFactors(m map[string]*IntFactor) []IntFactor {
	res := make([]IntFactor, 0, len(m))
	for _, f := range m {
		if f == nil || f.Prime == nil || f.Exp <= 0 {
			continue
		}
		res = append(res, IntFactor{Prime: new(big.Int).Set(f.Prime), Exp: f.Exp})
	}
	sort.Slice(res, func(i, j int) bool {
		return res[i].Prime.Cmp(res[j].Prime) < 0
	})
	return res
}

func trialDivisionFactor(n *big.Int, limit int64) *big.Int {
	if n == nil || n.Sign() <= 0 {
		return nil
	}
	if n.Bit(0) == 0 {
		return big.NewInt(2)
	}
	if n.Cmp(big.NewInt(3)) <= 0 {
		return nil
	}

	for d := int64(3); d <= limit; d += 2 {
		dBig := big.NewInt(d)
		dSq := new(big.Int).Mul(dBig, dBig)
		if dSq.Cmp(n) > 0 {
			break
		}
		if new(big.Int).Mod(n, dBig).Sign() == 0 {
			return big.NewInt(d)
		}
	}
	return nil
}

func pollardPMinusOneFactor(n *big.Int, bound int64) *big.Int {
	if n == nil || n.Sign() <= 0 || n.Bit(0) == 0 {
		return nil
	}
	if bound < 3 {
		bound = 3
	}

	a := big.NewInt(2)
	if a.Cmp(n) >= 0 {
		a.Mod(a, n)
	}

	for _, p := range smallPrimesUpTo(bound) {
		pk := int64(p)
		for pk*int64(p) <= bound {
			pk *= int64(p)
		}
		a.Exp(a, big.NewInt(pk), n)
	}

	g := new(big.Int).Sub(a, big.NewInt(1))
	g.GCD(nil, nil, g, n)
	if g.Cmp(big.NewInt(1)) > 0 && g.Cmp(n) < 0 {
		return g
	}
	return nil
}

// pollardRhoFactor runs rho with the constants c = 1, 2, ..., stopping after maxFullRuns runs
// that used all their steps without meeting a factor (a run that collapses to gcd = n does not
// count: the next constant is then tried at once).
func pollardRhoFactor(n *big.Int, maxFullRuns int) *big.Int {
	if n == nil || n.Sign() <= 0 || n.Bit(0) == 0 {
		return nil
	}
	if n.Cmp(big.NewInt(9)) < 0 {
		return nil
	}

	one := big.NewInt(1)
	two := big.NewInt(2)
	d := new(big.Int)
	abs := new(big.Int)
	fullRuns := 0

	for c := int64(1); c <= 32; c++ {
		cc := big.NewInt(c)
		x := big.NewInt(2)
		y := big.NewInt(2)
		d.SetInt64(1)

		for iter := 0; iter < 200000; iter++ {
			x = rhoStep(x, cc, n)
			y = rhoStep(y, cc, n)
			y = rhoStep(y, cc, n)

			abs.Sub(x, y)
			abs.Abs(abs)
			d.GCD(nil, nil, abs, n)
			if d.Cmp(one) == 0 {
				continue
			}
			if d.Cmp(n) == 0 {
				break
			}
			if d.Cmp(two) >= 0 {
				return new(big.Int).Set(d)
			}
		}
		if d.Cmp(one) == 0 {
			if fullRuns++; fullRuns >= maxFullRuns {
				return nil
			}
		}
	}
	return nil
}

func rhoStep(x, c, n *big.Int) *big.Int {
	out := new(big.Int).Mul(x, x)
	out.Add(out, c)
	out.Mod(out, n)
	return out
}

func fermatDifferenceFactor(n *big.Int, maxIters int) *big.Int {
	if n == nil || n.Sign() <= 0 || n.Bit(0) == 0 {
		return nil
	}
	if n.Cmp(big.NewInt(3)) <= 0 {
		return nil
	}

	a := new(big.Int).Sqrt(n)
	a2 := new(big.Int).Mul(a, a)
	if a2.Cmp(n) < 0 {
		a.Add(a, big.NewInt(1))
		a2.Mul(a, a)
	}
	b2 := new(big.Int)
	b := new(big.Int)
	for i := 0; i < maxIters; i++ {
		b2.Sub(a2, n)
		if b2.Sign() >= 0 {
			b.Sqrt(b2)
			if new(big.Int).Mul(b, b).Cmp(b2) == 0 {
				d := new(big.Int).Sub(a, b)
				if d.Cmp(big.NewInt(1)) > 0 && d.Cmp(n) < 0 {
					return d
				}
			}
		}
		a.Add(a, big.NewInt(1))
		a2.Mul(a, a)
	}
	return nil
}

func smallPrimesUpTo(bound int64) []int {
	if bound < 2 {
		return nil
	}
	isComposite := make([]bool, bound+1)
	primes := make([]int, 0)
	for i := int64(2); i <= bound; i++ {
		if isComposite[i] {
			continue
		}
		primes = append(primes, int(i))
		if i*i <= bound {
			for j := i * i; j <= bound; j += i {
				isComposite[j] = true
			}
		}
	}
	return primes
}

func formatIntFactorization(factors []IntFactor) string {
	if len(factors) == 0 {
		return "1"
	}
	parts := make([]string, 0, len(factors))
	for _, f := range factors {
		if f.Prime == nil || f.Exp <= 0 {
			continue
		}
		if f.Exp == 1 {
			parts = append(parts, f.Prime.String())
		} else {
			parts = append(parts, fmt.Sprintf("%s^%d", f.Prime.String(), f.Exp))
		}
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, " * ")
}
