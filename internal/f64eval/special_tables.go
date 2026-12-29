package f64eval

import (
	"math"
	"math/big"
	"sync"
)

// Constants and tables of the special-function kernels. No table is typed in: each is computed on
// first use, exactly (Bernoulli numbers, factorials) or from a formula named here.
//
// The equation numbers in this package are those of the NIST Handbook of Mathematical Functions
// (2010), which are also those of the DLMF. The handbook is in "CAS New Math Sources/Advanced
// special-function universe/NIST", and chapters 7, 15 and 16 are in pdf/.

func ddNeg(a dd) dd { return dd{-a.hi, -a.lo} }

func ddDiv(a, b dd) dd {
	q := a.hi / b.hi
	r := ddAdd(a, ddNeg(ddMulD(b, q)))
	s, e := fastTwoSum(q, r.hi/b.hi)
	return dd{s, e}
}

func ddDivD(a dd, b float64) dd {
	q := a.hi / b
	p, e := twoProd(q, b)
	s, t := fastTwoSum(q, ((a.hi-p)-e+a.lo)/b)
	return dd{s, t}
}

func (a dd) value() float64 { return a.hi + a.lo }

// Double-double constants. math.Pi and math.E are untyped constants with more digits than a dd
// holds, so that each lo is exact constant arithmetic. Euler's constant has the 26 digits of
// polynomial.eulerGammaDigits; TestEulerGammaDigits computes it again from (5.11.2).
const (
	eulerGamma = 0.57721566490153286060651209
	catalan    = 0.91596559417721901505460351 // NIST Handbook 25.11.40
	piHi       = 0x1.921fb54442d18p+1
	eHi        = 0x1.5bf0a8b145769p+1
	gammaHi    = 0x1.2788cfc6fb619p-1
)

var (
	ddPi    = dd{piHi, math.Pi - piHi}
	ddE     = dd{eHi, math.E - eHi}
	ddGamma = dd{gammaHi, eulerGamma - gammaHi}
)

const (
	zetaTableMax  = 160 // zetaTables has zeta(n) for |n| <= zetaTableMax
	bernoulliMax  = 20  // B_2 ... B_(2 bernoulliMax) in float64, for the asymptotic expansions
	lambertCoeffs = 32
	eulerianMax   = 20
)

type specialTables struct {
	bernoulli  [bernoulliMax + 1]float64 // B_(2k)
	bernFact   [bernoulliMax + 1]float64 // B_(2k)/(2k)!
	zetaPos    [zetaTableMax + 1]float64 // zeta(n), n >= 2
	zetaPosM1  [zetaTableMax + 1]float64 // zeta(n) - 1, n >= 2
	zetaNeg    [zetaTableMax + 1]float64 // zeta(-n), n >= 0
	harmonic   [zetaTableMax + 1]float64
	lambert    [lambertCoeffs]float64
	eulerian   [eulerianMax + 1][]dd
	factorials [171]float64
}

var tables = sync.OnceValue(func() *specialTables {
	t := &specialTables{}
	// The Bernoulli numbers from sum_(k<=n) binom(n+1,k) B_k = 0, exactly.
	exact := make([]*big.Rat, zetaTableMax+2)
	for n := range exact {
		if n > 1 && n%2 == 1 {
			exact[n] = new(big.Rat)
			continue
		}
		sum := new(big.Rat)
		for k := 0; k < n; k++ {
			if exact[k].Sign() != 0 {
				c := new(big.Rat).SetInt(new(big.Int).Binomial(int64(n+1), int64(k)))
				sum.Add(sum, c.Mul(c, exact[k]))
			}
		}
		if n == 0 {
			exact[0] = big.NewRat(1, 1)
			continue
		}
		exact[n] = sum.Quo(sum.Neg(sum), big.NewRat(int64(n+1), 1))
	}
	fact := big.NewInt(1)
	for n := range t.factorials {
		if n > 0 {
			fact.Mul(fact, big.NewInt(int64(n)))
		}
		t.factorials[n], _ = new(big.Float).SetInt(fact).Float64()
		if n%2 == 0 && n/2 <= bernoulliMax {
			t.bernoulli[n/2], _ = exact[n].Float64()
			t.bernFact[n/2], _ = new(big.Rat).Quo(exact[n], new(big.Rat).SetInt(fact)).Float64()
		}
	}
	// zeta(0) = -1/2 and zeta(-n) = -B_(n+1)/(n+1) (25.6.3); zeta(n) = 1 + zeta(n, 2).
	t.zetaNeg[0] = -0.5
	for n := 1; n <= zetaTableMax; n++ {
		t.zetaNeg[n], _ = new(big.Rat).Quo(exact[n+1], big.NewRat(int64(-n-1), 1)).Float64()
		t.harmonic[n] = t.harmonic[n-1] + 1/float64(n)
		if n > 1 {
			t.zetaPosM1[n] = hurwitzPositive(float64(n), 2, &t.bernFact)
			t.zetaPos[n] = 1 + t.zetaPosM1[n]
		}
	}
	// The coefficients of W(-e^(-1-t^2/2)) = sum (-1)^(n-1) c_n t^n, (4.13.8).
	var c [lambertCoeffs + 1]float64
	c[0], c[1] = 1, 1
	for n := 2; n < lambertCoeffs; n++ {
		v := c[n-1]
		for k := 2; k <= n-1; k++ {
			v -= float64(k) * c[k] * c[n+1-k]
		}
		c[n] = v / float64(n+1)
	}
	for n := range t.lambert {
		t.lambert[n] = c[n]
		if n%2 == 0 {
			t.lambert[n] = -c[n]
		}
	}
	// Eulerian numbers A(m, k) = (k+1) A(m-1, k) + (m-k) A(m-1, k-1), (26.14.8).
	row := []*big.Int{big.NewInt(1)}
	for m := 1; m <= eulerianMax; m++ {
		next := make([]*big.Int, m)
		for k := range next {
			next[k] = new(big.Int)
			if k < len(row) {
				next[k].Mul(row[k], big.NewInt(int64(k+1)))
			}
			if k > 0 {
				next[k].Add(next[k], new(big.Int).Mul(row[k-1], big.NewInt(int64(m-k))))
			}
		}
		row = next
		t.eulerian[m] = make([]dd, m)
		for k, v := range row {
			f := new(big.Float).SetPrec(120).SetInt(v)
			hi, _ := f.Float64()
			lo, _ := f.Sub(f, big.NewFloat(hi)).Float64()
			t.eulerian[m][k] = dd{hi, lo}
		}
	}
	return t
})

// nearInteger is the integer that x stands for: x itself when it is one, and the integer next to x
// when they differ by the rounding of parameters of size scale, as (7/3) - (1/3) may.
func nearInteger(x, scale float64) (float64, bool) {
	n := math.Round(x)
	if math.Abs(x-n) <= 0x1p-50*math.Max(1, scale) && scale < 1e6 {
		return n, true
	}
	return x, false
}

func isInteger(x float64) bool { return x == math.Trunc(x) && !math.IsInf(x, 0) }

// nonPositiveInteger reports whether x is 0, -1, -2, ...
func nonPositiveInteger(x float64) bool { return x <= 0 && isInteger(x) }
