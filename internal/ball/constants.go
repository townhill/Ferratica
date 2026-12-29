package ball

import (
	"math"
	"math/big"
	"sync"
)

// constant is a number computed once at the highest precision asked for.
type constant struct {
	mu      sync.Mutex
	prec    uint
	value   Real
	compute func(prec uint) Real
}

func (k *constant) at(c Ctx) Real {
	k.mu.Lock()
	defer k.mu.Unlock()
	if k.prec < c.Prec {
		prec := c.Prec + c.Prec/4 + 64
		k.value, k.prec = k.compute(prec), prec
	}
	return c.round(k.value)
}

var (
	piConstant      = constant{compute: computePi}
	log2Constant    = constant{compute: computeLog2}
	gammaConstant   = constant{compute: computeEulerGamma}
	catalanConstant = constant{compute: computeCatalan}
)

func (c Ctx) pi() Real   { return piConstant.at(c) }
func (c Ctx) log2() Real { return log2Constant.at(c) }

// Pi is the number pi.
func (c Ctx) Pi() Real { return c.pi() }

// E is the base of the natural logarithm.
func (c Ctx) E() Real { return c.exp(Int(1)) }

// EulerGamma is Euler's constant, -psi(1) (NIST 5.4.12).
func (c Ctx) EulerGamma() Real { return gammaConstant.at(c) }

// Catalan is Catalan's constant, sum_k (-1)^k/(2k+1)^2 (NIST 25.11.40).
func (c Ctx) Catalan() Real { return catalanConstant.at(c) }

// computeCatalan is pi/8*log(2+sqrt 3) + 3/8*sum_k 1/((2k+1)^2*binomial(2k,k)), the sum in fixed point. binomial(2k+2,k+1) is
// binomial(2k,k)*2*(2k+1)/(k+1), so each term is at most half the one before, and the terms left out sum to less than the
// last one taken.
func computeCatalan(prec uint) Real {
	bits := prec + 32
	c := Ctx{Prec: bits + 8}
	sum, units := new(big.Int), int64(0)
	central := new(big.Int).Lsh(big.NewInt(1), bits) // 2^bits/binomial(2k,k), short by less than 2 units
	for k := int64(0); central.Sign() != 0; k++ {
		sum.Add(sum, new(big.Int).Quo(central, big.NewInt((2*k+1)*(2*k+1))))
		units += 3
		central.Mul(central, big.NewInt(k+1)).Quo(central, big.NewInt(2*(2*k+1)))
	}
	units += 4 // the terms after the last one
	v := c.finish(new(big.Float).SetPrec(bits+8).SetInt(sum), Mag{}).widen(magFloat(float64(units)))
	rest := c.mul(c.pi(), c.log(c.add(Int(2), c.sqrt(Int(3)))))
	return shift(c.add(shift(c.mulInt(v, 3), -int(bits)), rest), -3)
}

// computePi sums the series of the Chudnovsky brothers by binary splitting. The terms alternate and fall by
// more than 2^47 each, so the first one left out bounds the error.
func computePi(prec uint) Real {
	c := Ctx{Prec: prec + 32}
	n := int64(prec/47) + 2
	_, q, t := chudnovsky(0, n)
	c3 := c.mul(Int(426880), c.sqrt(Int(10005)))
	v := c.div(c.mul(BigInt(q), c3), BigInt(t))
	return v.widen(pow2(int(-47*n) + 8))
}

// chudnovsky is P, Q, T over the terms a <= k < b.
func chudnovsky(a, b int64) (p, q, t *big.Int) {
	if b-a == 1 {
		p, q = big.NewInt(1), big.NewInt(1)
		if a > 0 {
			p.Mul(big.NewInt(6*a-5), big.NewInt(2*a-1))
			p.Mul(p, big.NewInt(6*a-1))
			q.Mul(big.NewInt(a*a), big.NewInt(a))
			q.Mul(q, big.NewInt(10939058860032000))
		}
		t = new(big.Int).Mul(big.NewInt(545140134), big.NewInt(a))
		t.Mul(t.Add(t, big.NewInt(13591409)), p)
		if a%2 == 1 {
			t.Neg(t)
		}
		return p, q, t
	}
	m := (a + b) / 2
	p1, q1, t1 := chudnovsky(a, m)
	p2, q2, t2 := chudnovsky(m, b)
	t = new(big.Int).Add(t1.Mul(t1, q2), t2.Mul(t2, p1))
	return p1.Mul(p1, p2), q1.Mul(q1, q2), t
}

// computeLog2 is log 2 = 18 artanh(1/26) - 2 artanh(1/4801) + 8 artanh(1/8749), in fixed point.
func computeLog2(prec uint) Real {
	bits := prec + 32
	sum, units := new(big.Int), int64(0)
	for _, t := range []struct{ weight, x int64 }{{18, 26}, {-2, 4801}, {8, 8749}} {
		square := big.NewInt(t.x * t.x)
		power := new(big.Int).Lsh(big.NewInt(1), bits)
		power.Quo(power, big.NewInt(t.x))
		part := new(big.Int)
		for k := int64(1); power.Sign() != 0; k += 2 {
			part.Add(part, new(big.Int).Quo(power, big.NewInt(k)))
			power.Quo(power, square)
			units += 2 * 18 // each quotient is short by less than one unit
		}
		units += 2 * 18 // the terms after the last one
		sum.Add(sum, part.Mul(part, big.NewInt(t.weight)))
	}
	v := Ctx{Prec: bits + 8}.finish(new(big.Float).SetPrec(bits+8).SetInt(sum), Mag{})
	return shift(v.widen(magFloat(float64(units))), -int(bits))
}

// computeEulerGamma takes gamma from the series of K_0 at 2n (NIST 10.31.2):
//
//	gamma = (sum_k H_k*(n^k/k!)^2 - K_0(2n))/I_0(2n) - log n,  I_0(2n) = sum_k (n^k/k!)^2  (10.25.2),
//
// and leaves out K_0(2n) = int_0^inf exp(-2n*cosh t) dt < exp(-2n) (10.32.9, with cosh t >= 1 + t^2/2). As I_0(2n) grows
// like exp(2n), that is an error of about exp(-4n).
func computeEulerGamma(prec uint) Real {
	n := int64(float64(prec)*math.Ln2/4) + 8
	c := Ctx{Prec: prec + 64}
	square := n * n
	term, harmonic := Int(1), Int(0) // (n^k/k!)^2 and H_k
	first, bessel := Int(0), Int(1)
	for k := int64(1); ; k++ {
		term = c.divInt(c.mulInt(term, square), k*k)
		harmonic = c.add(harmonic, c.divInt(Int(1), k))
		first, bessel = c.add(first, c.mul(term, harmonic)), c.add(bessel, term)
		if k > 2*n && term.upper().log2() < -float64(c.Prec) {
			// later terms fall by more than 4 each, and those with H_k <= k by more than 3
			first, bessel = first.widen(term.upper().mul(magFloat(float64(k)))), bessel.widen(term.upper())
			break
		}
	}
	first = first.widen(magExp(-2 * float64(n)))
	return c.sub(c.div(first, bessel), c.log(Int(n)))
}

// ---- Bernoulli numbers ----

var (
	bernoulliMu    sync.Mutex
	bernoulliTable []*big.Rat // bernoulliTable[k] = B_(2k)
)

// bernoulliRat is B_(2k), k >= 0, from the tangent numbers T_k (NIST 24.15.4):
// B_(2k) = (-1)^(k-1)*2k*T_k/(4^k*(4^k-1)).
func bernoulliRat(k int) *big.Rat {
	bernoulliMu.Lock()
	defer bernoulliMu.Unlock()
	if k >= len(bernoulliTable) {
		n := max(2*len(bernoulliTable), k+1, 64)
		t := make([]*big.Int, n+1)
		t[1] = big.NewInt(1)
		for j := 2; j <= n; j++ {
			t[j] = new(big.Int).Mul(t[j-1], big.NewInt(int64(j-1)))
		}
		var u, w big.Int
		for i := 2; i <= n; i++ {
			for j := i; j <= n; j++ {
				u.Mul(t[j-1], w.SetInt64(int64(j-i)))
				t[j].Mul(t[j], w.SetInt64(int64(j-i+2)))
				t[j].Add(t[j], &u)
			}
		}
		table := make([]*big.Rat, n+1)
		table[0] = big.NewRat(1, 1)
		for j := 1; j <= n; j++ {
			num := new(big.Int).Mul(t[j], big.NewInt(int64(2*j)))
			if j%2 == 0 {
				num.Neg(num)
			}
			den := new(big.Int).Lsh(big.NewInt(1), uint(2*j))
			den.Mul(den, new(big.Int).Sub(den, big.NewInt(1)))
			table[j] = new(big.Rat).SetFrac(num, den)
		}
		bernoulliTable = table
	}
	return bernoulliTable[k]
}

// bernoulliRow gives |B_(2k)|/(2k)! one after another, k = 1, 2, .... Rows of one precision share what they computed.
//
// Up to a limit it takes the exact number. Beyond, |B_(2k)|/(2k)! = 2*zeta(2k)/(2 pi)^(2k) (NIST 25.6.2).
type bernoulliRow struct {
	c      Ctx
	k      int
	values *bernoulliValues
}

type bernoulliValues struct {
	mu         sync.Mutex
	list       []Real // |B_(2k)|/(2k)! at k-1
	factorial  Real   // (2k)!
	scale      Real   // 2/(2 pi)^(2k)
	step       Real   // 1/(2 pi)^2
	exactLimit int
	precision  uint
}

var (
	bernoulliRowsMu sync.Mutex
	bernoulliRows   []*bernoulliValues // the rows used last, at most 16
)

func (c Ctx) newBernoulliRow() *bernoulliRow {
	twoPi := shift(c.pi(), 1)
	bernoulliRowsMu.Lock()
	defer bernoulliRowsMu.Unlock()
	for i, v := range bernoulliRows {
		if v.precision == c.Prec {
			bernoulliRows = append(append(bernoulliRows[:i:i], bernoulliRows[i+1:]...), v)
			return &bernoulliRow{c: c, values: v}
		}
	}
	limit := min(max(300, int(c.Prec)/4), 1500)
	v := &bernoulliValues{factorial: Int(1), scale: Int(2), step: c.inv(c.mul(twoPi, twoPi)), exactLimit: limit, precision: c.Prec}
	bernoulliRows = append(bernoulliRows, v)
	if len(bernoulliRows) > 16 {
		bernoulliRows = bernoulliRows[1:]
	}
	return &bernoulliRow{c: c, values: v}
}

// next is (-1)^(k-1)*B_(2k)/(2k)! > 0 for the next k.
func (r *bernoulliRow) next() Real {
	r.k++
	v := r.values
	v.mu.Lock()
	defer v.mu.Unlock()
	c := r.c
	for len(v.list) < r.k {
		k := len(v.list) + 1
		c.tick(8)
		v.scale = c.mul(v.scale, v.step)
		if k <= v.exactLimit {
			v.factorial = c.mulInt(v.factorial, int64(2*k)*int64(2*k-1))
			v.list = append(v.list, c.div(c.Rat(bernoulliRat(k)).abs(), v.factorial))
		} else {
			v.list = append(v.list, c.mul(v.scale, c.zetaSum(2*k)))
		}
	}
	return v.list[r.k-1]
}

// zetaSum is zeta(s) for a large integer s, by its series.
func (c Ctx) zetaSum(s int) Real {
	sum := Int(1)
	for j := 2; ; j++ {
		c.tick(4)
		if float64(s-1)*math.Log2(float64(j)) > float64(c.Prec)+4 {
			// sum_{i >= j} i^(-s) <= j^(-s) + j^(1-s)/(s-1) <= 2*j^(1-s)
			return sum.widen(magExp(-float64(s-1) * math.Log(float64(j))).mul(pow2(1)))
		}
		sum = c.add(sum, c.inv(c.powInt(Int(int64(j)), uint64(s))))
	}
}
