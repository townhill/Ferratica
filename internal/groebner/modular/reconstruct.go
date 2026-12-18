package modular

import (
	"context"
	"math/big"
	"sync"
)

// reconstruct settles every open coefficient of the class by rational reconstruction modulo M and
// reports whether all of them now are. It stops at the first coefficient that does not
// reconstruct, and tries that one first next time (the cheap-failure trick): until M is large
// enough, almost every attempt then costs one coefficient.
func (c *class) reconstruct(ctx context.Context) (bool, error) {
	if c.openCount() == 0 {
		return true, nil
	}
	if c.tried {
		return false, nil // nothing changed since the last failed attempt
	}
	c.tried = true
	n := farey(&c.m)
	if pr := c.probe; pr.elem >= 0 && pr.elem < len(c.elems) {
		e := &c.elems[pr.elem]
		if pr.term < len(e.rats) && e.rats[pr.term] == nil {
			sc := new(scratch)
			q, _ := reconstructCoeff(&e.vals[pr.term], &c.m, n, e.denominator(sc), sc)
			if q == nil {
				return false, nil
			}
			e.rats[pr.term] = q
			e.open--
			e.den = nil
		}
	}
	var mu sync.Mutex
	done := c.par.forEach(len(c.elems), c.termCount(), func(i int, sc *scratch) bool {
		if ctx.Err() != nil {
			return false
		}
		j := c.elems[i].settle(&c.m, n, sc)
		if j < 0 {
			return true
		}
		mu.Lock()
		c.probe = termRef{i, j}
		mu.Unlock()
		return false
	})
	if err := ctx.Err(); err != nil {
		return false, err
	}
	return done, nil
}

func (c *class) openCount() int {
	n := 0
	for i := range c.elems {
		n += c.elems[i].open
	}
	return n
}

// farey returns N = floor(sqrt((M−1)/2)), the largest bound with 2N² < M: two fractions r/t and
// r'/t' with |r|, |r'|, t, t' <= N that are congruent modulo M have |rt' − r't| <= 2N² < M, so they
// are equal (the argument of MCA Thm 5.26 (iv); Arnold p.415 states the bound as sqrt(M/2)).
func farey(m *big.Int) *big.Int {
	n := new(big.Int).Sub(m, big.NewInt(1))
	n.Rsh(n, 1)
	return n.Sqrt(n)
}

// settle reconstructs the open coefficients of the element in order and returns the index of the
// first failure, or -1.
func (e *elemAcc) settle(m, n *big.Int, sc *scratch) int {
	if e.open == 0 {
		return -1
	}
	d := e.denominator(sc)
	defer func() { e.den = d }()
	for j := range e.rats {
		if e.rats[j] != nil {
			continue
		}
		q, viaD := reconstructCoeff(&e.vals[j], m, n, d, sc)
		if q == nil {
			return j
		}
		e.rats[j] = q
		e.open--
		if den := q.Denom(); !viaD && !isOne(den) && den.Cmp(d) != 0 {
			d = lcm(d, den, sc) // a denominator found by Thm 5.26 joins the common one
		}
	}
	return -1
}

// denominator returns the lcm of the settled denominators, computing it if it is not cached. The
// caller must not modify the result.
func (e *elemAcc) denominator(sc *scratch) *big.Int {
	if e.den == nil {
		e.den = e.commonDen(sc)
	}
	return e.den
}

// commonDen returns the lcm of the denominators of the settled coefficients. Every one of them is
// coprime to M (see reopen), so the lcm is too.
func (e *elemAcc) commonDen(sc *scratch) *big.Int {
	d := big.NewInt(1)
	for _, q := range e.rats {
		if q == nil {
			continue
		}
		if den := q.Denom(); !isOne(den) && den.Cmp(d) != 0 {
			d = lcm(d, den, sc)
		}
	}
	return d
}

func isOne(x *big.Int) bool {
	b := x.Bits()
	return x.Sign() > 0 && len(b) == 1 && b[0] == 1
}

func lcm(a, b *big.Int, sc *scratch) *big.Int {
	g := sc.z.GCD(nil, nil, a, b)
	out := new(big.Int).Quo(a, g)
	return out.Mul(out, b)
}

// reconstructCoeff returns the rational number that x stands for modulo m, or nil, and whether it
// was found through d (its denominator then divides d).
//
// First the element's common denominator d is tried (an addition to MCA Thm 5.26, as in most
// modular Gröbner implementations): if y = x·d mod m, taken in (−m/2, m/2], has |y| <= N, the
// answer is y/d. Its denominator divides d, which is coprime to m, so y/d ≡ x (mod m). When the
// coefficients of an element share their denominator, which is the common case, this replaces the
// Euclidean algorithm by one multiplication, and it needs only |numerator| <= N rather than both
// parts. When it does not apply, Thm 5.26 is used as stated.
//
// When can the shortcut be wrong? Let a/b be the true value and a·d/b = R/S in lowest terms. An
// accepted y has y·S ≡ R (mod m) and |y·S − R| <= N·S + |R|, so if N·S + |R| < m then y·S = R,
// hence S = 1 and y = R: the right answer. A wrong answer therefore needs |R| >= m − N·S, where y
// behaves like a random residue and passes with probability about 2N/m ≈ 1/N, far below the ≈ 0.6
// of Thm 5.26 itself on a random residue (≈ 1.2N² box fractions against m residues). Running
// Thm 5.26 on y as well, to allow S > 1, loses this: when |R| is just above N and S is small, the
// true fraction R/S is just outside the box, and Thm 5.26 then usually returns a wrong one inside
// it. On bases whose elements mix denominators that made most candidates fail their pTest
// (TestReconstructShortcutStructured keeps it out).
func reconstructCoeff(x, m, n, d *big.Int, sc *scratch) (*big.Rat, bool) {
	if n.Sign() == 0 {
		return nil, false // M < 3: no denominator t >= 1 fits the box
	}
	y, one := x, isOne(d)
	if !one {
		y = sc.y.Mul(x, d)
		y.Mod(y, m)
	}
	if y.Cmp(n) > 0 {
		y = sc.z.Sub(m, y)
		if y.Cmp(n) > 0 {
			return ratRecon(x, m, n, sc), false
		}
		y.Neg(y)
	}
	if one {
		return new(big.Rat).SetInt(y), true
	}
	return new(big.Rat).SetFrac(y, d), true
}

// ratRecon is rational number reconstruction, MCA §5.10, Theorem 5.26, with k = N+1: run the
// Extended Euclidean Algorithm on (m, x) to the first row j with r_j <= N; then r_j/t_j (sign
// moved to the numerator) is the answer iff |t_j| <= N and gcd(r_j, t_j) = 1. Thm 5.26 (i) gives
// r_j ≡ t_j·x (mod m); gcd(r_j, t_j) = 1 makes t_j invertible modulo m, because any common factor
// of t_j and m divides r_j = s_j·m + t_j·x. Completeness for the box |r|, t <= N with 2N² < m:
// a solution r/t has |x/m − s/t| < 1/(2t²) for the integer s = (t·x − r)/m, so by Legendre's
// theorem it is a row i of the algorithm with r_i <= N; |t_j| <= |t_i| for j <= i, so row j is in
// the box too, and by uniqueness (see farey) it is the same fraction.
func ratRecon(x, m, n *big.Int, sc *scratch) *big.Rat {
	r0, r1 := sc.r[0].Set(m), sc.r[1].Set(x)
	t0, t1 := sc.r[2].SetInt64(0), sc.r[3].SetInt64(1)
	q, rem := &sc.q, &sc.rem
	for r1.Cmp(n) > 0 {
		q.QuoRem(r0, r1, rem)
		r0, r1, rem = r1, rem, r0 // rem's old storage (r0) becomes the next scratch
		rem.Mul(q, t1)
		rem.Sub(t0, rem)
		t0, t1, rem = t1, rem, t0
	}
	if t1.CmpAbs(n) > 0 || t1.Sign() == 0 {
		return nil
	}
	out := new(big.Rat).SetFrac(r1, t1)
	if out.Denom().CmpAbs(t1) != 0 { // gcd(r_j, t_j) != 1
		return nil
	}
	return out
}
