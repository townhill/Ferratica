package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Legendre's theorem and the Cremona-Rusin descent, used by findRationalConicPoint in
// conic_rational_pullback.go to decide existence of a rational point on a conic EXACTLY (no
// bounded search) and to construct one whenever it exists.
//
// Source: J. E. Cremona and D. Rusin, "Efficient solution of rational conics", Math. Comp. 72
// (2003), no. 243, 1417-1441.
//
// The conic y^2 = a*x^2 + b*x + c is homogenized through U = 2a*x+b, V = 2y, W (see the
// "Mapping the conic to the norm form" derivation used by rationalConicPointByLegendre below)
// into the norm form of their eq. (4): X^2 - A*Z^2 = B*Y^2 with A, B nonzero squarefree
// integers, not necessarily coprime. Their Lemma 2.1 (via the congruences of their (6)) decides
// solvability of this ternary form exactly; their Algorithm I (Section 2.3) constructs a
// nontrivial solution whenever one exists, by a Legendre/Lagrange descent that reduces |B| at
// each step via Gauss reduction of a positive-definite binary form. Both are implemented below
// with exact big.Int arithmetic throughout -- no floating point, no search bound.

// squarefreeKernelInt factors n = kernel * square^2 with kernel squarefree (sign of n carried by
// kernel) and square >= 1. Used to reduce an arbitrary nonzero integer coefficient of the conic's
// norm form to the squarefree form Cremona-Rusin's algorithm requires.
func squarefreeKernelInt(n *big.Int) (kernel, square *big.Int, err error) {
	if n == nil || n.Sign() == 0 {
		return nil, nil, fmt.Errorf("squarefreeKernelInt: n must be nonzero")
	}
	factors, ferr := polynomial.FactorIntMCA(n)
	if ferr != nil {
		return nil, nil, ferr
	}
	kernel = big.NewInt(1)
	square = big.NewInt(1)
	for _, f := range factors {
		if f.Prime == nil || f.Exp <= 0 {
			continue
		}
		if f.Exp%2 == 1 {
			kernel = new(big.Int).Mul(kernel, f.Prime)
		}
		if half := f.Exp / 2; half > 0 {
			pw := new(big.Int).Exp(f.Prime, big.NewInt(int64(half)), nil)
			square = new(big.Int).Mul(square, pw)
		}
	}
	return kernel, square, nil
}

// isSquareModSquarefree reports whether r is a square modulo the squarefree integer n (Cremona-
// Rusin's congruences (6)): since n is squarefree, this holds iff for every ODD prime p | n, r is
// 0 or a quadratic residue mod p. A square mod 1 is trivially true, and p = 2 imposes no
// condition here (Legendre's classical mod-4 refinement is not needed once the sign condition on
// A1, B1, C1 in Lemma 2.1 is checked separately -- see legendreNormFormSolvable).
func isSquareModSquarefree(r, n *big.Int) (bool, error) {
	if n == nil {
		return true, nil
	}
	nAbs := new(big.Int).Abs(n)
	if nAbs.Sign() == 0 {
		return false, fmt.Errorf("isSquareModSquarefree: modulus is zero")
	}
	if nAbs.Cmp(big.NewInt(1)) == 0 {
		return true, nil
	}
	factors, err := polynomial.FactorIntMCA(nAbs)
	if err != nil {
		return false, err
	}
	two := big.NewInt(2)
	for _, f := range factors {
		if f.Prime == nil || f.Prime.Cmp(two) == 0 {
			continue
		}
		if big.Jacobi(r, f.Prime) == -1 {
			return false, nil
		}
	}
	return true, nil
}

// legendreNormFormSolvable decides, via Cremona-Rusin's Lemma 2.1, whether
//
//	X^2 - a*Z^2 = b*Y^2
//
// has a nontrivial rational (equivalently integer) solution, for nonzero squarefree integers a,
// b that need NOT be coprime.
//
// Write g = gcd(|a|,|b|), a1 = a/g, b1 = b/g. Substituting X = g*X' turns the form into
// g*X'^2 - a1*Z^2 - b1*Y^2 = 0, i.e. the diagonal form A1*X'^2 + B1*Z^2 + C1*Y^2 = 0 with
// (A1, B1, C1) = (g, -a1, -b1); since a, b are squarefree and g = gcd(|a|,|b|), the product
// A1*B1*C1 is squarefree and A1, B1, C1 are pairwise coprime, exactly Lemma 2.1's hypothesis.
// Lemma 2.1 then gives: solvable iff (i) A1, B1, C1 are not all of one sign, i.e. NOT(a<0 AND
// b<0). A1 = g > 0 always (a, b nonzero), so "all one sign" can only mean all POSITIVE: B1 =
// -a1 > 0 and C1 = -b1 > 0, i.e. a1 < 0 and b1 < 0, i.e. (g > 0) a < 0 and b < 0 -- exactly the
// failure condition checked below; and (ii) -B1*C1 = -a1*b1 is a square mod g = A1, -C1*A1 =
// g*b1 is a square mod |a1| = |B1|, and
// -A1*B1 = g*a1 is a square mod |b1| = |C1|.
func legendreNormFormSolvable(a, b *big.Int) (bool, error) {
	if a == nil || b == nil || a.Sign() == 0 || b.Sign() == 0 {
		return false, fmt.Errorf("legendreNormFormSolvable: a and b must be nonzero")
	}
	if a.Sign() < 0 && b.Sign() < 0 {
		return false, nil
	}
	g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(a), new(big.Int).Abs(b))
	a1 := new(big.Int).Quo(a, g)
	b1 := new(big.Int).Quo(b, g)

	negA1B1 := new(big.Int).Neg(new(big.Int).Mul(a1, b1))
	ok, err := isSquareModSquarefree(negA1B1, g)
	if err != nil || !ok {
		return false, err
	}
	gb1 := new(big.Int).Mul(g, b1)
	ok, err = isSquareModSquarefree(gb1, new(big.Int).Abs(a1))
	if err != nil || !ok {
		return false, err
	}
	ga1 := new(big.Int).Mul(g, a1)
	return isSquareModSquarefree(ga1, new(big.Int).Abs(b1))
}

// roundToNearestBigInt rounds the exact rational N/D (D > 0) to the nearest integer, ties away
// from zero (Cremona-Rusin Algorithm I, step 8: "mu = nearest integer to (e1.e2)/(e1.e1)").
func roundToNearestBigInt(n, d *big.Int) *big.Int {
	q, r := new(big.Int).QuoRem(n, d, new(big.Int))
	twiceR := new(big.Int).Lsh(new(big.Int).Abs(r), 1)
	if twiceR.Cmp(d) >= 0 {
		if n.Sign() >= 0 {
			q.Add(q, big.NewInt(1))
		} else {
			q.Sub(q, big.NewInt(1))
		}
	}
	return q
}

// legendreLatticeVec is a basis vector (u, v) of Z^2 in Cremona-Rusin's step 8 lattice.
type legendreLatticeVec struct{ u, v *big.Int }

// legendreLatticeReduce runs the Lagrange-Gauss reduction of Cremona-Rusin's Algorithm I, step 8,
// on the positive-definite form ||(u,v)||^2 = (w*u+b*v)^2 + |a|*u^2, and returns the shortest
// nonzero vector of the reduced basis.
func legendreLatticeReduce(w, a, b *big.Int) (u0, v0 *big.Int) {
	absA := new(big.Int).Abs(a)
	linForm := func(e legendreLatticeVec) *big.Int {
		return new(big.Int).Add(new(big.Int).Mul(w, e.u), new(big.Int).Mul(b, e.v))
	}
	normSq := func(e legendreLatticeVec) *big.Int {
		l := linForm(e)
		return new(big.Int).Add(new(big.Int).Mul(l, l), new(big.Int).Mul(absA, new(big.Int).Mul(e.u, e.u)))
	}
	dot := func(e1, e2 legendreLatticeVec) *big.Int {
		l1, l2 := linForm(e1), linForm(e2)
		return new(big.Int).Add(new(big.Int).Mul(l1, l2), new(big.Int).Mul(absA, new(big.Int).Mul(e1.u, e2.u)))
	}
	e1 := legendreLatticeVec{big.NewInt(1), big.NewInt(0)}
	e2 := legendreLatticeVec{big.NewInt(0), big.NewInt(1)}
	for {
		if normSq(e1).Cmp(normSq(e2)) > 0 {
			e1, e2 = e2, e1
		}
		mu := roundToNearestBigInt(dot(e1, e2), normSq(e1))
		e2 = legendreLatticeVec{
			u: new(big.Int).Sub(e2.u, new(big.Int).Mul(mu, e1.u)),
			v: new(big.Int).Sub(e2.v, new(big.Int).Mul(mu, e1.v)),
		}
		if normSq(e2).Cmp(normSq(e1)) >= 0 {
			break
		}
	}
	if normSq(e1).Cmp(normSq(e2)) <= 0 {
		return e1.u, e1.v
	}
	return e2.u, e2.v
}

// legendreFindW implements Cremona-Rusin Algorithm I, step 7: finds w with w^2 = a (mod |b|),
// |w| <= |b|/2, for squarefree b. Combines a square root of a modulo each prime factor of |b| by
// CRT (the factors are pairwise coprime since b is squarefree), then centers the result. Returns
// ok = false (no error) when a is not a square mod some prime factor of b -- i.e. the norm form is
// in fact not solvable along this branch, which is a legitimate outcome, not a failure.
func legendreFindW(a, b *big.Int) (w *big.Int, ok bool, err error) {
	absB := new(big.Int).Abs(b)
	factors, ferr := polynomial.FactorIntMCA(absB)
	if ferr != nil {
		return nil, false, ferr
	}
	two := big.NewInt(2)
	residues := make([]*big.Int, 0, len(factors))
	moduli := make([]*big.Int, 0, len(factors))
	for _, f := range factors {
		if f.Prime == nil {
			continue
		}
		p := f.Prime
		if p.Cmp(two) == 0 {
			residues = append(residues, new(big.Int).Mod(a, two))
			moduli = append(moduli, new(big.Int).Set(two))
			continue
		}
		aModP := new(big.Int).Mod(a, p)
		root := new(big.Int).ModSqrt(aModP, p)
		if root == nil {
			return nil, false, nil
		}
		residues = append(residues, root)
		moduli = append(moduli, new(big.Int).Set(p))
	}
	if len(residues) == 0 {
		return big.NewInt(0), true, nil
	}
	r, m := residues[0], moduli[0]
	for i := 1; i < len(residues); i++ {
		ri, mi := residues[i], moduli[i]
		// Solve x = r (mod m), x = ri (mod mi); m, mi coprime (distinct primes / one factor of 2).
		mInvModMi := new(big.Int).ModInverse(new(big.Int).Mod(m, mi), mi)
		if mInvModMi == nil {
			return nil, false, fmt.Errorf("legendreFindW: CRT moduli not coprime (m=%v, mi=%v)", m, mi)
		}
		k := new(big.Int).Mod(new(big.Int).Mul(new(big.Int).Sub(ri, r), mInvModMi), mi)
		r = new(big.Int).Add(r, new(big.Int).Mul(m, k))
		m = new(big.Int).Mul(m, mi)
		r = new(big.Int).Mod(r, m)
	}
	// Center into (-|b|/2, |b|/2].
	if new(big.Int).Lsh(r, 1).Cmp(absB) > 0 {
		r = new(big.Int).Sub(r, absB)
	}
	return r, true, nil
}

// legendreDescentCore is the recursive body of Cremona-Rusin Algorithm I (Section 2.3), solving
// X^2 - a*Z^2 = b*Y^2 for nonzero squarefree integers a, b. It does not reduce or verify its
// result -- that happens once, in solveLegendreNormForm, after the top-level call returns.
func legendreDescentCore(a, b *big.Int) (x, y, z *big.Int, ok bool, err error) {
	if a == nil || b == nil || a.Sign() == 0 || b.Sign() == 0 {
		return nil, nil, nil, false, fmt.Errorf("legendreDescentCore: a and b must be nonzero (a=%v, b=%v)", a, b)
	}
	absA, absB := new(big.Int).Abs(a), new(big.Int).Abs(b)

	// Step 1: |a| > |b| -- solve with a, b swapped, then swap y and z in the result.
	if absA.Cmp(absB) > 0 {
		x1, y1, z1, ok1, err1 := legendreDescentCore(b, a)
		if err1 != nil || !ok1 {
			return nil, nil, nil, ok1, err1
		}
		return x1, z1, y1, true, nil
	}

	one, negOne := big.NewInt(1), big.NewInt(-1)
	// Step 2: b = 1.
	if b.Cmp(one) == 0 {
		return big.NewInt(1), big.NewInt(1), big.NewInt(0), true, nil
	}
	// Step 3: a = 1.
	if a.Cmp(one) == 0 {
		return big.NewInt(1), big.NewInt(0), big.NewInt(1), true, nil
	}
	// Step 4: b = -1 (only reachable with a = -1, by steps 1-3 and |a| <= |b| = 1) -- no solution.
	if b.Cmp(negOne) == 0 {
		return nil, nil, nil, false, nil
	}
	// Step 5: b = -a.
	if b.Cmp(new(big.Int).Neg(a)) == 0 {
		return big.NewInt(0), big.NewInt(1), big.NewInt(1), true, nil
	}
	// Step 6: b = a -- recurse on X^2 + Z^2 = a*Y^2, i.e. (a, b) = (-1, a).
	if b.Cmp(a) == 0 {
		x1, y1, z1, ok1, err1 := legendreDescentCore(negOne, a)
		if err1 != nil || !ok1 {
			return nil, nil, nil, ok1, err1
		}
		return new(big.Int).Mul(a, y1), x1, z1, true, nil
	}

	// Step 7: w with w^2 = a (mod |b|), |w| <= |b|/2.
	w, wok, werr := legendreFindW(a, b)
	if werr != nil {
		return nil, nil, nil, false, werr
	}
	if !wok {
		return nil, nil, nil, false, nil
	}

	// Step 8: Gauss/Lagrange lattice reduction to find (u0, v0), then (x0, z0) = (u0*w+b*v0, u0).
	u0, v0 := legendreLatticeReduce(w, a, b)
	x0 := new(big.Int).Add(new(big.Int).Mul(u0, w), new(big.Int).Mul(b, v0))
	z0 := new(big.Int).Set(u0)

	// Step 9: t = (x0^2 - a*z0^2) / b, exactly (x0^2 - a*z0^2 = u0^2*(w^2-a) = 0 mod b by
	// construction of w); split t = t1*t2^2 with t1 squarefree.
	x0Sq := new(big.Int).Mul(x0, x0)
	aZ0Sq := new(big.Int).Mul(a, new(big.Int).Mul(z0, z0))
	tNum := new(big.Int).Sub(x0Sq, aZ0Sq)
	tQ, tR := new(big.Int).QuoRem(tNum, b, new(big.Int))
	if tR.Sign() != 0 {
		return nil, nil, nil, false, fmt.Errorf("legendreDescentCore: x0^2-a*z0^2 not divisible by b (internal error, a=%v b=%v)", a, b)
	}
	if tQ.Sign() == 0 {
		return nil, nil, nil, false, fmt.Errorf("legendreDescentCore: degenerate t=0 (internal error, a=%v b=%v)", a, b)
	}
	t1, t2, kerr := squarefreeKernelInt(tQ)
	if kerr != nil {
		return nil, nil, nil, false, kerr
	}

	// Step 10: recurse on (a, t1); |t1| <= |t| < |b| guarantees termination. Step 7's congruence
	// is necessary but not sufficient for solvability of (a, b) (the other two Legendre
	// congruences are not tested here), so the reduced subproblem (a, t1) can legitimately turn
	// out unsolvable even though w was found -- that is simply "(a, b) has no solution", not an
	// internal error, so it is propagated exactly like the other recursive calls above.
	x1, y1, z1, ok1, err1 := legendreDescentCore(a, t1)
	if err1 != nil || !ok1 {
		return nil, nil, nil, ok1, err1
	}
	x = new(big.Int).Add(new(big.Int).Mul(x0, x1), new(big.Int).Mul(a, new(big.Int).Mul(z0, z1)))
	y = new(big.Int).Mul(new(big.Int).Mul(t1, t2), y1)
	z = new(big.Int).Add(new(big.Int).Mul(z0, x1), new(big.Int).Mul(x0, z1))
	return x, y, z, true, nil
}

// solveLegendreNormForm solves X^2 - a*Z^2 = b*Y^2 for nonzero squarefree integers a, b (not
// necessarily coprime) via Cremona-Rusin Algorithm I (Section 2.3), and, at the top level only,
// reduces the result by gcd(|x|,|y|,|z|) and verifies it exactly. A failed verification, or the
// descent finding no solution after the top-level call, is reported as an error: it means the
// input violated the algorithm's preconditions (a, b not squarefree, or not actually solvable),
// never a silently wrong point.
func solveLegendreNormForm(a, b *big.Int) (x, y, z *big.Int, ok bool, err error) {
	x, y, z, ok, err = legendreDescentCore(a, b)
	if err != nil {
		return nil, nil, nil, false, err
	}
	if !ok {
		return nil, nil, nil, false, nil
	}
	g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(x), new(big.Int).Abs(y))
	g.GCD(nil, nil, g, new(big.Int).Abs(z))
	if g.Sign() != 0 {
		x = new(big.Int).Quo(x, g)
		y = new(big.Int).Quo(y, g)
		z = new(big.Int).Quo(z, g)
	}
	if x.Sign() == 0 && y.Sign() == 0 && z.Sign() == 0 {
		return nil, nil, nil, false, fmt.Errorf("solveLegendreNormForm: descent produced only the trivial solution (a=%v, b=%v)", a, b)
	}
	lhs := new(big.Int).Sub(new(big.Int).Mul(x, x), new(big.Int).Mul(a, new(big.Int).Mul(z, z)))
	rhs := new(big.Int).Mul(b, new(big.Int).Mul(y, y))
	if lhs.Cmp(rhs) != 0 {
		return nil, nil, nil, false, fmt.Errorf("solveLegendreNormForm: internal verification failed for a=%v b=%v: got (x,y,z)=(%v,%v,%v)", a, b, x, y, z)
	}
	return x, y, z, true, nil
}

// rationalConicPointByLegendre finds a rational point on y^2 = a*x^2 + b*x + c, for a not zero,
// disc = b^2-4ac not a rational square, c not a rational square and a not a rational square (the
// caller, findRationalConicPoint, tries those cheaper shortcuts first -- this is the fallback
// general case).
//
// Homogenizing by U = 2a*x+b, V = 2y, W gives U^2 - a*V^2 = disc*W^2 (from
// (2ax+b)^2 - 4a*y^2 = b^2-4ac = disc, i.e. U^2 - 4a*(ax^2+bx+c) - ... expand directly: U^2 =
// 4a^2x^2+4abx+b^2 = 4a*(ax^2+bx+c) + b^2-4ac = 4a*y^2 + disc, so U^2 - 4a*y^2 = disc, i.e. with
// V=2y: U^2 - a*V^2 = disc). Writing a = p/q in lowest terms, p*q = A*kA^2 with A squarefree
// gives a*V^2 = A*(kA*V/q)^2; writing disc = p'/q' likewise gives p'*q' = B*kB^2 and
// disc*W^2 = B*(kB*W/q')^2. Solving X^2 - A*Z^2 = B*Y^2 (Cremona-Rusin's norm form, their eq.
// (4)) and setting U = X, V = q*Z/kA, W = q'*Y/kB recovers a point of the homogeneous conic, and
// since a is not a rational square here W is guaranteed nonzero (Cremona-Rusin Section 2.1),
// giving the affine point x0 = (U/W-b)/(2a), y0 = V/(2W).
func rationalConicPointByLegendre(a, b, c *big.Rat) (x0, y0 *big.Rat, status conicPointStatus) {
	if a == nil || a.Sign() == 0 {
		return nil, nil, conicPointUndecided
	}
	p, q := a.Num(), a.Denom()
	A, kA, err := squarefreeKernelInt(new(big.Int).Mul(p, q))
	if err != nil {
		return nil, nil, conicPointUndecided
	}

	disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)))
	if disc.Sign() == 0 {
		// A square discriminant (0 included) is caught by findRationalConicPoint's earlier
		// shortcut; reaching here with disc = 0 would be a caller-contract violation.
		return nil, nil, conicPointUndecided
	}
	pPrime, qPrime := disc.Num(), disc.Denom()
	B, kB, err := squarefreeKernelInt(new(big.Int).Mul(pPrime, qPrime))
	if err != nil {
		return nil, nil, conicPointUndecided
	}

	solvable, err := legendreNormFormSolvable(A, B)
	if err != nil {
		return nil, nil, conicPointUndecided
	}
	if !solvable {
		return nil, nil, conicPointNone
	}

	X, Y, Z, ok, err := solveLegendreNormForm(A, B)
	if err != nil || !ok {
		// Legendre proved solvable, so a descent failure here is an internal inconsistency,
		// never a proof of "no point" -- report undecided.
		return nil, nil, conicPointUndecided
	}

	U := new(big.Rat).SetInt(X)
	V := new(big.Rat).SetFrac(new(big.Int).Mul(q, Z), kA)
	W := new(big.Rat).SetFrac(new(big.Int).Mul(qPrime, Y), kB)
	if W.Sign() == 0 {
		return nil, nil, conicPointUndecided
	}

	two := big.NewRat(2, 1)
	x := new(big.Rat).Quo(new(big.Rat).Sub(new(big.Rat).Quo(U, W), b), new(big.Rat).Mul(two, a))
	y := new(big.Rat).Quo(V, new(big.Rat).Mul(two, W))

	qx := new(big.Rat).Add(new(big.Rat).Add(new(big.Rat).Mul(a, new(big.Rat).Mul(x, x)), new(big.Rat).Mul(b, x)), c)
	if qx.Cmp(new(big.Rat).Mul(y, y)) != 0 {
		return nil, nil, conicPointUndecided
	}
	return x, y, conicPointFound
}
