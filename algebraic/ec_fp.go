// algebraic/ec_fp.go
//
// Elliptic-curve arithmetic over F_p (J(F_p) kernel stage (b1)). For a genus-1 curve the
// Jacobian IS an elliptic curve, so the divisor-class group law and order computation the
// Schultz §4.2 certificate needs reduce to the chord-tangent law on a Weierstrass model
// Y^2 = X^3 + aX + b over F_p. This file is the self-contained, exact group-law engine;
// stage (b2) maps a reduced superelliptic divisor class to an ecPointFp and uses
// ecPointOrderFp here.
//
// All arithmetic is exact in F_p (int64; good reduction primes are small, so products stay
// well within int64). No floats.
package algebraic

// ecPointFp is an affine point (X, Y) on Y^2 = X^3 + aX + b over F_p, or the point at
// infinity (the group identity).
type ecPointFp struct {
	x, y int64
	inf  bool
}

func ecInfinityFp() ecPointFp { return ecPointFp{inf: true} }

func (P ecPointFp) isInf() bool { return P.inf }

func ecEqualFp(P, Q ecPointFp) bool {
	if P.inf || Q.inf {
		return P.inf == Q.inf
	}
	return P.x == Q.x && P.y == Q.y
}

// modFp normalizes v into [0, p).
func modFp(v, p int64) int64 {
	v %= p
	if v < 0 {
		v += p
	}
	return v
}

// ecIsOnCurveFp reports whether P lies on Y^2 = X^3 + aX + b over F_p.
func ecIsOnCurveFp(P ecPointFp, a, b, p int64) bool {
	if P.inf {
		return true
	}
	lhs := modFp(P.y*P.y, p)
	rhs := modFp(modFp(modFp(P.x*P.x, p)*P.x, p)+modFp(a*P.x, p)+b, p)
	return lhs == rhs
}

// ecNegFp returns -P = (x, -y).
func ecNegFp(P ecPointFp, p int64) ecPointFp {
	if P.inf {
		return P
	}
	return ecPointFp{x: P.x, y: modFp(-P.y, p)}
}

// ecAddFp returns P + Q on Y^2 = X^3 + aX + b over F_p (full chord-tangent law).
func ecAddFp(P, Q ecPointFp, a, p int64) ecPointFp {
	if P.inf {
		return Q
	}
	if Q.inf {
		return P
	}
	if P.x == Q.x {
		// P == -Q  -> identity; else P == Q -> doubling.
		if modFp(P.y+Q.y, p) == 0 {
			return ecInfinityFp()
		}
		// Doubling: λ = (3x^2 + a) / (2y).
		num := modFp(3*modFp(P.x*P.x, p)+a, p)
		den := modFp(2*P.y, p)
		denInv, ok := modInverseFp(den, p)
		if !ok {
			return ecInfinityFp() // 2y = 0: P is 2-torsion, P + P = O
		}
		lam := modFp(num*denInv, p)
		x3 := modFp(modFp(lam*lam, p)-2*P.x, p)
		y3 := modFp(modFp(lam*modFp(P.x-x3, p), p)-P.y, p)
		return ecPointFp{x: x3, y: y3}
	}
	// Distinct x: λ = (Qy - Py) / (Qx - Px).
	num := modFp(Q.y-P.y, p)
	den := modFp(Q.x-P.x, p)
	denInv, ok := modInverseFp(den, p)
	if !ok {
		return ecInfinityFp()
	}
	lam := modFp(num*denInv, p)
	x3 := modFp(modFp(lam*lam, p)-P.x-Q.x, p)
	y3 := modFp(modFp(lam*modFp(P.x-x3, p), p)-P.y, p)
	return ecPointFp{x: x3, y: y3}
}

// ecScalarMulFp returns n·P for n >= 0 (double-and-add).
func ecScalarMulFp(n int64, P ecPointFp, a, p int64) ecPointFp {
	result := ecInfinityFp()
	addend := P
	if n < 0 {
		n = -n
		addend = ecNegFp(P, p)
	}
	for n > 0 {
		if n&1 == 1 {
			result = ecAddFp(result, addend, a, p)
		}
		addend = ecAddFp(addend, addend, a, p)
		n >>= 1
	}
	return result
}

// weierstrassOrderModP returns #E(F_p) for Y^2 = X^3 + aX + b by Legendre-symbol summation
// (exact): 1 (the point O) + Σ_X (1 + χ(X^3+aX+b)).
func weierstrassOrderModP(a, b, p int64) int64 {
	count := int64(1) // O
	for x := int64(0); x < p; x++ {
		rhs := modFp(modFp(modFp(x*x, p)*x, p)+modFp(a*x, p)+b, p)
		count += int64(1 + legendreSymbolFp(rhs, p))
	}
	return count
}

// legendreSymbolFp returns 0 if c≡0, +1 if c is a nonzero QR mod p, -1 otherwise (p odd).
func legendreSymbolFp(c, p int64) int {
	c = modFp(c, p)
	if c == 0 {
		return 0
	}
	if powModInt(c, (p-1)/2, p) == 1 {
		return 1
	}
	return -1
}

// ecPointOrderFp returns the order of P in E(F_p): the smallest d > 0 with d·P = O. It uses
// N = #E(F_p) (Lagrange: ord | N), factors N, and strips prime factors. Returns ok=false
// only on degenerate input (P not on the curve).
func ecPointOrderFp(P ecPointFp, a, b, p int64) (int64, bool) {
	if !ecIsOnCurveFp(P, a, b, p) {
		return 0, false
	}
	if P.inf {
		return 1, true
	}
	N := weierstrassOrderModP(a, b, p)
	order := N
	for _, q := range primeFactorsInt64(N) {
		for order%q == 0 {
			if ecScalarMulFp(order/q, P, a, p).isInf() {
				order /= q
			} else {
				break
			}
		}
	}
	return order, true
}

// modInverseFp returns v^{-1} mod p via Fermat (p prime). ok=false if v≡0.
func modInverseFp(v, p int64) (int64, bool) {
	v = modFp(v, p)
	if v == 0 {
		return 0, false
	}
	return powModInt(v, p-2, p), true
}

// primeFactorsInt64 returns the DISTINCT prime factors of n > 0 (trial division; n small).
func primeFactorsInt64(n int64) []int64 {
	var out []int64
	for d := int64(2); d*d <= n; d++ {
		if n%d == 0 {
			out = append(out, d)
			for n%d == 0 {
				n /= d
			}
		}
	}
	if n > 1 {
		out = append(out, n)
	}
	return out
}
