package ball

import (
	"fmt"
	"math"
	"math/big"
	"strings"
)

// Decimal is the ball's midpoint written with the given number of significant decimal digits, and how many of them,
// from the first, every number of the ball has when it is written in the same way. A ball that holds 0 has none.
func (c Ctx) Decimal(a Real, digits int) (text string, certain int) {
	if a.IsZero() {
		return "0.0", digits
	}
	if a.mid.Sign() == 0 {
		return "0.0", 0
	}
	w := Ctx{max(c.Prec, a.mid.Prec(), uint(float64(digits)*bitsPerDigit)) + 96, c.work}
	size := a.abs()
	m, e := new(big.Float).Abs(a.mid), a.mid.MantExp(nil)
	f, _ := new(big.Float).SetMantExp(m, -e).Float64()
	exponent := int(math.Floor((math.Log2(f) + float64(e)) / bitsPerDigit)) // of the first digit, up to 1
	ten := func(k int) Real {
		if k < 0 {
			return w.inv(w.powInt(Int(10), uint64(-k)))
		}
		return w.powInt(Int(10), uint64(k))
	}
	low, high := intPow10(digits-1), intPow10(digits)
	middle := new(big.Int)
	var scaled Real
	for try := 0; ; try++ {
		scaled = w.mul(size, ten(digits-1-exponent))
		middle = nearestEven(scaled.mid)
		if try > 2 || middle.Cmp(low) >= 0 && middle.Cmp(high) <= 0 {
			break
		}
		if middle.Cmp(low) < 0 {
			exponent--
		} else {
			exponent++
		}
	}
	if a.HasZero() {
		return decimalText(a.mid.Sign(), middle, exponent, digits), 0
	}
	lo, hi := scaled.ends(w.Prec + 64)
	first, firstExponent := decimalDigits(nearestEven(lo), exponent, digits)
	last, lastExponent := decimalDigits(nearestEven(hi), exponent, digits)
	if firstExponent == lastExponent && len(first) == digits && len(last) == digits {
		for certain < digits && first[certain] == last[certain] {
			certain++
		}
	}
	return decimalText(a.mid.Sign(), middle, exponent, digits), certain
}

// bitsPerDigit is log2(10).
const bitsPerDigit = 3.3219280948873623

func intPow10(n int) *big.Int { return new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(n)), nil) }

// RatDecimal is a rational number written with the given number of significant decimal digits.
func RatDecimal(q *big.Rat, digits int) string {
	if q.Sign() == 0 {
		return "0.0"
	}
	size := new(big.Rat).Abs(q)
	exponent := int(math.Floor(float64(size.Num().BitLen()-size.Denom().BitLen()) / bitsPerDigit))
	low, high := new(big.Rat).SetInt(intPow10(digits-1)), new(big.Rat).SetInt(intPow10(digits))
	for {
		scale := new(big.Rat).SetInt(intPow10(max(digits-1-exponent, exponent-digits+1)))
		if exponent > digits-1 {
			scale.Inv(scale)
		}
		scaled := scale.Mul(scale, size)
		switch {
		case scaled.Cmp(low) < 0:
			exponent--
		case scaled.Cmp(high) >= 0:
			exponent++
		default:
			n, rest := new(big.Int).QuoRem(scaled.Num(), scaled.Denom(), new(big.Int))
			if side := rest.Lsh(rest, 1).Cmp(scaled.Denom()); side > 0 || side == 0 && n.Bit(0) == 1 {
				n.Add(n, big.NewInt(1))
			}
			return decimalText(q.Sign(), n, exponent, digits)
		}
	}
}

// nearestEven is the integer nearest to x, the even one of two at the same distance.
func nearestEven(x *big.Float) *big.Int {
	n, _ := x.Int(nil)
	rest := new(big.Float).Sub(x, new(big.Float).SetInt(n))
	if side := rest.Abs(rest).Cmp(big.NewFloat(0.5)); side > 0 || side == 0 && n.Bit(0) == 1 {
		n.Add(n, big.NewInt(int64(x.Sign())))
	}
	return n
}

// decimalDigits are the digits of n, where 10^digits is read as 1 with the exponent one higher.
func decimalDigits(n *big.Int, exponent, digits int) (string, int) {
	text := n.String()
	if len(text) == digits+1 {
		q, r := new(big.Int).QuoRem(n, big.NewInt(10), new(big.Int))
		if r.Int64() >= 5 {
			q.Add(q, big.NewInt(1))
		}
		return q.String(), exponent + 1
	}
	return text, exponent
}

func decimalText(sign int, n *big.Int, exponent, digits int) string {
	text, exponent := decimalDigits(n, exponent, digits)
	var b strings.Builder
	if sign < 0 {
		b.WriteByte('-')
	}
	b.WriteString(text[:1])
	if len(text) > 1 {
		b.WriteByte('.')
		b.WriteString(text[1:])
	}
	fmt.Fprintf(&b, "e%+03d", exponent)
	return b.String()
}

// Floor is the largest integer that is not above the number; known is false where the ball does not decide it.
func (a Real) Floor() (n *big.Int, known bool) {
	lo, hi, ok := a.Ends()
	if !ok || a.mid.MantExp(nil) > 1<<24 {
		return nil, false
	}
	floor := func(x *big.Float) *big.Int {
		n, rounded := x.Int(nil)
		if rounded == big.Above {
			n.Sub(n, big.NewInt(1))
		}
		return n
	}
	n = floor(lo)
	return n, n.Cmp(floor(hi)) == 0
}

// Radius is the radius of the ball, rounded up.
func (a Real) Radius() *big.Float { return a.rad.big() }

// Nearest is the integer nearest to the middle of the ball; holds reports that it lies in the ball.
func (a Real) Nearest() (n *big.Int, holds bool) {
	if a.rad.isInf() || a.mid.MantExp(nil) > 1<<24 {
		return nil, false
	}
	n = nearestInt(a.mid)
	return n, Ctx{Prec: a.mid.Prec() + 64}.sub(a, BigInt(n)).HasZero()
}

// BigFloat is a number known exactly.
func BigFloat(x *big.Float) Real { return Real{mid: x} }

// Fail ends an evaluation as the functions of this package do; Catch returns the reason.
func Fail(kind Kind, reason string) { stop(kind, reason) }
