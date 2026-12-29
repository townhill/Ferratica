package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// Functions with identities that hold everywhere, in the simplify certificate.
//
// PARITY. f(-u) = -f(u) for the functions of certificateOdd, on their cuts too: the principal arcsin, arctan, arcsinh and arctanh
// are odd (NIST Handbook 4.23(iii), 4.37(iii)) and the others are odd entire functions or sign. Of f(u) and f(-u) one is the kernel, and
// abs(-u) is abs(u). erfc(u) is
// 1 - erf(u) (DLMF 7.2.2) and arccos(u) is pi/2 - arcsin(u) (4.23.16).
//
// GAMMA. gamma(u + n) = u*(u+1)*...*(u+n-1)*gamma(u) for integers n and gamma(u)*gamma(1-u) = pi/sin(pi*u) (5.5.1, 5.5.3).
// All arguments that differ by an integer share the kernel whose constant term lies in [0, 1), and of u and 1 - u one
// is used. factorial(u) = gamma(u+1), binomial(u, v) = gamma(u+1)/(gamma(v+1)*gamma(u-v+1)) and beta(u, v) = gamma(u)*gamma(v)/gamma(u+v)
// are written by it (5.4.1, 1.2.6, 5.12.1). These are identities of meromorphic functions: as with (x^2-1)/(x-1) = x+1, a
// side may extend the other where a pole cancels. An argument that is an integer <= 0 is a pole, and nothing is certified there.

// certificateOdd are the odd functions, by the names of certificateName.
var certificateOdd = map[string]bool{
	"arcsin": true, "arctan": true, "arcsinh": true, "arctanh": true,
	"erf": true, "erfi": true, "Si": true, "Shi": true, "FresnelS": true, "FresnelC": true, "sign": true,
}

// certificateMaxShift bounds the number of factors that one shift of a gamma function makes.
const certificateMaxShift = 60

// certificateName is one name for all spellings of a function.
func certificateName(n *ast.CallExpr) string {
	if n.Callee == nil {
		return ""
	}
	name := n.Callee.Name
	if len(n.Args) != 1 {
		return strings.ToLower(name)
	}
	if known, ok := dfCallNames[strings.ToLower(name)]; ok {
		return known
	}
	return name
}

// functionRule applies the identities above. ok is false for a function without one.
func (c *simplifyCertifier) functionRule(name string, args []*spFraction) (f *spFraction, ok bool, err error) {
	switch {
	case len(args) == 1 && certificateOdd[name]:
		f, err = c.oddKernel(name, args[0])
		return f, true, err
	case len(args) == 1 && name == "arccos":
		if f, err = c.oddKernel("arcsin", args[0]); err == nil {
			f, err = c.quarterTurnMinus(f)
		}
		return f, true, err
	case len(args) == 1 && name == "erfc":
		if f, err = c.oddKernel("erf", args[0]); err == nil {
			f, err = c.add(c.rational(big.NewRat(1, 1)), f, -1)
		}
		return f, true, err
	case len(args) == 1 && name == "abs":
		u := c.fold(args[0])
		if c.turned(u) {
			u = c.negative(u)
		}
		f, _, err = c.generator("abs(" + c.text(u) + ")")
		return f, true, err
	case len(args) == 1 && name == "Gamma":
		f, err = c.gamma(args[0])
		return f, true, err
	case len(args) == 1 && strings.EqualFold(name, "factorial"):
		if f, err = c.plusOne(args[0]); err == nil {
			f, err = c.gamma(f)
		}
		return f, true, err
	case len(args) == 2 && (name == "binomial" || name == "beta"):
		u, v := args[0], args[1]
		sign := 1
		if name == "binomial" {
			sign = -1
		}
		last, err := c.add(u, v, sign)
		if err != nil {
			return nil, true, err
		}
		list := []*spFraction{u, v, last}
		for i := range list {
			if name == "binomial" {
				if list[i], err = c.plusOne(list[i]); err != nil {
					return nil, true, err
				}
			}
			if list[i], err = c.gamma(list[i]); err != nil {
				return nil, true, err
			}
		}
		// gamma(u+1)/(gamma(v+1)*gamma(u-v+1)), or gamma(u)*gamma(v)/gamma(u+v)
		over := []*spFraction{list[1], list[2]}
		out := list[0]
		if name == "beta" {
			over = over[1:]
			if out, err = c.mul(out, list[1]); err != nil {
				return nil, true, err
			}
		}
		for _, d := range over {
			inverse, err := c.pow(d, -1)
			if err != nil {
				return nil, true, err
			}
			if out, err = c.mul(out, inverse); err != nil {
				return nil, true, err
			}
		}
		return out, true, nil
	}
	return nil, false, nil
}

func (c *simplifyCertifier) plusOne(u *spFraction) (*spFraction, error) {
	return c.add(u, c.rational(big.NewRat(1, 1)), 1)
}

func (c *simplifyCertifier) negative(u *spFraction) *spFraction {
	return &spFraction{u.num.neg(), u.den}
}

// turned reports whether -u is the argument for the kernel, not u.
func (c *simplifyCertifier) turned(u *spFraction) bool { return c.text(c.negative(u)) > c.text(u) }

func (c *simplifyCertifier) oddKernel(name string, u *spFraction) (*spFraction, error) {
	u = c.fold(u)
	if u.num.isZero() {
		return u, nil
	}
	minus := c.turned(u)
	if minus {
		u = c.negative(u)
	}
	f, _, err := c.generator(name + "(" + c.text(u) + ")")
	if err == nil && minus {
		f = c.negative(f)
	}
	return f, err
}

// gamma is gamma(u).
func (c *simplifyCertifier) gamma(u *spFraction) (*spFraction, error) {
	u = c.fold(u)
	one := c.rational(big.NewRat(1, 1))
	constantDenominator := len(u.den.terms) == 1 && u.den.terms[""] != nil
	constant := new(big.Rat)
	if constantDenominator && u.num.terms[""] != nil {
		constant.SetFrac(u.num.terms[""], u.num.den)
		constant.Mul(constant, new(big.Rat).SetFrac(u.den.den, u.den.terms[""]))
	}
	shift := new(big.Int).Div(constant.Num(), constant.Denom()) // the floor
	number := constantDenominator && (u.num.isZero() || len(u.num.terms) == 1 && u.num.terms[""] != nil)
	if number && constant.IsInt() {
		if constant.Sign() <= 0 {
			return nil, errSimplifyNoCertificate // a pole
		}
		shift.Sub(shift, big.NewInt(1)) // gamma(n) from gamma(1) = 1
	}
	if new(big.Int).Abs(shift).Cmp(big.NewInt(certificateMaxShift)) > 0 {
		return c.gammaGenerator(u)
	}
	n := int(shift.Int64())
	base, err := c.add(u, c.rational(new(big.Rat).SetInt(shift)), -1)
	if err != nil {
		return nil, err
	}
	// gamma(base + n) = base*...*(base+n-1)*gamma(base), and for n < 0 gamma(base)/((base+n)*...*(base-1))
	product := one
	for j := min(n, 0); j < max(n, 0); j++ {
		factor, err := c.add(base, c.rational(big.NewRat(int64(j), 1)), 1)
		if err == nil {
			product, err = c.mul(product, factor)
		}
		if err != nil {
			return nil, err
		}
	}
	if n < 0 {
		if product, err = c.pow(product, -1); err != nil {
			return nil, err
		}
	}
	if number && constant.IsInt() {
		return product, nil
	}
	kernel, err := c.gammaKernel(base, number)
	if err != nil {
		return nil, err
	}
	return c.mul(product, kernel)
}

// gammaKernel is gamma(u) for an argument with a constant term in [0, 1).
func (c *simplifyCertifier) gammaKernel(u *spFraction, number bool) (*spFraction, error) {
	gpi, err := c.g.intern("pi", false, true)
	if err != nil {
		return nil, err
	}
	pi := &spFraction{spGen(gpi), simplifyOne()}
	half := big.NewRat(1, 2)
	if number {
		q := new(big.Rat).SetFrac(u.num.terms[""], u.num.den)
		q.Mul(q, new(big.Rat).SetFrac(u.den.den, u.den.terms[""]))
		if q.Cmp(half) == 0 {
			return c.radical(pi, 1, 2) // NIST Handbook 5.4.6
		}
		if q.Cmp(half) < 0 {
			return c.gammaGenerator(u)
		}
	} else if len(u.den.terms) != 1 || u.den.terms[""] == nil {
		// Neither shifts nor the sign are read off a quotient: the kernel stays as it is.
		return c.gammaGenerator(u)
	} else {
		// The sign is that of the part without the constant term, which reflection turns around.
		constant := new(big.Rat)
		if u.num.terms[""] != nil {
			constant.SetFrac(u.num.terms[""], u.num.den)
			constant.Mul(constant, new(big.Rat).SetFrac(u.den.den, u.den.terms[""]))
		}
		rest, err := c.add(u, c.rational(constant), -1)
		if err != nil {
			return nil, err
		}
		if !c.turned(rest) {
			return c.gammaGenerator(u)
		}
	}
	// gamma(u) = pi/(sin(pi*u)*gamma(1-u))
	angle, err := c.mul(pi, u)
	if err != nil {
		return nil, err
	}
	sin, _, err := c.circular(angle)
	if err != nil {
		return nil, err
	}
	other, err := c.add(c.rational(big.NewRat(1, 1)), u, -1)
	if err != nil {
		return nil, err
	}
	if other, err = c.gamma(other); err != nil {
		return nil, err
	}
	below, err := c.mul(sin, other)
	if err != nil {
		return nil, err
	}
	if below, err = c.pow(below, -1); err != nil {
		return nil, err
	}
	return c.mul(pi, below)
}

// plainPair makes f(u) and g(u) kernels, f odd and g even.
func (c *simplifyCertifier) plainPair(f, g string, u *spFraction) (odd, even *spFraction, err error) {
	if odd, err = c.oddKernel(f, u); err != nil {
		return nil, nil, err
	}
	u = c.fold(u)
	if u.num.isZero() {
		return odd, c.rational(big.NewRat(1, 1)), nil
	}
	if c.turned(u) {
		u = c.negative(u)
	}
	even, _, err = c.generator(g + "(" + c.text(u) + ")")
	return odd, even, err
}

// gammaGenerator is the kernel gamma(u). As a factorial it is factorial(u)/u.
func (c *simplifyCertifier) gammaGenerator(u *spFraction) (*spFraction, error) {
	if !c.factorials {
		f, _, err := c.generator("gamma(" + c.text(u) + ")")
		return f, err
	}
	f, _, err := c.generator("factorial(" + c.text(u) + ")")
	if err != nil {
		return nil, err
	}
	inverse, err := c.pow(u, -1)
	if err != nil {
		return nil, err
	}
	return c.mul(f, inverse)
}
