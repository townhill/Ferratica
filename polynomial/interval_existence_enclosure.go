package polynomial

// What the interval certificates of interval_existence.go may rely on (Ferratica-cu80q).
//
// parseStandaloneRational writes tan(x), log(x) or sqrt(x) as a generator of a differential field.
// Its numerator and denominator are then polynomials in several generators, and their roots in x
// alone say nothing: tan(x) has denominator 1 and was certified continuous on [0, 2]. The root
// argument is used only for rational functions of the variable over Q. Everything else is decided by
// interval arithmetic with outward rounding (constant_enclosure.go) on a subdivision of the interval;
// an undecided sign is never a certificate.

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
)

const (
	// enclosureSubdivisionDepth bounds the bisections of one interval, enclosureSubdivisionBoxes the
	// boxes of one certificate, enclosureSubdivisionBits the working precision.
	enclosureSubdivisionDepth = 20
	enclosureSubdivisionBoxes = 2000
	enclosureSubdivisionBits  = 96
)

// rationalDivisorsInVariable reports whether expr is a rational function of the variable as written
// (no function and no power with a non-integer exponent contains it), and its divisors that contain
// the variable or are not certified nonzero.
func rationalDivisorsInVariable(expr ast.Expr, variable string) ([]ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	divisor := func(e ast.Expr) []ast.Expr {
		if containsVariable(e, variable) || !constantCertifiedNonzero(e) {
			return []ast.Expr{e}
		}
		return nil
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return nil, true
	case *ast.UnaryExpr:
		return rationalDivisorsInVariable(n.Expr, variable)
	case *ast.BinaryExpr:
		left, okLeft := rationalDivisorsInVariable(n.Left, variable)
		if n.Op == ast.BinaryPow {
			exponent, ok := evalNumericRat(n.Right)
			switch {
			case !containsVariable(expr, variable):
				if ok && exponent != nil && exponent.Sign() < 0 {
					return append(left, divisor(n.Left)...), okLeft
				}
				return left, okLeft
			case !ok || exponent == nil || !exponent.IsInt() || !okLeft:
				return nil, false
			case exponent.Sign() < 0:
				return append(left, divisor(n.Left)...), true
			}
			return left, true
		}
		right, okRight := rationalDivisorsInVariable(n.Right, variable)
		if !okLeft || !okRight {
			return nil, false
		}
		out := append(append([]ast.Expr(nil), left...), right...)
		if n.Op == ast.BinaryDiv {
			out = append(out, divisor(n.Right)...)
		}
		return out, true
	}
	return nil, !containsVariable(expr, variable)
}

// rationalOverQOnInterval returns the numerator and denominator of a rational function of the
// variable with rational coefficients, the only ones isolateRealRootIntervals decides: for
// 1/(x-sqrt(2)) or 1/(x-a) it reports no root at all.
func rationalOverQOnInterval(expr ast.Expr, variable string) (rf *RationalFunc, num, den *PolyOverField, ok bool) {
	if _, rational := rationalDivisorsInVariable(expr, variable); !rational {
		return nil, nil, nil, false
	}
	rf, _, err := parseStandaloneRational(ast.Format(expr), variable)
	if err != nil || rf == nil {
		return nil, nil, nil, false
	}
	parts := make([]*PolyOverField, 2)
	for i, mv := range []*PolyMV{rf.Num, rf.Den} {
		p, err := PolyMVToPolyOverFieldSafe(mv, variable)
		if err != nil {
			return nil, nil, nil, false
		}
		p = normalizePolyOverFieldInput(p)
		if p == nil {
			return nil, nil, nil, false
		}
		for exp := 0; exp <= p.Degree(); exp++ {
			if _, rational := polyOverFieldCoeffAsRat(p, exp); !rational {
				return nil, nil, nil, false
			}
		}
		parts[i] = p
	}
	return rf, parts[0], parts[1], true
}

// polynomialHasRootOnInterval is true also when the roots could not be isolated.
func polynomialHasRootOnInterval(poly *PolyOverField, interval *realClosedInterval) bool {
	if poly.IsZero() {
		return true
	}
	if poly.Degree() <= 0 {
		return false
	}
	roots, err := isolateRealRootIntervals(poly)
	return err != nil || rationalIntervalsIntersectClosedInterval(roots, interval)
}

// enclosedSignOnInterval is the sign of expr on the whole closed interval when the enclosures of the
// boxes of a subdivision all have that sign, and 0 when that was not established.
func enclosedSignOnInterval(expr ast.Expr, variable string, interval *realClosedInterval) int {
	type box struct {
		lo, hi *big.Rat
		depth  int
	}
	sign := 0
	stack := []box{{interval.lowerRat, interval.upperRat, 0}}
	for visited := 0; len(stack) > 0; visited++ {
		b := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if visited >= enclosureSubdivisionBoxes {
			return 0
		}
		here := 0
		if iv, ok := boxEnclosure(expr, variable, b.lo, b.hi, enclosureSubdivisionBits); ok {
			switch {
			case iv.lo.Sign() > 0:
				here = 1
			case iv.hi.Sign() < 0:
				here = -1
			}
		}
		if here == 0 {
			if b.depth >= enclosureSubdivisionDepth || b.lo.Cmp(b.hi) == 0 {
				return 0
			}
			mid := new(big.Rat).Add(b.lo, b.hi)
			mid.Quo(mid, big.NewRat(2, 1))
			stack = append(stack, box{b.lo, mid, b.depth + 1}, box{mid, b.hi, b.depth + 1})
			continue
		}
		if sign != 0 && sign != here {
			return 0
		}
		sign = here
	}
	return sign
}

// withoutEndpointRoots divides poly by every power of x-a and x-b it contains. Neither factor
// changes sign on [a, b], so poly is of one sign there when the quotient has no root of odd
// multiplicity on [a, b]: x is nonnegative on [0, 1] although 0 is a simple root.
func withoutEndpointRoots(poly *PolyOverField, variable string, interval *realClosedInterval) (*PolyOverField, error) {
	coeffs, err := polyOverFieldCoeffsAscendingRat(poly)
	if err != nil {
		return nil, err
	}
	for _, end := range []*big.Rat{interval.lowerRat, interval.upperRat} {
		for len(coeffs) > 1 && evalPolyAtRat(coeffs, end).Sign() == 0 {
			// Synthetic division by x-end, whose remainder is 0.
			quotient := make([]*big.Rat, len(coeffs)-1)
			carry := new(big.Rat)
			for k := len(coeffs) - 1; k >= 1; k-- {
				carry = new(big.Rat).Add(coeffs[k], new(big.Rat).Mul(carry, end))
				quotient[k-1] = carry
			}
			coeffs = quotient
		}
	}
	terms := make([]string, len(coeffs))
	for k, c := range coeffs {
		terms[k] = "(" + c.RatString() + ")*" + variable + "^" + strconv.Itoa(k)
	}
	return parseStandalonePoly(strings.Join(terms, "+"), variable)
}
