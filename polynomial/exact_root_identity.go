package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Exact identities between expressions with calls and roots, for answers that keep every root as it is written
// (Ferratica-ouwe9). Every call is an indeterminate, as exactRationalReader reads it with atoms, and every
// rational power of one radicand B is a power of one symbol r = B^(1/Q), Q the least common multiple of the root
// indices of B: B^(p/q) = r^(p*Q/q), and r^Q = B.
//
// Both identities hold on the principal branches: (B^v)^w = B^(v*w)*exp(2*pi*i*w*K(v*ln B)) with K an integer
// (Corless-Jeffrey, The Unwinding Number, Theorems 1-5, pp.30-31), and w is an integer here, so the factor is 1. No
// radical is merged, split or extracted: sqrt(x^2) and x stay different. Radicands are compared as text, and calls
// other than sqrt and cbrt stay as they are, so a zero can be missed and is never invented.

const (
	// rootIdentityMaxNodes and rootIdentityMaxRadicands bound the expressions with roots that isZeroOverRoots reads: every
	// node is formatted once per radicand, which the reader's work budget does not see. Structural caps (CLAUDE.md §7),
	// never a verdict: past them an expression is not read, and an answer keeps the label it had.
	rootIdentityMaxNodes     = 2000
	rootIdentityMaxRadicands = 32
)

// principalRoot is one radicand of an expression with its symbol r and index Q.
type principalRoot struct {
	radicand ast.Expr
	text     string
	index    *big.Int
}

// The brackets are those of exactRationalReader.atom: no symbol of an expression is spelled with them.
func (p *principalRoot) symbol() string { return "⟦root of " + p.text + "⟧" }

func radicandText(e ast.Expr) string { return strings.TrimSpace(formatExpr(e)) }

// principalRootsOf lists the radicands of e outside its calls, the radicands inside radicands included. A radicand
// comes before those it contains: its text is longer.
func principalRootsOf(e ast.Expr) []*principalRoot {
	byText := map[string]*principalRoot{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if base, exponent, ok := rationalRootOf(e); ok {
			text, q := radicandText(base), exponent.Denom()
			if known := byText[text]; known != nil {
				gcd := new(big.Int).GCD(nil, nil, known.index, q)
				known.index = new(big.Int).Mul(known.index, new(big.Int).Quo(q, gcd))
			} else {
				byText[text] = &principalRoot{radicand: base, text: text, index: new(big.Int).Set(q)}
			}
			walk(base)
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			if n.Op != ast.BinaryPow {
				walk(n.Right)
			}
		}
	}
	walk(e)
	roots := make([]*principalRoot, 0, len(byText))
	for _, p := range byText {
		roots = append(roots, p)
	}
	sort.Slice(roots, func(i, j int) bool {
		if len(roots[i].text) != len(roots[j].text) {
			return len(roots[i].text) > len(roots[j].text)
		}
		return roots[i].text < roots[j].text
	})
	return roots
}

// overPrincipalRoots writes every root of e, and every radicand spelled out in e, through the symbols of roots.
func overPrincipalRoots(e ast.Expr, roots []*principalRoot) ast.Expr {
	power := func(p *principalRoot, exponent *big.Rat) ast.Expr {
		scaled := new(big.Rat).Mul(exponent, new(big.Rat).SetInt(p.index))
		return ast.NewPower(&ast.Symbol{Name: p.symbol()}, ast.NewNumberLiteral(scaled))
	}
	byText := make(map[string]*principalRoot, len(roots))
	for _, p := range roots {
		byText[p.text] = p
	}
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		if base, exponent, ok := rationalRootOf(e); ok {
			if p := byText[radicandText(base)]; p != nil {
				return power(p, exponent)
			}
		}
		if p := byText[radicandText(e)]; p != nil {
			return power(p, big.NewRat(1, 1))
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: n.Right}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		}
		return e
	}
	return rewrite(e)
}

// rationalRootOf reads sqrt(B), cbrt(B) (B^(1/3) on the principal branch, as cdEval evaluates it) or B^(p/q), q > 1.
func rationalRootOf(e ast.Expr) (ast.Expr, *big.Rat, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, nil, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			return n.Args[0], big.NewRat(1, 2), true
		case "cbrt":
			return n.Args[0], big.NewRat(1, 3), true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if exponent, ok := evalNumericRationalConstant(n.Right); ok && exponent != nil && !exponent.IsInt() {
				return n.Left, exponent, true
			}
		}
	}
	return nil, nil, false
}

// isZeroOverRoots reports that e is identically 0 by rational arithmetic over its calls and r^Q = B for its roots,
// wherever it is defined. A denominator that vanishes by those relations is not read.
func (r *exactRationalReader) isZeroOverRoots(e ast.Expr) bool {
	roots := principalRootsOf(e)
	if len(roots) == 0 {
		return r.isZero(e)
	}
	if len(roots) > rootIdentityMaxRadicands || afNodeCount(e) > rootIdentityMaxNodes {
		return false
	}
	value, ok := r.read(overPrincipalRoots(e, roots))
	if !ok {
		return false
	}
	for i, p := range roots {
		// Without p itself: B is written over the roots inside it.
		radicand, ok := r.read(overPrincipalRoots(p.radicand, roots[i+1:]))
		if !ok {
			return false
		}
		if value.num, ok = r.reduceRoot(value.num, p, radicand); !ok {
			return false
		}
		if value.den, ok = r.reduceRoot(value.den, p, radicand); !ok {
			return false
		}
	}
	return densePolyIsZero(value.num) && !densePolyIsZero(value.den)
}

// reduceRoot replaces r^Q by num/den of the radicand in poly and multiplies by the power of den that clears the
// result, which has the zeros of poly. ok=false past the reader's budget.
func (r *exactRationalReader) reduceRoot(poly densePoly, p *principalRoot, radicand exactRational) (densePoly, bool) {
	if !p.index.IsInt64() {
		return nil, false
	}
	index, symbol := int(p.index.Int64()), p.symbol()
	byQuotient := map[int]densePoly{}
	highest := 0
	for key, coeff := range poly {
		exponents := decodeMonomialKey(key)
		quotient := exponents[symbol] / index
		exponents[symbol] %= index
		highest = max(highest, quotient)
		byQuotient[quotient] = densePolyAddCoefficient(byQuotient[quotient], encodeMonomial(exponents), coeff)
	}
	if highest == 0 {
		return poly, true
	}
	numPowers, okNum := r.powersUpTo(radicand.num, highest)
	denPowers, okDen := r.powersUpTo(radicand.den, highest)
	if !okNum || !okDen {
		return nil, false
	}
	var out densePoly
	for quotient, part := range byQuotient {
		scaled, ok := r.mul(part, numPowers[quotient])
		if !ok {
			return nil, false
		}
		if scaled, ok = r.mul(scaled, denPowers[highest-quotient]); !ok {
			return nil, false
		}
		if out = densePolyAdd(out, scaled); len(out) > identicalZeroMaxTerms {
			return nil, false
		}
	}
	return out, true
}

// powersUpTo lists p^0, ..., p^n.
func (r *exactRationalReader) powersUpTo(p densePoly, n int) ([]densePoly, bool) {
	powers := []densePoly{densePolyOne()}
	for i := 1; i <= n; i++ {
		next, ok := r.mul(powers[i-1], p)
		if !ok {
			return nil, false
		}
		powers = append(powers, next)
	}
	return powers, true
}
