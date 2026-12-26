package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// sumListedTerms is the largest number of terms of a sum between numbers that are written out when the sum
// has no closed form and no rational value.
const sumListedTerms = 100

// sumListed adds the terms of a sum between two integers one by one, whatever the summand is: each term is
// simplified, terms that differ by a rational factor are joined, and the rest is written in the order of the
// index. declined is the reason why no closed form was found; it stays the reason when a term has no value.
func sumListed(term, k, lo, hi string, declined error) (*SumReport, error) {
	bound := func(text string) *int64 {
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return nil
		}
		return sumIntegerLiteral(e)
	}
	from, to := bound(lo), bound(hi)
	if from == nil || to == nil || *to < *from {
		return nil, declined
	}
	if *to-*from >= sumListedTerms {
		return nil, fmt.Errorf("no closed form was found, and at most %d terms are added one by one", sumListedTerms)
	}
	summand, err := parseStandaloneExpr(term)
	if err != nil {
		return nil, declined
	}
	type part struct {
		factor *big.Rat
		text   string // "" for a number
	}
	var parts []*part
	at := map[string]*part{}
	add := func(factor *big.Rat, text string) {
		if p := at[text]; p != nil {
			p.factor.Add(p.factor, factor)
			return
		}
		p := &part{new(big.Rat).Set(factor), text}
		at[text] = p
		parts = append(parts, p)
	}
	for j := *from; j <= *to; j++ {
		at := substituteSymbolAST(cloneExprAST(summand), k, ast.NewNumberLiteral(big.NewRat(j, 1)))
		value, err := SimplifyExactString(ast.Format(mapExprAST(at, sumFoldTerm)))
		if err != nil {
			return nil, declined
		}
		if symbols, _, err := ExprSymbolsString(value); err == nil && len(symbols) == 0 {
			if _, ok := systemValue(value, nil); !ok {
				return nil, fmt.Errorf("the summand has no value at %s = %d", k, j)
			}
			v := newDfEnv()
			if form, ok := v.readForm(value); ok {
				value = v.format(form)
			}
		}
		e, err := parseStandaloneExpr(value)
		if err != nil || !sumHasValue(e) {
			return nil, declined
		}
		factor, rest := sumRationalFactor(e)
		text := ""
		if rest != nil {
			text = ast.Format(rest)
		}
		add(factor, text)
	}
	var out strings.Builder
	for _, p := range parts {
		if p.factor.Sign() == 0 {
			continue
		}
		size := new(big.Rat).Abs(p.factor)
		switch {
		case out.Len() == 0 && p.factor.Sign() < 0:
			out.WriteString("-")
		case out.Len() > 0 && p.factor.Sign() < 0:
			out.WriteString(" - ")
		case out.Len() > 0:
			out.WriteString(" + ")
		}
		out.WriteString(sumScaledText(size, p.text))
	}
	if out.Len() == 0 {
		out.WriteString("0")
	}
	return &SumReport{Result: out.String()}, nil
}

// sumFoldTerm evaluates a factorial or a binomial of numbers, and a power 0 or 1.
func sumFoldTerm(n ast.Expr) ast.Expr {
	switch n := n.(type) {
	case *ast.CallExpr:
		if n.Callee.Name == "factorial" || n.Callee.Name == "binomial" {
			if q, err := sumEvalExact(n, nil); err == nil {
				return ast.NewNumberLiteral(q)
			}
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			break
		}
		if q, ok := evalNumericRationalConstant(n.Right); ok && q.IsInt() && q.Num().IsInt64() {
			switch q.Num().Int64() {
			case 0:
				if base, number := evalNumericRationalConstant(n.Left); !number || base.Sign() != 0 {
					return ast.NewNumberLiteral(big.NewRat(1, 1))
				}
			case 1:
				return n.Left
			}
		}
	}
	return n
}

// sumScaledText is n*text/d for q = n/d.
func sumScaledText(q *big.Rat, text string) string {
	if text == "" {
		return q.RatString()
	}
	if e, err := parseStandaloneExpr(text); err == nil && q.Cmp(big.NewRat(1, 1)) != 0 {
		if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
			text = "(" + text + ")"
		}
	}
	if q.Num().Cmp(big.NewInt(1)) != 0 {
		text = q.Num().String() + "*" + text
	}
	if !q.IsInt() {
		text += "/" + q.Denom().String()
	}
	return text
}

// sumRationalFactor splits e into a rational number and the rest, nil for a number.
func sumRationalFactor(e ast.Expr) (*big.Rat, ast.Expr) {
	one := big.NewRat(1, 1)
	if q, ok := evalNumericRationalConstant(e); ok {
		return q, nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			q, rest := sumRationalFactor(n.Expr)
			return new(big.Rat).Neg(q), rest
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryMul && n.Op != ast.BinaryDiv {
			break
		}
		a, left := sumRationalFactor(n.Left)
		b, right := sumRationalFactor(n.Right)
		if n.Op == ast.BinaryDiv {
			if b.Sign() == 0 {
				break
			}
			b = new(big.Rat).Inv(b)
			if right != nil {
				if left == nil {
					left = ast.NewNumberLiteral(one)
				}
				return a.Mul(a, b), ast.NewDiv(left, right)
			}
			return a.Mul(a, b), left
		}
		switch q := new(big.Rat).Mul(a, b); {
		case left == nil:
			return q, right
		case right == nil:
			return q, left
		default:
			return q, ast.NewMul(left, right)
		}
	}
	return one, e
}

// sumHasValue reports whether no divisor of e is a number equal to 0, and e is no infinity.
func sumHasValue(e ast.Expr) bool {
	ok := true
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		switch n := n.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryDiv {
				if q, number := evalNumericRationalConstant(n.Right); number && q.Sign() == 0 {
					ok = false
				}
			}
		case *ast.Symbol:
			if sumIsInfinity(n.Name) != 0 || strings.EqualFold(n.Name, "undefined") || strings.EqualFold(n.Name, "nan") {
				ok = false
			}
		}
		return n
	})
	return ok
}
