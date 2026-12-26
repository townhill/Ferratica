package polynomial

import (
	"ferratica/ast"
)

// setMonomial is c times a product of powers of the variables.
type setMonomial struct {
	c      *dfForm
	powers []int
}

func (m setMonomial) degree() int {
	d := 0
	for _, k := range m.powers {
		d += k
	}
	return d
}

// setPolynomial is a polynomial in the variables of a problem, whose coefficients do not hold them.
type setPolynomial []setMonomial

// setPolynomialDegree bounds the exponents.
const setPolynomialDegree = 64

// readSetPolynomial reads a polynomial. It is false for an expression that is written with a division by a variable or a
// function of one, even where this cancels: x^2/x has no value at 0.
func readSetPolynomial(v *dfEnv, e ast.Expr, vars []string) (setPolynomial, bool) {
	if !writtenAsPolynomial(e, vars) {
		return nil, false
	}
	var out setPolynomial
	_, ok := dfTry(func() {
		u := v.fromAST(e)
		place := map[string]int{}
		for i, name := range vars {
			place[name] = i
		}
		at := map[string]int{}
		for _, t := range u.terms {
			m := setMonomial{powers: make([]int, len(vars))}
			rest := dfTerm{c: t.c}
			for _, f := range t.f {
				i, isVariable := place[f.a.name]
				if f.a.kind == dfSymbol && isVariable {
					if !f.e.IsInt() || f.e.Sign() < 0 || f.e.Num().Int64() > setPolynomialDegree {
						v.fail("not a polynomial")
					}
					m.powers[i] = int(f.e.Num().Int64())
					continue
				}
				for _, name := range vars {
					if f.a.hasSymbol(name) {
						v.fail("not a polynomial")
					}
				}
				rest.f = append(rest.f, f)
			}
			m.c = dfTermForm(rest)
			key := dfPowersKey(m.powers)
			if k, seen := at[key]; seen {
				out[k].c = v.add(out[k].c, m.c)
				continue
			}
			at[key] = len(out)
			out = append(out, m)
		}
	})
	return out, ok
}

func dfPowersKey(powers []int) string {
	b := make([]byte, len(powers))
	for i, k := range powers {
		b[i] = byte(k)
	}
	return string(b)
}

// writtenAsPolynomial reports that the variables stand only in sums, products and whole powers.
func writtenAsPolynomial(e ast.Expr, vars []string) bool {
	free := func(e ast.Expr) bool {
		for _, name := range vars {
			if containsVariable(e, name) {
				return false
			}
		}
		return true
	}
	var plain func(e ast.Expr) bool
	plain = func(e ast.Expr) bool {
		if free(e) {
			return true
		}
		switch n := e.(type) {
		case *ast.Symbol:
			return true
		case *ast.UnaryExpr:
			return plain(n.Expr)
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
				return plain(n.Left) && plain(n.Right)
			case ast.BinaryDiv:
				return plain(n.Left) && free(n.Right)
			case ast.BinaryPow:
				q, ok := rationalConstant(n.Right)
				return ok && q.IsInt() && q.Sign() >= 0 && plain(n.Left)
			}
		}
		return false
	}
	return plain(e)
}
