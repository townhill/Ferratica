package polynomial

// Atom multinomials for the Shi/Chi display fold (output_exponential_integral_fold.go,
// Ferratica-3i86i).
//
// The fold must recognize u and -u, k and -k, and equal cofactors however a route spelled them:
// ((c + x*d)*b)/d against ((-c - x*d)*b)/d, exp((d*a - c*b)/d) against exp(((-d)*a + c*b)/d). An
// eiForm writes an expression as a sum of rational multiples of monomials in opaque ATOMS (calls,
// symbols, non-integer powers: anything that is not a sum, product, quotient, sign, integer power or
// rational literal), with integer exponents. Products are expanded, so equal polynomials in the atoms
// get equal forms. A quotient by a sum keeps the sum as an atom, normalized to leading coefficient 1
// so that 1/(c + d*x) and 1/(-c - d*x) share it. Every step is an identity of rational expressions in
// the atoms (a quotient d/d cancels only where it is defined), so equal forms denote equal values.

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// eiFormMaxTerms bounds the expansion of products of sums; a larger form is declined.
const eiFormMaxTerms = 64

// eiFormMaxExponent bounds the integer powers that are expanded or kept as atom exponents.
const eiFormMaxExponent = 16

// eiMono is coef * prod atom^exp.
type eiMono struct {
	coef  *big.Rat
	exps  map[string]int
	atoms map[string]ast.Expr
}

func (m *eiMono) key() string {
	keys := make([]string, 0, len(m.exps))
	for k := range m.exps {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = fmt.Sprintf("%s^%d", k, m.exps[k])
	}
	return strings.Join(parts, "*")
}

func (m *eiMono) times(n *eiMono) *eiMono {
	out := &eiMono{coef: new(big.Rat).Mul(m.coef, n.coef), exps: map[string]int{}, atoms: map[string]ast.Expr{}}
	for _, src := range []*eiMono{m, n} {
		for k, e := range src.exps {
			out.exps[k] += e
			out.atoms[k] = src.atoms[k]
		}
	}
	for k, e := range out.exps {
		if e == 0 {
			delete(out.exps, k)
			delete(out.atoms, k)
		}
	}
	return out
}

// eiForm maps each monomial key to its monomial; zero coefficients are never stored.
type eiForm map[string]*eiMono

func eiConstForm(r *big.Rat) eiForm {
	return eiMonoForm(&eiMono{coef: new(big.Rat).Set(r), exps: map[string]int{}, atoms: map[string]ast.Expr{}})
}

func eiAtomForm(key string, atom ast.Expr, exp int) eiForm {
	return eiMonoForm(&eiMono{coef: big.NewRat(1, 1), exps: map[string]int{key: exp}, atoms: map[string]ast.Expr{key: atom}})
}

func eiMonoForm(m *eiMono) eiForm {
	if m.coef.Sign() == 0 {
		return eiForm{}
	}
	return eiForm{m.key(): m}
}

func (f eiForm) sortedKeys() []string {
	keys := make([]string, 0, len(f))
	for k := range f {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// key is the canonical text of the form, coefficients included.
func (f eiForm) key() string {
	keys := f.sortedKeys()
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = f[k].coef.RatString() + "@" + k
	}
	return strings.Join(parts, ";")
}

func (f eiForm) plus(g eiForm, sign int) eiForm {
	out := eiForm{}
	add := func(m *eiMono, s int) {
		k := m.key()
		c := new(big.Rat).Set(m.coef)
		if s < 0 {
			c.Neg(c)
		}
		if have, ok := out[k]; ok {
			sum := new(big.Rat).Add(have.coef, c)
			if sum.Sign() == 0 {
				delete(out, k)
				return
			}
			out[k] = &eiMono{coef: sum, exps: have.exps, atoms: have.atoms}
			return
		}
		out[k] = &eiMono{coef: c, exps: m.exps, atoms: m.atoms}
	}
	for _, m := range f {
		add(m, 1)
	}
	for _, m := range g {
		add(m, sign)
	}
	return out
}

func (f eiForm) times(g eiForm) (eiForm, bool) {
	if len(f)*len(g) > eiFormMaxTerms {
		return nil, false
	}
	out := eiForm{}
	for _, m := range f {
		for _, n := range g {
			out = out.plus(eiMonoForm(m.times(n)), 1)
		}
	}
	return out, true
}

func (f eiForm) scaled(r *big.Rat) eiForm {
	out := eiForm{}
	if r.Sign() == 0 {
		return out
	}
	for k, m := range f {
		out[k] = &eiMono{coef: new(big.Rat).Mul(m.coef, r), exps: m.exps, atoms: m.atoms}
	}
	return out
}

// negates reports whether f = -g; two zero forms negate each other.
func (f eiForm) negates(g eiForm) bool {
	if len(f) != len(g) {
		return false
	}
	for k, m := range f {
		n, ok := g[k]
		if !ok || new(big.Rat).Add(m.coef, n.coef).Sign() != 0 {
			return false
		}
	}
	return true
}

// leading is the coefficient of the first monomial in key order (nil for the zero form). Its sign
// picks one orientation of each pair f, -f.
func (f eiForm) leading() *big.Rat {
	keys := f.sortedKeys()
	if len(keys) == 0 {
		return nil
	}
	return f[keys[0]].coef
}

// monic writes a nonzero f as lc * g with the leading coefficient of g equal to 1.
func (f eiForm) monic() (*big.Rat, eiForm) {
	lc := new(big.Rat).Set(f.leading())
	return lc, f.scaled(new(big.Rat).Inv(lc))
}

// power is f^n for an integer n with |n| <= eiFormMaxExponent: a monomial is raised exactly, a sum
// becomes the atom of its monic part raised to n. A zero f has no nonpositive power.
func (f eiForm) power(n int) (eiForm, bool) {
	if len(f) == 0 {
		return eiForm{}, n > 0
	}
	if n == 0 {
		return eiConstForm(big.NewRat(1, 1)), true
	}
	if len(f) == 1 {
		for _, m := range f {
			out := &eiMono{coef: eiRatPow(m.coef, n), exps: map[string]int{}, atoms: map[string]ast.Expr{}}
			for k, e := range m.exps {
				out.exps[k] = e * n
				out.atoms[k] = m.atoms[k]
			}
			return eiMonoForm(out), true
		}
	}
	lc, g := f.monic()
	return eiAtomForm("("+g.key()+")", g.toAST(), n).scaled(eiRatPow(lc, n)), true
}

// eiRatPow is r^n for any integer n (r nonzero when n < 0).
func eiRatPow(r *big.Rat, n int) *big.Rat {
	if n < 0 {
		return new(big.Rat).Inv(ratPow(r, -n))
	}
	return ratPow(r, n)
}

// eiFormOf writes e as an eiForm. ok is false for a quotient by zero or an expansion past
// eiFormMaxTerms.
func eiFormOf(e ast.Expr) (eiForm, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, false
		}
		return eiConstForm(n.Value), true
	case *ast.UnaryExpr:
		inner, ok := eiFormOf(n.Expr)
		if !ok {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			return inner.scaled(big.NewRat(-1, 1)), true
		}
		return inner, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, ok := rationalLiteralFactor(n.Right); ok && r.IsInt() && r.Num().IsInt64() {
				if k := r.Num().Int64(); k >= -eiFormMaxExponent && k <= eiFormMaxExponent {
					base, ok := eiFormOf(n.Left)
					if !ok {
						return nil, false
					}
					return base.power(int(k))
				}
			}
			break
		}
		left, ok := eiFormOf(n.Left)
		if !ok {
			return nil, false
		}
		right, ok := eiFormOf(n.Right)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return left.plus(right, 1), true
		case ast.BinarySub:
			return left.plus(right, -1), true
		case ast.BinaryMul:
			return left.times(right)
		case ast.BinaryDiv:
			inv, ok := right.power(-1)
			if !ok {
				return nil, false
			}
			return left.times(inv)
		}
	case *ast.CallExpr:
		// exp(0) is 1: routes print constant factors as exp(-0) or exp(-1*(-0)).
		if n != nil && n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "exp") {
			if arg, ok := eiFormOf(n.Args[0]); ok && len(arg) == 0 {
				return eiConstForm(big.NewRat(1, 1)), true
			}
		}
	}
	return eiAtomForm(ast.FormatS(e), e, 1), true
}

// allNegative reports whether f is nonzero with every coefficient negative.
func (f eiForm) allNegative() bool {
	for _, m := range f {
		if m.coef.Sign() > 0 {
			return false
		}
	}
	return len(f) > 0
}

// toAST prints the form: the monomials with a positive coefficient first, then the others, each group
// in key order (the constant first), each monomial as (p * atoms) / (q * atoms).
func (f eiForm) toAST() ast.Expr {
	keys := f.sortedKeys()
	var ordered []string
	for _, positive := range []bool{true, false} {
		for _, k := range keys {
			if (f[k].coef.Sign() > 0) == positive {
				ordered = append(ordered, k)
			}
		}
	}
	var sum ast.Expr
	for _, k := range ordered {
		m := f[k]
		switch {
		case sum == nil:
			sum = m.toAST(m.coef, nil)
		case m.coef.Sign() < 0:
			sum = ast.NewSub(sum, m.toAST(new(big.Rat).Neg(m.coef), nil))
		default:
			sum = ast.NewAdd(sum, m.toAST(m.coef, nil))
		}
	}
	if sum == nil {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	return sum
}

// toAST prints r * (the atoms of m) * extra as (p * atoms * extra) / (q * atoms), r = p/q.
func (m *eiMono) toAST(r *big.Rat, extra []ast.Expr) ast.Expr {
	var num, den []ast.Expr
	keys := make([]string, 0, len(m.exps))
	for k := range m.exps {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		e := m.exps[k]
		atom := cloneExprAST(m.atoms[k])
		if abs := max(e, -e); abs != 1 {
			atom = ast.NewPower(atom, ast.NewNumberLiteral(big.NewRat(int64(abs), 1)))
		}
		if e > 0 {
			num = append(num, atom)
		} else {
			den = append(den, atom)
		}
	}
	for _, x := range extra {
		num = append(num, cloneExprAST(x))
	}
	if p := new(big.Rat).SetInt(r.Num()); p.Cmp(big.NewRat(1, 1)) != 0 || len(num) == 0 {
		num = append([]ast.Expr{ast.NewNumberLiteral(p)}, num...)
	}
	if q := r.Denom(); q.Cmp(big.NewInt(1)) != 0 {
		den = append([]ast.Expr{ast.NewNumberLiteral(new(big.Rat).SetInt(q))}, den...)
	}
	numer := multiplyASTFactorList(num)
	if len(den) == 0 {
		return numer
	}
	return ast.NewDiv(numer, multiplyASTFactorList(den))
}
