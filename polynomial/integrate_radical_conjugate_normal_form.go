package polynomial

// The radical normal form of integrate_post_failure_rewrites.go.
//
// NORMAL FORM. Let y_1..y_m be the square roots of the integrand, y_j^2 = E_j with E_j free of the y's,
// and K the field generated over the variable and the parameters by everything else. The map below
// uses only the VALUE identities y_j^2 = E_j and (d0 + d1*y)(d0 - d1*y) = d0^2 - d1^2*E, so it chooses no
// branch and does not need the y_j to be independent (Lang, Algebra, Ch. VI §8 is what would make the
// sum below unique, and uniqueness is not used). When a conjugate norm d0^2 - d1^2*E vanishes the
// radicals are dependent and the algebra has zero divisors (Schultz §7): a decline. The result is
//
//	f = sum_S c_S * prod_j y_j^(s_j),   c_S in K,   s_j in {-1, 0, 1},
//
// where s_j = -1 keeps a monomial denominator as the integrand wrote it: 1/sqrt(E) is what the routes
// that receive the piece recognize, and rewriting it as sqrt(E)/E would hide that.

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// radicalNormalFormMaxRoots bounds the square roots of one integrand: the normal form has up to 3^m
// pieces, and postFailureRewriteMaxTerms refuses more than that anyway. A cost guard.
const radicalNormalFormMaxRoots = 6

// radicalAbstraction replaces the square roots of an expression by symbols y_j and every other
// non-rational part by an opaque symbol, so that the field builder sees a rational function.
type radicalAbstraction struct {
	variable string
	syms     []string
	values   map[string]ast.Expr
	symFor   map[string]string
	roots    []string
	radicand map[string]*RationalFunc
	failed   bool
}

func newRadicalAbstraction(variable string) *radicalAbstraction {
	return &radicalAbstraction{
		variable: variable,
		values:   map[string]ast.Expr{},
		symFor:   map[string]string{},
		radicand: map[string]*RationalFunc{},
	}
}

func (a *radicalAbstraction) atom(prefix string, e ast.Expr) ast.Expr {
	key := strings.TrimSpace(formatExpr(e))
	if s, ok := a.symFor[key]; ok {
		return ast.NewVar(s)
	}
	s := fmt.Sprintf("%s%d", prefix, len(a.syms)+1)
	a.symFor[key] = s
	a.values[s] = cloneExprAST(e)
	a.syms = append(a.syms, s)
	return ast.NewVar(s)
}

// squareRootRadicand returns E for sqrt(E) when E depends on the variable and carries no square root
// of its own (a nested radical stays opaque: y_j^2 = E_j has to be free of the y's).
func (a *radicalAbstraction) squareRootRadicand(e ast.Expr) (ast.Expr, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "sqrt") {
		return nil, false
	}
	if !containsVariable(call.Args[0], a.variable) || exprContainsSqrtCall(call.Args[0]) || exprContainsFractionalPower(call.Args[0]) {
		return nil, false
	}
	return call.Args[0], true
}

// root returns the symbol of sqrt(radicand).
func (a *radicalAbstraction) root(radicand ast.Expr) ast.Expr {
	call := ast.NewCall("sqrt", cloneExprAST(radicand))
	v := a.atom("Yr", call)
	name := v.(*ast.Symbol).Name
	known := false
	for _, r := range a.roots {
		known = known || r == name
	}
	if !known {
		a.roots = append(a.roots, name)
	}
	return v
}

func (a *radicalAbstraction) abstract(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == a.variable {
			return cloneExprAST(n)
		}
		return a.atom("Zr", n)
	case *ast.CallExpr:
		if radicand, ok := a.squareRootRadicand(n); ok {
			return a.root(radicand)
		}
		return a.atom("Zr", n)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			lit, ok := extractSimpleRationalLiteral(n.Right)
			if !ok || lit == nil {
				return a.atom("Zr", n)
			}
			if lit.IsInt() {
				return &ast.BinaryExpr{Op: n.Op, Left: a.abstract(n.Left), Right: cloneExprAST(n.Right)}
			}
			// E^(p/2) = exp(p/2*log(E)) = (exp(log(E)/2))^p = sqrt(E)^p on the principal branch.
			if lit.Denom().Cmp(big.NewInt(2)) == 0 && containsVariable(n.Left, a.variable) &&
				!exprContainsSqrtCall(n.Left) && !exprContainsFractionalPower(n.Left) {
				return &ast.BinaryExpr{Op: ast.BinaryPow, Left: a.root(n.Left), Right: ast.NewInteger(new(big.Int).Set(lit.Num()))}
			}
			return a.atom("Zr", n)
		}
		return &ast.BinaryExpr{Op: n.Op, Left: a.abstract(n.Left), Right: a.abstract(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: a.abstract(n.Expr)}
	}
	return cloneExprAST(e)
}

// radicalSplit reduces p in y modulo y^2 = r: p = a0 + a1*y.
func radicalSplit(p *PolyMV, y string, r *RationalFunc) (a0, a1 *RationalFunc, ok bool) {
	a0, a1 = rationalZero, rationalZero
	if p == nil || p.IsZero() {
		return a0, a1, true
	}
	if !polyMVContainsVar(p, y) {
		return NewRationalFunc(p, polyOne), a1, true
	}
	coeffs, degree, ok := polyMVCoeffsByVar(p, y)
	if !ok {
		return nil, nil, false
	}
	for k := 0; k <= degree; k++ {
		if coeffs[k] == nil || coeffs[k].IsZero() {
			continue
		}
		term := NewRationalFunc(coeffs[k], polyOne).Mul(rationalFuncPow(r, k/2))
		if k%2 == 0 {
			a0 = a0.Add(term)
		} else {
			a1 = a1.Add(term)
		}
	}
	return a0, a1, true
}

// radicalMonomialTerm is one summand c * prod y_j^(s_j) of the normal form.
type radicalMonomialTerm struct {
	coefficient *RationalFunc
	exponents   []int
}

// radicalNormalForm expands f over the roots, in the order given. ok=false on a zero conjugate norm.
func radicalNormalForm(f *RationalFunc, roots []string, radicands map[string]*RationalFunc, exponents []int) ([]radicalMonomialTerm, bool) {
	f = f.Simplify()
	if f.IsZero() {
		return nil, true
	}
	if len(roots) == 0 {
		return []radicalMonomialTerm{{coefficient: f, exponents: append([]int(nil), exponents...)}}, true
	}
	y, r := roots[0], radicands[roots[0]]
	n0, n1, ok1 := radicalSplit(f.Num, y, r)
	d0, d1, ok2 := radicalSplit(f.Den, y, r)
	if !ok1 || !ok2 {
		return nil, false
	}
	var parts map[int]*RationalFunc
	switch {
	case d1.IsZero():
		if d0.IsZero() {
			return nil, false
		}
		parts = map[int]*RationalFunc{0: n0.Div(d0), 1: n1.Div(d0)}
	case d0.IsZero():
		// (n0 + n1*y)/(d1*y): the monomial denominator stays, n0/d1 * y^(-1) + n1/d1.
		parts = map[int]*RationalFunc{-1: n0.Div(d1), 0: n1.Div(d1)}
	default:
		norm := d0.Mul(d0).Sub(d1.Mul(d1).Mul(r)).Simplify()
		if norm.IsZero() {
			return nil, false
		}
		parts = map[int]*RationalFunc{
			0: n0.Mul(d0).Sub(n1.Mul(d1).Mul(r)).Div(norm),
			1: n1.Mul(d0).Sub(n0.Mul(d1)).Div(norm),
		}
	}
	var out []radicalMonomialTerm
	for _, s := range []int{-1, 0, 1} {
		part, present := parts[s]
		if !present || part.IsZero() {
			continue
		}
		terms, ok := radicalNormalForm(part, roots[1:], radicands, append(append([]int(nil), exponents...), s))
		if !ok {
			return nil, false
		}
		out = append(out, terms...)
	}
	return out, true
}

// radicalNormalFormTerms returns the pieces of the normal form as expressions in the integrand's own
// atoms, ok=false when there are fewer than two pieces or nothing can be said.
func radicalNormalFormTerms(parsed ast.Expr, variable string, params []string) ([]ast.Expr, bool) {
	a := newRadicalAbstraction(variable)
	abstracted := a.abstract(parsed)
	if len(a.roots) == 0 || len(a.roots) > radicalNormalFormMaxRoots {
		return nil, false
	}
	// Abstract the radicands before the builder is made: they may mint more opaque symbols, and the
	// builder reads a symbol as a free constant only when it is declared. They carry no square root
	// (squareRootRadicand), so a.roots is final here.
	radicands := make(map[string]ast.Expr, len(a.roots))
	for _, y := range a.roots {
		radicands[y] = a.abstract(a.values[y].(*ast.CallExpr).Args[0])
	}
	builderParams := append([]string(nil), a.syms...)
	sort.Strings(builderParams)
	b := NewFieldBuilderWithParams(variable, builderParams)
	f, err := b.BuildNormalized(abstracted)
	if err != nil || f == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, false
	}
	for _, y := range a.roots {
		r, err := b.BuildNormalized(radicands[y])
		if err != nil || r == nil || r.IsZero() || len(b.Field.Extensions) > 0 {
			return nil, false
		}
		a.radicand[y] = r
	}
	terms, ok := radicalNormalForm(f, a.roots, a.radicand, nil)
	if !ok || len(terms) < 2 || len(terms) > postFailureRewriteMaxTerms {
		return nil, false
	}
	out := make([]ast.Expr, 0, len(terms))
	for _, term := range terms {
		e := mustParseOrNil(term.coefficient.Simplify().String())
		if e == nil {
			return nil, false
		}
		for j, s := range term.exponents {
			root := cloneExprAST(a.values[a.roots[j]])
			switch s {
			case 1:
				e = ast.NewMul(e, root)
			case -1:
				e = &ast.BinaryExpr{Op: ast.BinaryDiv, Left: e, Right: root}
			}
		}
		for _, sym := range a.syms {
			if !strings.HasPrefix(sym, "Yr") {
				e = substituteSymbolAST(e, sym, a.values[sym])
			}
		}
		out = append(out, e)
	}
	return out, true
}

func radicalConjugateNormalFormAnswer(expr, variable string, params []string, share func(*IntegrateOptions)) (string, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", false
	}
	terms, ok := radicalNormalFormTerms(parsed, variable, params)
	if !ok {
		return "", "", false
	}
	answer, _, ok := postFailureIntegrateTerms(terms, variable, params, share)
	if !ok {
		return "", "", false
	}
	return answer, fmt.Sprintf("%d radical monomials", len(terms)), true
}
