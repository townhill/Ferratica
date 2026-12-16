package polynomial

// Log symbols and the expansion of the integrand in them (integrate_log_polylog.go): reading the
// derivative of a log call, finding the symbols of an expression, and expanding it as a sum of
// R(x) times a monomial in the symbols.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// lpRationalInX reports an expression that is a rational function of x: calls and non-integer powers
// must be free of x.
func lpRationalInX(e ast.Expr, variable string) bool {
	if !containsVariable(e, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return lpRationalInX(n.Expr, variable)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			k, ok := sfbpSmallInteger(n.Right)
			return ok && k >= -64 && k <= 64 && lpRationalInX(n.Left, variable)
		}
		return lpRationalInX(n.Left, variable) && lpRationalInX(n.Right, variable)
	}
	return false
}

// letters of the derivative of a log call; the symbol is refused unless D u has simple poles only.
func (e *lpEngine) makeSymbol(call ast.Expr) (*lpSymbol, bool) {
	ihlpSeedFactors(e, call)
	text := computeDerivative(call, e.variable)
	du, ok := sfbpParse(text)
	if !ok {
		return nil, false
	}
	du = e.tidy(du)
	dec, ok := e.decompose(du)
	if !ok || len(dec.poly) > 0 && !sfbpIsZero(dec.poly[len(dec.poly)-1]) {
		return nil, false
	}
	sym := &lpSymbol{call: call, du: du}
	for _, pole := range dec.poles {
		if len(pole.coefs) != 1 || pole.coefs[1] == nil {
			return nil, false
		}
		sym.letters = append(sym.letters, lpLetter{beta: pole.beta, n: pole.coefs[1], lin: pole.lin})
	}
	if len(sym.letters) == 0 {
		return nil, false
	}
	// D u as the sum of its letters, n_i/(x - beta_i): the same rational function, but with its linear factors
	// visible, so that the structural partial fractions (integrate_log_polylog_structural.go) can read a product
	// with it instead of the expanded fraction.
	var sum ast.Expr
	for _, let := range sym.letters {
		sum = sfbpAdd(sum, ast.NewDiv(cloneExprAST(let.n), ast.NewSub(e.x(), cloneExprAST(let.beta))))
	}
	sym.duSum = sum
	return sym, true
}

type lpTerm struct {
	exps []int
	coef ast.Expr
}

func (e *lpEngine) findSymbols(n ast.Expr) bool {
	switch v := n.(type) {
	case *ast.CallExpr:
		// atanh(g) and acoth(g) are symbols like log(g): opaque calls whose derivative D g/(1-g^2) is read
		// for its simple poles (inverse_hyperbolic_log_polylog.go, RUBI batch 26).
		if v.Callee != nil && (strings.EqualFold(v.Callee.Name, "log") || ihlpCallName(v.Callee.Name)) && len(v.Args) == 1 && containsVariable(v, e.variable) {
			key := sfbpKey(v)
			for _, s := range e.syms {
				if sfbpKey(s.call) == key {
					return true
				}
			}
			if len(e.syms) >= lpMaxSymbols || lpHasCall(v.Args[0]) || !lpRationalInXOrPower(v.Args[0], e.variable) {
				return false
			}
			sym, ok := e.makeSymbol(v)
			if !ok {
				lpDebug("symbol %s not read", formatExpr(v))
				return false
			}
			e.syms = append(e.syms, sym)
			return true
		}
		if containsVariable(v, e.variable) {
			return false
		}
		return true
	case *ast.BinaryExpr:
		return e.findSymbols(v.Left) && e.findSymbols(v.Right)
	case *ast.UnaryExpr:
		return e.findSymbols(v.Expr)
	}
	return true
}

func lpHasCall(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		return true
	case *ast.BinaryExpr:
		return lpHasCall(n.Left) || lpHasCall(n.Right)
	case *ast.UnaryExpr:
		return lpHasCall(n.Expr)
	}
	return false
}

// lpRationalInXOrPower allows powers with symbolic exponents of x-dependent bases (log(c*(d+e*x)^n)).
func lpRationalInXOrPower(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.Symbol, *ast.NumberLiteral:
		return true
	case *ast.UnaryExpr:
		return lpRationalInXOrPower(n.Expr, variable)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Right, variable) {
			return false
		}
		return lpRationalInXOrPower(n.Left, variable) && lpRationalInXOrPower(n.Right, variable)
	}
	return false
}

func (e *lpEngine) symbolIndex(n ast.Expr) int {
	if c, ok := n.(*ast.CallExpr); ok {
		key := sfbpKey(c)
		for i, s := range e.syms {
			if sfbpKey(s.call) == key {
				return i
			}
		}
	}
	return -1
}

func (e *lpEngine) unit() lpTerm { return lpTerm{exps: make([]int, len(e.syms)), coef: sfbpOne()} }

func lpExpKey(exps []int) string { return fmt.Sprint(exps) }

func (e *lpEngine) mulTerms(a, b map[string]lpTerm) (map[string]lpTerm, bool) {
	out := map[string]lpTerm{}
	for _, ta := range a {
		for _, tb := range b {
			exps := make([]int, len(ta.exps))
			w := 0
			for i := range exps {
				exps[i] = ta.exps[i] + tb.exps[i]
				w += exps[i]
			}
			if w > lpMaxWeight {
				return nil, false
			}
			term := ast.Expr(ast.NewMul(cloneExprAST(ta.coef), cloneExprAST(tb.coef)))
			k := lpExpKey(exps)
			if prev, ok := out[k]; ok {
				out[k] = lpTerm{exps: exps, coef: ast.NewAdd(prev.coef, term)}
			} else {
				out[k] = lpTerm{exps: exps, coef: term}
			}
		}
	}
	return out, true
}

func (e *lpEngine) expand(n ast.Expr) (map[string]lpTerm, bool) {
	if idx := e.symbolIndex(n); idx >= 0 {
		t := e.unit()
		t.exps[idx] = 1
		return map[string]lpTerm{lpExpKey(t.exps): t}, true
	}
	if !lpMentionsSymbol(e, n) {
		t := e.unit()
		t.coef = cloneExprAST(n)
		return map[string]lpTerm{lpExpKey(t.exps): t}, true
	}
	switch v := n.(type) {
	case *ast.UnaryExpr:
		in, ok := e.expand(v.Expr)
		if !ok {
			return nil, false
		}
		if v.Op != ast.UnaryMinus {
			return in, true
		}
		out := map[string]lpTerm{}
		for k, t := range in {
			out[k] = lpTerm{exps: t.exps, coef: sfbpNegate(t.coef)}
		}
		return out, true
	case *ast.BinaryExpr:
		switch v.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, ok1 := e.expand(v.Left)
			r, ok2 := e.expand(v.Right)
			if !ok1 || !ok2 {
				return nil, false
			}
			out := map[string]lpTerm{}
			for k, t := range l {
				out[k] = t
			}
			for k, t := range r {
				c := t.coef
				if v.Op == ast.BinarySub {
					c = sfbpNegate(c)
				}
				if prev, ok := out[k]; ok {
					out[k] = lpTerm{exps: t.exps, coef: ast.NewAdd(prev.coef, c)}
				} else {
					out[k] = lpTerm{exps: t.exps, coef: c}
				}
			}
			return out, true
		case ast.BinaryMul:
			l, ok1 := e.expand(v.Left)
			r, ok2 := e.expand(v.Right)
			if !ok1 || !ok2 {
				return nil, false
			}
			return e.mulTerms(l, r)
		case ast.BinaryDiv:
			if lpMentionsSymbol(e, v.Right) {
				return nil, false
			}
			l, ok := e.expand(v.Left)
			if !ok {
				return nil, false
			}
			out := map[string]lpTerm{}
			for k, t := range l {
				out[k] = lpTerm{exps: t.exps, coef: ast.NewDiv(t.coef, cloneExprAST(v.Right))}
			}
			return out, true
		case ast.BinaryPow:
			k, ok := sfbpSmallInteger(v.Right)
			if !ok || k < 1 || k > lpMaxWeight {
				return nil, false
			}
			base, ok := e.expand(v.Left)
			if !ok {
				return nil, false
			}
			out := map[string]lpTerm{lpExpKey(e.unit().exps): e.unit()}
			for i := int64(0); i < k; i++ {
				if out, ok = e.mulTerms(out, base); !ok {
					return nil, false
				}
			}
			return out, true
		}
	}
	return nil, false
}

func lpMentionsSymbol(e *lpEngine, n ast.Expr) bool {
	if e.symbolIndex(n) >= 0 {
		return true
	}
	switch v := n.(type) {
	case *ast.CallExpr:
		for _, a := range v.Args {
			if lpMentionsSymbol(e, a) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return lpMentionsSymbol(e, v.Left) || lpMentionsSymbol(e, v.Right)
	case *ast.UnaryExpr:
		return lpMentionsSymbol(e, v.Expr)
	}
	return false
}

func (e *lpEngine) monomial(exps []int) ast.Expr {
	var out ast.Expr = sfbpOne()
	for i, p := range exps {
		if p == 0 {
			continue
		}
		var f ast.Expr = cloneExprAST(e.syms[i].call)
		if p != 1 {
			f = ast.NewPower(f, ast.NewInteger(big.NewInt(int64(p))))
		}
		out = ast.NewMul(out, f)
	}
	return out
}
