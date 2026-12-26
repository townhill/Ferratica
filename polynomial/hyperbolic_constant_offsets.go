package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// Constant offsets beside hyperbolic calls (Ferratica-ouwe9, review 4).
//
// THE GAP. The hyperbolic phase writes a call of k*x through one generator E = exp(g*x)
// (RewriteHyperbolicToExponential) and reuses a written exponential only when its operand is c*x
// (findReusableHyperbolicExp). A written exp(x+1) is adjoined first, as its own generator
// t = exp(x+1). The phase then adjoins E = exp(x) below it, and t = exp(1)*E is no longer a monomial
// over the tower below it: by the structure theorem (Bronstein, Symbolic Integration I, Thm 9.3.1 and
// Cor 9.3.1, printed pp.283-285) exp(x+1) is algebraic over a field that contains exp(x). The
// rewrite's certificate refuses that tower (hyperbolic_rewrite_certificate.go), the placeholder
// stays, and Integrate declines (hyperbolicPlaceholderDecline). So exp(x+1)*sinh(x) + 1/x, which
// main answered over the dependent tower, was undecided. A call with an offset, cosh(x+1), is not
// rewritten at all: normalizeHyperbolicArgs refuses a constant term.
//
// THE REWRITE. exp(u + c) = exp(c)*exp(u) for all complex u and c, so the rewrite is exact on every
// branch (as for rewriteExpToPrimitiveGenerator). The hyperbolic functions of u + c are then rational
// in exp(c), exp(u) and exp(-u), from their definitions sinh w = (e^w - e^-w)/2, cosh w = (e^w + e^-w)/2,
// tanh, coth, sech, csch from them (NIST Handbook 4.28.1-4.28.7), with e^(u+c) = exp(c)*exp(u) and
// e^-(u+c) = exp(-u)/exp(c). exp(-c) is written 1/exp(c), so the builder makes exp(c) one constant
// symbol (expOfConstantFactor) and exp(c)*exp(-c) = 1 holds in the field's own arithmetic, instead of
// two unrelated constants.
//
// SCOPE. Only an expression with a hyperbolic call of k*x is rewritten, and only a call whose
// argument is u + c with u a nonzero rational multiple of the variable and c a summand free of it: the
// operands the hyperbolic phase handles (parseAffineArg) up to the constant. Any other exponential is
// adjoined by the builder, which already folds a constant offset into a generator it has
// (reuseDependentExp). The constant part is found in the written sum, through products and quotients
// by factors free of the variable: x + 1, a + 2*x and (x+1)/2 are split, but exp(x*(1 + 1/x)) is not.

// splitConstantOffsetsBesideHyperbolicCalls returns expr with every exp, sinh, cosh, tanh, coth, sech
// and csch of u + c (u = k*x, c constant, k rational) rewritten as above, when expr has a hyperbolic
// call of k*x; otherwise expr itself. A shifted call alone already uses the exponential
// definition in buildSymbolicHyperbolic. Splitting it early can separate the two spellings of
// the same argument, e.g. tan(sinh(u)) and tan((exp(u)-exp(-u))/2), u = 2*x+1.
func (fb *FieldBuilder) splitConstantOffsetsBesideHyperbolicCalls(expr ast.Expr) ast.Expr {
	if fb == nil || fb.baseVar == "" || expr == nil {
		return expr
	}
	x := fb.baseVar
	needed := false
	mapExprAST(expr, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 && isHyperbolicName(call.Callee.Name) {
			if k, ok := rationalMultipleOfVariable(call.Args[0], x); ok && k.Sign() != 0 {
				needed = true
			}
		}
		return n
	})
	if !needed {
		return expr
	}
	return mapExprAST(expr, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			return n
		}
		if split, ok := splitOffsetCall(strings.ToLower(strings.TrimSpace(call.Callee.Name)), call.Args[0], x); ok {
			return split
		}
		return n
	})
}

// splitOffsetCall rewrites name(u + c) when name is exp or a hyperbolic function, u a nonzero rational
// multiple of x and c a nonzero constant.
func splitOffsetCall(name string, arg ast.Expr, x string) (ast.Expr, bool) {
	if name != "exp" && !isHyperbolicName(name) {
		return nil, false
	}
	u, c := splitConstantSummands(arg, x)
	if u == nil || c == nil {
		return nil, false
	}
	if k, ok := rationalMultipleOfVariable(u, x); !ok || k.Sign() == 0 {
		return nil, false
	}
	if v, numeric := evalNumericRationalConstant(c); numeric && v.Sign() == 0 {
		return nil, false
	}
	expC := func() ast.Expr { return ast.NewCall("exp", cloneExprAST(c)) }
	ep := func() ast.Expr { return ast.NewMul(expC(), ast.NewCall("exp", cloneExprAST(u))) }
	if name == "exp" {
		return ep(), true
	}
	em := func() ast.Expr {
		return ast.NewDiv(ast.NewCall("exp", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(u)}), expC())
	}
	return hyperbolicFromExponentials(name, ep, em)
}

// splitConstantSummands splits e into u + c, where c collects the summands free of x and u the rest,
// distributing products and quotients by a factor free of x over a sum. A nil part is absent.
func splitConstantSummands(e ast.Expr, x string) (u, c ast.Expr) {
	if !containsVariable(e, x) {
		return nil, e
	}
	switch t := e.(type) {
	case *ast.UnaryExpr:
		iu, ic := splitConstantSummands(t.Expr, x)
		if t.Op == ast.UnaryMinus {
			return negatedPart(iu), negatedPart(ic)
		}
		return iu, ic
	case *ast.BinaryExpr:
		switch t.Op {
		case ast.BinaryAdd, ast.BinarySub:
			lu, lc := splitConstantSummands(t.Left, x)
			ru, rc := splitConstantSummands(t.Right, x)
			return combinedPart(t.Op, lu, ru), combinedPart(t.Op, lc, rc)
		case ast.BinaryMul:
			if !containsVariable(t.Left, x) {
				ru, rc := splitConstantSummands(t.Right, x)
				return scaledPart(ru, t.Left, ast.BinaryMul, true), scaledPart(rc, t.Left, ast.BinaryMul, true)
			}
			if !containsVariable(t.Right, x) {
				lu, lc := splitConstantSummands(t.Left, x)
				return scaledPart(lu, t.Right, ast.BinaryMul, false), scaledPart(lc, t.Right, ast.BinaryMul, false)
			}
		case ast.BinaryDiv:
			if !containsVariable(t.Right, x) {
				lu, lc := splitConstantSummands(t.Left, x)
				return scaledPart(lu, t.Right, ast.BinaryDiv, false), scaledPart(lc, t.Right, ast.BinaryDiv, false)
			}
		}
	}
	return e, nil
}

func negatedPart(p ast.Expr) ast.Expr {
	if p == nil {
		return nil
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: p}
}

// combinedPart is l + r or l - r, either part possibly absent.
func combinedPart(op ast.BinaryOp, l, r ast.Expr) ast.Expr {
	switch {
	case r == nil:
		return l
	case l == nil && op == ast.BinarySub:
		return negatedPart(r)
	case l == nil:
		return r
	}
	return &ast.BinaryExpr{Op: op, Left: l, Right: r}
}

// scaledPart is k*p (factorFirst), p*k or p/k, and absent with p.
func scaledPart(p, k ast.Expr, op ast.BinaryOp, factorFirst bool) ast.Expr {
	if p == nil {
		return nil
	}
	if factorFirst {
		return &ast.BinaryExpr{Op: op, Left: cloneExprAST(k), Right: p}
	}
	return &ast.BinaryExpr{Op: op, Left: p, Right: cloneExprAST(k)}
}

// rationalMultipleOfVariable returns k when e is k*x with k rational, written as a sum, product or
// quotient of x and rational numbers.
func rationalMultipleOfVariable(e ast.Expr, x string) (*big.Rat, bool) {
	switch t := e.(type) {
	case *ast.Symbol:
		if t.Name == x {
			return big.NewRat(1, 1), true
		}
	case *ast.UnaryExpr:
		k, ok := rationalMultipleOfVariable(t.Expr, x)
		if !ok {
			return nil, false
		}
		if t.Op == ast.UnaryMinus {
			return new(big.Rat).Neg(k), true
		}
		return k, true
	case *ast.BinaryExpr:
		return rationalMultipleOfVariableBinary(t, x)
	}
	return nil, false
}

func rationalMultipleOfVariableBinary(t *ast.BinaryExpr, x string) (*big.Rat, bool) {
	switch t.Op {
	case ast.BinaryAdd, ast.BinarySub:
		l, okL := rationalMultipleOfVariable(t.Left, x)
		r, okR := rationalMultipleOfVariable(t.Right, x)
		if !okL || !okR {
			return nil, false
		}
		if t.Op == ast.BinarySub {
			return new(big.Rat).Sub(l, r), true
		}
		return new(big.Rat).Add(l, r), true
	case ast.BinaryMul:
		if n, ok := evalNumericRationalConstant(t.Left); ok {
			if k, okK := rationalMultipleOfVariable(t.Right, x); okK {
				return new(big.Rat).Mul(n, k), true
			}
		}
		if n, ok := evalNumericRationalConstant(t.Right); ok {
			if k, okK := rationalMultipleOfVariable(t.Left, x); okK {
				return new(big.Rat).Mul(k, n), true
			}
		}
	case ast.BinaryDiv:
		if n, ok := evalNumericRationalConstant(t.Right); ok && n.Sign() != 0 {
			if k, okK := rationalMultipleOfVariable(t.Left, x); okK {
				return new(big.Rat).Quo(k, n), true
			}
		}
	}
	return nil, false
}
