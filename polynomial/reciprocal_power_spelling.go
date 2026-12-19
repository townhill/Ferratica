package polynomial

// Quotients spelled as negative powers. The OpenSymbolicRules integrands of casbench bench H write every quotient
// as a product with a factor (...)^((-1)), N*(D)^(-1) for N/D, and several routes recognize a quotient only by its
// "/" (bench H rubi_4_1_4_2_r29: (A+B*sin(u)+C*sin(u)^2)*((a+b*sin(u))*(c+d*sin(u)))^(-1) was undecided after 20 s
// while the same integrand written with "/" is answered at once). For an integer k, X^(-k) = 1/X^k identically, so
// moving such a factor of a product into a denominator changes the spelling and nothing else. Only factors of that
// form move: a quotient the user wrote with "/" and every other factor keep their shape, so integrands already
// spelled with "/" are left exactly as they are. Two more spellings are kept:
//   - a factor free of the variable (e^(-2)*x^2): no route reads a constant coefficient by its "/", and the answer
//     is rendered back in the request's spelling;
//   - a product that also has a fractional negative power ((1+k*u)^(-2)*(u-1)^(-1/2)*(u-t)^(-1/2)): moving only its
//     integer powers would leave a mixed spelling, which routes the power-product readers (AppellF1 of three linear
//     factors) no longer see and the core reaches only by a slower path. Neither bench H nor RUBI writes one.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// negativeIntegerPowerBase returns X and k for X^(-k) with k a positive integer literal and X depending on the
// variable.
func negativeIntegerPowerBase(e ast.Expr, variable string) (ast.Expr, *big.Int, bool) {
	pow, ok := e.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow || !containsVariable(pow.Left, variable) {
		return nil, nil, false
	}
	k, ok := rationalLiteralValue(pow.Right)
	if !ok || !k.IsInt() || k.Sign() >= 0 {
		return nil, nil, false
	}
	return pow.Left, new(big.Int).Neg(k.Num()), true
}

// isFractionalNegativePower reports X^r with r a negative rational literal that is not an integer.
func isFractionalNegativePower(e ast.Expr) bool {
	pow, ok := e.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return false
	}
	r, ok := rationalLiteralValue(pow.Right)
	return ok && r.Sign() < 0 && !r.IsInt()
}

// quotientOfNegativePowers rewrites e bottom-up: a product chain with factors X^(-k) becomes N/D, with the other
// factors (in their order) in N and the X^k in D; a lone X^(-k) becomes 1/X^k. changed reports any rewrite.
func quotientOfNegativePowers(e ast.Expr, variable string) (out ast.Expr, changed bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, c := quotientOfNegativePowers(n.Expr, variable)
		if !c {
			return e, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		any := false
		for i, a := range n.Args {
			var c bool
			args[i], c = quotientOfNegativePowers(a, variable)
			any = any || c
		}
		if !any {
			return e, false
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul {
			var factors []ast.Expr
			var flatten func(ast.Expr)
			flatten = func(f ast.Expr) {
				if m, ok := f.(*ast.BinaryExpr); ok && m.Op == ast.BinaryMul {
					flatten(m.Left)
					flatten(m.Right)
					return
				}
				factors = append(factors, f)
			}
			flatten(n)
			mixed := false
			for _, f := range factors {
				mixed = mixed || isFractionalNegativePower(f)
			}
			var num, den []ast.Expr
			any := false
			for _, f := range factors {
				if base, k, ok := negativeIntegerPowerBase(f, variable); ok {
					b, c := quotientOfNegativePowers(base, variable)
					if mixed {
						// The power keeps its place and its exponent; only its base is read.
						any = any || c
						num = append(num, &ast.BinaryExpr{Op: ast.BinaryPow, Left: b, Right: f.(*ast.BinaryExpr).Right})
						continue
					}
					den = append(den, positiveIntegerPower(b, k))
					any = true
					continue
				}
				g, c := quotientOfNegativePowers(f, variable)
				any = any || c
				num = append(num, g)
			}
			if !any {
				return e, false
			}
			if len(den) == 0 {
				return productOf(num), true
			}
			return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: productOf(num), Right: productOf(den)}, true
		}
		if base, k, ok := negativeIntegerPowerBase(n, variable); ok {
			b, _ := quotientOfNegativePowers(base, variable)
			return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: ast.NewNumberLiteral(big.NewRat(1, 1)), Right: positiveIntegerPower(b, k)}, true
		}
		left, cl := quotientOfNegativePowers(n.Left, variable)
		right, cr := quotientOfNegativePowers(n.Right, variable)
		if !cl && !cr {
			return e, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	}
	return e, false
}

// positiveIntegerPower is b^k, or b itself for k = 1.
func positiveIntegerPower(b ast.Expr, k *big.Int) ast.Expr {
	if k.Cmp(big.NewInt(1)) == 0 {
		return b
	}
	return &ast.BinaryExpr{Op: ast.BinaryPow, Left: b, Right: ast.NewNumberLiteral(new(big.Rat).SetInt(k))}
}

// productOf is the left-associated product of fs without factors equal to the literal 1, or 1 for none.
func productOf(fs []ast.Expr) ast.Expr {
	var out ast.Expr
	for _, f := range fs {
		if isRationalOneLiteral(f) {
			continue
		}
		if out == nil {
			out = f
			continue
		}
		out = &ast.BinaryExpr{Op: ast.BinaryMul, Left: out, Right: f}
	}
	if out == nil {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	return out
}

// rewriteNegativePowersAsQuotients is quotientOfNegativePowers on the text of a request in variable; ok is false
// when nothing changes.
func rewriteNegativePowersAsQuotients(expr, variable string) (string, bool) {
	if !strings.Contains(expr, "^") || !strings.Contains(expr, "-") {
		return "", false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	out, changed := quotientOfNegativePowers(parsed, variable)
	if !changed {
		return "", false
	}
	return strings.TrimSpace(formatExpr(out)), true
}
