package polynomial

// Changes of variable that feed the trig linear-form chart (integrate_trig_linear_chart.go).
//
//  1. SUM SPLIT. A factor (c_1 + c_2*G_2 + ...)^k, k an integer in 2..4, whose terms are x-free constants times
//     powers of one trig function (a + b*sin(u)^n)^3 * tan(u)^m, is expanded EXACTLY (multinomial theorem)
//     into a sum of products, and each product (sin(u)^(k*n+m) * cos(u)^(-m), ...) is integrated by the chart. The
//     antiderivative of a sum is the sum of the antiderivatives; every summand is certified by the
//     caller's certificate as part of the total, against the ORIGINAL integrand.
//
//  2. POWER SUBSTITUTION t = x^n. For an integrand (e*x)^(n-1) * F(x^n) (n an x-free exponent, symbolic or
//     rational, F containing x only through x^n), with D t = n*x^(n-1), the chain rule gives
//     int (e x)^(n-1) F(x^n) dx = unit * H(x^n), H' = F(t), unit = integrand/(n*x^(n-1)*F(x^n)) =
//     e^(n-1) (e x)^(n-1)/((e x)^(n-1)...) i.e. a ratio of two powers of one value, whose logarithmic
//     derivative is zero, hence locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30). H is the
//     chart's primitive of F(t) in the variable t, so int (e x)^(n-1) (b sin(c+d x^n))^p dx is answered
//     through int (b sin(c+d t))^p dt.

import (
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
)

// trigChartSumSplitPieces expands the first suitable sum power of expr into the pieces' integrands.
func trigChartSumSplitPieces(expr ast.Expr, variable string) ([]ast.Expr, bool) {
	nums, dens, _ := collectMulFactors(expr)
	for i, f := range nums {
		base, k := f, big.NewRat(1, 1)
		if pow, ok := f.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
			kk, isRat := evalNumericRationalConstant(pow.Right)
			if !isRat || !kk.IsInt() || kk.Sign() <= 0 || kk.Cmp(big.NewRat(4, 1)) > 0 {
				continue
			}
			base, k = pow.Left, kk
		}
		if !exprDependsOnVariable(base, variable) {
			continue
		}
		terms := trigChartFlattenSum(base)
		if len(terms) < 2 || len(terms) > 3 {
			continue
		}
		type piece struct {
			count int64
			term  ast.Expr
		}
		acc := map[string]*piece{"": {1, ast.NewNumberLiteral(big.NewRat(1, 1))}}
		for step := int64(0); step < k.Num().Int64(); step++ {
			next := map[string]*piece{}
			for _, pc := range acc {
				for _, t := range terms {
					prod := ast.Expr(ast.NewMul(cloneExprAST(pc.term), cloneExprAST(t)))
					key := formatExpr(prod)
					if ex, ok := next[key]; ok {
						ex.count += pc.count
					} else {
						next[key] = &piece{pc.count, prod}
					}
				}
			}
			acc = next
		}
		var out []ast.Expr
		for _, pc := range acc {
			rest := []ast.Expr{}
			for j, g := range nums {
				if j == i {
					rest = append(rest, ast.NewMul(ast.NewNumberLiteral(big.NewRat(pc.count, 1)), cloneExprAST(pc.term)))
				} else {
					rest = append(rest, cloneExprAST(g))
				}
			}
			var num ast.Expr = multiplyExprs(rest)
			if len(dens) > 0 {
				num = ast.NewDiv(num, multiplyExprs(trigChartCloneList(dens)))
			}
			out = append(out, num)
		}
		return out, len(out) > 0
	}
	return nil, false
}

func trigChartFlattenSum(e ast.Expr) []ast.Expr {
	if b, ok := e.(*ast.BinaryExpr); ok {
		switch b.Op {
		case ast.BinaryAdd:
			return append(trigChartFlattenSum(b.Left), trigChartFlattenSum(b.Right)...)
		case ast.BinarySub:
			r := trigChartFlattenSum(b.Right)
			for i := range r {
				r[i] = negateExprAST(r[i])
			}
			return append(trigChartFlattenSum(b.Left), r...)
		}
	}
	return []ast.Expr{e}
}

// trigChartSumSplitAnswer integrates every piece of the sum split with the chart and adds the answers.
func trigChartSumSplitAnswer(expr ast.Expr, variable string, params []string) (string, bool) {
	pieces, ok := trigChartSumSplitPieces(expr, variable)
	if !ok {
		return "", false
	}
	var total ast.Expr
	for _, piece := range pieces {
		var parsed ast.Expr
		if answer, ok := trigLinearChartPrimitive(piece, variable, params, false); ok {
			var err error
			if parsed, err = parseStandaloneExpr(answer); err != nil {
				return "", false
			}
		} else {
			// A piece that is a rational/elementary member (a^2*tan(u)^3): the ordinary pipeline, as a nested request.
			engine := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
			elem, ok := engine.elementary(engine.tidy(piece))
			if !ok {
				return "", false
			}
			parsed = elem
		}
		if total == nil {
			total = parsed
		} else {
			total = ast.NewAdd(total, parsed)
		}
	}
	return formatExpr(total), true
}

// trigChartPowerSubstitutionAnswer is item 2 of the header.
func trigChartPowerSubstitutionAnswer(expr ast.Expr, variable string, params []string) (string, bool) {
	nums, dens, _ := collectMulFactors(expr)
	if len(dens) > 0 {
		return "", false
	}
	// The factor (k*x)^q or x^q with q symbolic or rational and not an integer-free-of-n shape.
	idx, q := -1, expForm{}
	for i, f := range nums {
		pow, ok := f.(*ast.BinaryExpr)
		if !ok || pow.Op != ast.BinaryPow || exprDependsOnVariable(pow.Right, variable) {
			continue
		}
		if trigChartIsScaledVariable(pow.Left, variable) {
			if form, ok := parseExpForm(pow.Right); ok {
				idx, q = i, form
				break
			}
		}
	}
	if idx < 0 {
		return "", false
	}
	// n = q+1 must be the exponent of x in the rest.
	n := q.plusConst(big.NewRat(1, 1))
	if n.isZero() || n.isRationalInteger() && n.plusConst(big.NewRat(-1, 1)).isZero() {
		return "", false
	}
	tName := freshVariableName("T", expr)
	tSym := ast.NewVar(tName)
	xPow := ast.NewPower(ast.NewVar(variable), n.expr())
	var rest []ast.Expr
	for j, g := range nums {
		if j != idx {
			rest = append(rest, cloneExprAST(g))
		}
	}
	image := trigChartReplacePower(multiplyExprs(rest), variable, formatExpr(xPow), tSym)
	if exprDependsOnVariable(image, variable) {
		return "", false
	}
	inner, ok := trigLinearChartPrimitive(image, tName, append(append([]string(nil), params...), n.paramNames()...), false)
	if !ok {
		return "", false
	}
	h, err := parseStandaloneExpr(inner)
	if err != nil {
		return "", false
	}
	h = substituteSymbolAST(h, tName, xPow)
	imageX := substituteSymbolAST(cloneExprAST(image), tName, cloneExprAST(xPow))
	derivative := ast.NewMul(n.expr(), ast.NewPower(ast.NewVar(variable), q.expr()))
	unit := ast.NewDiv(cloneExprAST(expr), ast.NewMul(derivative, imageX))
	return formatExpr(rewriteNeutralElements(ast.NewMul(unit, h))), true
}

func (f expForm) paramNames() []string { return nil }

func trigChartIsScaledVariable(e ast.Expr, variable string) bool {
	if s, ok := e.(*ast.Symbol); ok {
		return s.Name == variable
	}
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul {
		l, r := exprDependsOnVariable(b.Left, variable), exprDependsOnVariable(b.Right, variable)
		if l && !r {
			return trigChartIsScaledVariable(b.Left, variable)
		}
		if r && !l {
			return trigChartIsScaledVariable(b.Right, variable)
		}
	}
	return false
}

// trigChartReplacePower replaces every subexpression whose printed form is key by sym.
func trigChartReplacePower(e ast.Expr, variable, key string, sym ast.Expr) ast.Expr {
	if formatExpr(e) == key {
		return cloneExprAST(sym)
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: trigChartReplacePower(n.Expr, variable, key, sym)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: trigChartReplacePower(n.Left, variable, key, sym), Right: trigChartReplacePower(n.Right, variable, key, sym)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = trigChartReplacePower(a, variable, key, sym)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

var _ = os.Getenv
var _ = strings.TrimSpace

func trigChartCloneList(in []ast.Expr) []ast.Expr {
	out := make([]ast.Expr, len(in))
	for i, e := range in {
		out[i] = cloneExprAST(e)
	}
	return out
}
