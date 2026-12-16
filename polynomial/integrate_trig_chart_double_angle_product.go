package polynomial

// The double-angle product reading of the trigonometric linear-form chart (integrate_trig_linear_chart.go;
// Ferratica-69lb9, RUBI 6.7.1 (a+b*cosh(c+d*x)*sinh(c+d*x))^m and its circular twin
// (a+b*cos(c+d*x)*sin(c+d*x))^m).
//
// MATHEMATICS. For every complex u (NIST Handbook of Mathematical Functions (2010) 4.21.27)
//
//	sin(u) cos(u) = sin(2u)/2,
//
// an identity of values, so no branch is chosen: a power of a base that carries the product is the same power of
// the rewritten base. In the chart variable U = sin(u) the product is U*sqrt(1-U^2), which no linear form of the
// chart reads, while the rewritten base a + (b/2)*sin(2u) is one linear form in sin(2u). The chart reads the
// rewritten integrand, and its candidate is certified against the ORIGINAL integrand like every other reading
// (verifyHypergeometricAnswerByComplexAD and the independent refuter, trigLinearChartFallbackOutcome).
//
// The hyperbolic product cosh(u)*sinh(u) reaches this reading through the circular rotation
// (integrate_hyperbolic_circular_rotation.go: cosh(u)*sinh(u) = cos(iu)*(-i)*sin(iu)), whose rotated request is an
// outermost request of the chart; NIST 4.35.26, sinh(2u) = 2 sinh(u) cosh(u), is the same identity at iu. The
// hyperbolic double-angle route (integrate_hyperbolic_double_angle.go) makes the same rewrite on the hyperbolic
// integrand, but its image is an inner request, and the rotation of that image is nested one level further, where
// the chart does not run.
//
// SCOPE. The reading exists only when a pair sin(u), cos(u) (each to the first power, one product, the same
// argument) lies in the base of a power whose exponent is not an integer: a symbolic or non-integer rational
// exponent, sqrt or cbrt. An integer power of such a base is a polynomial in sin(u), cos(u), whose elementary
// antiderivative the exact core finds before any post-failure route runs, and a special-function reading must not
// compete there. When the reading exists, every pair of the integrand is rewritten, so that a cofactor
// sin(u)*cos(u) carries the argument 2u of the base too. A decline is "not handled", never a verdict.

import (
	"strings"

	"ferratica/ast"
)

// trigChartDoubleAngleProducts returns the integrand with every product sin(u)*cos(u) written sin(2*u)/2, when a
// pair lies in the base of a non-integer power (see the file comment); ok=false otherwise.
func trigChartDoubleAngleProducts(e ast.Expr, variable string) (ast.Expr, bool) {
	if !trigChartPairUnderNonIntegerPower(e, variable) {
		return nil, false
	}
	return trigChartRewriteSinCosPairs(e, variable)
}

// trigChartPairUnderNonIntegerPower reports a pair sin(u), cos(u) in the base of a power whose exponent is not an
// integer (a symbolic or non-integer rational exponent, or a sqrt or cbrt call).
func trigChartPairUnderNonIntegerPower(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found {
			return
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				if r, ok := ratOfExpr(v.Right); !ok || !r.IsInt() {
					if _, changed := trigChartRewriteSinCosPairs(v.Left, variable); changed {
						found = true
						return
					}
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				switch strings.ToLower(v.Callee.Name) {
				case "sqrt", "cbrt":
					if _, changed := trigChartRewriteSinCosPairs(v.Args[0], variable); changed {
						found = true
						return
					}
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// trigChartRewriteSinCosPairs replaces every pair sin(u), cos(u) of one product (each a factor to the first power,
// u the same argument and dependent on the variable) by sin(2*u)/2; changed=false when no pair was found.
func trigChartRewriteSinCosPairs(e ast.Expr, variable string) (ast.Expr, bool) {
	changed := false
	call := func(f ast.Expr, name string) *ast.CallExpr {
		if c, ok := f.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, name) && len(c.Args) == 1 && containsVariable(c.Args[0], variable) {
			return c
		}
		return nil
	}
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op != ast.BinaryMul {
				return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
			}
			var factors []ast.Expr
			var flatten func(ast.Expr)
			flatten = func(x ast.Expr) {
				if b, ok := x.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul {
					flatten(b.Left)
					flatten(b.Right)
					return
				}
				factors = append(factors, x)
			}
			flatten(v)
			used := make([]bool, len(factors))
			var out []ast.Expr
			for i, fi := range factors {
				if used[i] {
					continue
				}
				s := call(fi, "sin")
				if s == nil {
					continue
				}
				for j, fj := range factors {
					if used[j] {
						continue
					}
					if c := call(fj, "cos"); c != nil && sfbpKey(c.Args[0]) == sfbpKey(s.Args[0]) {
						used[i], used[j] = true, true
						out = append(out, ast.NewDiv(ast.NewCall("sin", ast.NewMul(itsNum(2), cloneExprAST(s.Args[0]))), itsNum(2)))
						changed = true
						break
					}
				}
			}
			for k, f := range factors {
				if !used[k] {
					out = append(out, walk(f))
				}
			}
			res := out[0]
			for _, f := range out[1:] {
				res = ast.NewMul(res, f)
			}
			return res
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		}
		return cloneExprAST(n)
	}
	out := walk(e)
	return out, changed
}
