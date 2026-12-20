package polynomial

// Euler-Cauchy equations of any order,
//
//	a_n*x^n*y^(n) + ... + a_1*x*y' + a_0*y = f(x)     (a_k rational, a_n != 0),
//
// and their multiples by a function of x.
//
// Sources, read on the rendered pages:
//
//   - E. Kreyszig, Advanced Engineering Mathematics, 10th ed. (2011), sec. 2.5 (pp. 71-73): the
//     order-two equation, y = x^m and the auxiliary equation (2), the basis x^m1, x^m2 for real
//     different roots, (c1 + c2*ln x)*x^m for a double root (6), and
//     x^a*(A*cos(b*ln x) + B*sin(b*ln x)) for complex roots a +- b*i (8), all for x > 0.
//     Problem set 2.5, team project 20(d): x = e^t turns the equation into one with constant
//     coefficients. Sec. 3.2, Example 4 (p. 108): order three by y = x^m. Sec. 3.3, Example 2
//     (p. 119): x^3*y''' - 3*x^2*y'' + 6*x*y' - 6*y = x^4*ln x has the particular solution
//     x^4*(ln x - 11/6)/6, which is a test here.
//
// The book treats the repeated and complex roots at order two only. For order n this file uses
// the substitution of project 20(d): with x = e^s and T = d/ds,
//
//	x^k * d^k/dx^k = T*(T - 1)*...*(T - k + 1),
//
// which follows from x*d/dx = T by induction on k (x^(k+1)*D^(k+1) = (T - k)*x^k*D^k). The
// equation becomes Q(T)y = f(e^s) with Q(m) = sum a_k*m*(m-1)*...*(m-k+1), the auxiliary
// polynomial that y = x^m gives directly. It is then solved as a constant-coefficient equation
// in s (dsolve_linear_cc.go) and s = log(x) is put back. That identity is this file's own
// derivation, so nothing rests on it alone: the caller checks every printed solution against
// the equation as it was entered.

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
)

// dsolveEulerCauchyCoefficients returns the rational a_k for which the equation is a multiple
// of sum a_k*x^k*y^(k), with a_n = 1.
func dsolveEulerCauchyCoefficients(part dsolveLinearComponent, order int, variable string) ([]*big.Rat, bool) {
	lead := part.coeffs[order]
	if lead == nil {
		return nil, false
	}
	x := &ast.Symbol{Name: variable}
	coeffs := make([]*big.Rat, order+1)
	for k := 0; k <= order; k++ {
		if part.coeffs[k] == nil {
			coeffs[k] = new(big.Rat)
			continue
		}
		// a_k(x)*x^(n-k)/a_n(x) must be a number.
		ratio := ast.Expr(&ast.BinaryExpr{Op: ast.BinaryDiv, Left: cloneExprAST(part.coeffs[k]), Right: cloneExprAST(lead)})
		if k < order {
			power := &ast.BinaryExpr{Op: ast.BinaryPow, Left: x, Right: &ast.NumberLiteral{Value: big.NewRat(int64(order-k), 1)}}
			ratio = &ast.BinaryExpr{Op: ast.BinaryMul, Left: ratio, Right: power}
		}
		r, ok := dsolveParseRat(simplifyStandaloneFormattedExpr(ratio, variable))
		if !ok {
			return nil, false
		}
		coeffs[k] = r
	}
	return coeffs, true
}

// dsolveEulerCauchyAuxiliary is Q(m) = sum a_k*m*(m-1)*...*(m-k+1), lowest degree first.
func dsolveEulerCauchyAuxiliary(coeffs []*big.Rat) []*big.Rat {
	q := []*big.Rat{new(big.Rat)}
	falling := []*big.Rat{big.NewRat(1, 1)} // m*(m-1)*...*(m-k+1)
	for k, a := range coeffs {
		if k > 0 {
			falling = dsRPMul(falling, []*big.Rat{big.NewRat(int64(1-k), 1), big.NewRat(1, 1)})
		}
		for len(q) < len(falling) {
			q = append(q, new(big.Rat))
		}
		for i, c := range falling {
			q[i].Add(q[i], new(big.Rat).Mul(a, c))
		}
	}
	return q
}

// dsolveEulerCauchyBasisTexts are the basis functions for the roots of the auxiliary
// polynomial: x^r*log(x)^j for a real root r, and x^a*cos(b*log(x))*log(x)^j with its sine for
// a pair a +- b*i, j below the multiplicity.
func dsolveEulerCauchyBasisTexts(roots []dsCCRoot, variable string) []string {
	logText := "log(" + variable + ")"
	var basis []string
	for _, r := range roots {
		// An exponent that is not rational is written exp(r*log(x)): the same function for
		// x > 0, and one the checker can differentiate.
		power := "exp(" + dsTimesVar(r.re, logText) + ")"
		if r.reRat != nil {
			power = variable + "^(" + r.re + ")"
			switch {
			case r.reRat.Sign() == 0:
				power = ""
			case r.reRat.Cmp(big.NewRat(1, 1)) == 0:
				power = variable
			case r.reRat.IsInt() && r.reRat.Sign() > 0:
				power = variable + "^" + r.reRat.Num().String()
			}
		}
		arg := ""
		if r.isPair() {
			arg = dsTimesVar(r.im, logText)
		}
		for j := 0; j < r.mult; j++ {
			var factors []string
			if power != "" {
				factors = append(factors, power)
			}
			logs := ""
			switch {
			case j == 1:
				logs = logText
			case j > 1:
				logs = fmt.Sprintf("%s^%d", logText, j)
			}
			join := func(extra string) string {
				all := append([]string(nil), factors...)
				if extra != "" {
					all = append(all, extra)
				}
				if logs != "" {
					all = append(all, logs)
				}
				if len(all) == 0 {
					return "1"
				}
				return strings.Join(all, "*")
			}
			if r.isPair() {
				basis = append(basis, join("cos("+arg+")"), join("sin("+arg+")"))
			} else {
				basis = append(basis, join(""))
			}
		}
	}
	return basis
}

// dsolveEulerCauchyToLog rewrites an expression in x as one in s, where x = exp(s): log(x) is
// s, a power x^c with c free of x is exp(c*s), and x elsewhere is exp(s).
func dsolveEulerCauchyToLog(e ast.Expr, variable, s string) ast.Expr {
	sym := func() ast.Expr { return &ast.Symbol{Name: s} }
	expOf := func(arg ast.Expr) ast.Expr {
		return &ast.CallExpr{Callee: &ast.Symbol{Name: "exp"}, Args: []ast.Expr{arg}}
	}
	isVar := func(e ast.Expr) bool {
		v, ok := e.(*ast.Symbol)
		return ok && v.Name == variable
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return expOf(sym())
		}
		return n
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: dsolveEulerCauchyToLog(n.Expr, variable, s)}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && isVar(n.Left) && !containsVariable(n.Right, variable) {
			return expOf(&ast.BinaryExpr{Op: ast.BinaryMul, Left: cloneExprAST(n.Right), Right: sym()})
		}
		return &ast.BinaryExpr{Op: n.Op, Left: dsolveEulerCauchyToLog(n.Left, variable, s), Right: dsolveEulerCauchyToLog(n.Right, variable, s)}
	case *ast.CallExpr:
		if len(n.Args) == 1 && isVar(n.Args[0]) && n.Callee != nil {
			switch n.Callee.Name {
			case "log", "ln":
				return sym()
			case "sqrt":
				return expOf(&ast.BinaryExpr{Op: ast.BinaryMul, Left: &ast.NumberLiteral{Value: big.NewRat(1, 2)}, Right: sym()})
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = dsolveEulerCauchyToLog(a, variable, s)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// dsolveEulerCauchyFromLog is the way back for the solver's exponential polynomials in s:
// exp(c*s) is x^c and s elsewhere is log(x). It fails on an exponential whose argument is not
// a constant multiple of s.
func dsolveEulerCauchyFromLog(e ast.Expr, variable, s string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == s {
			return &ast.CallExpr{Callee: &ast.Symbol{Name: "log"}, Args: []ast.Expr{&ast.Symbol{Name: variable}}}, true
		}
		return n, true
	case *ast.UnaryExpr:
		inner, ok := dsolveEulerCauchyFromLog(n.Expr, variable, s)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, ok
	case *ast.BinaryExpr:
		l, ok1 := dsolveEulerCauchyFromLog(n.Left, variable, s)
		r, ok2 := dsolveEulerCauchyFromLog(n.Right, variable, s)
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, ok1 && ok2
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "exp" && len(n.Args) == 1 && containsVariable(n.Args[0], s) {
			// The argument is c*s: c is its value at s = 1, and c*s - arg must vanish.
			one := &ast.NumberLiteral{Value: big.NewRat(1, 1)}
			c, ok := dsolveParseRat(simplifyStandaloneFormattedExpr(substituteSymbolAST(cloneExprAST(n.Args[0]), s, one), s))
			if !ok {
				return nil, false
			}
			rest := &ast.BinaryExpr{Op: ast.BinarySub, Left: cloneExprAST(n.Args[0]),
				Right: &ast.BinaryExpr{Op: ast.BinaryMul, Left: &ast.NumberLiteral{Value: new(big.Rat).Set(c)}, Right: &ast.Symbol{Name: s}}}
			if !symbolicIsZero(simplifyStandaloneFormattedExpr(rest, s)) {
				return nil, false
			}
			x := &ast.Symbol{Name: variable}
			if c.Cmp(big.NewRat(1, 1)) == 0 {
				return x, true
			}
			return &ast.BinaryExpr{Op: ast.BinaryPow, Left: x, Right: &ast.NumberLiteral{Value: new(big.Rat).Set(c)}}, true
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			arg, ok := dsolveEulerCauchyFromLog(a, variable, s)
			if !ok {
				return nil, false
			}
			args[i] = arg
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	}
	return e, true
}

// dsolveNegativePower matches a negative numeric exponent written without parentheses.
var dsolveNegativePower = regexp.MustCompile(`\^-([0-9]+(?:/[0-9]+)?)`)

// dsolveSolveEulerCauchy solves an Euler-Cauchy equation of any order, or reports ok = false
// when the equation is not one. The solution is stated for x > 0, as in Kreyszig sec. 2.5.
func dsolveSolveEulerCauchy(ctx dsolveContext, part dsolveLinearComponent, order int, classifyOnly bool) (string, bool) {
	if order < 1 || order > dsolveMaxLinOrder {
		return "", false
	}
	coeffs, ok := dsolveEulerCauchyCoefficients(part, order, ctx.Variable)
	if !ok {
		return "", false
	}
	x := ctx.Variable
	auxiliary := dsolveEulerCauchyAuxiliary(coeffs)
	fields := []string{
		"type = euler_cauchy_linear",
		"order = " + fmt.Sprint(order),
		"linear = true",
		"auxiliary = " + dsolveCharacteristicText(auxiliary, "r"),
	}
	if classifyOnly {
		return formatBlumFields(append(fields, "solution = not_requested")...), true
	}
	roots, err := dsolveCCRoots(auxiliary)
	if err != nil {
		reason := strings.ReplaceAll(err.Error(), "characteristic", "auxiliary")
		return formatBlumFields(append(fields, "solution = unsupported", "reason = "+reason)...), true
	}
	basis := dsolveEulerCauchyBasisTexts(roots, x)
	hom := dsolveCCLinearCombination(basis)
	fields = append(fields,
		"homogeneous_basis = "+formatStringList(basis),
		"homogeneous_solution = "+hom,
		"valid_where = "+x+" > 0",
	)
	if part.free == nil || symbolicIsZero(dsolveFreeText(part, x)) {
		return formatBlumFields(append(fields, "general_solution = "+ctx.DepName+" = "+hom)...), true
	}
	// Q(T)y = F(e^s), with F(x) = -free*x^n/a_n(x).
	s := dsolveFreshSymbol(ast.Format(part.free)+ast.Format(part.coeffs[order])+x, "s")
	forcing := ast.Expr(&ast.BinaryExpr{
		Op:   ast.BinaryMul,
		Left: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(part.free)},
		Right: &ast.BinaryExpr{Op: ast.BinaryDiv,
			Left:  &ast.BinaryExpr{Op: ast.BinaryPow, Left: &ast.Symbol{Name: x}, Right: &ast.NumberLiteral{Value: big.NewRat(int64(order), 1)}},
			Right: cloneExprAST(part.coeffs[order])},
	})
	inLog := ast.Format(dsolveEulerCauchyToLog(forcing, x, s))
	particular, method := "", ""
	if text, ok := dsolveUCParticular(auxiliary, inLog, s); ok {
		particular, method = text, "undetermined_coefficients"
	} else if text, ok := dsolveVoPParticular(auxiliary, roots, inLog, s); ok {
		particular, method = text, "variation_of_parameters"
	}
	if particular != "" {
		back, ok := ast.Expr(nil), false
		if parsed, err := parseStandaloneExpr(particular); err == nil {
			back, ok = dsolveEulerCauchyFromLog(parsed, x, s)
		}
		if !ok {
			particular = ""
		} else {
			particular = dsolveNegativePower.ReplaceAllString(ast.Format(dsolveFoldConstants(back)), "^(-$1)")
			if tidy, ok := dsolveTidySum(particular, x); ok {
				particular = tidy
			}
		}
	}
	if particular == "" {
		return formatBlumFields(append(fields,
			"particular_solution = unsupported",
			"general_solution = "+ctx.DepName+" = "+hom+" + y_p",
			"reason = the right-hand side is not a sum of powers of "+x+" times powers of log("+x+"), and variation of parameters did not produce a verified closed form",
		)...), true
	}
	return formatBlumFields(append(fields,
		"particular_solution = "+particular,
		"particular_method = "+method,
		"general_solution = "+ctx.DepName+" = "+dsolveJoinSum(hom, particular),
	)...), true
}
