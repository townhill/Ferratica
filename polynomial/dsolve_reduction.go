package polynomial

// Reduction of order: a linear equation of order n, one solution y1 of its homogeneous
// equation given, is reduced to a linear equation of order n - 1.
//
// Sources, read on the rendered pages:
//
//   - E. A. Coddington, N. Levinson, Theory of Ordinary Differential Equations (1955), Ch. 3
//     sec. 6, p. 84: "let x = u*phi_1. Then L_n x = 0 yields a linear differential equation of
//     the nth order in u which has u = 1 as a solution ... Thus the coefficient of u in the new
//     equation must vanish. Considered as an equation in u', it is of order n - 1." (The
//     reduction for first-order systems is Ch. 3 sec. 2, p. 71.)
//   - E. Kreyszig, Advanced Engineering Mathematics, 10th ed. (2011), sec. 2.1, pp. 51-52: for
//     y'' + p*y' + q*y = 0, y2 = y1*int(U) with U = exp(-int(p))/y1^2 (9). Example 7:
//     (x^2 - x)*y'' - x*y' + y = 0 with y1 = x gives y2 = x*ln|x| + 1, which is a test here.
//
// With y = y1*u and Leibniz's rule, sum a_k*y^(k) = sum_j b_j*u^(j) where
//
//	b_j = sum_{k >= j} binomial(k, j)*a_k*y1^(k-j),
//
// and b_0 = L[y1] = 0. The equation for v = u' is sum_{j >= 1} b_j*v^(j-1) = f, of order
// n - 1, with the forcing function f of the given equation unchanged, so a nonhomogeneous
// equation is reduced as well. It is handed back to dsolve. Its solution is affine in its
// constants, v = v_p + sum C_i*v_i, and then
//
//	y = C1*y1 + sum C_(i+1)*y1*int(v_i) + y1*int(v_p).
//
// Every integral must have a verified closed form; otherwise the equation is declined. The
// result goes through the same check as every other solution of dsolve.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// dsolveReductionMaxOrder bounds the order: each further order adds a reduced equation with
// coefficients that are sums of products of derivatives of y1.
const dsolveReductionMaxOrder = 8

// DSolveWithKnownSolutionString solves the linear equation ode for dependent(variable) by
// reduction of order, given one solution known of its homogeneous equation.
func DSolveWithKnownSolutionString(ode, dependent, variable, known string, conditions []ODECondition) (*DSolveSolution, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	residual, depName, err := dsolveResidual(ode, dependent, variable)
	if err != nil {
		return nil, err
	}
	if depName == variable {
		return nil, fmt.Errorf("the function and its variable are both %s", variable)
	}
	part, err := dsolveDecomposeLinearODEExpr(residual, depName, variable)
	if err != nil {
		return nil, fmt.Errorf("reduction of order needs a linear equation: %v", err)
	}
	order := dsolveLinearOrder(part)
	if order < 2 {
		return nil, fmt.Errorf("reduction of order needs an equation of order two or more; this one has order %d", order)
	}
	if order > dsolveReductionMaxOrder {
		return nil, fmt.Errorf("reduction of order is limited to order %d here", dsolveReductionMaxOrder)
	}
	y1, err := parseStandaloneExpr(known)
	if err != nil {
		return nil, fmt.Errorf("cannot read the known solution %q: %v", known, err)
	}
	if symbols, _, err := ExprSymbolsString(ast.Format(y1)); err == nil {
		for _, s := range symbols {
			if s == depName || dsolveConstantName.MatchString(s) {
				return nil, fmt.Errorf("the known solution must be an expression in %s; it uses the name %s", variable, s)
			}
		}
	}
	if dsolveExprIsZero(ast.Format(y1), variable) {
		return nil, fmt.Errorf("the known solution is zero; reduction of order needs a nonzero solution")
	}
	derivs := []ast.Expr{y1}
	for k := 1; k <= order; k++ {
		next, err := differentiateStandaloneRealAST(derivs[k-1], variable)
		if err != nil {
			return nil, fmt.Errorf("cannot differentiate the known solution: %v", err)
		}
		derivs = append(derivs, next)
	}
	// b_j = sum_{k >= j} binomial(k, j)*a_k*y1^(k-j), j = 0..n.
	b := make([]string, order+1)
	for j := 0; j <= order; j++ {
		var sum ast.Expr = zeroExprAST()
		for k := j; k <= order; k++ {
			if part.coeffs[k] == nil {
				continue
			}
			binom := new(big.Rat).SetInt(new(big.Int).Binomial(int64(k), int64(j)))
			term := &ast.BinaryExpr{Op: ast.BinaryMul,
				Left:  &ast.BinaryExpr{Op: ast.BinaryMul, Left: &ast.NumberLiteral{Value: binom}, Right: cloneExprAST(part.coeffs[k])},
				Right: cloneExprAST(derivs[k-j])}
			sum = &ast.BinaryExpr{Op: ast.BinaryAdd, Left: sum, Right: term}
		}
		b[j] = simplifyStandaloneFormattedExpr(sum, variable)
	}
	if !dsolveExprIsZero(b[0], variable) {
		return nil, fmt.Errorf("%s could not be confirmed as a solution of the homogeneous equation: substituting it leaves %s", ast.Format(y1), b[0])
	}
	// The reduced equation, for w = u'.
	all := strings.Join(b, " ") + " " + ast.Format(residual) + " " + variable
	w := dsolveFreshSymbol(all, "w")
	var terms []string
	for j := order; j >= 1; j-- {
		if symbolicIsZero(b[j]) {
			continue
		}
		atom := w + "(" + variable + ")"
		switch {
		case j == 2:
			atom = "diff(" + atom + ", " + variable + ")"
		case j > 2:
			atom = fmt.Sprintf("diff(%s, %s, %d)", atom, variable, j-1)
		}
		terms = append(terms, "("+b[j]+")*"+atom)
	}
	if len(terms) == 0 || symbolicIsZero(b[order]) {
		return nil, fmt.Errorf("the reduced equation lost its leading term")
	}
	reduced := strings.Join(terms, " + ")
	if part.free != nil {
		reduced += " + (" + ast.Format(part.free) + ")"
	}
	inner, err := DSolveExplicitString(reduced+" = 0", w, variable, nil)
	if err != nil {
		return nil, fmt.Errorf("the reduced equation of order %d, %s = 0, was not solved: %v", order-1, reduced, err)
	}
	if len(inner.Solutions) != 1 {
		return nil, fmt.Errorf("the reduced equation of order %d has %d solution branches; one is needed", order-1, len(inner.Solutions))
	}
	solved, err := parseStandaloneExpr(inner.Solutions[0])
	if err != nil {
		return nil, err
	}
	zero := &ast.NumberLiteral{Value: new(big.Rat)}
	one := &ast.NumberLiteral{Value: big.NewRat(1, 1)}
	at := func(chosen string) ast.Expr { // the solution with the constant chosen = 1 and the others 0
		e := cloneExprAST(solved)
		for _, c := range inner.Constants {
			if c == chosen {
				e = substituteSymbolAST(e, c, one)
			} else {
				e = substituteSymbolAST(e, c, zero)
			}
		}
		return e
	}
	integral := func(integrand ast.Expr) (string, error) {
		text := simplifyStandaloneFormattedExpr(integrand, variable)
		if symbolicIsZero(text) {
			return "", nil
		}
		// The tidy sum first: the integrator does better on exp(-x)*x than on a quotient.
		if tidy, ok := dsolveTidySum(ast.Format(dsolveFoldConstants(integrand)), variable); ok {
			if out, ok := dsolveAntiderivative(tidy, variable); ok {
				return out, nil
			}
		}
		out, ok := dsolveAntiderivative(text, variable)
		if !ok {
			return "", fmt.Errorf("the integral of %s, which reduction of order needs, has no closed form here", text)
		}
		return out, nil
	}
	y1Text := dsWrapSum(ast.Format(y1))
	pieces := []string{"C1*" + y1Text}
	particular := at("")
	for i, c := range inner.Constants {
		basis := &ast.BinaryExpr{Op: ast.BinarySub, Left: at(c), Right: cloneExprAST(particular)}
		text, err := integral(basis)
		if err != nil {
			return nil, err
		}
		if text == "" {
			return nil, fmt.Errorf("the solution of the reduced equation does not depend on its constant %s", c)
		}
		pieces = append(pieces, fmt.Sprintf("C%d*%s*(%s)", i+2, y1Text, text))
	}
	if len(inner.Constants) != order-1 {
		return nil, fmt.Errorf("the reduced equation of order %d was solved with %d constants", order-1, len(inner.Constants))
	}
	text, err := integral(particular)
	if err != nil {
		return nil, err
	}
	if text != "" {
		pieces = append(pieces, y1Text+"*("+text+")")
	}
	fields := map[string]string{
		"type":             "reduction_of_order",
		"order":            fmt.Sprint(order),
		"general_solution": depName + " = " + strings.Join(pieces, " + "),
	}
	if len(inner.ValidWhere) > 0 {
		fields["valid_where"] = inner.ValidWhere[0]
	}
	return dsolveExplicitFromFields(residual, depName, variable, fields, conditions)
}
