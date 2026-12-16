package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"math/big"
)

// integrateEvenRationalSplit retains the known factors in K[t²] while
// reducing the numerator. Partial fractions in z=t² need only linear poles;
// each resulting repeated quadratic is integrated by Hermite recurrence.
// No algebraic constant is introduced into coefficient arithmetic.
func integrateEvenRationalSplit(expr ast.Expr, variable string) (string, bool) {
	num, den, ok := splitEulerRationalAST(expr)
	if !ok {
		return "", false
	}
	z := freshVariableName("__even", expr)
	denZ, ok := substituteVariablePowersByAux(den, variable, z, 2)
	if !ok {
		return "", false
	}
	fb := NewFieldBuilder(variable)
	rf, err := fb.BuildNormalized(num)
	if err != nil || rf == nil || len(fb.Field.Extensions) != 0 {
		return "", false
	}
	np := convertPolyMVToPolyOverField(rf.Num, variable)
	dp := convertPolyMVToPolyOverField(rf.Den, variable)
	if np == nil || dp == nil || dp.Degree() != 0 {
		return "", false
	}
	p := NewPolyOverFieldConst(rationalZero)
	for k := 0; k <= np.Degree(); k++ {
		c := coeffAtPolyOverField(np, k)
		if c.IsZero() {
			continue
		}
		if k%2 != 0 {
			return "", false
		}
		p = p.Add(NewPolyOverFieldMonomial(z, c.Div(dp.LeadingCoeff()), k/2))
	}
	numZ, errs := parser.Parse(fb.FormatWithSubstitution(p.String()))
	if len(errs) != 0 {
		return "", false
	}
	return integrateMultiLinearPowerPartialFractions(ast.NewDiv(numZ, denZ), z, variable)
}

// Preserve explicit factors, including powers, instead of expanding their
// product before partial fractions has had a chance to use them.
func splitEulerRationalAST(e ast.Expr) (ast.Expr, ast.Expr, bool) {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	if b, ok := e.(*ast.BinaryExpr); ok {
		if b.Op == ast.BinaryPow {
			n, ok := extractNumericConstant(b.Right)
			if !ok || !n.IsInt() {
				return nil, nil, false
			}
			a, d, ok := splitEulerRationalAST(b.Left)
			if !ok {
				return nil, nil, false
			}
			if n.Sign() < 0 {
				a, d = d, a
				n.Neg(n)
			}
			return ast.NewPower(a, ast.NewNumberLiteral(n)), ast.NewPower(d, ast.NewNumberLiteral(n)), true
		}
		a, bden, ok := splitEulerRationalAST(b.Left)
		if !ok {
			return nil, nil, false
		}
		c, d, ok := splitEulerRationalAST(b.Right)
		if !ok {
			return nil, nil, false
		}
		switch b.Op {
		case ast.BinaryMul:
			return ast.NewMul(a, c), ast.NewMul(bden, d), true
		case ast.BinaryDiv:
			return ast.NewMul(a, d), ast.NewMul(bden, c), true
		case ast.BinaryAdd:
			return ast.NewAdd(ast.NewMul(a, d), ast.NewMul(c, bden)), ast.NewMul(bden, d), true
		case ast.BinarySub:
			return ast.NewSub(ast.NewMul(a, d), ast.NewMul(c, bden)), ast.NewMul(bden, d), true
		}
	}
	if u, ok := e.(*ast.UnaryExpr); ok {
		a, d, ok := splitEulerRationalAST(u.Expr)
		return &ast.UnaryExpr{Op: u.Op, Expr: a}, d, ok
	}
	switch e.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return e, one, true
	}
	return nil, nil, false
}
