package polynomial

// polylog(n, u) of a literal integer order in an INTEGRAND (RUBI 8.8 "Polylogarithm function", batch 26).
//
// NIST Handbook 25.12.10: Li_s(z) = sum_{k>=1} z^k/k^s, so z*d/dz Li_s(z) = Li_(s-1)(z) termwise, and
//
//	Li_1(z) = -log(1-z),   Li_0(z) = z/(1-z),   Li_(-k)(z) = z*A_k(z)/(1-z)^(k+1)
//
// with A_0 = 1 and A_(k+1) = (A_k + z*A_k')*(1-z) + (k+1)*z*A_k (apply z*d/dz to z*A_k/(1-z)^(k+1)).
// The tower therefore reads
//
//	n <= 0   a rational function of u,
//	n = 1    -log(1-u),
//	n = 2    the dilogarithm primitive of buildLi2, D t = -log(1-u)*Du/u,
//	n >= 3   a primitive t_n over the field of t_(n-1): D t_n = t_(n-1)*Du/u.
//
// Each primitive is added through AddPrimitiveExtension, which runs the structure-theorem dependency
// check like every other primitive of the builder. A symbolic or non-integer order has no finite tower
// (the ladder Li_s, Li_(s-1), ... never reaches an elementary function): it is refused here, and the
// post-failure route of integrate_polylog_ladder.go reads those integrands.

import (
	"fmt"
	"math/big"

	"ferratica/ast"
)

// plgMaxBuilderOrder bounds |n|: the evaluator of special_function_polylog_n.go ends at the same order.
const plgMaxBuilderOrder = polylogMaxOrder

// plgLiteralInteger reads an integer literal order (also -k and +k).
func plgLiteralInteger(e ast.Expr) (int64, bool) {
	r, ok := extractNumericConstant(e)
	if !ok || r == nil || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	return r.Num().Int64(), true
}

// plgEulerianNumerator returns the coefficients (low to high) of A_k, Li_(-k)(z) = z*A_k(z)/(1-z)^(k+1).
func plgEulerianNumerator(k int) []*big.Int {
	a := []*big.Int{big.NewInt(1)}
	for j := 0; j < k; j++ {
		// (A + z*A')*(1-z) + (j+1)*z*A
		next := make([]*big.Int, len(a)+1)
		for i := range next {
			next[i] = new(big.Int)
		}
		for i, c := range a {
			withDeriv := new(big.Int).Mul(c, big.NewInt(int64(i+1))) // coefficient of z^i in A + z*A'
			next[i].Add(next[i], withDeriv)
			next[i+1].Sub(next[i+1], withDeriv)
			next[i+1].Add(next[i+1], new(big.Int).Mul(c, big.NewInt(int64(j+1))))
		}
		a = next
	}
	for len(a) > 1 && a[len(a)-1].Sign() == 0 {
		a = a[:len(a)-1]
	}
	return a
}

// plgNonPositiveClosedForm writes Li_n(u) for n <= 0 as a rational function of u.
func plgNonPositiveClosedForm(n int64, u ast.Expr) ast.Expr {
	k := int(-n)
	one := func() ast.Expr { return ast.NewInteger(big.NewInt(1)) }
	var numerator ast.Expr
	for i, c := range plgEulerianNumerator(k) {
		if c.Sign() == 0 {
			continue
		}
		term := ast.Expr(ast.NewInteger(new(big.Int).Set(c)))
		if i > 0 {
			term = ast.NewMul(term, ast.NewPower(cloneExprAST(u), ast.NewInteger(big.NewInt(int64(i)))))
		}
		if numerator == nil {
			numerator = term
		} else {
			numerator = ast.NewAdd(numerator, term)
		}
	}
	den := ast.Expr(ast.NewSub(one(), cloneExprAST(u)))
	if k > 0 {
		den = ast.NewPower(den, ast.NewInteger(big.NewInt(int64(k+1))))
	}
	return ast.NewDiv(ast.NewMul(cloneExprAST(u), numerator), den)
}

// plgElementaryOrderForm writes Li_n(u), n <= 1, without a polylog call.
func plgElementaryOrderForm(n int64, u ast.Expr) ast.Expr {
	if n == 1 {
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewLog(ast.NewSub(ast.NewInteger(big.NewInt(1)), cloneExprAST(u)))}
	}
	return plgNonPositiveClosedForm(n, u)
}

func (fb *FieldBuilder) buildPolylog(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 2 {
		return nil, fmt.Errorf("polylog requires exactly 2 arguments, got %d", len(c.Args))
	}
	order, ok := plgLiteralInteger(c.Args[0])
	if !ok {
		return nil, fmt.Errorf("unsupported function polylog of a non-integer or symbolic order")
	}
	if order > plgMaxBuilderOrder || order < -plgMaxBuilderOrder {
		return nil, fmt.Errorf("unsupported function polylog of order %d (beyond %d)", order, plgMaxBuilderOrder)
	}
	return fb.buildPolylogOrder(order, c.Args[1])
}

func (fb *FieldBuilder) buildPolylogOrder(order int64, arg ast.Expr) (*RationalFunc, error) {
	if order <= 1 {
		return fb.Build(plgElementaryOrderForm(order, arg))
	}
	if order == 2 {
		// The dilogarithm primitive of buildLi2, shared with Li_2(u) and dilog(u) of the same argument;
		// a primitive first met as polylog(2, u) keeps that spelling in the output.
		_, known := fb.ExprMap[formatUnaryCallKey("Li_2", arg)]
		rf, err := fb.buildLi2(&ast.CallExpr{Callee: &ast.Symbol{Name: "Li_2"}, Args: []ast.Expr{arg}})
		if err != nil || known {
			return rf, err
		}
		if varName, created := fb.ExprMap[formatUnaryCallKey("Li_2", arg)]; created {
			if info, ok := fb.VarToExpr[varName]; ok {
				info.FuncName, info.ArgStr = "polylog", "2, "+info.ArgStr
				fb.VarToExpr[varName] = info
			}
		}
		return rf, nil
	}
	argRat, err := fb.Build(arg)
	if err != nil {
		return nil, fmt.Errorf("polylog argument: %w", err)
	}
	exprKey := fmt.Sprintf("polylog(%d,%s)", order, formatExprKey(arg))
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}
	dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
	deriv := rationalZero
	if !dArg.IsZero() {
		if argRat.IsZero() {
			return nil, fmt.Errorf("polylog derivative undefined at argument 0")
		}
		lower, errLower := fb.buildPolylogOrder(order-1, arg)
		if errLower != nil {
			return nil, errLower
		}
		deriv = lower.Mul(dArg).Div(argRat).Simplify()
	}
	newVar := fb.NextVarName("s")
	if err := fb.Field.AddPrimitiveExtension(deriv, newVar); err != nil {
		return nil, fmt.Errorf("failed to add polylog extension: %w", err)
	}
	if ext := fb.Field.GetExtension(newVar); ext != nil {
		ext.Type = ExtensionPrimitive
		ext.Operand = argRat
	}
	fb.ExprMap[exprKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "polylog",
		ArgStr:   fmt.Sprintf("%d, %s", order, fb.FormatWithSubstitution(argRat.String())),
	}
	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}
