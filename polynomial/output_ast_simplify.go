package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

func simplifyOutputAST(expr ast.Expr, variable string) ast.Expr {
	return simplifyOutputASTMode(expr, variable, false)
}

// simplifyOutputASTMode is simplifyOutputAST; with branchSafe it keeps sqrt(1-sin(u)^2) and the
// half-angle square roots sqrt(1 +- sin u), sqrt(1 +- cos u) as written. Those rewrites
// (simplifyPythagoreanIdentityAST) give cos(u), sin(u) and sin(u/2) +- cos(u/2) for what are
// |cos u|, |sin u| and |sin(u/2) +- cos(u/2)| on the real line (Corless-Jeffrey, The Unwinding
// Number, p.32, Aslaksen test 2: sqrt(z^2) = z only for arg z in (-pi/2, pi/2]); the public
// simplifier reads its output as an identity (Ferratica-64obz).
func simplifyOutputASTMode(expr ast.Expr, variable string, branchSafe bool) ast.Expr {
	if expr == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}

	current := expr
	for i := 0; i < 8; i++ {
		next := simplifyOutputASTOnce(current)
		if !branchSafe {
			next = simplifyPythagoreanIdentityAST(next, variable)
		}
		if ast.FormatS(next) == ast.FormatS(current) {
			return next
		}
		current = next
	}
	return current
}

func simplifyOutputASTOnce(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		inner := simplifyOutputASTOnce(e.Expr)
		switch e.Op {
		case ast.UnaryPlus:
			return inner
		case ast.UnaryMinus:
			if innerNum, ok := asRat(inner); ok {
				return ast.NewNumberLiteral(new(big.Rat).Neg(innerNum))
			}
			if nested, ok := inner.(*ast.UnaryExpr); ok && nested.Op == ast.UnaryMinus {
				return nested.Expr
			}
			return &ast.UnaryExpr{Op: e.Op, Expr: inner}
		default:
			return &ast.UnaryExpr{Op: e.Op, Expr: inner}
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = simplifyOutputASTOnce(arg)
		}
		lowerName := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		canonicalName := canonicalSpecialOutputFunctionName(e.Callee.Name)
		if len(args) == 1 && isUpperGammaSpelling(strings.TrimSpace(e.Callee.Name)) {
			canonicalName = "gamma" // the complete gamma function keeps the repo's lower-case spelling
		}
		if lowerName == "psi" {
			if len(args) == 1 {
				canonicalName = "Digamma"
			} else if len(args) == 2 {
				canonicalName = "PolyGamma"
			}
		}
		if lowerName == "trigamma" && len(args) == 1 {
			canonicalName = "PolyGamma"
			args = []ast.Expr{ast.NewNumberLiteral(big.NewRat(1, 1)), args[0]}
		}
		if canonicalName == "Hypergeometric2F1" && len(args) == 4 {
			// 2F1 is symmetric in the first two parameters; normalize order for stable output.
			if ast.FormatS(args[0]) > ast.FormatS(args[1]) {
				args[0], args[1] = args[1], args[0]
			}
			// Gauss degeneration: 2F1(a,b;b;z) = (1-z)^(-a), and by symmetry also a=c.
			if sameExprAST(args[1], args[2]) {
				oneMinusZ := ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), args[3])
				return ast.NewPower(oneMinusZ, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: args[0]})
			}
			if sameExprAST(args[0], args[2]) {
				oneMinusZ := ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), args[3])
				return ast.NewPower(oneMinusZ, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: args[1]})
			}
		}
		if canonicalName == "Hypergeometric1F1" && len(args) == 3 {
			// Kummer diagonal case: 1F1(a;a;z) = exp(z).
			if sameExprAST(args[0], args[1]) {
				return &ast.CallExpr{
					Callee: &ast.Symbol{Name: "exp"},
					Args:   []ast.Expr{args[2]},
				}
			}
		}
		canonicalCall := &ast.CallExpr{Callee: &ast.Symbol{Name: canonicalName}, Args: args}
		if canonicalName == "GammaInc" && len(args) == 2 {
			if order, ok := asRat(args[0]); ok {
				if order.Cmp(big.NewRat(0, 1)) == 0 {
					return &ast.UnaryExpr{
						Op: ast.UnaryMinus,
						Expr: &ast.CallExpr{
							Callee: &ast.Symbol{Name: "Ei"},
							Args: []ast.Expr{
								&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: args[1]},
							},
						},
					}
				}
			}
		}
		if len(args) == 1 && canonicalName == "erfc" {
			if inner, neg := stripLeadingUnaryMinus(args[0]); neg {
				return &ast.BinaryExpr{
					Op:   ast.BinarySub,
					Left: ast.NewNumberLiteral(big.NewRat(2, 1)),
					Right: &ast.CallExpr{
						Callee: &ast.Symbol{Name: canonicalName},
						Args:   []ast.Expr{inner},
					},
				}
			}
		}
		if len(args) == 1 && (canonicalName == "erf" || canonicalName == "Si" || canonicalName == "FresnelS" || canonicalName == "FresnelC") {
			if inner, neg := stripLeadingUnaryMinus(args[0]); neg {
				return &ast.UnaryExpr{
					Op:   ast.UnaryMinus,
					Expr: &ast.CallExpr{Callee: &ast.Symbol{Name: canonicalName}, Args: []ast.Expr{inner}},
				}
			}
		}
		if canonicalName == "Digamma" && len(args) == 1 {
			if inner, ok := stripAdditiveOne(args[0]); ok {
				return simplifyOutputASTOnce(&ast.BinaryExpr{
					Op: ast.BinaryAdd,
					Left: &ast.CallExpr{
						Callee: &ast.Symbol{Name: canonicalName},
						Args:   []ast.Expr{inner},
					},
					Right: &ast.BinaryExpr{
						Op:    ast.BinaryDiv,
						Left:  ast.NewNumberLiteral(big.NewRat(1, 1)),
						Right: inner,
					},
				})
			}
		}
		if canonicalName == "PolyGamma" && len(args) == 2 {
			if n, ok := nonNegativeIntExpr(args[0]); ok {
				if n == 0 {
					return simplifyOutputASTOnce(&ast.CallExpr{
						Callee: &ast.Symbol{Name: "Digamma"},
						Args:   []ast.Expr{args[1]},
					})
				}
				if inner, ok := stripAdditiveOne(args[1]); ok {
					fact := factorialBigInt(n)
					sign := int64(1)
					if n%2 == 1 {
						sign = -1
					}
					coeffInt := new(big.Int).Mul(big.NewInt(sign), fact)
					corr := ast.NewMul(
						ast.NewNumberLiteral(new(big.Rat).SetInt(coeffInt)),
						ast.NewPower(inner, ast.NewNumberLiteral(big.NewRat(int64(-(n+1)), 1))),
					)
					return simplifyOutputASTOnce(&ast.BinaryExpr{
						Op: ast.BinaryAdd,
						Left: &ast.CallExpr{
							Callee: &ast.Symbol{Name: canonicalName},
							Args:   []ast.Expr{ast.NewNumberLiteral(big.NewRat(int64(n), 1)), inner},
						},
						Right: corr,
					})
				}
			}
		}
		if reduced := reduceConfluentHypergeometricCall(canonicalCall); reduced != nil {
			if ast.FormatS(reduced) != ast.FormatS(canonicalCall) {
				return simplifyOutputASTOnce(reduced)
			}
		}
		return canonicalCall
	case *ast.BinaryExpr:
		left := simplifyOutputASTOnce(e.Left)
		right := simplifyOutputASTOnce(e.Right)
		simplified := simplifyBinaryNode(e.Op, left, right)
		if simplified != nil {
			return simplified
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	default:
		return expr
	}
}

func simplifyBinaryNode(op ast.BinaryOp, left, right ast.Expr) ast.Expr {
	switch op {
	case ast.BinaryAdd:
		if left != nil && left.IsZero() {
			return right
		}
		if right != nil && right.IsZero() {
			return left
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok {
				return ast.NewNumberLiteral(new(big.Rat).Add(l, r))
			}
		}
		// a + (-b) → a - b
		if neg, ok := right.(*ast.UnaryExpr); ok && neg.Op == ast.UnaryMinus {
			return &ast.BinaryExpr{Op: ast.BinarySub, Left: left, Right: neg.Expr}
		}
		// (-a) + b → b - a
		if neg, ok := left.(*ast.UnaryExpr); ok && neg.Op == ast.UnaryMinus {
			return &ast.BinaryExpr{Op: ast.BinarySub, Left: right, Right: neg.Expr}
		}
		// a + (-k)*b → a - k*b  (negative rational coefficient)
		if mul, ok := right.(*ast.BinaryExpr); ok && mul.Op == ast.BinaryMul {
			if coeff, ok := asRat(mul.Left); ok && coeff.Sign() < 0 {
				posCoeff := new(big.Rat).Neg(coeff)
				posMul := &ast.BinaryExpr{Op: ast.BinaryMul, Left: ast.NewNumberLiteral(posCoeff), Right: mul.Right}
				return &ast.BinaryExpr{Op: ast.BinarySub, Left: left, Right: posMul}
			}
		}
	case ast.BinarySub:
		if refl := simplifyDigammaReflection(left, right); refl != nil {
			return refl
		}
		if right != nil && right.IsZero() {
			return left
		}
		if left != nil && left.IsZero() {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right}
		}
		if sameExprAST(left, right) {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok {
				return ast.NewNumberLiteral(new(big.Rat).Sub(l, r))
			}
		}
	case ast.BinaryMul:
		if (left != nil && left.IsZero()) || (right != nil && right.IsZero()) {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		if left != nil && left.IsOne() {
			return right
		}
		if right != nil && right.IsOne() {
			return left
		}
		if isNegOne(left) {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right}
		}
		if isNegOne(right) {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: left}
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok {
				return ast.NewNumberLiteral(new(big.Rat).Mul(l, r))
			}
		}
		if combined := combineSameBasePowers(ast.BinaryMul, left, right); combined != nil {
			return combined
		}
	case ast.BinaryDiv:
		if left != nil && left.IsZero() {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		if right != nil && right.IsOne() {
			return left
		}
		if sameExprAST(left, right) {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok && r.Sign() != 0 {
				return ast.NewNumberLiteral(new(big.Rat).Quo(l, r))
			}
		}
		if combined := combineSameBasePowers(ast.BinaryDiv, left, right); combined != nil {
			return combined
		}
		if trig := simplifyWeierstrassRational(left, right); trig != nil {
			return trig
		}
		// 1/(1+tan(u)^2) → cos(u)^2
		if sec := simplifySecantSquaredAST(left, right); sec != nil {
			return sec
		}
	case ast.BinaryPow:
		if right != nil && right.IsOne() {
			return left
		}
		if rightNum, ok := asRat(right); ok {
			if rightNum.Sign() == 0 {
				return ast.NewNumberLiteral(big.NewRat(1, 1))
			}
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok && r.IsInt() {
				exp := r.Num().Int64()
				if exp >= 0 && exp <= 12 {
					pow := new(big.Rat).SetInt64(1)
					base := new(big.Rat).Set(l)
					for i := int64(0); i < exp; i++ {
						pow.Mul(pow, base)
					}
					return ast.NewNumberLiteral(pow)
				}
			}
		}
		// (a^m)^n -> a^(m*n) for rational exponents, where that is the same function on principal
		// branches (nestedPowerMergeIsExact).
		if innerPow, ok := left.(*ast.BinaryExpr); ok && innerPow.Op == ast.BinaryPow {
			if m, ok := asRat(innerPow.Right); ok {
				if n, ok := asRat(right); ok && nestedPowerMergeIsExact(innerPow.Left, m, n) {
					return buildPowerWithExponent(innerPow.Left, new(big.Rat).Mul(m, n))
				}
			}
		}
		// exp(a)^n -> exp(n*a), sqrt(f)^n -> f^(n/2).
		full := &ast.BinaryExpr{Op: ast.BinaryPow, Left: left, Right: right}
		if fp := simplifyFuncPowAST(full); fp != nil {
			return fp
		}
	}

	return nil
}

// nestedPowerMergeIsExact reports whether (a^m)^n = a^(m*n) for every real value of the symbols of
// a, with principal branches z^w = exp(w Log z). Corless-Jeffrey, The Unwinding Number, SIGSAM
// Bulletin 30(2) (1996), Theorem 5(c), pp.30-31: (z^v)^w = z^(vw) exp(2*pi*i*w*K(v ln z)). The
// factor is 1 for an integer w (exp(2*pi*i*w*K) = 1), when -1 < v <= 1 so that v*Arg z stays in
// (-pi, pi] (v = 1/2: sqrt(sqrt(z)) = z^(1/4)), and when a is a positive real (K = 0). It is not 1
// for v = -1, where -Arg z = -pi leaves the strip: (z^(-1))^(1/2) = -z^(-1/2) for z < 0
// (Ferratica-lh86t). Nor is it 1 for (x^2)^(1/2) = |x| or (x^4)^(2/5) = |x|^(8/5), which
// differ from x and x^(8/5) for x < 0 (Ferratica-64obz).
func nestedPowerMergeIsExact(base ast.Expr, m, n *big.Rat) bool {
	if n.IsInt() {
		return true
	}
	if m.Cmp(big.NewRat(-1, 1)) > 0 && m.Cmp(big.NewRat(1, 1)) <= 0 {
		return true
	}
	return isProvablyPositiveConstantExpr(base)
}

func simplifyWeierstrassRational(num, den ast.Expr) ast.Expr {
	if denTan, ok := tanCallFromOnePlusTanSquare(den); ok {
		if arg, ok := tanHalfToFullArg(denTan); ok && matchOneMinusTanSquare(num, denTan) {
			return ast.NewCall("cos", arg)
		}
	}

	tanCall, ok := matchTwoTanOver(num)
	if !ok {
		return nil
	}
	arg, ok := tanHalfToFullArg(tanCall)
	if !ok {
		return nil
	}

	switch {
	case matchOnePlusTanSquare(den, tanCall):
		return ast.NewCall("sin", arg)
	case matchOneMinusTanSquare(den, tanCall):
		return ast.NewCall("tan", arg)
	}

	if matchOneMinusTanSquare(num, tanCall) && matchOnePlusTanSquare(den, tanCall) {
		return ast.NewCall("cos", arg)
	}
	return nil
}

func tanCallFromOnePlusTanSquare(expr ast.Expr) (*ast.CallExpr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin.Op != ast.BinaryAdd {
		return nil, false
	}
	if isOneExpr(bin.Left) {
		if call, ok := tanCallFromSquare(bin.Right); ok {
			return call, true
		}
	}
	if isOneExpr(bin.Right) {
		if call, ok := tanCallFromSquare(bin.Left); ok {
			return call, true
		}
	}
	return nil, false
}

func tanCallFromSquare(expr ast.Expr) (*ast.CallExpr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow || !outputASTIsTwo(pow.Right) {
		return nil, false
	}
	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || !outputASTIsTanCall(call) {
		return nil, false
	}
	return call, true
}

func matchTwoTanOver(expr ast.Expr) (*ast.CallExpr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if ok && bin.Op == ast.BinaryMul {
		if outputASTIsTwo(bin.Left) {
			if call, ok := bin.Right.(*ast.CallExpr); ok && outputASTIsTanCall(call) {
				return call, true
			}
		}
		if outputASTIsTwo(bin.Right) {
			if call, ok := bin.Left.(*ast.CallExpr); ok && outputASTIsTanCall(call) {
				return call, true
			}
		}
	}
	return nil, false
}

func tanHalfToFullArg(call *ast.CallExpr) (ast.Expr, bool) {
	if !outputASTIsTanCall(call) || len(call.Args) != 1 {
		return nil, false
	}
	inner := call.Args[0]
	if byDiv, ok := inner.(*ast.BinaryExpr); ok && byDiv.Op == ast.BinaryDiv && outputASTIsTwo(byDiv.Right) {
		return byDiv.Left, true
	}
	if byMul, ok := inner.(*ast.BinaryExpr); ok && byMul.Op == ast.BinaryMul {
		if half, ok := asRat(byMul.Left); ok && half.Cmp(big.NewRat(1, 2)) == 0 {
			return byMul.Right, true
		}
		if half, ok := asRat(byMul.Right); ok && half.Cmp(big.NewRat(1, 2)) == 0 {
			return byMul.Left, true
		}
	}
	return nil, false
}

func matchOnePlusTanSquare(expr ast.Expr, tanCall *ast.CallExpr) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin.Op != ast.BinaryAdd {
		return false
	}
	return (isOneExpr(bin.Left) && isTanSquare(bin.Right, tanCall)) ||
		(isOneExpr(bin.Right) && isTanSquare(bin.Left, tanCall))
}

func matchOneMinusTanSquare(expr ast.Expr, tanCall *ast.CallExpr) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return false
	}
	// Direct form: 1 - tan(u)^2
	if bin.Op == ast.BinarySub {
		return isOneExpr(bin.Left) && isTanSquare(bin.Right, tanCall)
	}
	// Commuted form from parser: -tan(u)^2 + 1  (parsed as Add(Neg(tan^2), 1))
	if bin.Op == ast.BinaryAdd {
		if isOneExpr(bin.Right) && isNegTanSquare(bin.Left, tanCall) {
			return true
		}
		if isOneExpr(bin.Left) && isNegTanSquare(bin.Right, tanCall) {
			return true
		}
	}
	return false
}

// isNegTanSquare checks for -tan(u)^2 (UnaryMinus wrapping tan^2).
func isNegTanSquare(expr ast.Expr, tanCall *ast.CallExpr) bool {
	neg, ok := expr.(*ast.UnaryExpr)
	if !ok || neg.Op != ast.UnaryMinus {
		return false
	}
	return isTanSquare(neg.Expr, tanCall)
}

func isTanSquare(expr ast.Expr, tanCall *ast.CallExpr) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return false
	}
	return outputASTIsTwo(pow.Right) && sameExprAST(pow.Left, tanCall)
}

func outputASTIsTanCall(call *ast.CallExpr) bool {
	return call != nil && call.Callee != nil && call.Callee.Name == "tan"
}

// simplifyFuncPowAST rewrites func(arg)^n patterns:
//   - exp(a)^n  → exp(n*a)       (exponent law)
//   - sqrt(f)^n → f^(n/2)        (e.g. ^2→f, ^3→f^(3/2), ^4→f^2)
func simplifyFuncPowAST(expr ast.Expr) ast.Expr {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return nil
	}
	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return nil
	}
	n, ok := asRat(pow.Right)
	if !ok {
		return nil
	}

	switch call.Callee.Name {
	case "exp":
		// exp(a)^n → exp(n*a). For an integer n that is exact; otherwise Log(exp(a)) = a +
		// 2*pi*i*K(a), so it needs K(a) = 0, which a provably real a gives (Corless-Jeffrey Thm 5(c),
		// pp.30-31): exp(4*i)^(1/2) = -exp(2*i), not exp(2*i) (Ferratica-64obz).
		if !n.IsInt() && !isProvablyRealValuedExpr(call.Args[0]) {
			return nil
		}
		newArg := &ast.BinaryExpr{
			Op:    ast.BinaryMul,
			Left:  ast.NewNumberLiteral(new(big.Rat).Set(n)),
			Right: call.Args[0],
		}
		return ast.NewCall("exp", newArg)
	case "sqrt":
		// sqrt(f)^n → f^(n/2)
		halfN := new(big.Rat).Mul(n, big.NewRat(1, 2))
		return buildPowerWithExponent(call.Args[0], halfN)
	}
	return nil
}

// simplifySecantSquaredAST rewrites 1/(1+tan(u)^2) → cos(u)^2
// (reciprocal of the sec²(u) identity).
func simplifySecantSquaredAST(num, den ast.Expr) ast.Expr {
	// Check num == 1
	if !isOneExpr(num) {
		return nil
	}
	// Check den == 1 + tan(u)^2  (either order)
	tanCall, ok := tanCallFromOnePlusTanSquare(den)
	if !ok {
		return nil
	}
	if tanCall == nil || len(tanCall.Args) != 1 {
		return nil
	}
	return &ast.BinaryExpr{
		Op:    ast.BinaryPow,
		Left:  ast.NewCall("cos", tanCall.Args[0]),
		Right: ast.NewNumberLiteral(big.NewRat(2, 1)),
	}
}

func combineSameBasePowers(op ast.BinaryOp, left, right ast.Expr) ast.Expr {
	leftBase, leftExp, okLeft := asPower(left)
	rightBase, rightExp, okRight := asPower(right)
	if !okLeft || !okRight || !sameExprAST(leftBase, rightBase) {
		return nil
	}

	exp := new(big.Rat)
	switch op {
	case ast.BinaryMul:
		exp.Add(leftExp, rightExp)
	case ast.BinaryDiv:
		exp.Sub(leftExp, rightExp)
	default:
		return nil
	}
	return buildPowerWithExponent(leftBase, exp)
}

func asPower(expr ast.Expr) (ast.Expr, *big.Rat, bool) {
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
		if exp, ok := asRat(pow.Right); ok {
			return pow.Left, exp, true
		}
		return nil, nil, false
	}
	return expr, big.NewRat(1, 1), true
}

func buildPowerWithExponent(base ast.Expr, exp *big.Rat) ast.Expr {
	if exp == nil {
		return &ast.BinaryExpr{Op: ast.BinaryPow, Left: base, Right: ast.NewNumberLiteral(big.NewRat(1, 1))}
	}
	if exp.Sign() == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if exp.Cmp(big.NewRat(1, 1)) == 0 {
		return base
	}
	return &ast.BinaryExpr{Op: ast.BinaryPow, Left: base, Right: ast.NewNumberLiteral(exp)}
}

func asRat(expr ast.Expr) (*big.Rat, bool) {
	num, ok := expr.(*ast.NumberLiteral)
	if !ok || num == nil || num.Value == nil {
		return nil, false
	}
	return new(big.Rat).Set(num.Value), true
}

func sameExprAST(left, right ast.Expr) bool {
	if left == nil || right == nil {
		return left == right
	}
	return ast.FormatS(left) == ast.FormatS(right)
}

func outputASTIsTwo(expr ast.Expr) bool {
	r, ok := asRat(expr)
	return ok && r.Cmp(big.NewRat(2, 1)) == 0
}

func isNegOne(expr ast.Expr) bool {
	r, ok := asRat(expr)
	return ok && r.Cmp(big.NewRat(-1, 1)) == 0
}

func isOneExpr(expr ast.Expr) bool {
	return expr != nil && expr.IsOne()
}

func canonicalSpecialOutputFunctionName(name string) string {
	// The capital spellings GAMMA and Gamma are the UPPER incomplete function (RUBI, Mathematica; see
	// isUpperGammaSpelling), and only the exact lower-case gamma is the repo's lower-incomplete reading:
	// folding GAMMA(s, z) to gamma(s, z) turned a correct antiderivative into a wrong one.
	if t := strings.TrimSpace(name); isUpperGammaSpelling(t) {
		return t
	}
	lower := strings.ToLower(strings.TrimSpace(name))
	switch lower {
	case "ei":
		return "Ei"
	case "e1":
		return "E1"
	case "ein":
		return "Ein"
	case "expintegrale", "exponentialintegrale":
		return "ExpIntegralE"
	case "si":
		return "Si"
	case "ci":
		return "Ci"
	case "cin":
		return "Cin"
	case "shi":
		return "Shi"
	case "chi":
		return "Chi"
	case "li2", "li_2", "dilog", "dilogarithm":
		return "Li_2"
	case "cl2", "cl_2", "clausen2", "clausen":
		return "Cl_2"
	case "ellipticf", "elliptic_f":
		return "EllipticF"
	case "elliptice", "elliptic_e":
		return "EllipticE"
	case "fresnels", "fresnel_s":
		return "FresnelS"
	case "fresnelc", "fresnel_c":
		return "FresnelC"
	case "gammainc", "gamma_inc", "incompletegamma", "uppergamma", "gammaupper":
		return "GammaInc"
	case "gamma", "lowergamma", "gammalower":
		return "gamma"
	case "hyp2f1", "hypergeometric2f1":
		return "Hypergeometric2F1"
	case "hypergeometricpfq", "hyperpfq", "pfq":
		return "HypergeometricPFQ"
	case "meijerg", "meijer_g":
		return "MeijerG"
	case "bessely", "bessel_y":
		return "BesselY"
	case "hankelh1", "hankel_h1", "hankel1", "besselh1", "bessel_h1":
		return "HankelH1"
	case "hankelh2", "hankel_h2", "hankel2", "besselh2", "bessel_h2":
		return "HankelH2"
	case "sphericalbesselj", "spherical_bessel_j":
		return "SphericalBesselJ"
	case "sphericalbessely", "spherical_bessel_y":
		return "SphericalBesselY"
	case "sphericalhankelh1", "spherical_hankel_h1", "sphericalhankel1":
		return "SphericalHankelH1"
	case "sphericalhankelh2", "spherical_hankel_h2", "sphericalhankel2":
		return "SphericalHankelH2"
	case "sphericalbesseli1", "spherical_bessel_i1", "modifiedsphericalbesseli1":
		return "SphericalBesselI1"
	case "sphericalbesseli2", "spherical_bessel_i2", "modifiedsphericalbesseli2":
		return "SphericalBesselI2"
	case "sphericalbesselk", "spherical_bessel_k", "modifiedsphericalbesselk":
		return "SphericalBesselK"
	case "kelvinber", "ber":
		return "KelvinBer"
	case "kelvinbei", "bei":
		return "KelvinBei"
	case "kelvinker", "ker":
		return "KelvinKer"
	case "kelvinkei", "kei":
		return "KelvinKei"
	case "hyp1f1", "hypergeometric1f1", "kummerm":
		return "Hypergeometric1F1"
	case "hyperu", "kummeru", "hypergeometricu", "tricomiu":
		return "HypergeometricU"
	case "whittakerm", "whittaker_m":
		return "WhittakerM"
	case "whittakerw", "whittaker_w":
		return "WhittakerW"
	case "paraboliccylinderu", "parabolic_cylinder_u", "pcfu", "pcu", "weberu":
		return "ParabolicCylinderU"
	case "paraboliccylinderv", "parabolic_cylinder_v", "pcfv", "pcv", "weberv":
		return "ParabolicCylinderV"
	case "paraboliccylinderd", "parabolic_cylinder_d", "pcfd", "pcd":
		return "ParabolicCylinderD"
	case "paraboliccylinderw", "parabolic_cylinder_w", "pcfw", "pcw", "weberw":
		return "ParabolicCylinderW"
	case "paraboliccylinderwprime", "parabolic_cylinder_w_prime", "pcfwprime", "pcwprime", "weberwprime":
		return "ParabolicCylinderWPrime"
	case "besseli", "bessel_i":
		return "BesselI"
	case "besselj", "bessel_j":
		return "BesselJ"
	case "besselk", "bessel_k":
		return "BesselK"
	case "struveh", "struve_h":
		return "StruveH"
	case "struvek", "struve_k":
		return "StruveK"
	case "struvel", "modifiedstruvel", "modified_struve_l":
		return "ModifiedStruveL"
	case "struvem", "modifiedstruvem", "modified_struve_m":
		return "ModifiedStruveM"
	case "lommels", "lommel_s", "lommelsmalls", "smalllommel":
		return "LommelSmallS"
	case "lommelbigs", "lommel_capital_s", "biglommel":
		return "LommelBigS"
	case "lommelsmallsprime", "lommel_small_s_prime":
		return "LommelSmallSPrime"
	case "lommelbigsprime", "lommel_big_s_prime":
		return "LommelBigSPrime"
	case "angerj", "anger_j":
		return "AngerJ"
	case "webere", "weber_e":
		return "WeberE"
	case "associatedangerwebera", "angerwebera", "anger_weber_a":
		return "AssociatedAngerWeberA"
	case "associatedangerweberaprime", "angerweberaprime", "anger_weber_a_prime":
		return "AssociatedAngerWeberAPrime"
	case "laguerrel", "laguerre_l":
		return "LaguerreL"
	case "erf":
		return "erf"
	case "erfc":
		return "erfc"
	case "erfi":
		return "erfi"
	case "inverf", "inverseerf":
		return "inverf"
	case "inverfc", "inverseerfc":
		return "inverfc"
	case "li":
		return "li"
	case "zeta", "riemannzeta":
		return "Zeta"
	case "hurwitzzeta", "zeta_hurwitz":
		return "HurwitzZeta"
	case "polylog", "polylogarithm":
		return "PolyLog"
	case "periodiczeta", "periodic_zeta":
		return "PeriodicZeta"
	case "lerchphi", "lerch", "lerchtranscendent":
		return "LerchPhi"
	case "dirichletl", "dirichlet_l":
		return "DirichletL"
	case "beta":
		return "Beta"
	case "digamma":
		return "Digamma"
	case "polygamma", "trigamma":
		return "PolyGamma"
	case "incompletebeta", "beta_inc", "betainc", "betaincomplete":
		return "IncompleteBeta"
	case "regularizedincompletebeta", "ibeta", "betaregularized":
		return "RegularizedIncompleteBeta"
	case "dawson", "dawsonf":
		return "DawsonF"
	case "goodwinstaton", "goodwinstatong":
		return "GoodwinStatonG"
	case "repeatederfc", "ierfc", "inerfc":
		return "RepeatedErfcIntegral"
	default:
		if canonical, ok := specialFunctionCanonicalRegistryName(name); ok {
			return canonical
		}
		return name
	}
}

func stripLeadingUnaryMinus(expr ast.Expr) (ast.Expr, bool) {
	u, ok := expr.(*ast.UnaryExpr)
	if !ok || u == nil || u.Op != ast.UnaryMinus || u.Expr == nil {
		return nil, false
	}
	return u.Expr, true
}

func stripAdditiveOne(expr ast.Expr) (ast.Expr, bool) {
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil || b.Op != ast.BinaryAdd {
		return nil, false
	}
	if r, ok := asRat(b.Left); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return b.Right, true
	}
	if r, ok := asRat(b.Right); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return b.Left, true
	}
	return nil, false
}

func nonNegativeIntExpr(expr ast.Expr) (int, bool) {
	r, ok := asRat(expr)
	if !ok || !r.IsInt() || r.Sign() < 0 {
		return 0, false
	}
	if !r.Num().IsInt64() {
		return 0, false
	}
	n64 := r.Num().Int64()
	if int64(int(n64)) != n64 {
		return 0, false
	}
	return int(n64), true
}

func factorialBigInt(n int) *big.Int {
	out := big.NewInt(1)
	if n <= 1 {
		return out
	}
	for i := 2; i <= n; i++ {
		out.Mul(out, big.NewInt(int64(i)))
	}
	return out
}

func digammaArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "digamma" {
		return nil, false
	}
	return call.Args[0], true
}

func simplifyDigammaReflection(left, right ast.Expr) ast.Expr {
	leftArg, okLeft := digammaArg(left)
	rightArg, okRight := digammaArg(right)
	if !okLeft || !okRight {
		return nil
	}
	oneMinus, ok := leftArg.(*ast.BinaryExpr)
	if !ok || oneMinus.Op != ast.BinarySub {
		return nil
	}
	if one, ok := asRat(oneMinus.Left); !ok || one.Cmp(big.NewRat(1, 1)) != 0 {
		return nil
	}
	if !sameExprAST(oneMinus.Right, rightArg) {
		return nil
	}
	piX := ast.NewMul(&ast.Symbol{Name: "pi"}, rightArg)
	return ast.NewMul(
		&ast.Symbol{Name: "pi"},
		&ast.CallExpr{
			Callee: &ast.Symbol{Name: "cot"},
			Args:   []ast.Expr{piX},
		},
	)
}
