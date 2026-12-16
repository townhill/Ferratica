package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

type quadraticSqrtRadicand struct {
	expr string
	a    *big.Rat // a*x^2 + b*x + c
	b    *big.Rat
	c    *big.Rat
}

type radicalSumLogTerm struct {
	sign int
	rad  quadraticSqrtRadicand
}

type radicalSumLogCandidate struct {
	expr  string
	terms []radicalSumLogTerm
}

// tryIntegrateRadicalSumLogDerivative detects exact logarithmic derivatives
// of radical sums
//
//	H(x) = c + sum_i eps_i*sqrt(q_i(x)),
//
// where the q_i are rational quadratics. The derivative has the algebraic
// identity
//
//	D(log H) =
//	  (1/2 * sum_i eps_i*q_i'(x)*sqrt(q_i(x))*prod_{j != i} q_j(x))
//	  / (prod_i q_i(x) * H(x)).
//
// This is a standard logarithmic derivative in the radical compositum. Routing it
// through the generic algebraic Hermite/Rothstein-Trager path can build a large
// rational-parameterization problem and hang; the identity above proves the
// primitive directly and is checked by exact cross-multiplication before returning.
func tryIntegrateRadicalSumLogDerivative(expr ast.Expr, variable string) (string, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv || div.Left == nil || div.Right == nil {
		return "", false
	}
	candidates := collectRadicalSumLogCandidates(div.Right, variable)
	for _, cand := range candidates {
		if radicalSumLogDerivativeMatches(div.Left, div.Right, cand, variable) {
			return "log(" + cand.expr + ")", true
		}
	}
	return "", false
}

// tryIntegrateQuadraticRadicalQuotientAtanh integrates logarithmic differentials
// on the quadratic-extension curve
//
//	R(x)*sqrt(A(x))/sqrt(B(x)),  deg(A)=deg(B)=2,
//
// when R has rational simple poles p_i and each pole admits the classical
// tangent-log kernel
//
//	atanh(h_i(x)*sqrt(A)/sqrt(B)).
//
// The kernel h_i=u_i/v_i is not guessed from a table: it is the [1/1] Pade
// approximant to sqrt(B/A) at p_i. Equivalently,
//
//	B*v_i^2 - A*u_i^2 = C_i*(x-p_i)^4,
//
// so d atanh((u_i/v_i)*sqrt(A/B)) has only the intended logarithmic pole on the
// algebraic curve. The final coefficients are solved exactly over Q by matching
// rational functions after dividing out sqrt(A/B).
func tryIntegrateQuadraticRadicalQuotientAtanh(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	rads := collectQuadraticSqrtRadicands(expr, variable)
	if len(rads) < 2 {
		return "", false
	}
	exprStr := formatExpr(expr)
	if strings.TrimSpace(exprStr) == "" {
		return "", false
	}

	for i := range rads {
		for j := range rads {
			if i == j {
				continue
			}
			out, ok := tryQuadraticRadicalQuotientOrder(exprStr, rads[i], rads[j], variable)
			if ok {
				return out, true
			}
		}
	}
	return "", false
}

func tryQuadraticRadicalQuotientOrder(exprStr string, A, B quadraticSqrtRadicand, variable string) (string, bool) {
	ratioStr := "((" + exprStr + ")/(sqrt(" + A.expr + ")/sqrt(" + B.expr + ")))"
	parsed, errs := parser.Parse(ratioStr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	R, err := builder.BuildNormalized(parsed)
	if err != nil || R == nil || builder.Field == nil {
		return "", false
	}
	if R.Den == nil || R.Den.IsZero() {
		return "", false
	}
	if rationalFuncContainsExtensionVar(R, builder.Field.Extensions) {
		return "", false
	}

	poles, ok := rationalLinearPoles(R.Den, variable)
	if !ok || len(poles) == 0 {
		return "", false
	}

	kernels := make([]*RationalFunc, 0, len(poles))
	hs := make([]atanhPadeKernel, 0, len(poles))
	for _, p := range poles {
		kernel, ok := padeAtanhKernelForPole(A, B, p, variable)
		if !ok {
			return "", false
		}
		K, ok := atanhKernelDerivativeOverRadical(A, B, kernel, variable)
		if !ok || K == nil {
			return "", false
		}
		kernels = append(kernels, K)
		hs = append(hs, kernel)
	}

	coeffs, ok := solveKernelCombination(R, kernels, variable)
	if !ok || len(coeffs) != len(kernels) {
		return "", false
	}

	terms := make([]string, 0, len(coeffs))
	for idx, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		h := hs[idx].String(variable)
		arg := "(" + h + ")*sqrt(" + A.expr + ")/sqrt(" + B.expr + ")"
		terms = append(terms, "("+ratLit(c)+")*atanh("+arg+")")
	}
	if len(terms) == 0 {
		return "", false
	}
	return strings.Join(terms, " + "), true
}

func collectQuadraticSqrtRadicands(expr ast.Expr, variable string) []quadraticSqrtRadicand {
	seen := map[string]bool{}
	var out []quadraticSqrtRadicand
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(strings.TrimSpace(n.Callee.Name), "sqrt") && len(n.Args) == 1 {
				if rad, ok := quadraticSqrtRadicandFromExpr(n.Args[0], variable); ok && !seen[rad.expr] {
					seen[rad.expr] = true
					out = append(out, rad)
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(expr)
	return out
}

func collectRadicalSumLogCandidates(expr ast.Expr, variable string) []radicalSumLogCandidate {
	seen := map[string]bool{}
	var out []radicalSumLogCandidate
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		if cand, ok := radicalSumLogCandidateFromExpr(e, variable); ok && !seen[cand.expr] {
			seen[cand.expr] = true
			out = append(out, cand)
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	return out
}

func radicalSumLogCandidateFromExpr(expr ast.Expr, variable string) (radicalSumLogCandidate, bool) {
	var signed []signedRadicalSumExpr
	flattenSignedRadicalSum(expr, 1, &signed)
	if len(signed) < 2 {
		return radicalSumLogCandidate{}, false
	}
	terms := make([]radicalSumLogTerm, 0, len(signed))
	for _, item := range signed {
		if item.expr == nil {
			return radicalSumLogCandidate{}, false
		}
		if isRadicalSumConstant(item.expr, variable) {
			continue
		}
		rad, ok := quadraticSqrtFromExpr(item.expr, variable)
		if !ok {
			return radicalSumLogCandidate{}, false
		}
		terms = append(terms, radicalSumLogTerm{sign: item.sign, rad: rad})
	}
	if len(terms) < 2 {
		return radicalSumLogCandidate{}, false
	}
	return radicalSumLogCandidate{expr: formatExpr(expr), terms: terms}, true
}

type signedRadicalSumExpr struct {
	sign int
	expr ast.Expr
}

func flattenSignedRadicalSum(expr ast.Expr, sign int, out *[]signedRadicalSumExpr) {
	if expr == nil {
		return
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			flattenSignedRadicalSum(n.Expr, -sign, out)
			return
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			flattenSignedRadicalSum(n.Left, sign, out)
			flattenSignedRadicalSum(n.Right, sign, out)
			return
		case ast.BinarySub:
			flattenSignedRadicalSum(n.Left, sign, out)
			flattenSignedRadicalSum(n.Right, -sign, out)
			return
		}
	}
	*out = append(*out, signedRadicalSumExpr{sign: sign, expr: expr})
}

func isRadicalSumConstant(expr ast.Expr, variable string) bool {
	if expr == nil {
		return false
	}
	if containsVariable(expr, variable) {
		return false
	}
	if _, ok := evalNumericRationalConstant(expr); ok {
		return true
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
		return false
	}
	return rf.Den != nil && rf.Den.IsOne() && !polyMVContainsVar(rf.Num, variable)
}

func quadraticSqrtFromExpr(expr ast.Expr, variable string) (quadraticSqrtRadicand, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 ||
		!strings.EqualFold(strings.TrimSpace(call.Callee.Name), "sqrt") {
		return quadraticSqrtRadicand{}, false
	}
	return quadraticSqrtRadicandFromExpr(call.Args[0], variable)
}

func radicalSumLogDerivativeMatches(numAST, denAST ast.Expr, cand radicalSumLogCandidate, variable string) bool {
	if len(cand.terms) < 2 {
		return false
	}
	expectedNum, expectedDen := radicalSumLogDerivativeFraction(cand, variable)
	if expectedNum == "" || expectedDen == "" {
		return false
	}

	numText := formatExpr(numAST)
	denText := formatExpr(denAST)
	if numText == "" || denText == "" {
		return false
	}
	builder := NewFieldBuilder(variable)
	build := func(text string) (*RationalFunc, bool) {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 || parsed == nil {
			return nil, false
		}
		rf, err := builder.BuildNormalized(parsed)
		return rf, err == nil && rf != nil && rf.Den != nil && !rf.Den.IsZero()
	}
	num, ok1 := build(numText)
	den, ok2 := build(denText)
	expNum, ok3 := build(expectedNum)
	expDen, ok4 := build(expectedDen)
	if !ok1 || !ok2 || !ok3 || !ok4 {
		return false
	}
	// D(log H) = H'/H only means something when H != 0. expDen = (prod q_i)*H, and the q_i are
	// nonzero quadratics, so expDen is zero in the builder's field exactly when H is. The
	// candidates come from SUBEXPRESSIONS of the denominator, and one of them can vanish
	// identically, e.g. sqrt(x)*sqrt(x+1) - sqrt(x)*sqrt(x+1) inside
	// 1/(sqrt(x)*sqrt(x+1) - sqrt(x)*sqrt(x+1) + 1). Then expNum = 0 as well, both sides of the
	// cross-multiplication below are 0, and the check would accept log(0)
	// (Ferratica-yr0x). Reject a zero H, and a zero den (no integrand at all).
	if expDen.Simplify().IsZero() || den.Simplify().IsZero() {
		return false
	}
	left := num.Mul(expDen)
	right := expNum.Mul(den)
	if left == nil || right == nil {
		return false
	}
	diff := left.Sub(right).Simplify()
	return diff == nil || diff.IsZero()
}

func radicalSumLogDerivativeFraction(cand radicalSumLogCandidate, variable string) (string, string) {
	if len(cand.terms) == 0 {
		return "", ""
	}
	all := make([]string, len(cand.terms))
	for i, term := range cand.terms {
		all[i] = "(" + term.rad.expr + ")"
	}
	prodAll := strings.Join(all, "*")
	var parts []string
	for i, term := range cand.terms {
		deriv := quadraticDerivativeString(term.rad, variable)
		piece := "(" + deriv + ")*sqrt(" + term.rad.expr + ")"
		for j, other := range cand.terms {
			if i == j {
				continue
			}
			piece += "*(" + other.rad.expr + ")"
		}
		if term.sign < 0 {
			piece = "(-1)*(" + piece + ")"
		}
		parts = append(parts, piece)
	}
	return "(1/2)*(" + strings.Join(parts, " + ") + ")", "(" + prodAll + ")*(" + cand.expr + ")"
}

func quadraticDerivativeString(rad quadraticSqrtRadicand, variable string) string {
	linear := big.NewRat(0, 1)
	if rad.a != nil {
		linear.Mul(big.NewRat(2, 1), rad.a)
	}
	constant := big.NewRat(0, 1)
	if rad.b != nil {
		constant.Set(rad.b)
	}
	return linearRatPolyString(constant, linear, variable)
}

func quadraticSqrtRadicandFromExpr(expr ast.Expr, variable string) (quadraticSqrtRadicand, bool) {
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
		return quadraticSqrtRadicand{}, false
	}
	if rf.Den == nil || !rf.Den.IsOne() {
		return quadraticSqrtRadicand{}, false
	}
	a, b, c, ok := quadraticRationalCoeffs(rf.Num, variable)
	if !ok || a == nil || a.Sign() == 0 {
		return quadraticSqrtRadicand{}, false
	}
	return quadraticSqrtRadicand{
		expr: gStr(a, b, c, variable),
		a:    new(big.Rat).Set(a),
		b:    new(big.Rat).Set(b),
		c:    new(big.Rat).Set(c),
	}, true
}

func rationalFuncContainsExtensionVar(r *RationalFunc, exts []*Extension) bool {
	if r == nil || len(exts) == 0 {
		return false
	}
	for _, ext := range exts {
		if ext == nil || ext.Var == "" {
			continue
		}
		if polyMVContainsVar(r.Num, ext.Var) || polyMVContainsVar(r.Den, ext.Var) {
			return true
		}
	}
	return false
}

type atanhPadeKernel struct {
	num0 *big.Rat
	num1 *big.Rat
	den0 *big.Rat
	den1 *big.Rat
}

func (k atanhPadeKernel) String(variable string) string {
	num := linearRatPolyString(k.num0, k.num1, variable)
	den := linearRatPolyString(k.den0, k.den1, variable)
	return "(" + num + ")/(" + den + ")"
}

func padeAtanhKernelForPole(A, B quadraticSqrtRadicand, p *big.Rat, variable string) (atanhPadeKernel, bool) {
	_ = variable
	AS := shiftedQuadraticCoeffs(A, p)
	BS := shiftedQuadraticCoeffs(B, p)
	if AS[0].Sign() == 0 {
		return atanhPadeKernel{}, false
	}
	s := make([]*big.Rat, 4)
	for n := 0; n < 4; n++ {
		bn := big.NewRat(0, 1)
		if n < len(BS) {
			bn = BS[n]
		}
		acc := new(big.Rat).Set(bn)
		for i := 1; i <= n && i < len(AS); i++ {
			acc.Sub(acc, new(big.Rat).Mul(AS[i], s[n-i]))
		}
		s[n] = new(big.Rat).Quo(acc, AS[0])
	}

	c := make([]*big.Rat, 4)
	c[0] = isPerfectSquareRat(s[0])
	if c[0] == nil {
		return atanhPadeKernel{}, false
	}
	for n := 1; n < 4; n++ {
		acc := new(big.Rat).Set(s[n])
		for i := 1; i < n; i++ {
			acc.Sub(acc, new(big.Rat).Mul(c[i], c[n-i]))
		}
		c[n] = new(big.Rat).Quo(acc, new(big.Rat).Mul(big.NewRat(2, 1), c[0]))
	}
	if c[1].Sign() == 0 {
		return atanhPadeKernel{}, false
	}
	d := new(big.Rat).Neg(c[2])
	d.Quo(d, c[1])
	check := new(big.Rat).Add(c[3], new(big.Rat).Mul(d, c[2]))
	if check.Sign() != 0 {
		return atanhPadeKernel{}, false
	}

	u1 := new(big.Rat).Add(c[1], new(big.Rat).Mul(d, c[0]))
	num0 := new(big.Rat).Sub(c[0], new(big.Rat).Mul(u1, p))
	num1 := u1
	den0 := new(big.Rat).Sub(big.NewRat(1, 1), new(big.Rat).Mul(d, p))
	den1 := d
	return atanhPadeKernel{num0: num0, num1: num1, den0: den0, den1: den1}, true
}

func atanhKernelDerivativeOverRadical(A, B quadraticSqrtRadicand, kernel atanhPadeKernel, variable string) (*RationalFunc, bool) {
	field := NewDifferentialField(variable)
	D := field.DerivOp
	aPoly := polyMVFromRatCoeffs(variable, []*big.Rat{A.c, A.b, A.a})
	bPoly := polyMVFromRatCoeffs(variable, []*big.Rat{B.c, B.b, B.a})
	if aPoly == nil || bPoly == nil || aPoly.IsZero() || bPoly.IsZero() {
		return nil, false
	}
	AExpr := NewRationalFunc(aPoly, polyOne)
	BExpr := NewRationalFunc(bPoly, polyOne)
	h := NewRationalFunc(
		polyMVFromRatCoeffs(variable, []*big.Rat{kernel.num0, kernel.num1}),
		polyMVFromRatCoeffs(variable, []*big.Rat{kernel.den0, kernel.den1}),
	)
	hPrime := D.DerivRationalFunc(h)
	logDer := D.DerivRationalFunc(AExpr).Div(AExpr).Sub(D.DerivRationalFunc(BExpr).Div(BExpr))
	numer := hPrime.Add(h.Mul(logDer).Mul(NewRationalConst(big.NewRat(1, 2))))
	oneMinus := NewRationalOne().Sub(h.Mul(h).Mul(AExpr).Div(BExpr))
	if oneMinus == nil || oneMinus.IsZero() {
		return nil, false
	}
	return numer.Div(oneMinus).Simplify(), true
}

func solveKernelCombination(target *RationalFunc, kernels []*RationalFunc, variable string) ([]*big.Rat, bool) {
	if target == nil || len(kernels) == 0 {
		return nil, false
	}
	rows, rhs := sampleKernelRows(target, kernels, variable)
	n := len(kernels)
	if len(rows) < n {
		return nil, false
	}
	idx := make([]int, n)
	var tryComb func(start, depth int) ([]*big.Rat, bool)
	tryComb = func(start, depth int) ([]*big.Rat, bool) {
		if depth == n {
			A := make([][]*big.Rat, n)
			b := make([]*big.Rat, n)
			for i := 0; i < n; i++ {
				A[i] = rows[idx[i]]
				b[i] = rhs[idx[i]]
			}
			return solveRatLinearSystemQRQ(A, b)
		}
		for i := start; i <= len(rows)-(n-depth); i++ {
			idx[depth] = i
			if sol, ok := tryComb(i+1, depth+1); ok {
				if kernelCombinationResidualZero(target, kernels, sol) {
					return sol, true
				}
			}
		}
		return nil, false
	}
	return tryComb(0, 0)
}

func sampleKernelRows(target *RationalFunc, kernels []*RationalFunc, variable string) ([][]*big.Rat, []*big.Rat) {
	var rows [][]*big.Rat
	var rhs []*big.Rat
	for i := -12; i <= 12; i++ {
		x := big.NewRat(int64(i), 1)
		tv, ok := evalRationalFuncAtRat(target, variable, x)
		if !ok {
			continue
		}
		row := make([]*big.Rat, len(kernels))
		good := true
		for j, k := range kernels {
			kv, ok := evalRationalFuncAtRat(k, variable, x)
			if !ok {
				good = false
				break
			}
			row[j] = kv
		}
		if good {
			rows = append(rows, row)
			rhs = append(rhs, tv)
		}
	}
	return rows, rhs
}

func kernelCombinationResidualZero(target *RationalFunc, kernels []*RationalFunc, coeffs []*big.Rat) bool {
	sum := NewRationalZero()
	for i, k := range kernels {
		if i >= len(coeffs) || coeffs[i] == nil || coeffs[i].Sign() == 0 {
			continue
		}
		sum = sum.Add(k.Mul(NewRationalConst(coeffs[i])))
	}
	residual := target.Sub(sum).Simplify()
	return residual == nil || residual.IsZero()
}

func rationalLinearPoles(den *PolyMV, variable string) ([]*big.Rat, bool) {
	p := convertPolyMVToPolyOverField(den, variable)
	if p == nil || p.IsZero() {
		return nil, false
	}
	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, false
	}
	seen := map[string]bool{}
	var poles []*big.Rat
	for _, f := range factors {
		f = normalizePolyOverFieldInput(f)
		if f == nil || f.IsZero() || f.Degree() == 0 {
			continue
		}
		if f.Degree() != 1 {
			return nil, false
		}
		c0, ok0 := polyOverFieldCoeffAsRat(f, 0)
		c1, ok1 := polyOverFieldCoeffAsRat(f, 1)
		if !ok0 || !ok1 || c1.Sign() == 0 {
			return nil, false
		}
		root := new(big.Rat).Neg(c0)
		root.Quo(root, c1)
		key := root.String()
		if !seen[key] {
			seen[key] = true
			poles = append(poles, root)
		}
	}
	return poles, true
}

func polyOverFieldCoeffAsRat(p *PolyOverField, exp int) (*big.Rat, bool) {
	if p == nil {
		return big.NewRat(0, 1), true
	}
	var c *RationalFunc
	if exp == 0 {
		c = p.Const
	} else {
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp == exp {
				c = t.Coeff
				break
			}
		}
	}
	if c == nil {
		return big.NewRat(0, 1), true
	}
	return rationalFuncAsRat(c)
}

func shiftedQuadraticCoeffs(q quadraticSqrtRadicand, p *big.Rat) []*big.Rat {
	q0 := new(big.Rat).Add(q.c, new(big.Rat).Mul(q.b, p))
	q0.Add(q0, new(big.Rat).Mul(q.a, new(big.Rat).Mul(p, p)))
	q1 := new(big.Rat).Add(q.b, new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(q.a, p)))
	q2 := new(big.Rat).Set(q.a)
	return []*big.Rat{q0, q1, q2}
}

func polyMVFromRatCoeffs(variable string, coeffs []*big.Rat) *PolyMV {
	out := polyZero
	pow := newPolyOneDetached()
	x := NewPolyVar(variable)
	for i, c := range coeffs {
		if i == 0 {
			pow = newPolyOneDetached()
		} else if i == 1 {
			pow = x
		} else {
			pow = pow.Mul(x)
		}
		if c == nil || c.Sign() == 0 {
			continue
		}
		out = out.Add(pow.Mul(NewPolyConst(c)))
	}
	return out
}

func linearRatPolyString(c0, c1 *big.Rat, variable string) string {
	left := "0"
	if c1 != nil && c1.Sign() != 0 {
		left = "(" + ratLit(c1) + ")*" + variable
	}
	if c0 == nil || c0.Sign() == 0 {
		return left
	}
	if left == "0" {
		return "(" + ratLit(c0) + ")"
	}
	return left + " + (" + ratLit(c0) + ")"
}

func evalRationalFuncAtRat(r *RationalFunc, variable string, x *big.Rat) (*big.Rat, bool) {
	if r == nil {
		return big.NewRat(0, 1), true
	}
	num, ok := evalPolyMVAtRat(r.Num, variable, x)
	if !ok {
		return nil, false
	}
	den, ok := evalPolyMVAtRat(r.Den, variable, x)
	if !ok || den.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(num, den), true
}

func evalPolyMVAtRat(p *PolyMV, variable string, x *big.Rat) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return big.NewRat(0, 1), true
	}
	if p.Var == "" {
		if p.Const == nil {
			return big.NewRat(0, 1), true
		}
		return new(big.Rat).Set(p.Const), true
	}
	if p.Var != variable {
		return nil, false
	}
	out := big.NewRat(0, 1)
	if p.Const != nil {
		out.Set(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		cv, ok := evalPolyMVAtRat(t.Coeff, variable, x)
		if !ok {
			return nil, false
		}
		out.Add(out, new(big.Rat).Mul(cv, ratPowNonNegativeQRQ(x, t.Exp)))
	}
	return out, true
}

func ratPowNonNegativeQRQ(x *big.Rat, exp int) *big.Rat {
	if exp <= 0 {
		return big.NewRat(1, 1)
	}
	out := big.NewRat(1, 1)
	for i := 0; i < exp; i++ {
		out.Mul(out, x)
	}
	return out
}

func solveRatLinearSystemQRQ(A [][]*big.Rat, b []*big.Rat) ([]*big.Rat, bool) {
	n := len(b)
	if n == 0 || len(A) != n {
		return nil, false
	}
	aug := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, false
		}
		aug[i] = make([]*big.Rat, n+1)
		for j := 0; j < n; j++ {
			aug[i][j] = new(big.Rat).Set(A[i][j])
		}
		aug[i][n] = new(big.Rat).Set(b[i])
	}
	for col := 0; col < n; col++ {
		pivot := -1
		for r := col; r < n; r++ {
			if aug[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			return nil, false
		}
		if pivot != col {
			aug[pivot], aug[col] = aug[col], aug[pivot]
		}
		pv := new(big.Rat).Set(aug[col][col])
		for j := col; j <= n; j++ {
			aug[col][j].Quo(aug[col][j], pv)
		}
		for r := 0; r < n; r++ {
			if r == col || aug[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(aug[r][col])
			for j := col; j <= n; j++ {
				aug[r][j].Sub(aug[r][j], new(big.Rat).Mul(f, aug[col][j]))
			}
		}
	}
	sol := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		sol[i] = new(big.Rat).Set(aug[i][n])
	}
	return sol, true
}
