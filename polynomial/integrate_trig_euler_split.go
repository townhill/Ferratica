package polynomial

// Products of trigonometric functions of TWO affine arguments, one of them only in a polynomial in sin, cos
// (RUBI batch 24, 4.7: sin(a+b*x)*sin(c+d*x)^n, cos(c+d*x)^n*sin(a+b*x)^3, sin(a+b*x)*tan(c+d*x),
// sin(x)*tan(n*x)). Euler's formula (NIST Handbook 4.14.1-4.14.2) expands the polynomial part exactly,
//
//	P(sin t1, cos t1) = sum_k c_k exp(i k t1),   sin t1 = (E - 1/E)/(2i), cos t1 = (E + 1/E)/2, E = exp(i t1),
//
// so the integrand is a finite sum of exp(i k t1) * R(t2), each term in the exponential kind of the trig chart
// (integrate_trig_log_chart.go) for k != 0 and a plain trig integrand (a nested request) for k = 0. The sum is
// certified against the ORIGINAL integrand by the caller.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// trigEulerMaxDegree bounds the total degree of the expanded polynomial part.
const trigEulerMaxDegree = 6

type eulerGauss struct{ re, im *big.Rat }

func (g eulerGauss) mul(h eulerGauss) eulerGauss {
	re := new(big.Rat).Sub(new(big.Rat).Mul(g.re, h.re), new(big.Rat).Mul(g.im, h.im))
	im := new(big.Rat).Add(new(big.Rat).Mul(g.re, h.im), new(big.Rat).Mul(g.im, h.re))
	return eulerGauss{re, im}
}

func (g eulerGauss) add(h eulerGauss) eulerGauss {
	return eulerGauss{new(big.Rat).Add(g.re, h.re), new(big.Rat).Add(g.im, h.im)}
}

func (g eulerGauss) isZero() bool { return g.re.Sign() == 0 && g.im.Sign() == 0 }

func (g eulerGauss) ast() ast.Expr {
	re := ast.Expr(ast.NewNumberLiteral(new(big.Rat).Set(g.re)))
	if g.im.Sign() == 0 {
		return re
	}
	im := ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(g.im)), trigEulerImaginaryUnit())
	if g.re.Sign() == 0 {
		return im
	}
	return ast.NewAdd(re, im)
}

// laurentE is a Laurent polynomial in E with Gaussian rational coefficients.
type laurentE map[int]eulerGauss

func (p laurentE) mul(q laurentE) laurentE {
	out := laurentE{}
	for i, a := range p {
		for j, b := range q {
			c := a.mul(b)
			if cur, ok := out[i+j]; ok {
				out[i+j] = cur.add(c)
			} else {
				out[i+j] = c
			}
		}
	}
	for k, c := range out {
		if c.isZero() {
			delete(out, k)
		}
	}
	return out
}

// trigEulerSplitAnswer returns the antiderivative of a two-argument trig product by the Euler expansion of the
// polynomial factor, or ok=false.
func trigEulerSplitAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	nums, dens, sign := collectMulFactors(parsed)
	// every trig argument of the integrand
	argOf := map[string]ast.Expr{}
	var collect func(ast.Expr)
	collect = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 && isTrigName(strings.ToLower(v.Callee.Name)) && containsVariable(v.Args[0], variable) {
				argOf[sfbpKey(v.Args[0])] = v.Args[0]
			}
			for _, a := range v.Args {
				collect(a)
			}
		case *ast.BinaryExpr:
			collect(v.Left)
			collect(v.Right)
		case *ast.UnaryExpr:
			collect(v.Expr)
		}
	}
	collect(parsed)
	isPolyFactor := func(f ast.Expr) (string, int64, string, bool) {
		base, k := f, int64(1)
		if p, ok := f.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			n, okN := sfbpSmallInteger(p.Right)
			if !okN || n < 0 {
				return "", 0, "", false
			}
			base, k = p.Left, n
		}
		call, ok := base.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			return "", 0, "", false
		}
		name := strings.ToLower(call.Callee.Name)
		if name != "sin" && name != "cos" {
			return "", 0, "", false
		}
		return name, k, sfbpKey(call.Args[0]), true
	}
	if len(argOf) != 2 {
		return "", false
	}
	var t1 string
	for k := range argOf {
		ok := true
		// every occurrence of t1 must be a top-level numerator factor sin/cos(t1)^k, k >= 0
		for _, f := range dens {
			if trigEulerHasArg(f, k, variable) {
				ok = false
			}
		}
		for _, f := range nums {
			if !trigEulerHasArg(f, k, variable) {
				continue
			}
			if _, _, key, isP := isPolyFactor(f); !isP || key != k {
				ok = false
			}
		}
		if ok {
			if t1 != "" {
				return "", false // both arguments polynomial: the ordinary product linearization handles it
			}
			t1 = k
		}
	}
	if t1 == "" {
		return "", false
	}
	poly := laurentE{0: {big.NewRat(1, 1), new(big.Rat)}}
	degree := int64(0)
	var rest []ast.Expr
	for _, f := range nums {
		name, k, key, isP := isPolyFactor(f)
		if !isP || key != t1 {
			rest = append(rest, f)
			continue
		}
		degree += k
		if degree > trigEulerMaxDegree {
			return "", false
		}
		var one laurentE
		if name == "sin" {
			one = laurentE{1: {new(big.Rat), big.NewRat(-1, 2)}, -1: {new(big.Rat), big.NewRat(1, 2)}}
		} else {
			one = laurentE{1: {big.NewRat(1, 2), new(big.Rat)}, -1: {big.NewRat(1, 2), new(big.Rat)}}
		}
		for i := int64(0); i < k; i++ {
			poly = poly.mul(one)
		}
	}
	restExpr := multiplyExprs(rest)
	if len(dens) > 0 {
		restExpr = ast.NewDiv(restExpr, multiplyExprs(dens))
	}
	if sign < 0 {
		restExpr = negateExprAST(restExpr)
	}
	theta1 := argOf[t1]
	var total ast.Expr
	for k, c := range poly {
		var piece string
		if k == 0 {
			// the linear chart first (an outermost-only route, which a nested request would not reach)
			if ans, ok := trigLinearChartRun(cloneExprAST(restExpr), variable, params); ok {
				piece = ans
			} else {
				inner, err := integrateInnerOutcome(strings.TrimSpace(formatExpr(restExpr)), variable, params)
				if err != nil || inner == nil {
					return "", false
				}
				piece = strings.TrimSpace(inner.Formatted)
				if piece == "" || isNonElementaryOutputString(piece) || strings.Contains(piece, UndecidedIntegralText) {
					return "", false
				}
			}
		} else {
			e := ast.NewCall("exp", ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(int64(k))), trigEulerImaginaryUnit()), cloneExprAST(theta1)))
			ans, ok := trigLogChartAnswer(ast.NewMul(e, cloneExprAST(restExpr)), variable, params)
			if !ok {
				return "", false
			}
			piece = ans
		}
		pa, err := parseStandaloneExpr(piece)
		if err != nil || pa == nil {
			return "", false
		}
		term := ast.Expr(ast.NewMul(c.ast(), pa))
		if total == nil {
			total = term
		} else {
			total = ast.NewAdd(total, term)
		}
	}
	if total == nil {
		return "", false
	}
	return formatExpr(total), true
}

// trigHalfAngleShiftAnswer handles factors k*(1 +- sin t) and k*(1 +- cos t) beside an exponential (RUBI 4.7.5
// F^(c*(a+b*x))/(f+f*sin(d+e*x))^2, F^(a+b*x)*cos(c+d*x)/(e+e*sin(c+d*x))) by the exact value identities
// (NIST Handbook 4.21.7 with t = 2 psi + pi/2, resp. t = 2 psi)
//
//	psi = t/2 - pi/4:  1 + sin t = 2 cos(psi)^2,  1 - sin t = 2 sin(psi)^2,  cos t = -2 sin(psi) cos(psi),
//	psi = t/2:         1 + cos t = 2 cos(psi)^2,  1 - cos t = 2 sin(psi)^2,  sin t = 2 sin(psi) cos(psi),
//
// which leave a product of trig powers of the one affine argument psi for the exponential chart. Any other
// occurrence of t (sin t in the first case, cos t in the second, tan t, ...) declines.
func trigHalfAngleShiftAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	for _, base := range []string{"sin", "cos"} {
		rewritten, ok := trigHalfAngleShiftRewrite(parsed, variable, base)
		if !ok {
			continue
		}
		if ans, ok := trigLogChartAnswer(rewritten, variable, params); ok {
			return ans, true
		}
	}
	return "", false
}

// trigHalfAngleShiftRewrite rewrites the sums k +- k*base(t) and the companion of base(t) as above; ok=false
// when no sum was rewritten or some other occurrence of t remains.
func trigHalfAngleShiftRewrite(e ast.Expr, variable, base string) (ast.Expr, bool) {
	companion := "cos"
	if base == "cos" {
		companion = "sin"
	}
	var theta ast.Expr
	sums := 0
	bad := false
	psiOf := func(t ast.Expr) ast.Expr {
		half := ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, 2)), cloneExprAST(t))
		if base == "sin" {
			return ast.NewSub(half, ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, 4)), ast.NewVar("pi")))
		}
		return half
	}
	call := func(name string, t ast.Expr) ast.Expr { return ast.NewCall(name, psiOf(t)) }
	sameTheta := func(t ast.Expr) bool {
		if theta == nil {
			theta = t
			return true
		}
		return sfbpKey(theta) == sfbpKey(t)
	}
	// k + s*k*base(t): s = +1 -> 2k cos(psi)^2, s = -1 -> 2k sin(psi)^2
	asShiftedSum := func(n ast.Expr) (ast.Expr, bool) {
		b, ok := n.(*ast.BinaryExpr)
		if !ok || (b.Op != ast.BinaryAdd && b.Op != ast.BinarySub) {
			return nil, false
		}
		k, trig := b.Left, b.Right
		if containsVariable(k, variable) {
			k, trig = b.Right, b.Left
			if b.Op == ast.BinarySub {
				return nil, false
			}
		}
		if containsVariable(k, variable) {
			return nil, false
		}
		coef, name, t, okT := phaseShiftTerm(trig, variable)
		if !okT || name != base || !containsVariable(t, variable) {
			return nil, false
		}
		sign := 1
		if b.Op == ast.BinarySub {
			sign = -1
		}
		if !radicalStringIsZero(strings.TrimSpace(formatExpr(ast.NewSub(cloneExprAST(coef), cloneExprAST(k))))) {
			if !radicalStringIsZero(strings.TrimSpace(formatExpr(ast.NewAdd(cloneExprAST(coef), cloneExprAST(k))))) {
				return nil, false
			}
			sign = -sign
		}
		if !sameTheta(t) {
			bad = true
			return nil, false
		}
		sq := "cos"
		if sign < 0 {
			sq = "sin"
		}
		return ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(k)),
			ast.NewPower(call(sq, t), ast.NewInteger(big.NewInt(2)))), true
	}
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(n ast.Expr) ast.Expr {
		if out, ok := asShiftedSum(n); ok {
			sums++
			return out
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 && isTrigName(strings.ToLower(v.Callee.Name)) && containsVariable(v.Args[0], variable) {
				if strings.ToLower(v.Callee.Name) != companion || !sameTheta(v.Args[0]) {
					bad = true
					return n
				}
				sign := int64(2)
				if base == "sin" {
					sign = -2 // cos t = -2 sin(psi) cos(psi)
				}
				return ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(sign)), call("sin", v.Args[0])), call("cos", v.Args[0]))
			}
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: v.Op, Left: rewrite(v.Left), Right: rewrite(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: rewrite(v.Expr)}
		}
		return n
	}
	out := rewrite(e)
	return out, sums > 0 && !bad
}

// trigEulerHasArg reports whether e contains a trig call whose argument has the key k.
func trigEulerHasArg(e ast.Expr, k, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 && isTrigName(strings.ToLower(v.Callee.Name)) && containsVariable(v.Args[0], variable) &&
				sfbpKey(v.Args[0]) == k {
				found = true
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(e)
	return found
}
