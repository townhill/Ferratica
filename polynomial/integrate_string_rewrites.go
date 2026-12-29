package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// rewriteHalfAngleTrigRadicalPower rewrites the half-angle perfect-square trig radicals
// (1 ± cos(u))^(1/2) and (1 ± sin(u))^(1/2) into the equivalent sqrt(...) call form, so
// the dedicated half-angle handlers — which match sqrt(...) calls — fire for the power
// spelling too. Without this, (1+cos(x))^(1/2) and (1±sin(x))^(1/2) miss those handlers:
// the former leaks an internal Weierstrass variable and the latter are reported
// non-elementary (Ferratica-gwqk, Ferratica-1jmz), while the sqrt(...)
// spellings integrate correctly.
//
// Only these 1±sin/cos perfect-square radicands are converted; polynomial radicands such
// as the Chebyshev/binomial (a+b*x)^(1/2) are intentionally left in power form so their
// dedicated handlers (which match the power spelling) keep firing.
func rewriteHalfAngleTrigRadicalPower(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		left := rewriteHalfAngleTrigRadicalPower(e.Left)
		right := rewriteHalfAngleTrigRadicalPower(e.Right)
		if e.Op == ast.BinaryPow {
			if r, ok := evalNumericRationalConstant(right); ok && r != nil && r.Cmp(big.NewRat(1, 2)) == 0 &&
				isOnePlusMinusSinCos(left) {
				return ast.NewCall("sqrt", left)
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteHalfAngleTrigRadicalPower(e.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteHalfAngleTrigRadicalPower(a)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	default:
		return expr
	}
}

// isOnePlusMinusSinCos reports whether g is 1 ± cos(u) or 1 ± sin(u), including the
// (-cos(u)) + 1, 1 + (-cos(u)) and (-1)*cos(u) sign spellings — the half-angle
// perfect-square radicands.
func isOnePlusMinusSinCos(g ast.Expr) bool {
	_, _, _, ok := matchOnePlusMinusSinCos(g)
	return ok
}

// matchOnePlusMinusSinCos decomposes g = 1 + s*T(u), where s ∈ {+1,-1} and
// T ∈ {sin,cos}. It accepts the same sign spellings as isOnePlusMinusSinCos.
func matchOnePlusMinusSinCos(g ast.Expr) (funcName string, arg ast.Expr, sign int, ok bool) {
	b, ok := g.(*ast.BinaryExpr)
	if !ok || b == nil || (b.Op != ast.BinaryAdd && b.Op != ast.BinarySub) {
		return "", nil, 0, false
	}
	switch b.Op {
	case ast.BinaryAdd:
		if isOneLiteral(b.Left) {
			return matchSignedSinCosCall(b.Right)
		}
		if isOneLiteral(b.Right) {
			return matchSignedSinCosCall(b.Left)
		}
	case ast.BinarySub:
		if isOneLiteral(b.Left) {
			fn, a, s, ok := matchSignedSinCosCall(b.Right)
			if !ok {
				return "", nil, 0, false
			}
			return fn, a, -s, true
		}
	}
	return "", nil, 0, false
}

func matchSignedSinCosCall(expr ast.Expr) (funcName string, arg ast.Expr, sign int, ok bool) {
	sign = 1
	other := expr
	if u, ok := other.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		other = u.Expr
		sign = -sign
	}
	if m, ok := other.(*ast.BinaryExpr); ok && m != nil && m.Op == ast.BinaryMul {
		if n, ok := m.Left.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(-1, 1)) == 0 {
			other = m.Right
			sign = -sign
		} else if n, ok := m.Right.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(-1, 1)) == 0 {
			other = m.Left
			sign = -sign
		}
	}
	c, ok := other.(*ast.CallExpr)
	if !ok || c == nil || c.Callee == nil || len(c.Args) != 1 {
		return "", nil, 0, false
	}
	name := strings.ToLower(c.Callee.Name)
	if name != "sin" && name != "cos" {
		return "", nil, 0, false
	}
	return name, c.Args[0], sign, true
}

// rewriteSqrtReciprocal simplifies sqrt(1/tan(x)) and sqrt(cot(x)) into 1/sqrt(tan(x))
// so algebraic integration can reuse the sqrt(tan) path.
//
// This is a change of PRESENTATION, not an identity: sqrt(1/z) = exp(pi*i*K(-ln z))/sqrt(z)
// (Corless-Jeffrey p.32, Aslaksen test 3), so the two sides differ by -1 where z is a negative
// real. Only the integration pipeline applies it, and it undoes it in the finished answer
// (planSqrtReciprocalTransport, radical_reciprocal_transport.go); the public simplify and the
// verifier do not (Ferratica-jr29g), and neither do the standalone and rationalize
// normalizers (jr29g follow-up: limit(sqrt(1/x), x, -1) was -i, rationalize(sqrt(1/x)) was the
// negative of its input for x < 0).
func rewriteSqrtReciprocal(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && strings.ToLower(e.Callee.Name) == "sqrt" && len(e.Args) == 1 {
			arg := rewriteSqrtReciprocal(e.Args[0])
			if div, ok := arg.(*ast.BinaryExpr); ok && div.Op == ast.BinaryDiv {
				if num, ok := div.Left.(*ast.NumberLiteral); ok && isNumberLiteralOne(num) {
					return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)),
						&ast.CallExpr{Callee: e.Callee, Args: []ast.Expr{rewriteSqrtReciprocal(div.Right)}})
				}
			}
			if call, ok := arg.(*ast.CallExpr); ok && call.Callee != nil &&
				strings.ToLower(call.Callee.Name) == "cot" && len(call.Args) == 1 {
				tanCall := &ast.CallExpr{Callee: &ast.Symbol{Name: "tan"}, Args: []ast.Expr{call.Args[0]}}
				return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)),
					&ast.CallExpr{Callee: e.Callee, Args: []ast.Expr{tanCall}})
			}
			return &ast.CallExpr{Callee: e.Callee, Args: []ast.Expr{arg}}
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteSqrtReciprocal(arg)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteSqrtReciprocal(e.Left),
			Right: rewriteSqrtReciprocal(e.Right),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{
			Op:   e.Op,
			Expr: rewriteSqrtReciprocal(e.Expr),
		}
	default:
		return expr
	}
}

// rewriteExpLogCompositions simplifies exp(log(f)) -> f and log(exp(f)) -> f
// when the principal-branch identities are valid in the supported real-expression
// fragment. log(exp(f)) is folded only when isGuaranteedPrincipalLogExpArgument proves
// f real-valued (or itself a log call); a complex exponent such as 4*sqrt(-1) keeps
// log(exp(f)) = f + 2*pi*i*K(f) (Ferratica-ve7d1).
//
// Source:
//   - Bronstein/Chapter 5/page_149.png (Def. 5.1.3: introduces logarithm and exponential monomials t=log(b), t=e^b)
//   - Bronstein/Chapter 5/page_151.png (Example 5.2.2: uses exp(-x + log(x)/2), i.e. exp and log composed in exponents)
//   - complex/M337 UnitA2_clean.md L1830-L1848: e^Log(z)=z on C\\{0}, while Log(e^z)=z
//     only on the strip {x+iy : -pi < y <= pi}.
func rewriteExpLogCompositions(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteExpLogCompositions(a)
		}
		name := ""
		if e.Callee != nil {
			name = strings.ToLower(e.Callee.Name)
		}

		// exp(log(f)) -> f
		if name == "exp" && len(args) == 1 {
			if inner, ok := args[0].(*ast.CallExpr); ok && inner.Callee != nil && strings.ToLower(inner.Callee.Name) == "log" && len(inner.Args) == 1 {
				return inner.Args[0]
			}
		}
		// log(exp(f)) -> f
		if name == "log" && len(args) == 1 {
			if inner, ok := args[0].(*ast.CallExpr); ok && inner.Callee != nil && strings.ToLower(inner.Callee.Name) == "exp" && len(inner.Args) == 1 {
				if isGuaranteedPrincipalLogExpArgument(inner.Args[0]) {
					return inner.Args[0]
				}
			}
		}

		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteExpLogCompositions(e.Left),
			Right: rewriteExpLogCompositions(e.Right),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteExpLogCompositions(e.Expr)}
	default:
		return expr
	}
}

// isGuaranteedPrincipalLogExpArgument reports whether Log(exp(u)) = u is proved for the exponent
// u: u is real for every real value of every symbol where it is defined (Im u = 0, so K(u) = 0),
// or u is itself a principal logarithm log(w) (Corless-Jeffrey Thm 2, p.30: K(ln w) = 0 for
// every w). Any other u may have Im u outside (-pi, pi]: log(exp(4*sqrt(-1))) is (4-2*pi)*i, not
// 4*i, and sqrt(x) leaves the strip for x < -pi^2 (Ferratica-ve7d1; real_valued_expr.go).
func isGuaranteedPrincipalLogExpArgument(expr ast.Expr) bool {
	return isProvablyRealValuedExpr(expr) || isPrincipalLogCall(expr)
}

// rewriteExpSumToProduct expands exp(A+B) → exp(A)*exp(B), e^(A+B) → exp(A)*exp(B),
// and the corresponding subtraction quotient when the exponent contains a transcendental
// subexpression (another exp/Euler-power layer or log call). This normalizes composite
// tower arguments like exp(x+exp(x)) and e^(x+e^x) so the field builder can construct
// the correct two-level hyperexponential tower instead of an unrecognized single-argument
// tower.
//
// Source:
// - Bronstein §5.2 Example 5.2.2: exp(-x + log(x)/2) is handled via tower factoring.
// - Bronstein Def 5.1.3: t_i = exp(b_i)=e^{b_i} is a primitive monomial; tower must be split.
//
// Only applied when the exp argument has a transcendental sub-term to avoid
// over-aggressively expanding exp(a*x + b) (which is already correct as-is).
func rewriteExpSumToProduct(expr ast.Expr) ast.Expr {
	if expr == nil {
		return expr
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteExpSumToProduct(a)
		}
		return rewriteExpLayerSumToProduct(&ast.CallExpr{Callee: e.Callee, Args: args})
	case *ast.BinaryExpr:
		rewritten := &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteExpSumToProduct(e.Left),
			Right: rewriteExpSumToProduct(e.Right),
		}
		return rewriteExpLayerSumToProduct(rewritten)
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteExpSumToProduct(e.Expr)}
	default:
		return expr
	}
}

func rewriteExpLayerSumToProduct(expr ast.Expr) ast.Expr {
	arg, ok := expLayerArgument(expr)
	if !ok || arg == nil {
		return expr
	}
	bin, ok := arg.(*ast.BinaryExpr)
	if !ok || bin == nil || (bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub) {
		return expr
	}
	// Only split if at least one side contains a transcendental call or Euler-power
	// exponential layer. Leave affine exp(a*x+b) intact; it is already a single
	// Bronstein exponential monomial and splitting it just worsens display.
	if !containsTranscendentalCall(bin.Left) && !containsTranscendentalCall(bin.Right) {
		return expr
	}
	expLeft := ast.NewCall("exp", bin.Left)
	expRight := ast.NewCall("exp", bin.Right)
	if bin.Op == ast.BinaryAdd {
		return ast.NewMul(expLeft, expRight)
	}
	return ast.NewDiv(expLeft, expRight)
}

// containsTranscendentalCall reports whether expr contains any call to a transcendental
// function (exp/e^, log, sin, cos, tan, sinh, cosh, tanh, arcsin, arccos, arctan, etc.).
func containsTranscendentalCall(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	transcendental := map[string]bool{
		"exp": true, "log": true, "ln": true,
		"sin": true, "cos": true, "tan": true,
		"sec": true, "csc": true, "cot": true,
		"sinh": true, "cosh": true, "tanh": true,
		"arcsin": true, "arccos": true, "arctan": true,
		"asin": true, "acos": true, "atan": true,
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && transcendental[strings.ToLower(e.Callee.Name)] {
			return true
		}
		for _, a := range e.Args {
			if containsTranscendentalCall(a) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow && isEulerSymbolExpr(e.Left) {
			return true
		}
		return containsTranscendentalCall(e.Left) || containsTranscendentalCall(e.Right)
	case *ast.UnaryExpr:
		return containsTranscendentalCall(e.Expr)
	}
	return false
}

// rewriteTrigInverseTrigCompositions simplifies direct trig-of-inverse-trig compositions.
//
// These compositions should be simplified before field construction; otherwise the integrator
// may introduce unnecessary transcendental extensions and misclassify an integrand as non-elementary.
//
// Implemented identities:
//
//	sin(arcsin(u)) → u
//	cos(arccos(u)) → u
//	tan(arctan(u)) → u
//	sin(arctan(u)) → u / sqrt(1 + u^2)
//	cos(arctan(u)) → 1 / sqrt(1 + u^2)
//	sin(arccos(u)) → sqrt(1 - u^2)
//	cos(arcsin(u)) → sqrt(1 - u^2)
//	tan(arcsin(u)) → u / sqrt(1 - u^2)
//	tan(arccos(u)) → sqrt(1 - u^2) / u
//	cosh(arcsinh(u)) → sqrt(1 + u^2)
//	tanh(arcsinh(u)) → u / sqrt(1 + u^2)
//	exp(arcsinh(u)) → u + sqrt(1 + u^2)
//	sinh(arccosh(u)) → sqrt(u^2 - 1)
//	tanh(arccosh(u)) → sqrt(u^2 - 1) / u
//	sinh(arctanh(u)) → u / sqrt(1 - u^2)
//	cosh(arctanh(u)) → 1 / sqrt(1 - u^2)
func rewriteTrigInverseTrigCompositions(expr ast.Expr) ast.Expr {
	return rewriteTrigInverseTrigCompositionsMode(expr, false)
}

// rewriteTrigInverseTrigCompositionsMode is rewriteTrigInverseTrigCompositions with the radical of
// sinh(acosh u) chosen by the caller. With principal it is sqrt(u-1)*sqrt(u+1), both roots principal
// (NIST 4.37.19): the function itself on the whole real line, for the commands that print a value
// (simplify, the REPL's diff). Without, it is the merged sqrt(u^2-1) that the integration routes
// match and transport back to the integrand's radicals; as a function it is the negative for real
// u < -1 (Corless-Jeffrey p.31), where exp(acosh u) = u - sqrt(u^2-1) (Ferratica-ry8rt).
func rewriteTrigInverseTrigCompositionsMode(expr ast.Expr, principal bool) ast.Expr {
	sqrt1MinusSq := func(u ast.Expr) ast.Expr {
		return ast.NewCall("sqrt", ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(2, 1)))))
	}
	sqrt1PlusSq := func(u ast.Expr) ast.Expr {
		return ast.NewCall("sqrt", ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(2, 1)))))
	}
	sqrtSqMinus1 := func(u ast.Expr) ast.Expr {
		one := ast.NewNumberLiteral(big.NewRat(1, 1))
		if principal {
			return ast.NewMul(ast.NewCall("sqrt", ast.NewSub(u, one)), ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(u), cloneExprAST(one))))
		}
		return ast.NewCall("sqrt", ast.NewSub(ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(2, 1))), one))
	}

	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteTrigInverseTrigCompositionsMode(a, principal)
		}

		if len(args) == 1 && args[0] != nil {
			if inner, ok := args[0].(*ast.CallExpr); ok && inner != nil && inner.Callee != nil && len(inner.Args) == 1 && inner.Args[0] != nil {
				u := inner.Args[0]
				outer := strings.ToLower(e.Callee.Name)
				innerName := strings.ToLower(inner.Callee.Name)

				switch outer {
				case "sin":
					switch innerName {
					case "arcsin", "asin":
						return u
					case "arccos", "acos":
						return sqrt1MinusSq(u)
					case "arctan", "atan":
						return ast.NewDiv(u, sqrt1PlusSq(u))
					}
				case "cos":
					switch innerName {
					case "arccos", "acos":
						return u
					case "arcsin", "asin":
						return sqrt1MinusSq(u)
					case "arctan", "atan":
						return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), sqrt1PlusSq(u))
					}
				case "tan":
					switch innerName {
					case "arctan", "atan":
						return u
					case "arcsin", "asin":
						return ast.NewDiv(u, sqrt1MinusSq(u))
					case "arccos", "acos":
						return ast.NewDiv(sqrt1MinusSq(u), u)
					}
				case "sinh":
					switch innerName {
					case "arcsinh", "asinh":
						return u
					case "arccosh", "acosh":
						return sqrtSqMinus1(u)
					case "arctanh", "atanh":
						return ast.NewDiv(u, sqrt1MinusSq(u))
					}
				case "cosh":
					switch innerName {
					case "arccosh", "acosh":
						return u
					case "arcsinh", "asinh":
						return sqrt1PlusSq(u)
					case "arctanh", "atanh":
						return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), sqrt1MinusSq(u))
					}
				case "tanh":
					switch innerName {
					case "arctanh", "atanh":
						return u
					case "arcsinh", "asinh":
						return ast.NewDiv(u, sqrt1PlusSq(u))
					case "arccosh", "acosh":
						return ast.NewDiv(sqrtSqMinus1(u), u)
					}
				case "exp":
					switch innerName {
					case "arcsinh", "asinh":
						return ast.NewAdd(u, sqrt1PlusSq(u))
					case "arccosh", "acosh":
						return ast.NewAdd(u, sqrtSqMinus1(u))
					}
				}
			}
		}

		return &ast.CallExpr{Callee: e.Callee, Args: args}

	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteTrigInverseTrigCompositionsMode(e.Left, principal),
			Right: rewriteTrigInverseTrigCompositionsMode(e.Right, principal),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteTrigInverseTrigCompositionsMode(e.Expr, principal)}
	default:
		return expr
	}
}

// rewriteInverseTrigCofunctionIdentities applies exact cofunction identities
// before field construction:
//
//	arcsin(u) + arccos(u) = π/2
//	arcsec(u) + arccsc(u) = π/2
//
// but not arctan(u) + arccot(u), which is π/2 only where u > 0 and −π/2 where u < 0 (cofunctionOf,
// Ferratica-hei75); the field builder resolves that pair with a locally constant sum instead.
//
// and the derived product rewrite
//
//	f(u)*g(u) = h(u) * (π/2 - h(u))
//
// for cofunction pairs with the same argument. This keeps elementary inverse-trig
// families such as arcsin(x)*arccos(x) out of the heavier algebraic exact path.
func rewriteInverseTrigCofunctionIdentities(expr ast.Expr) ast.Expr {
	piHalfExpr := func() ast.Expr {
		return ast.NewDiv(&ast.Symbol{Name: "π"}, ast.NewNumberLiteral(big.NewRat(2, 1)))
	}
	canonicalName := func(name string) string {
		switch strings.ToLower(strings.TrimSpace(name)) {
		case "asin", "arcsin":
			return "arcsin"
		case "acos", "arccos":
			return "arccos"
		case "atan", "arctan":
			return "arctan"
		case "acot", "arccot":
			return "arccot"
		case "asec", "arcsec":
			return "arcsec"
		case "acsc", "arccsc":
			return "arccsc"
		default:
			return strings.ToLower(strings.TrimSpace(name))
		}
	}
	sameArgument := func(left, right ast.Expr) bool {
		l := ast.Format(rewriteNeutralElements(cloneExprAST(left)))
		r := ast.Format(rewriteNeutralElements(cloneExprAST(right)))
		return l == r
	}
	matchInverseTrigCall := func(expr ast.Expr) (string, ast.Expr, bool) {
		call, ok := expr.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
			return "", nil, false
		}
		name := canonicalName(call.Callee.Name)
		switch name {
		case "arcsin", "arccos", "arctan", "arccot", "arcsec", "arccsc":
			return name, call.Args[0], true
		default:
			return "", nil, false
		}
	}

	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(expr ast.Expr) ast.Expr {
		switch e := expr.(type) {
		case *ast.BinaryExpr:
			left := rewrite(e.Left)
			right := rewrite(e.Right)
			cur := &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}

			leftName, leftArg, leftOK := matchInverseTrigCall(left)
			rightName, rightArg, rightOK := matchInverseTrigCall(right)
			if leftOK && rightOK && sameArgument(leftArg, rightArg) {
				if target, ok := cofunctionOf(leftName); ok && target == rightName && cofunctionSumIsPiHalf(leftName) {
					leftExpr := cloneExprAST(left)
					switch cur.Op {
					case ast.BinaryAdd:
						return piHalfExpr()
					case ast.BinarySub:
						return ast.NewSub(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), leftExpr), piHalfExpr())
					case ast.BinaryMul:
						return ast.NewMul(leftExpr, ast.NewSub(piHalfExpr(), cloneExprAST(leftExpr)))
					}
				}
			}
			return cur
		case *ast.CallExpr:
			args := make([]ast.Expr, len(e.Args))
			for i, arg := range e.Args {
				args[i] = rewrite(arg)
			}
			return &ast.CallExpr{Callee: e.Callee, Args: args}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: e.Op, Expr: rewrite(e.Expr)}
		default:
			return expr
		}
	}

	return rewrite(expr)
}

func tryIntegrateArcsinArccosProduct(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return "", false
	}
	isInverseCallOfVar := func(e ast.Expr, names ...string) bool {
		call, ok := e.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || !isSymbolNamed(call.Args[0], variable) {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		for _, want := range names {
			if name == want {
				return true
			}
		}
		return false
	}
	isPiHalf := func(e ast.Expr) bool {
		div, ok := e.(*ast.BinaryExpr)
		if !ok || div == nil || div.Op != ast.BinaryDiv {
			return false
		}
		sym, ok := div.Left.(*ast.Symbol)
		if !ok || sym == nil || (sym.Name != "pi" && sym.Name != "π") {
			return false
		}
		den, ok := div.Right.(*ast.NumberLiteral)
		return ok && den != nil && den.Value != nil && den.Value.Cmp(big.NewRat(2, 1)) == 0
	}
	isPiHalfMinusArcsin := func(e ast.Expr) bool {
		sub, ok := e.(*ast.BinaryExpr)
		return ok && sub != nil && sub.Op == ast.BinarySub && isPiHalf(sub.Left) && isInverseCallOfVar(sub.Right, "asin", "arcsin")
	}
	leftSin := isInverseCallOfVar(bin.Left, "asin", "arcsin")
	rightSin := isInverseCallOfVar(bin.Right, "asin", "arcsin")
	leftCos := isInverseCallOfVar(bin.Left, "acos", "arccos")
	rightCos := isInverseCallOfVar(bin.Right, "acos", "arccos")
	if !(leftSin && rightCos) && !(leftCos && rightSin) && !(leftSin && isPiHalfMinusArcsin(bin.Right)) && !(rightSin && isPiHalfMinusArcsin(bin.Left)) {
		return "", false
	}

	// With a = arcsin(x), arccos(x)=π/2-a and
	// ∫a dx = x*a + sqrt(1-x^2),
	// ∫a^2 dx = x*a^2 + 2*a*sqrt(1-x^2) - 2*x.
	x := variable
	a := "arcsin(" + x + ")"
	s := "sqrt(1-" + x + "^2)"
	return "(pi/2)*(" + x + "*" + a + "+" + s + ")-(" + x + "*" + a + "^2+2*" + a + "*" + s + "-2*" + x + ")", true
}

func rewriteInverseHyperbolicLogForms(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}

	matchUnitCoeff := func(e ast.Expr) bool {
		num, ok := e.(*ast.NumberLiteral)
		return ok && num != nil && num.Value != nil && num.Value.Cmp(big.NewRat(1, 1)) == 0
	}

	var matchAtanhLogArg func(ast.Expr) (ast.Expr, bool)
	matchAtanhLogArg = func(e ast.Expr) (ast.Expr, bool) {
		call, ok := e.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
			return nil, false
		}
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if name != "log" && name != "ln" {
			return nil, false
		}
		div, ok := call.Args[0].(*ast.BinaryExpr)
		if !ok || div == nil || div.Op != ast.BinaryDiv {
			return nil, false
		}
		num, ok := div.Left.(*ast.BinaryExpr)
		if !ok || num == nil || num.Op != ast.BinaryAdd || !matchUnitCoeff(num.Left) {
			return nil, false
		}
		den, ok := div.Right.(*ast.BinaryExpr)
		if !ok || den == nil || den.Op != ast.BinarySub || !matchUnitCoeff(den.Left) {
			return nil, false
		}
		if ast.Format(rewriteNeutralElements(cloneExprAST(num.Right))) != ast.Format(rewriteNeutralElements(cloneExprAST(den.Right))) {
			return nil, false
		}
		return num.Right, true
	}

	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteInverseHyperbolicLogForms(e.Expr)}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteInverseHyperbolicLogForms(arg)
		}
		return ast.NewCall(e.Callee.Name, args...)
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := rewriteInverseHyperbolicLogForms(e.Left)
		right := rewriteInverseHyperbolicLogForms(e.Right)
		half := big.NewRat(1, 2)
		switch e.Op {
		case ast.BinaryMul:
			if num, ok := left.(*ast.NumberLiteral); ok && num != nil && num.Value != nil && num.Value.Cmp(half) == 0 {
				if u, ok := matchAtanhLogArg(right); ok {
					return ast.NewCall("arctanh", u)
				}
			}
			if num, ok := right.(*ast.NumberLiteral); ok && num != nil && num.Value != nil && num.Value.Cmp(half) == 0 {
				if u, ok := matchAtanhLogArg(left); ok {
					return ast.NewCall("arctanh", u)
				}
			}
		case ast.BinaryDiv:
			if num, ok := right.(*ast.NumberLiteral); ok && num != nil && num.Value != nil && num.Value.Cmp(big.NewRat(2, 1)) == 0 {
				if u, ok := matchAtanhLogArg(left); ok {
					return ast.NewCall("arctanh", u)
				}
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	default:
		return expr
	}
}

// rewriteNeutralElements performs safe algebraic simplifications involving neutral elements:
//
//	1*f -> f, f*1 -> f
//	0*f -> 0, f*0 -> 0
//	f+0 -> f, 0+f -> f
//	f-0 -> f, 0-f -> -f
//	f/1 -> f, 0/f -> 0
//
// This is intentionally conservative (no general constant folding) and exists primarily to
// make structurally-equivalent bases identical for subsequent rewrites (e.g. b^(p)*b^(q)).
func rewriteNeutralElements(expr ast.Expr) ast.Expr {
	isZero := func(e ast.Expr) bool {
		lit, ok := e.(*ast.NumberLiteral)
		return ok && lit != nil && lit.Value != nil && lit.Value.Sign() == 0
	}
	isOne := func(e ast.Expr) bool {
		lit, ok := e.(*ast.NumberLiteral)
		return ok && lit != nil && lit.Value != nil && lit.Value.Cmp(big.NewRat(1, 1)) == 0
	}

	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		inner := rewriteNeutralElements(e.Expr)
		// +f -> f
		if e.Op == ast.UnaryPlus {
			return inner
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteNeutralElements(a)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := rewriteNeutralElements(e.Left)
		right := rewriteNeutralElements(e.Right)

		switch e.Op {
		case ast.BinaryMul:
			if isZero(left) || isZero(right) {
				return ast.NewNumberLiteral(big.NewRat(0, 1))
			}
			if isOne(left) {
				return right
			}
			if isOne(right) {
				return left
			}
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		case ast.BinaryAdd:
			if isZero(left) {
				return right
			}
			if isZero(right) {
				return left
			}
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		case ast.BinarySub:
			if isZero(right) {
				return left
			}
			if isZero(left) {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right}
			}
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		case ast.BinaryDiv:
			if isZero(left) {
				return ast.NewNumberLiteral(big.NewRat(0, 1))
			}
			if isOne(right) {
				return left
			}
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		default:
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
	default:
		return expr
	}
}

// rewriteExactMulDivCancellation cancels identical multiplicative factors across a
// product/division tree without any algebraic factorization. This is deliberately
// conservative: only exact AST-equal factors are canceled.
func rewriteExactMulDivCancellation(expr ast.Expr) ast.Expr {
	numFactors, denFactors, ok := collectMulDivFactorsForCancellation(expr, false)
	if !ok {
		return expr
	}
	if len(numFactors) == 0 {
		return expr
	}

	denBuckets := make(map[string][]int)
	for i, factor := range denFactors {
		key := ast.FormatS(rewriteNeutralElements(factor))
		denBuckets[key] = append(denBuckets[key], i)
	}

	keepNum := make([]bool, len(numFactors))
	for i := range keepNum {
		keepNum[i] = true
	}
	keepDen := make([]bool, len(denFactors))
	for i := range keepDen {
		keepDen[i] = true
	}

	changed := false
	for i, factor := range numFactors {
		key := ast.FormatS(rewriteNeutralElements(factor))
		indices := denBuckets[key]
		if len(indices) == 0 {
			continue
		}
		j := indices[len(indices)-1]
		denBuckets[key] = indices[:len(indices)-1]
		keepNum[i] = false
		keepDen[j] = false
		changed = true
	}
	if !changed {
		return expr
	}

	reducedNum := make([]ast.Expr, 0, len(numFactors))
	for i, factor := range numFactors {
		if keepNum[i] {
			reducedNum = append(reducedNum, factor)
		}
	}
	reducedDen := make([]ast.Expr, 0, len(denFactors))
	for i, factor := range denFactors {
		if keepDen[i] {
			reducedDen = append(reducedDen, factor)
		}
	}

	return rebuildMulDivExpr(reducedNum, reducedDen)
}

// rewriteExactAdditiveQuotientCancellation distributes a single additive
// numerator factor over a common denominator, then cancels only syntactically
// identical multiplicative factors in every summand. It runs before
// rewriteSqrtProduct: otherwise products such as sqrt(x)*sqrt(x+1) are merged
// into a new radical and the exact factors shared with the denominator are lost.
//
// This is the constructive term decomposition for a compositum of simple
// radical extensions described in Trager, Appendix A.1, pp. 289-290: an
// element is decomposed into radical-basis terms and each term is integrated
// in its lower-degree simple extension. Requiring an exact cancellation in
// every summand keeps this rewrite conservative; unrelated non-polynomial
// quotients are left in their original routing form.
func rewriteExactAdditiveQuotientCancellation(expr ast.Expr) ast.Expr {
	// Keep unrelated integration routes bit-for-bit unchanged. In particular,
	// expensive trig/algebraic candidates are budget-sensitive and must not pay
	// for factor collection unless distributivity can actually apply.
	if !hasAdditiveNumeratorFactor(expr, false) {
		return expr
	}
	// Prefer ordinary fraction cancellation when a factor is common to the
	// entire numerator. Besides being the canonical algebraic order, this keeps
	// a polynomial numerator intact for downstream Hermite/Chebyshev reduction.
	// Distributivity is only needed when the canceling factor differs by summand.
	if globallyReduced := rewriteExactMulDivCancellation(expr); globallyReduced != expr {
		before := ast.FormatS(rewriteNeutralElements(expr))
		after := ast.FormatS(rewriteNeutralElements(globallyReduced))
		if before != after {
			return globallyReduced
		}
	}

	numFactors, denFactors, ok := collectMulDivFactorsForCancellation(expr, false)
	if !ok || len(numFactors) == 0 || len(denFactors) == 0 {
		return expr
	}

	additiveIndex := -1
	for i, factor := range numFactors {
		if !isTopLevelAdditiveExpr(factor) {
			continue
		}
		if additiveIndex >= 0 {
			// Distributing a product of sums can grow exponentially. The exact
			// single-sum normalization is sufficient for the intended theorem route.
			return expr
		}
		additiveIndex = i
	}
	if additiveIndex < 0 {
		return expr
	}

	commonNum := make([]ast.Expr, 0, len(numFactors)-1)
	commonNum = append(commonNum, numFactors[:additiveIndex]...)
	commonNum = append(commonNum, numFactors[additiveIndex+1:]...)

	rewritten, leaves, allCanceled := rewriteAdditiveQuotientLeaves(
		numFactors[additiveIndex], commonNum, denFactors,
	)
	if !allCanceled || leaves < 2 || rewritten == nil {
		return expr
	}
	return rewriteNeutralElements(rewritten)
}

// hasAdditiveNumeratorFactor is the allocation-free routing predicate for
// rewriteExactAdditiveQuotientCancellation. The invert flag records whether the
// current multiplication/division subtree contributes factors to the common
// denominator. An additive expression only qualifies on the numerator side.
func hasAdditiveNumeratorFactor(expr ast.Expr, invert bool) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return false
	}
	switch bin.Op {
	case ast.BinaryMul:
		if invert {
			return false
		}
		return hasAdditiveNumeratorFactor(bin.Left, false) ||
			hasAdditiveNumeratorFactor(bin.Right, false)
	case ast.BinaryDiv:
		return hasAdditiveNumeratorFactor(bin.Left, invert) ||
			hasAdditiveNumeratorFactor(bin.Right, !invert)
	case ast.BinaryAdd, ast.BinarySub:
		return !invert
	default:
		return false
	}
}

func isTopLevelAdditiveExpr(expr ast.Expr) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	return ok && bin != nil && (bin.Op == ast.BinaryAdd || bin.Op == ast.BinarySub)
}

func rewriteAdditiveQuotientLeaves(additive ast.Expr, commonNum, denFactors []ast.Expr) (ast.Expr, int, bool) {
	if bin, ok := additive.(*ast.BinaryExpr); ok && bin != nil {
		switch bin.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, leftLeaves, leftOK := rewriteAdditiveQuotientLeaves(bin.Left, commonNum, denFactors)
			right, rightLeaves, rightOK := rewriteAdditiveQuotientLeaves(bin.Right, commonNum, denFactors)
			if !leftOK || !rightOK {
				return nil, leftLeaves + rightLeaves, false
			}
			return &ast.BinaryExpr{Op: bin.Op, Left: left, Right: right}, leftLeaves + rightLeaves, true
		}
	}

	if unary, ok := additive.(*ast.UnaryExpr); ok && unary != nil &&
		(unary.Op == ast.UnaryMinus || unary.Op == ast.UnaryPlus) {
		rewritten, leaves, canceled := rewriteAdditiveQuotientLeaves(unary.Expr, commonNum, denFactors)
		if !canceled {
			return nil, leaves, false
		}
		if unary.Op == ast.UnaryPlus {
			return rewritten, leaves, true
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: rewritten}, leaves, true
	}

	num := make([]ast.Expr, 0, len(commonNum)+1)
	num = append(num, commonNum...)
	num = append(num, additive)
	candidate := rebuildMulDivExpr(num, denFactors)
	reduced := rewriteExactMulDivCancellation(candidate)
	before := ast.FormatS(rewriteNeutralElements(candidate))
	after := ast.FormatS(rewriteNeutralElements(reduced))
	if before == after {
		return nil, 1, false
	}
	return reduced, 1, true
}

func collectMulDivFactorsForCancellation(expr ast.Expr, invert bool) ([]ast.Expr, []ast.Expr, bool) {
	if expr == nil {
		return nil, nil, false
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.CallExpr:
		if invert {
			return nil, []ast.Expr{expr}, true
		}
		return []ast.Expr{expr}, nil, true
	case *ast.UnaryExpr:
		if e == nil {
			return nil, nil, false
		}
		if e.Op != ast.UnaryMinus && e.Op != ast.UnaryPlus {
			if invert {
				return nil, []ast.Expr{expr}, true
			}
			return []ast.Expr{expr}, nil, true
		}
		if invert {
			return nil, []ast.Expr{expr}, true
		}
		return []ast.Expr{expr}, nil, true
	case *ast.BinaryExpr:
		if e == nil {
			return nil, nil, false
		}
		switch e.Op {
		case ast.BinaryMul:
			ln, ld, okLeft := collectMulDivFactorsForCancellation(e.Left, invert)
			rn, rd, okRight := collectMulDivFactorsForCancellation(e.Right, invert)
			if !okLeft || !okRight {
				return nil, nil, false
			}
			return append(ln, rn...), append(ld, rd...), true
		case ast.BinaryDiv:
			ln, ld, okLeft := collectMulDivFactorsForCancellation(e.Left, invert)
			rn, rd, okRight := collectMulDivFactorsForCancellation(e.Right, !invert)
			if !okLeft || !okRight {
				return nil, nil, false
			}
			return append(ln, rn...), append(ld, rd...), true
		default:
			if invert {
				return nil, []ast.Expr{expr}, true
			}
			return []ast.Expr{expr}, nil, true
		}
	default:
		if invert {
			return nil, []ast.Expr{expr}, true
		}
		return []ast.Expr{expr}, nil, true
	}
}

func rebuildMulDivExpr(numFactors, denFactors []ast.Expr) ast.Expr {
	buildProduct := func(factors []ast.Expr) ast.Expr {
		if len(factors) == 0 {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		out := factors[0]
		for i := 1; i < len(factors); i++ {
			out = &ast.BinaryExpr{Op: ast.BinaryMul, Left: out, Right: factors[i]}
		}
		return out
	}

	num := buildProduct(numFactors)
	den := buildProduct(denFactors)
	if den == nil || isOneLiteral(den) {
		return num
	}
	return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: num, Right: den}
}

func tryIntegrateAffinePowerConstExponent(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return "", false
	}

	base := bin.Left
	exp := bin.Right

	// Require exponent to be constant w.r.t. variable (may be irrational like sqrt(2), or symbolic like a).
	if !isConstantWrtVar(exp, variable) {
		return "", false
	}

	k, ok := matchAffineConstTimesVar(base, variable)
	if !ok {
		return "", false
	}

	// If k is literally 0, base does not actually depend on variable; don't handle here.
	if lit, ok := k.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil && lit.Value.Sign() == 0 {
		return "", false
	}

	var rationalExp *big.Rat
	hasRationalExp := false
	if r, ok := evalNumericRationalConstant(exp); ok {
		rationalExp = r
		hasRationalExp = true
		if rationalExp.Sign() >= 0 && rationalExp.Denom().Cmp(big.NewInt(2)) <= 0 {
			// Leave sqrt / 1/sqrt / integer powers to the older canonical paths.
			return "", false
		}
	}

	isOne := func(e ast.Expr) bool {
		lit, ok := e.(*ast.NumberLiteral)
		return ok && lit != nil && lit.Value != nil && lit.Value.Cmp(big.NewRat(1, 1)) == 0
	}
	isMinusOne := func(e ast.Expr) bool {
		if lit, ok := e.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil {
			return lit.Value.Cmp(big.NewRat(-1, 1)) == 0
		}
		if u, ok := e.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
			if lit, ok := u.Expr.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil {
				return lit.Value.Cmp(big.NewRat(1, 1)) == 0
			}
		}
		return false
	}

	var anti ast.Expr
	if isMinusOne(exp) {
		// ∫ (k*x+c)^(-1) dx = log(k*x+c)/k
		logCall := ast.NewCall("log", base)
		if isOne(k) {
			anti = logCall
		} else {
			anti = ast.NewDiv(logCall, k)
		}
	} else if hasRationalExp {
		expPlusOneRat := new(big.Rat).Add(new(big.Rat).Set(rationalExp), big.NewRat(1, 1))
		expPlusOne := ast.NewNumberLiteral(expPlusOneRat)
		powExpr := ast.NewPower(base, expPlusOne)
		if isOne(k) {
			anti = ast.NewDiv(powExpr, expPlusOne)
		} else {
			anti = ast.NewDiv(powExpr, ast.NewMul(k, expPlusOne))
		}
	} else {
		one := ast.NewNumberLiteral(big.NewRat(1, 1))
		expPlusOne := ast.NewAdd(exp, one)

		// Prefer an exponential/log form instead of a non-rational power node,
		// since the polynomial field builder can reason about exp/log but not
		// general exponentiation with algebraic/symbolic exponents.
		//
		// (k*x+c)^a = exp(a*log(k*x+c)), so an antiderivative is:
		//   (k*x+c)*exp(a*log(k*x+c)) / (k*(a+1)).
		logBase := ast.NewCall("log", base)
		expArg := ast.NewMul(exp, logBase)
		powAsExp := ast.NewCall("exp", expArg)
		num := ast.NewMul(base, powAsExp)

		if isOne(k) {
			anti = ast.NewDiv(num, expPlusOne)
		} else {
			anti = ast.NewDiv(num, ast.NewMul(k, expPlusOne))
		}
	}

	anti = rewriteNeutralElements(anti)
	return normalizeKeptPatternResult(formatExpr(anti)), true
}

func evalNumericRationalConstant(expr ast.Expr) (*big.Rat, bool) {
	if expr == nil {
		return nil, false
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e == nil || e.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(e.Value), true
	case *ast.UnaryExpr:
		if e == nil {
			return nil, false
		}
		v, ok := evalNumericRationalConstant(e.Expr)
		if !ok {
			return nil, false
		}
		switch e.Op {
		case ast.UnaryPlus:
			return v, true
		case ast.UnaryMinus:
			return new(big.Rat).Neg(v), true
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, false
		}
		lv, okL := evalNumericRationalConstant(e.Left)
		rv, okR := evalNumericRationalConstant(e.Right)
		if !okL || !okR {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryAdd:
			return new(big.Rat).Add(lv, rv), true
		case ast.BinarySub:
			return new(big.Rat).Sub(lv, rv), true
		case ast.BinaryMul:
			return new(big.Rat).Mul(lv, rv), true
		case ast.BinaryDiv:
			if rv.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(lv, rv), true
		case ast.BinaryPow:
			if !rv.IsInt() {
				return nil, false
			}
			exp := rv.Num()
			if !exp.IsInt64() {
				return nil, false
			}
			n := exp.Int64()
			out := big.NewRat(1, 1)
			base := new(big.Rat).Set(lv)
			if n < 0 {
				if base.Sign() == 0 {
					return nil, false
				}
				base.Inv(base)
				n = -n
			}
			for i := int64(0); i < n; i++ {
				out.Mul(out, base)
			}
			return out, true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

// rewriteNonRationalPowersToExpLog rewrites f(x)^c into exp(c*log(f(x))) when c is constant
// w.r.t. the integration variable and c is not a purely-numeric rational.
//
// This is primarily used to make verification and field-building robust for expressions like
// (x+1)^sqrt(2), which are elementary but are not representable as simple algebraic extensions.
func rewriteNonRationalPowersToExpLog(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteNonRationalPowersToExpLog(e.Expr, variable)}
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteNonRationalPowersToExpLog(a, variable)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := rewriteNonRationalPowersToExpLog(e.Left, variable)
		right := rewriteNonRationalPowersToExpLog(e.Right, variable)

		if e.Op == ast.BinaryPow {
			// Only when exponent is constant and not a numeric rational.
			if isConstantWrtVar(right, variable) {
				if _, ok := evalNumericRationalConstant(right); !ok {
					logBase := ast.NewCall("log", left)
					return ast.NewCall("exp", ast.NewMul(right, logBase))
				}
			}
		}

		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	default:
		return expr
	}
}

func matchAffineConstTimesVar(arg ast.Expr, variable string) (ast.Expr, bool) {
	// Pure linear term.
	if k, ok := matchConstTimesVar(arg, variable); ok {
		return k, true
	}

	// Affine: (k*x) +/- c or c +/- (k*x), where c is constant w.r.t variable.
	bin, ok := arg.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, false
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return nil, false
	}

	leftConst := isConstantWrtVar(bin.Left, variable)
	rightConst := isConstantWrtVar(bin.Right, variable)

	// (k*x) +/- c
	if !rightConst {
		return nil, false
	}
	if k, ok := matchConstTimesVar(bin.Left, variable); ok {
		return k, true
	}

	// c + (k*x)
	if bin.Op == ast.BinaryAdd && leftConst {
		if k, ok := matchConstTimesVar(bin.Right, variable); ok {
			return k, true
		}
	}

	// c - (k*x) -> (-k)*x + c
	if bin.Op == ast.BinarySub && leftConst {
		if k, ok := matchConstTimesVar(bin.Right, variable); ok {
			neg := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: k}
			return rewriteNeutralElements(neg), true
		}
	}

	return nil, false
}

func matchConstTimesVar(arg ast.Expr, variable string) (ast.Expr, bool) {
	isConst := func(e ast.Expr) bool {
		return isConstantWrtVar(e, variable)
	}

	// Allow leading unary minus on the whole argument.
	if u, ok := arg.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		k, ok := matchConstTimesVar(u.Expr, variable)
		if !ok {
			return nil, false
		}
		neg := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: k}
		return rewriteNeutralElements(neg), true
	}

	var factors []ast.Expr
	collectMulFactorsSimple(arg, &factors)
	if len(factors) == 0 {
		return nil, false
	}

	varCount := 0
	var constFactors []ast.Expr
	for _, f := range factors {
		if sym, ok := f.(*ast.Symbol); ok && sym != nil && sym.Name == variable {
			varCount++
			continue
		}
		if !isConst(f) {
			return nil, false
		}
		constFactors = append(constFactors, f)
	}
	if varCount != 1 {
		return nil, false
	}

	if len(constFactors) == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1)), true
	}
	k := buildMulFromFactors(constFactors)
	k = rewriteNeutralElements(k)
	return k, true
}

func isConstantWrtVar(expr ast.Expr, variable string) bool {
	if expr == nil {
		return true
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		return e.Name != variable
	case *ast.NumberLiteral:
		return true
	case *ast.UnaryExpr:
		return isConstantWrtVar(e.Expr, variable)
	case *ast.BinaryExpr:
		return isConstantWrtVar(e.Left, variable) && isConstantWrtVar(e.Right, variable)
	case *ast.CallExpr:
		for _, a := range e.Args {
			if !isConstantWrtVar(a, variable) {
				return false
			}
		}
		return true
	default:
		return true
	}
}

// rewriteSameBaseRationalPowerProducts combines products of identical bases with rational exponents:
//
//	b^p * b^q  -> b^(p+q)          (p,q ∈ ℚ)
//	b * b^p    -> b^(1+p)          (p ∈ ℚ)
//
// This is a "simplify before integrate" normalization that prevents building dependent algebraic
// towers like adjoining both sqrt(b) and cbrt(b) when a single radical generator suffices.
//
// Source: Trager/images/Appendix/page_287.png (discussion of composita of simple radical extensions and
// reducing dependent radicals before integration).
func rewriteSameBaseRationalPowerProducts(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteSameBaseRationalPowerProducts(e.Expr)}
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteSameBaseRationalPowerProducts(a)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		// Recurse first.
		left := rewriteSameBaseRationalPowerProducts(e.Left)
		right := rewriteSameBaseRationalPowerProducts(e.Right)

		if e.Op != ast.BinaryMul {
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}

		var factors []ast.Expr
		collectMulFactorsSimple(left, &factors)
		collectMulFactorsSimple(right, &factors)
		if len(factors) < 2 {
			return &ast.BinaryExpr{Op: ast.BinaryMul, Left: left, Right: right}
		}

		type basePow struct {
			base ast.Expr
			exp  *big.Rat
		}

		// Pass 1: detect which bases appear in a rational power.
		powBases := map[string]ast.Expr{}
		for _, f := range factors {
			pow, ok := f.(*ast.BinaryExpr)
			if !ok || pow.Op != ast.BinaryPow {
				continue
			}
			if _, _, ok := extractRationalLiteralExponent(pow.Right); !ok {
				continue
			}
			key := formatExprKey(pow.Left)
			if _, exists := powBases[key]; !exists {
				powBases[key] = pow.Left
			}
		}
		if len(powBases) == 0 {
			return buildMulFromFactors(factors)
		}

		// Pass 2: accumulate exponents for those bases, including plain occurrences of the same base.
		expSums := make(map[string]*basePow, len(powBases))
		for key, base := range powBases {
			expSums[key] = &basePow{base: base, exp: big.NewRat(0, 1)}
		}

		for _, f := range factors {
			if pow, ok := f.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
				p, q, ok := extractRationalLiteralExponent(pow.Right)
				if ok {
					key := formatExprKey(pow.Left)
					if entry, exists := expSums[key]; exists {
						entry.exp.Add(entry.exp, big.NewRat(int64(p), int64(q)))
						continue
					}
				}
			}
			key := formatExprKey(f)
			if entry, exists := expSums[key]; exists {
				entry.exp.Add(entry.exp, big.NewRat(1, 1))
			}
		}

		// Pass 3: rebuild with a single combined factor per base, emitted at the first occurrence
		// of either base or base^q in the original factor order.
		emitted := map[string]bool{}
		out := make([]ast.Expr, 0, len(factors))
		one := big.NewRat(1, 1)
		for _, f := range factors {
			baseKey := ""
			if pow, ok := f.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
				if _, _, ok := extractRationalLiteralExponent(pow.Right); ok {
					baseKey = formatExprKey(pow.Left)
				}
			} else {
				baseKey = formatExprKey(f)
			}

			entry, combine := expSums[baseKey]
			if !combine {
				out = append(out, f)
				continue
			}
			if emitted[baseKey] {
				continue
			}
			emitted[baseKey] = true

			// If exponent sum is 0, omit this factor entirely.
			if entry.exp.Sign() == 0 {
				continue
			}

			// If exponent sum is 1, emit the base.
			if entry.exp.Cmp(one) == 0 {
				out = append(out, entry.base)
				continue
			}

			// Otherwise emit base^(p/q).
			out = append(out, ast.NewPower(entry.base, ast.NewNumberLiteral(entry.exp)))
		}

		return buildMulFromFactors(out)
	default:
		return expr
	}
}

// rewriteNestedRationalPowers collapses nested rational exponents on the same base:
//
//	(b^p)^q -> b^(p*q)   (p,q ∈ ℚ)
func rewriteNestedRationalPowers(expr ast.Expr) ast.Expr {
	return rewriteNestedRationalPowersGuarded(expr, func(_ ast.Expr, _, _ *big.Rat) bool { return true })
}

// rewriteNestedRationalPowersBranchSafe applies (b^p)^q -> b^(p*q) only where it holds on principal
// branches: Log(b^p) = p*Log(b) + 2*pi*i*K, so the merge is exact when q is an integer (the K term
// then drops out of exp(q*Log(b^p))), when -1 < p <= 1 (p*arg b stays in (-pi, pi], so K = 0), or
// when b is positive. For p = -1 and arg b = pi it is not: (b^(-1))^(1/2) = -b^(-1/2) for b < 0
// (Ferratica-lh86t). (x^2)^(1/3) is not x^(2/3) for x < 0 (Corless-Jeffrey Thm 5(c), pp.30-31).
func rewriteNestedRationalPowersBranchSafe(expr ast.Expr) ast.Expr {
	minusOne := big.NewRat(-1, 1)
	return rewriteNestedRationalPowersGuarded(expr, func(base ast.Expr, p, q *big.Rat) bool {
		if nestedPowerMergeIsExact(base, p, q) {
			return true
		}
		// (u^(-1))^q = u^(-q) where u is positive for all real values of its symbols: 1/(x^2+4).
		symbols := map[string]bool{}
		collectSymbolNames(base, symbols)
		return p.Cmp(minusOne) == 0 && positiveDomain(base, sortedKeys(symbols)) == domainWholeSpace
	})
}

func rewriteNestedRationalPowersGuarded(expr ast.Expr, allow func(base ast.Expr, p, q *big.Rat) bool) ast.Expr {
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteNestedRationalPowersGuarded(e.Expr, allow)}
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteNestedRationalPowersGuarded(a, allow)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := rewriteNestedRationalPowersGuarded(e.Left, allow)
		right := rewriteNestedRationalPowersGuarded(e.Right, allow)
		if e.Op != ast.BinaryPow {
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
		outerExp, ok := evalNumericRationalConstant(right)
		if !ok || outerExp == nil {
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
		innerPow, ok := left.(*ast.BinaryExpr)
		if !ok || innerPow == nil || innerPow.Op != ast.BinaryPow {
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
		innerExp, ok := evalNumericRationalConstant(innerPow.Right)
		if !ok || innerExp == nil {
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
		if !allow(innerPow.Left, innerExp, outerExp) {
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
		combined := new(big.Rat).Mul(innerExp, outerExp)
		if combined.Sign() == 0 {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		if combined.Cmp(big.NewRat(1, 1)) == 0 {
			return innerPow.Left
		}
		return ast.NewPower(innerPow.Left, ast.NewNumberLiteral(combined))
	default:
		return expr
	}
}

func buildMulFromFactors(factors []ast.Expr) ast.Expr {
	if len(factors) == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if len(factors) == 1 {
		return factors[0]
	}
	out := factors[0]
	for _, f := range factors[1:] {
		out = ast.NewMul(out, f)
	}
	return out
}

// rewriteHyperbolicLogComposition rewrites hyperbolic(log(f)) compositions into
// rational functions of f:
//
//	cosh(log(f)) -> (f + 1/f)/2
//	sinh(log(f)) -> (f - 1/f)/2
//	tanh(log(f)) -> (f^2 - 1)/(f^2 + 1)
//
// This is a "simplify before integrate" normalization to avoid building a tower
// K(log(f))(cosh(log(f))) when a purely rational form exists.
//
// NOTE: Branch/absolute-value issues are ignored consistently across this codebase.
//
// Source:
// - Bronstein/Chapter 5/page_149.png (Def. 5.1.3: log/exp monomials; hyperbolic functions treated as elementary functions of analysis)
// - polynomial/hyperbolic_preprocess.go (uses standard exp definitions for sinh/cosh/tanh already)
func rewriteHyperbolicLogComposition(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteHyperbolicLogComposition(a)
		}
		name := ""
		if e.Callee != nil {
			name = strings.ToLower(e.Callee.Name)
		}

		if (name == "cosh" || name == "sinh" || name == "tanh") && len(args) == 1 {
			if inner, ok := args[0].(*ast.CallExpr); ok && inner.Callee != nil && strings.ToLower(inner.Callee.Name) == "log" && len(inner.Args) == 1 {
				f := rewriteHyperbolicLogComposition(inner.Args[0])
				one := ast.NewNumberLiteral(big.NewRat(1, 1))
				half := ast.NewNumberLiteral(big.NewRat(1, 2))

				switch name {
				case "cosh":
					// (f + 1/f)/2
					return ast.NewMul(half, ast.NewAdd(f, ast.NewDiv(one, f)))
				case "sinh":
					// (f - 1/f)/2
					return ast.NewMul(half, ast.NewSub(f, ast.NewDiv(one, f)))
				case "tanh":
					// (f^2 - 1)/(f^2 + 1)
					f2 := ast.NewPower(f, ast.NewNumberLiteral(big.NewRat(2, 1)))
					return ast.NewDiv(ast.NewSub(f2, one), ast.NewAdd(f2, one))
				}
			}
		}

		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteHyperbolicLogComposition(e.Left),
			Right: rewriteHyperbolicLogComposition(e.Right),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteHyperbolicLogComposition(e.Expr)}
	default:
		return expr
	}
}

// sqrtProductCollapsesToConstantTimesSquare reports whether merging sqrt(a)*sqrt(b) into
// sqrt(a*b) (or sqrt(a)/sqrt(b) into a/sqrt(a*b)) would produce a radicand c*s^2 (c a number):
// the merged model y^2 = c*s^2 is a CONSTANT-FIELD extension in disguise (y/s = sqrt(c) is a
// constant) that the single-radical machinery declines, and the merge also moves the branch:
// sqrt(2x)*sqrt(x) = sqrt(2)*x for BOTH signs of x, while sqrt(2x^2) = sqrt(2)*|x|. Kept as two
// generators, the compositum split (Trager App. A.1, constant-field term) integrates it with the
// original radicals (Ferratica-feyj). Decided exactly for radicands that are polynomials
// in one and the same symbol; anything else keeps the historical merge.
func sqrtProductCollapsesToConstantTimesSquare(a, b ast.Expr) bool {
	syms := map[string]bool{}
	collectSymbolNames(a, syms)
	collectSymbolNames(b, syms)
	if len(syms) != 1 {
		return false
	}
	var v string
	for k := range syms {
		v = k
	}
	pa, okA := astToRatPolynomial(a, v)
	pb, okB := astToRatPolynomial(b, v)
	if !okA || !okB {
		return false
	}
	prod := ratPolyMul(pa, pb)
	poly := NewPolyOverFieldZero()
	for i, c := range prod {
		if c == nil || c.Sign() == 0 {
			continue
		}
		if i == 0 {
			poly = poly.Add(NewPolyOverFieldConst(NewRationalConst(c)))
		} else {
			poly = poly.Add(NewPolyOverFieldMonomial(v, NewRationalConst(c), i))
		}
	}
	if poly.Degree() < 1 {
		return false
	}
	sq, err := Squarefree(poly)
	if err != nil {
		return false
	}
	for k := 1; k < len(sq); k += 2 {
		if sq[k] != nil && sq[k].Degree() > 0 {
			return false // an odd-multiplicity factor survives: a genuine radical
		}
	}
	return true
}

// sqrtProductCollapsesInVar extends sqrtProductCollapsesToConstantTimesSquare to radicands
// with parameters: it reports whether a*b = c*s^2 with c free of variable and deg_variable s
// >= 1, the squarefree decomposition being taken in K[variable], K = Q(other symbols). Then
// y/s = sqrt(c) is again a constant, only now a parametric one.
func sqrtProductCollapsesInVar(variable string) func(a, b ast.Expr) bool {
	return func(a, b ast.Expr) bool {
		if sqrtProductCollapsesToConstantTimesSquare(a, b) {
			return true
		}
		syms := map[string]bool{}
		collectSymbolNames(a, syms)
		collectSymbolNames(b, syms)
		if !syms[variable] || len(syms) < 2 {
			return false
		}
		params := make([]string, 0, len(syms)-1)
		for name := range syms {
			if name != variable {
				params = append(params, name)
			}
		}
		sort.Strings(params)
		builder := NewFieldBuilderWithParams(variable, params)
		prod, err := builder.BuildNormalized(ast.NewMul(a, b))
		if err != nil || prod == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
			return false
		}
		if rationalFuncDependsOnVar(NewRationalFunc(prod.Den, polyOne), variable) {
			return false
		}
		poly, err := PolyMVToPolyOverFieldSafe(prod.Num, variable)
		if err != nil || poly == nil || poly.Degree() < 1 {
			return false
		}
		sq, err := Squarefree(poly)
		if err != nil {
			return false
		}
		for k := 1; k < len(sq); k += 2 {
			if sq[k] != nil && sq[k].Degree() > 0 {
				return false // an odd-multiplicity factor survives: a genuine radical
			}
		}
		return true
	}
}

// sqrtMergeIsBranchSafe reports whether sqrt(a)*sqrt(b) = sqrt(a*b) (equivalently
// sqrt(a)/sqrt(b) = a/sqrt(a*b)) holds for EVERY complex value of variable on principal
// branches, i.e. the unwinding number K(ln a + ln b) vanishes identically (Corless-Jeffrey,
// SIGSAM Bull. 30(2) Thm 5, pdf/). Two sufficient conditions are decided:
//   - one radicand is a positive number (its argument is 0);
//   - both are linear in variable with rational coefficients, slopes of opposite sign, and never
//     negative together on the real line: off the axis Im(a) and Im(b) have opposite signs, so
//     the arguments lie in opposite half-planes; on the axis at most one argument is pi.
// sqrt(1-x)*sqrt(1+x) = sqrt(1-x^2) qualifies; sqrt(x)*sqrt(x+1) (= -sqrt(x^2+x) for x < -1)
// does not, nor does anything with a parameter of unknown sign.
func sqrtMergeIsBranchSafe(a, b ast.Expr, variable string) bool {
	for _, e := range []ast.Expr{a, b} {
		if q, ok := evalNumericRationalConstant(e); ok && q != nil && q.Sign() > 0 {
			return true
		}
	}
	pa, okA := astToRatPolynomial(a, variable)
	pb, okB := astToRatPolynomial(b, variable)
	if !okA || !okB {
		return false
	}
	pa, pb = trimTrailingRatZeros(pa), trimTrailingRatZeros(pb)
	if len(pa) != 2 || len(pb) != 2 || pa[1].Sign()*pb[1].Sign() >= 0 {
		return false
	}
	// With opposite slopes one radicand is negative on (-inf, r) and the other on (r', inf):
	// they are negative together iff r' < r.
	ra := new(big.Rat).Neg(new(big.Rat).Quo(pa[0], pa[1]))
	rb := new(big.Rat).Neg(new(big.Rat).Quo(pb[0], pb[1]))
	if pa[1].Sign() > 0 { // a < 0 on (-inf, ra); b < 0 on (rb, inf)
		return rb.Cmp(ra) >= 0
	}
	return ra.Cmp(rb) >= 0 // a < 0 on (ra, inf); b < 0 on (-inf, rb)
}

// rewriteSqrtProductBranchSafe / rewriteSqrtQuotientBranchSafe merge only where
// sqrtMergeIsBranchSafe proves the merged radical denotes the same function. They are for
// output a user reads as an identity (the public simplify command); the integration pipeline
// keeps its merges and transports the answer back instead (transportAnswerRadicalsToIntegrand).
func rewriteSqrtProductBranchSafe(expr ast.Expr, variable string) ast.Expr {
	return rewriteSqrtProductGuarded(expr, func(a, b ast.Expr) bool { return !sqrtMergeIsBranchSafe(a, b, variable) })
}

func rewriteSqrtQuotientBranchSafe(expr ast.Expr, variable string) ast.Expr {
	return rewriteSqrtQuotientGuarded(expr, func(a, b ast.Expr) bool { return !sqrtMergeIsBranchSafe(a, b, variable) })
}

// rewriteSqrtProductForVar is rewriteSqrtProduct for an integrand in variable: it also keeps
// the radicals apart when their product is c*s^2 with c free of variable but not a number
// (sqrt(a*x)*sqrt(x) = a*x^2 under the root), which the variable-blind guard cannot see.
func rewriteSqrtProductForVar(expr ast.Expr, variable string) ast.Expr {
	return rewriteSqrtProductGuarded(expr, sqrtProductCollapsesInVar(variable))
}

func rewriteSqrtProductGuarded(expr ast.Expr, collapses func(a, b ast.Expr) bool) ast.Expr {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		left := rewriteSqrtProductGuarded(e.Left, collapses)
		right := rewriteSqrtProductGuarded(e.Right, collapses)
		if e.Op == ast.BinaryMul {
			leftCall, leftIsSqrt := isSqrtCall(left)
			rightCall, rightIsSqrt := isSqrtCall(right)
			if leftIsSqrt && rightIsSqrt && isPolynomialRadicand(leftCall.Args[0]) && isPolynomialRadicand(rightCall.Args[0]) &&
				!collapses(leftCall.Args[0], rightCall.Args[0]) {
				return &ast.CallExpr{
					Callee: leftCall.Callee,
					Args:   []ast.Expr{ast.NewMul(leftCall.Args[0], rightCall.Args[0])},
				}
			}
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  left,
			Right: right,
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteSqrtProductGuarded(arg, collapses)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{
			Op:   e.Op,
			Expr: rewriteSqrtProductGuarded(e.Expr, collapses),
		}
	default:
		return expr
	}
}

// rewriteSqrtRationalArgument rewrites sqrt(p/q) into sqrt(p)/sqrt(q) when the
// argument is a pure rational expression in symbols and numbers.
func rewriteSqrtRationalArgument(expr ast.Expr) ast.Expr {
	// (p/q)^(n/2) is first written with sqrt(p/q) where both occur: split alone, the square root became
	// a second generator of the same quadratic field (sqrt_quotient_half_powers.go).
	expr = expressHalfPowersThroughSplitRoots(expr)
	return rewriteSqrtRationalArgumentGuarded(expr, func(_, _ ast.Expr) bool { return true })
}

// rewriteSqrtRationalArgumentBranchSafe splits sqrt(p/q) into sqrt(p)/sqrt(q) only when q is a
// positive number, the one case where the split holds on every branch (Corless-Jeffrey Thm 5:
// otherwise it is off by exp(pi*i*K(ln p - ln q)); sqrt((x+1)/x) != sqrt(x+1)/sqrt(x) for -1<x<0).
func rewriteSqrtRationalArgumentBranchSafe(expr ast.Expr) ast.Expr {
	return rewriteSqrtRationalArgumentGuarded(expr, func(_, den ast.Expr) bool {
		q, ok := evalNumericRationalConstant(den)
		return ok && q != nil && q.Sign() > 0
	})
}

func rewriteSqrtRationalArgumentGuarded(expr ast.Expr, split func(num, den ast.Expr) bool) ast.Expr {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && strings.ToLower(e.Callee.Name) == "sqrt" && len(e.Args) == 1 {
			arg := rewriteSqrtRationalArgumentGuarded(e.Args[0], split)
			num, den, ok := splitRationalExpr(arg)
			if ok && !isExprOne(den) && split(num, den) {
				left := &ast.CallExpr{Callee: e.Callee, Args: []ast.Expr{num}}
				right := &ast.CallExpr{Callee: e.Callee, Args: []ast.Expr{den}}
				return ast.NewDiv(left, right)
			}
			return &ast.CallExpr{Callee: e.Callee, Args: []ast.Expr{arg}}
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteSqrtRationalArgumentGuarded(arg, split)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteSqrtRationalArgumentGuarded(e.Left, split),
			Right: rewriteSqrtRationalArgumentGuarded(e.Right, split),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{
			Op:   e.Op,
			Expr: rewriteSqrtRationalArgumentGuarded(e.Expr, split),
		}
	default:
		return expr
	}
}

func isExprOne(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	if expr.IsOne() {
		return true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryPlus {
			return isExprOne(e.Expr)
		}
		return false
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul:
			return isExprOne(e.Left) && isExprOne(e.Right)
		case ast.BinaryDiv:
			return isExprOne(e.Left) && isExprOne(e.Right)
		default:
			return false
		}
	default:
		return false
	}
}

// splitRationalExpr attempts to express expr as num/den with num and den as ASTs.
// Returns ok=false if expr is not a pure rational expression.
func splitRationalExpr(expr ast.Expr) (ast.Expr, ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return e, ast.NewNumberLiteral(big.NewRat(1, 1)), true
	case *ast.UnaryExpr:
		if e.Op != ast.UnaryMinus {
			return splitRationalExpr(e.Expr)
		}
		num, den, ok := splitRationalExpr(e.Expr)
		if !ok {
			return nil, nil, false
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: num}, den, true
	case *ast.BinaryExpr:
		leftNum, leftDen, okLeft := splitRationalExpr(e.Left)
		if !okLeft {
			return nil, nil, false
		}
		rightNum, rightDen, okRight := splitRationalExpr(e.Right)
		if !okRight {
			return nil, nil, false
		}
		switch e.Op {
		case ast.BinaryAdd:
			num := ast.NewAdd(ast.NewMul(leftNum, rightDen), ast.NewMul(rightNum, leftDen))
			den := ast.NewMul(leftDen, rightDen)
			return num, den, true
		case ast.BinarySub:
			num := ast.NewSub(ast.NewMul(leftNum, rightDen), ast.NewMul(rightNum, leftDen))
			den := ast.NewMul(leftDen, rightDen)
			return num, den, true
		case ast.BinaryMul:
			return ast.NewMul(leftNum, rightNum), ast.NewMul(leftDen, rightDen), true
		case ast.BinaryDiv:
			return ast.NewMul(leftNum, rightDen), ast.NewMul(leftDen, rightNum), true
		default:
			return nil, nil, false
		}
	default:
		return nil, nil, false
	}
}

// rewriteSqrtQuotientForVar is rewriteSqrtQuotient with the variable-aware collapse guard of
// rewriteSqrtProductForVar.
func rewriteSqrtQuotientForVar(expr ast.Expr, variable string) ast.Expr {
	return rewriteSqrtQuotientGuarded(expr, sqrtProductCollapsesInVar(variable))
}

func rewriteSqrtQuotientGuarded(expr ast.Expr, collapses func(a, b ast.Expr) bool) ast.Expr {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		left := rewriteSqrtQuotientGuarded(e.Left, collapses)
		right := rewriteSqrtQuotientGuarded(e.Right, collapses)

		if e.Op == ast.BinaryDiv {
			// Check if both are sqrt calls
			leftCall, leftIsSqrt := isSqrtCall(left)
			rightCall, rightIsSqrt := isSqrtCall(right)

			if leftIsSqrt && rightIsSqrt && isPolynomialRadicand(leftCall.Args[0]) && isPolynomialRadicand(rightCall.Args[0]) &&
				!collapses(leftCall.Args[0], rightCall.Args[0]) {
				// sqrt(a)/sqrt(b) -> a/sqrt(a*b)
				// This creates polynomial/sqrt form that expandSumOverSqrt can distribute.
				// Mathematically: sqrt(a)/sqrt(b) = sqrt(a)*sqrt(a)/(sqrt(a)*sqrt(b)) = a/sqrt(a*b)
				// Example: sqrt(1-x)/sqrt(1+x) -> (1-x)/sqrt((1-x)(1+x)) = (1-x)/sqrt(1-x²)
				// This form enables linearity: (1-x)/sqrt(1-x²) -> 1/sqrt(1-x²) - x/sqrt(1-x²)
				innerMul := ast.NewMul(leftCall.Args[0], rightCall.Args[0])
				sqrtProduct := &ast.CallExpr{
					Callee: leftCall.Callee,
					Args:   []ast.Expr{innerMul},
				}
				return ast.NewDiv(leftCall.Args[0], sqrtProduct)
			}
		}

		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  left,
			Right: right,
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteSqrtQuotientGuarded(arg, collapses)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{
			Op:   e.Op,
			Expr: rewriteSqrtQuotientGuarded(e.Expr, collapses),
		}
	default:
		return expr
	}
}

// rewriteDeepFractionalSqrtPower rewrites sqrt(A)^(p/q) with q > 2 into A^(p/(2q)), and
// sqrt(A)^(2k) (even integer exponents) into A^k — exact identities on the shared real
// domain A ≥ 0 (principal roots). Without the fractional case, nested powers such as
// x/sqrt(1−x²)^(9/4) (RUBI Hearn, Ferratica-9gvn) never reach the power-rule
// substitution; without the even case, substitution images like sqrt(1−u²)² block the
// sqrt-quadratic routes (Ferratica-ts9y). Odd sqrt powers (sqrt(A)^3 etc.) are
// deliberately left in sqrt form: the sqrt-shaped handlers own those routings.
func rewriteDeepFractionalSqrtPower(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		left := rewriteDeepFractionalSqrtPower(e.Left)
		right := rewriteDeepFractionalSqrtPower(e.Right)
		if e.Op == ast.BinaryPow {
			if call, ok := left.(*ast.CallExpr); ok && call.Callee != nil &&
				strings.EqualFold(call.Callee.Name, "sqrt") && len(call.Args) == 1 {
				if q, isRat := extractNumericConstant(right); isRat {
					deepFrac := q.Denom().Cmp(big.NewInt(2)) > 0
					evenInt := q.IsInt() && new(big.Int).Mod(q.Num(), big.NewInt(2)).Sign() == 0
					if deepFrac || evenInt {
						half := new(big.Rat).Quo(q, big.NewRat(2, 1))
						inner := rewriteDeepFractionalSqrtPower(call.Args[0])
						if evenInt && half.Cmp(big.NewRat(1, 1)) == 0 {
							return inner // sqrt(A)^2 = A
						}
						return &ast.BinaryExpr{
							Op:    ast.BinaryPow,
							Left:  inner,
							Right: ast.NewNumberLiteral(half),
						}
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteDeepFractionalSqrtPower(e.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteDeepFractionalSqrtPower(a)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	default:
		return expr
	}
}
