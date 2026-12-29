package polynomial

// Soundness rules for the symbolic limit engine (limit_string.go), bead
// Ferratica-packq.
//
// The engine used to return values where the mathematics gives no value. The
// root causes, each fixed here or at its source, were:
//
//  1. Direct substitution trusted the field builder, which folds a literal 0
//     numerator or factor BEFORE it looks at the other operand: 0/sin(0)^3,
//     0/tan(0), 0*exp(1/0) and 0/0 all "evaluate" to 0. A limit is a statement
//     about a punctured neighbourhood, so the value at the point is relevant only
//     where the expression is defined there (limitExprUndefinedAtPoint).
//  2. The exact 0^q for q > 0 was left as the text "sqrt(0)", which no later rule
//     recognised as zero (foldKnownZeroValues).
//  3. L'Hopital's rule was applied as an equivalence. It is an implication
//     (Rudin, Principles of Mathematical Analysis, Thm 5.13): when lim f'/g' does
//     not exist, lim f/g may still exist (x^2 sin(1/x) / sin(x) -> 0).
//  4. A bounded oscillating factor was recognised only as sin/cos, so (-1)^n,
//     whose principal value is exp(i*pi*n), was folded to a constant.
//
// Every rule here either proves its conclusion or returns "not handled": a
// declined limit must stay undecided, never become a value.

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

// ---------------------------------------------------------------------------
// Definedness at the limit point
// ---------------------------------------------------------------------------

// limitSubexprVanishesAtPoint reports whether expr is provably 0 at
// variable = point. expr must already be known to be defined there.
func limitSubexprVanishesAtPoint(expr ast.Expr, variable string, point ast.Expr) bool {
	sub := limitValueAtPoint(expr, variable, point)
	if r, ok := evalNumericRationalConstant(sub); ok {
		return r.Sign() == 0
	}
	// sub no longer contains the variable, so the substitution inside
	// evalExprAtPointStatus is a no-op and only the zero test runs.
	return limitEvalStatus(sub, variable, point) == pointEvaluationZero || constantProvedZeroByIdentity(sub)
}

func limitValueAtPoint(expr ast.Expr, variable string, point ast.Expr) ast.Expr {
	return foldKnownZeroValues(substituteSymbolAST(cloneExprAST(expr), variable, cloneExprAST(point)))
}

// limitSubexprSeemsZeroAtPoint is limitSubexprVanishesAtPoint, or evidence of a zero that nothing
// proves: a constant that vanishes at 200 of 256 bits (constantZeroVerdict). The field takes log(6),
// log(2) and log(3) for independent, and atan(1/2)+atan(1/3)-pi/4 for a number other than 0, so that
// w/(log(6)-log(2)-log(3)+w) at 0 was read as 0/c = 0 and not as 1 (Gruntz, Diss. ETH 11432, 1996,
// section 7.2). It may only refuse a value, never give one.
func limitSubexprSeemsZeroAtPoint(expr ast.Expr, variable string, point ast.Expr) bool {
	return limitSubexprVanishesAtPoint(expr, variable, point) || constantSeemsZero(limitValueAtPoint(expr, variable, point))
}

// limitExprUndefinedAtPoint reports whether some subexpression of expr
// is undefined at variable = point: a division by a quantity that is 0
// there, a non-positive power of 0, log of 0, or a pole of tan, sec, cot, csc,
// coth, csch, zeta, or of gamma, digamma and polygamma, or the logarithmic singularity of Ei, Ci,
// Chi and li. It never claims an expression is defined; an unknown function,
// or a zero test the field cannot decide, is left to the caller as before.
// A quantity that vanishes at 200 bits counts as 0 (limitSubexprSeemsZeroAtPoint):
// every caller withholds a value on true, and concludes nothing else from it.
func limitExprUndefinedAtPoint(expr ast.Expr, variable string, point ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return n != nil && limitExprUndefinedAtPoint(n.Expr, variable, point)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if limitExprUndefinedAtPoint(n.Left, variable, point) ||
			limitExprUndefinedAtPoint(n.Right, variable, point) {
			return true
		}
		switch n.Op {
		case ast.BinaryDiv:
			return limitSubexprSeemsZeroAtPoint(n.Right, variable, point)
		case ast.BinaryPow:
			if !limitSubexprSeemsZeroAtPoint(n.Left, variable, point) {
				return false
			}
			// 0^e is defined only for e > 0.
			exponent := foldKnownZeroValues(substituteSymbolAST(cloneExprAST(n.Right), variable, cloneExprAST(point)))
			if e, ok := evalNumericRationalConstant(exponent); ok {
				return e.Sign() <= 0
			}
		}
		return false
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		for _, arg := range n.Args {
			if limitExprUndefinedAtPoint(arg, variable, point) {
				return true
			}
		}
		// gamma, digamma and polygamma at a non-positive integer (limit_hyperbolic_gamma.go).
		if _, _, pole := limitGammaFamilyPoleAtPoint(n, variable, point); pole {
			return true
		}
		if len(n.Args) != 1 {
			return false
		}
		arg := n.Args[0]
		one := ast.NewNumberLiteral(big.NewRat(1, 1))
		switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
		case "log", "ln":
			return limitSubexprSeemsZeroAtPoint(arg, variable, point)
		case "tan", "sec", "cot", "csc", "coth", "csch":
			return limitTrigCallPoleAtPoint(n, variable, point)
		case "ei", "ci", "chi", "e1", "expint":
			// Logarithmic singularity at 0: Ei(x) = gamma + ln|x| + ... (NIST Handbook 6.6.1,
			// 6.6.2, 6.6.6), and the same for Ci and Chi.
			return limitSubexprSeemsZeroAtPoint(arg, variable, point)
		case "li":
			// li(x) = Ei(ln x) (NIST Handbook 6.2.8) is singular at 1.
			return limitSubexprSeemsZeroAtPoint(ast.NewSub(cloneExprAST(arg), one), variable, point)
		case "zeta":
			// The Riemann zeta function has its only pole at 1 (NIST Handbook 25.2(i)).
			return limitSubexprSeemsZeroAtPoint(ast.NewSub(cloneExprAST(arg), one), variable, point)
		case "atanh", "arctanh":
			return limitSubexprSeemsZeroAtPoint(ast.NewSub(cloneExprAST(arg), one), variable, point) ||
				limitSubexprSeemsZeroAtPoint(ast.NewAdd(cloneExprAST(arg), one), variable, point)
		}
		return false
	default:
		return false
	}
}

// limitSeriesHasUndefinedConstant reports whether a truncated series holds a constant subexpression
// (one free of the variable) that is provably undefined: a quotient whose divisor is 0, log(0), a
// pole of a named function. Such a "series" is the expression substituted at a singular point.
func limitSeriesHasUndefinedConstant(series ast.Expr, variable string, point ast.Expr) bool {
	found := false
	mapExprAST(cloneExprAST(series), func(n ast.Expr) ast.Expr {
		if !found && n != nil && !containsSymbolName(n, variable) && limitExprUndefinedAtPoint(n, variable, point) {
			found = true
		}
		return n
	})
	return found
}

// limitPiMultiple returns r when expr is the exact constant r*pi (r rational),
// or 0 for the literal 0.
func limitPiMultiple(expr ast.Expr) (*big.Rat, bool) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil && n.Value.Sign() == 0 {
			return new(big.Rat), true
		}
	case *ast.Symbol:
		if n != nil && strings.EqualFold(n.Name, "pi") {
			return big.NewRat(1, 1), true
		}
	case *ast.UnaryExpr:
		if n == nil {
			break
		}
		if r, ok := limitPiMultiple(n.Expr); ok {
			switch n.Op {
			case ast.UnaryPlus:
				return r, true
			case ast.UnaryMinus:
				return new(big.Rat).Neg(r), true
			}
		}
	case *ast.BinaryExpr:
		if n == nil {
			break
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, okL := limitPiMultiple(n.Left)
			r, okR := limitPiMultiple(n.Right)
			if okL && okR {
				if n.Op == ast.BinaryAdd {
					return new(big.Rat).Add(l, r), true
				}
				return new(big.Rat).Sub(l, r), true
			}
		case ast.BinaryMul:
			if c, ok := evalNumericRationalConstant(n.Left); ok {
				if r, ok := limitPiMultiple(n.Right); ok {
					return new(big.Rat).Mul(c, r), true
				}
			}
			if c, ok := evalNumericRationalConstant(n.Right); ok {
				if r, ok := limitPiMultiple(n.Left); ok {
					return new(big.Rat).Mul(c, r), true
				}
			}
		case ast.BinaryDiv:
			if c, ok := evalNumericRationalConstant(n.Right); ok && c.Sign() != 0 {
				if r, ok := limitPiMultiple(n.Left); ok {
					return new(big.Rat).Quo(r, c), true
				}
			}
		}
	}
	return nil, false
}

// foldKnownZeroValues rewrites, bottom-up, the constants whose value is exactly 0
// to the literal 0:
//
//   - sqrt(0) and 0^q for a positive rational q;
//   - f(0) for the odd functions sin, tan, sinh, tanh, arcsin, arctan, arcsinh and
//     arctanh;
//   - sin(k*pi) and tan(k*pi) for an integer k, and cos(k*pi + pi/2).
//
// Without it the field builder keeps them as opaque atoms ("sqrt(0)", "arctan(0)")
// that nothing recognises as zero, so a quotient by one of them looks defined and
// a limit such as x/arctan(x) at 0 is read as 0/atom = 0 instead of 1.
func foldKnownZeroValues(expr ast.Expr) ast.Expr {
	zero := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(0, 1)) }
	isZeroConst := func(e ast.Expr) bool {
		r, ok := evalNumericRationalConstant(e)
		return ok && r.Sign() == 0
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: foldKnownZeroValues(n.Expr)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		left := foldKnownZeroValues(n.Left)
		right := foldKnownZeroValues(n.Right)
		if n.Op == ast.BinaryPow && isZeroConst(left) {
			if q, ok := evalNumericRationalConstant(right); ok && q.Sign() > 0 {
				return zero()
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = foldKnownZeroValues(arg)
		}
		if len(args) == 1 {
			name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
			switch name {
			case "sqrt", "sin", "tan", "sinh", "tanh", "arcsin", "asin", "arctan", "atan",
				"arcsinh", "asinh", "arctanh", "atanh":
				if isZeroConst(args[0]) {
					return zero()
				}
			}
			if r, ok := limitPiMultiple(args[0]); ok {
				switch name {
				case "sin", "tan":
					if r.IsInt() {
						return zero()
					}
					// sin((k + 1/2)*pi) = (-1)^k. Without the value, 1 - sin(pi/2) is not read as
					// 0 and a quotient over it passes for defined (Ferratica-jv44s).
					if twice := new(big.Rat).Mul(r, big.NewRat(2, 1)); name == "sin" && twice.IsInt() && twice.Num().Bit(0) == 1 {
						k := new(big.Int).Rsh(new(big.Int).Sub(twice.Num(), big.NewInt(1)), 1) // floor((2r-1)/2)
						return ast.NewNumberLiteral(big.NewRat(1-2*int64(k.Bit(0)), 1))
					}
				case "cos":
					// cos(r*pi) = 0 exactly when 2r is an odd integer.
					if twice := new(big.Rat).Mul(r, big.NewRat(2, 1)); twice.IsInt() && twice.Num().Bit(0) == 1 {
						return zero()
					}
					// cos(k*pi) = (-1)^k: sqrt(1 + cos(pi)) is 0, so sin(pi)/sqrt(1 + cos(pi)) is
					// 0/0 and not the 0 that direct substitution read.
					if r.IsInt() {
						return ast.NewNumberLiteral(big.NewRat(1-2*int64(r.Num().Bit(0)), 1))
					}
				}
			}
		}
		return ast.NewCall(n.Callee.Name, args...)
	default:
		return expr
	}
}

// ---------------------------------------------------------------------------
// Two-sided limits from one-sided limits
// ---------------------------------------------------------------------------

// combineOneSidedLimits returns the two-sided limit determined by the right-hand
// and left-hand limits, or ok = false when they do not settle it. Two sides that
// agree give that value; two sides that are certifiably different give "Does not
// exist". A side that is itself undecided or "Does not exist" settles nothing.
func combineOneSidedLimits(right, left string) (string, bool) {
	right, left = strings.TrimSpace(right), strings.TrimSpace(left)
	if right == "" || left == "" || right == limitDoesNotExist || left == limitDoesNotExist {
		return "", false
	}
	if right == left {
		return right, true
	}
	isInf := func(s string) bool { return s == limitPositiveInfinity || s == limitNegativeInfinity }
	if isInf(right) || isInf(left) {
		// Different texts and at least one infinite side. A finite text could
		// only equal an infinity if it were the same text, so the sides differ.
		return limitDoesNotExist, true
	}
	rr, okR := limitRationalValueOfText(right)
	lr, okL := limitRationalValueOfText(left)
	if okR && okL {
		if rr.Cmp(lr) == 0 {
			return right, true
		}
		return limitDoesNotExist, true
	}
	// Complex one-sided limits (sqrt on the cut: +i and -i): see limit_complex_compare.go.
	switch limitComplexTextsCompare(right, left) {
	case limitComplexEqual:
		return right, true
	case limitComplexDiffer:
		return limitDoesNotExist, true
	}
	return "", false
}

// limitRationalValueOfText parses a limit result that is an exact rational.
func limitRationalValueOfText(text string) (*big.Rat, bool) {
	parsed, err := parseStandaloneExpr(strings.TrimSpace(text))
	if err != nil {
		return nil, false
	}
	return evalNumericRationalConstant(parsed)
}

// limitTextIsCertifiedNonzeroConstant reports whether a limit result is a
// constant that is provably not 0: an exact nonzero rational, or a closed form
// in pi and e that is nonzero in the constant field. A result that mentions any
// other symbol is a parameter, which may well be 0.
func limitTextIsCertifiedNonzeroConstant(text string) bool {
	text = strings.TrimSpace(text)
	if text == "" || text == limitDoesNotExist {
		return false
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	for name := range collectSymbolNameSet(parsed) {
		switch strings.ToLower(name) {
		case "pi", "e":
		default:
			return false
		}
	}
	if r, ok := evalNumericRationalConstant(parsed); ok {
		return r.Sign() != 0
	}
	rf, builder, err := limitParseRational(ast.Format(parsed), "x")
	if err != nil || rf == nil || containsVarInRationalFunc(rf, "x") {
		return false
	}
	if rf.IsZero() || (builder != nil && IsZeroInField(rf, builder.Field)) {
		return false
	}
	return true
}

// collectSymbolNameSet returns the free symbol names of expr (function names
// excluded).
func collectSymbolNameSet(expr ast.Expr) map[string]bool {
	out := make(map[string]bool)
	collectSymbolNames(expr, out)
	return out
}

// ---------------------------------------------------------------------------
// Bounded oscillating factors
// ---------------------------------------------------------------------------

// limitBoundedOscillationArg returns g when f is a factor of modulus at most 1
// that has no limit while g is unbounded: sin(g), cos(g), or (-1)^g.
//
// (-1)^g is the principal power exp(g*Log(-1)) = exp(i*pi*g), of modulus 1. For
// an integer g it is +-1 alternately; for a continuous g that tends to infinity
// it takes every value on the unit circle. Neither has a limit.
func limitBoundedOscillationArg(f ast.Expr) (ast.Expr, bool) {
	switch n := f.(type) {
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
		case "sin", "cos":
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n == nil || n.Op != ast.BinaryPow {
			return nil, false
		}
		if b, ok := evalNumericRationalConstant(n.Left); ok && b.Cmp(big.NewRat(-1, 1)) == 0 {
			return n.Right, true
		}
	}
	return nil, false
}

// tryLimitNonPositiveConstantBasePower decides u^g for a constant rational base
// u <= 0 when the exponent g has an infinite limit. The identity
// u^g = exp(g*log(u)) used by tryLimitPowerLogTransform needs u > 0; for u < 0
// the principal power is exp(g*(ln|u| + i*pi)), so the modulus is |u|^g and the
// phase rotates.
//
//   - |u|^g -> 0 (|u| < 1 and g -> +inf, or |u| > 1 and g -> -inf): the limit is 0,
//     by the squeeze |u^g| = |u|^g.
//   - |u| = 1, so u = -1: exp(i*pi*g) has no limit (see limitBoundedOscillationArg).
//   - |u|^g -> inf: the modulus diverges while the sign or phase alternates, so
//     there is no limit.
//
// Any other exponent limit is not decided here, and the caller must not fall back
// on the log transform, which is invalid for u <= 0.
func tryLimitNonPositiveConstantBasePower(pow *ast.BinaryExpr, base *big.Rat, variable string, point ast.Expr, dir string, budget int) (string, bool) {
	if budget <= 0 {
		return "", false
	}
	gLim, err := limitAtFinitePointString(limitNormalize(pow.Right, variable), variable, point, dir, budget-1)
	if err != nil {
		return "", false
	}
	if base.Sign() == 0 {
		// 0^g -> 0 as g -> +inf.
		if gLim == limitPositiveInfinity {
			return "0", true
		}
		return "", false
	}
	if gLim != limitPositiveInfinity && gLim != limitNegativeInfinity {
		return "", false
	}
	modulus := new(big.Rat).Abs(base)
	one := big.NewRat(1, 1)
	switch modulus.Cmp(one) {
	case 0:
		return limitDoesNotExist, true
	case -1: // |u| < 1
		if gLim == limitPositiveInfinity {
			return "0", true
		}
	case 1: // |u| > 1
		if gLim == limitNegativeInfinity {
			return "0", true
		}
	}
	return limitDoesNotExist, true
}

// tryLimitPositiveConstantBaseInfinitePower decides u^g for a constant rational
// base u > 0 whose exponent g tends to +-infinity: u^g = exp(g*ln u) with ln u of
// known sign, so u^g -> infinity when u > 1 and g -> +inf or u < 1 and g -> -inf,
// and u^g -> 0 in the other two cases. A finite exponent limit is left to the log
// transform.
func tryLimitPositiveConstantBaseInfinitePower(pow *ast.BinaryExpr, base *big.Rat, variable string, point ast.Expr, dir string, budget int) (string, bool) {
	if budget <= 0 || base.Cmp(big.NewRat(1, 1)) == 0 {
		return "", false
	}
	gLim, err := limitAtFinitePointString(limitNormalize(pow.Right, variable), variable, point, dir, budget-1)
	if err != nil || (gLim != limitPositiveInfinity && gLim != limitNegativeInfinity) {
		return "", false
	}
	grows := (base.Cmp(big.NewRat(1, 1)) > 0) == (gLim == limitPositiveInfinity)
	if grows {
		return limitPositiveInfinity, true
	}
	return "0", true
}

// ---------------------------------------------------------------------------
// One-sided limits through x = p +- 1/s
// ---------------------------------------------------------------------------

// limitAtInfinityDirect is the part of the limit-at-infinity analysis that does
// not substitute x = 1/t: the rational degree rule, then the growth hierarchy.
// It never calls back into the finite-point analysis for the expression itself,
// so it cannot loop with the reciprocal transform below.
func limitAtInfinityDirect(parsed ast.Expr, variable string, isNegInfinity bool) (string, bool) {
	if out, ok, err := limitAtInfinityRational(parsed, variable, isNegInfinity); err == nil && ok {
		return out, true
	}
	if out, ok, err := limitAtInfinityGrowthHierarchy(parsed, variable, isNegInfinity); err == nil && ok {
		return out, true
	}
	if expanded, ok := expandVariableHyperbolicCalls(parsed, variable); ok {
		return limitAtInfinityDirect(limitNormalize(expanded, variable), variable, isNegInfinity)
	}
	return limitInfinityExpPolynomial(parsed, variable, isNegInfinity)
}

// tryLimitViaReciprocalApproach evaluates a finite-point limit through the
// substitution x = p + 1/s (right-hand side) or x = p - 1/s (left-hand side),
// s -> +inf, which maps a one-sided approach to p onto the limit at infinity.
// This is exact: s -> 1/(x-p) is an increasing bijection from (p, p+eps) onto
// (1/eps, +inf), and from (p-eps, p) onto (-inf, -1/eps) after the sign flip.
// It lets the growth hierarchy at infinity decide essential singularities such
// as x*exp(1/x) or (x-1)*log(x-1), which are not Laurent expansions.
//
// A two-sided request needs both sides; they are combined only when they agree
// or when they differ provably (combineOneSidedLimits). The rule is a fallback of
// last resort, so it can only turn an undecided limit into a decided one.
func tryLimitViaReciprocalApproach(parsed ast.Expr, variable string, point ast.Expr, dir string) (string, bool) {
	if parsed == nil || point == nil || containsComplexLiteralOrI(point) {
		return "", false
	}
	if containsComplexNonHolomorphicStructure(parsed) {
		return "", false
	}
	// The growth hierarchy compares exp, log and powers. An expression with no
	// exp or log of the variable is a rational or algebraic germ, which the
	// Laurent/series rules decide; building its reciprocal image only costs time.
	if !limitContainsVariableExpOrLog(parsed, variable) {
		return "", false
	}
	side := func(sign string) (string, bool) {
		sVar := chooseFreshAuxVar(ast.NewAdd(cloneExprAST(parsed), cloneExprAST(point)), "s")
		inv := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewVariable(sVar))
		var replacement ast.Expr
		if sign == "+" {
			replacement = ast.NewAdd(cloneExprAST(point), inv)
		} else {
			replacement = ast.NewSub(cloneExprAST(point), inv)
		}
		transformed := substituteSymbolAST(cloneExprAST(parsed), variable, replacement)
		transformed = simplifyLimitWorkingAST(transformed, sVar)
		return limitAtInfinityDirect(transformed, sVar, false)
	}
	switch dir {
	case "+", "-":
		return side(dir)
	}
	right, okR := side("+")
	if !okR {
		return "", false
	}
	left, okL := side("-")
	if !okL {
		return "", false
	}
	return combineOneSidedLimits(right, left)
}

// ---------------------------------------------------------------------------
// Dominance of products at infinity
// ---------------------------------------------------------------------------

// limitPowerLaw describes a factor that behaves like c*s^exp at s -> +inf, with
// sign(c) = sign. The magnitude of c is not tracked: it never decides a limit
// that is infinite or zero.
type limitPowerLaw struct {
	sign int
	exp  *big.Rat
}

// limitInfinityPowerLaw returns the leading behaviour c*s^q of a rational
// function of variable (exact, from the degrees and leading coefficients), or of
// the sqrt / constant rational power of such a function with positive leading
// coefficient. ok is false when the leading coefficient's sign is not known
// (a symbolic parameter) or the expression is not of this form.
func limitInfinityPowerLaw(expr ast.Expr, variable string, isNegInfinity bool) (limitPowerLaw, bool) {
	switch n := expr.(type) {
	case *ast.CallExpr:
		if n != nil && n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(strings.TrimSpace(n.Callee.Name), "sqrt") && !isNegInfinity {
			base, ok := limitInfinityPowerLaw(n.Args[0], variable, isNegInfinity)
			if !ok || base.sign <= 0 {
				return limitPowerLaw{}, false
			}
			return limitPowerLaw{sign: 1, exp: new(big.Rat).Mul(base.exp, big.NewRat(1, 2))}, true
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryPow && !isNegInfinity {
			q, ok := evalNumericRationalConstant(n.Right)
			if ok && !q.IsInt() {
				base, ok := limitInfinityPowerLaw(n.Left, variable, isNegInfinity)
				if !ok || base.sign <= 0 {
					return limitPowerLaw{}, false
				}
				return limitPowerLaw{sign: 1, exp: new(big.Rat).Mul(base.exp, q)}, true
			}
		}
	}
	isRational, err := limitIsRationalCandidate(expr, variable)
	if err != nil || !isRational {
		// A sum of two power laws: the term of larger order leads, and two terms
		// of the same order and sign cannot cancel. Terms of the same order and
		// opposite signs may cancel, so nothing is claimed for them.
		if n, ok := expr.(*ast.BinaryExpr); ok && n != nil && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
			l, okL := limitInfinityPowerLaw(n.Left, variable, isNegInfinity)
			r, okR := limitInfinityPowerLaw(n.Right, variable, isNegInfinity)
			if okL && okR {
				if n.Op == ast.BinarySub {
					r.sign = -r.sign
				}
				switch l.exp.Cmp(r.exp) {
				case 1:
					return l, true
				case -1:
					return r, true
				}
				if l.sign == r.sign {
					return l, true
				}
			}
		}
		return limitPowerLaw{}, false
	}
	rf, builder, err := limitParseRational(ast.Format(expr), variable)
	if err != nil || rf == nil || rf.IsZero() || !seriesBuilderHasConstantDerivation(builder) {
		return limitPowerLaw{}, false
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, variable)
	if err != nil {
		return limitPowerLaw{}, false
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, variable)
	if err != nil {
		return limitPowerLaw{}, false
	}
	lc := numPoly.LeadingCoeff().Div(denPoly.LeadingCoeff()).Simplify()
	sign := getSignOfRationalFunc(lc)
	if sign == 0 {
		return limitPowerLaw{}, false
	}
	diff := numPoly.Degree() - denPoly.Degree()
	if isNegInfinity && diff%2 != 0 {
		sign = -sign
	}
	return limitPowerLaw{sign: sign, exp: big.NewRat(int64(diff), 1)}, true
}

// limitInfinityDominance decides lim_{s -> +/-inf} of a product or quotient of
// power-law factors c*s^q, powers of log(u) with u a power law, one family of
// exp(u) factors with u rational, and bounded sin/cos factors.
//
// The order of growth is the standard hierarchy: exp(u) with u -> +inf beats every
// power of s, which beats every power of log s (a Hardy-field fact; for exp(u)
// with u rational, u >= c*s eventually, and exp(c*s) >= (c*s)^k/k! for every k).
// A bounded factor cannot change a limit of 0, and it destroys an infinite or
// nonzero limit, which is then not decided here.
//
// ok is false whenever the sign or the dominating term is not certain.
func limitInfinityDominance(expr ast.Expr, variable string, isNegInfinity bool) (string, bool) {
	acc := &limitDominanceAcc{sign: 1, q: new(big.Rat)}
	if !acc.collect(expr, 1, variable, isNegInfinity) {
		return "", false
	}
	if acc.expGrow != 0 && acc.expDecay != 0 {
		return "", false
	}
	infinity := func() string {
		if acc.sign < 0 {
			return limitNegativeInfinity
		}
		return limitPositiveInfinity
	}
	switch {
	case acc.expGrow != 0:
		if acc.bounded {
			return "", false
		}
		return infinity(), true
	case acc.expDecay != 0:
		return "0", true
	case acc.q.Sign() > 0:
		if acc.bounded {
			return "", false
		}
		return infinity(), true
	case acc.q.Sign() < 0:
		return "0", true
	case acc.logPow > 0:
		if acc.bounded {
			return "", false
		}
		return infinity(), true
	case acc.logPow < 0:
		return "0", true
	}
	return "", false
}

type limitDominanceAcc struct {
	sign     int
	q        *big.Rat
	logPow   int
	expGrow  int
	expDecay int
	bounded  bool
}

// collect folds expr, raised to the integer multiplicity mult (negative for a
// divisor), into the accumulator.
func (a *limitDominanceAcc) collect(expr ast.Expr, mult int, variable string, isNeg bool) bool {
	if mult == 0 {
		return true
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			if mult%2 != 0 {
				a.sign = -a.sign
			}
			return a.collect(n.Expr, mult, variable, isNeg)
		}
		if n != nil && n.Op == ast.UnaryPlus {
			return a.collect(n.Expr, mult, variable, isNeg)
		}
	case *ast.BinaryExpr:
		if n == nil {
			break
		}
		switch n.Op {
		case ast.BinaryMul:
			return a.collect(n.Left, mult, variable, isNeg) && a.collect(n.Right, mult, variable, isNeg)
		case ast.BinaryDiv:
			return a.collect(n.Left, mult, variable, isNeg) && a.collect(n.Right, -mult, variable, isNeg)
		case ast.BinaryPow:
			if k, ok := evalNumericRationalConstant(n.Right); ok && k.IsInt() && k.Num().IsInt64() {
				if kk := k.Num().Int64(); kk >= -64 && kk <= 64 && kk != 0 {
					return a.collect(n.Left, mult*int(kk), variable, isNeg)
				}
			}
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			break
		}
		switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
		case "sin", "cos":
			if mult < 0 {
				return false
			}
			a.bounded = true
			return true
		case "log", "ln":
			if isNeg {
				return false
			}
			u, ok := limitInfinityPowerLaw(n.Args[0], variable, isNeg)
			if !ok || u.sign <= 0 || u.exp.Sign() == 0 {
				return false
			}
			// log u = (exp of u)*log s + O(1), with a log s of sign +.
			a.logPow += mult
			if u.exp.Sign() < 0 && mult%2 != 0 {
				a.sign = -a.sign
			}
			return true
		case "exp":
			// exp(u) with u ~ c*s^q, q > 0: |u| >= |c|*s^q eventually, and
			// exp(y) >= y^m/m! for y > 0 beats s^k once q*m >= k, so exp(u) with
			// u -> +inf outgrows every power of s (and of log s), and u -> -inf
			// makes it smaller than every power of 1/s.
			u, ok := limitInfinityPowerLaw(n.Args[0], variable, isNeg)
			if !ok || u.exp.Sign() <= 0 {
				return false
			}
			if (u.sign > 0) == (mult > 0) {
				a.expGrow++
			} else {
				a.expDecay++
			}
			return true
		}
	}
	// Remaining case: a power-law factor.
	pl, ok := limitInfinityPowerLaw(expr, variable, isNeg)
	if !ok {
		return false
	}
	if pl.sign < 0 && mult%2 != 0 {
		a.sign = -a.sign
	}
	a.q.Add(a.q, new(big.Rat).Mul(pl.exp, big.NewRat(int64(mult), 1)))
	return true
}

// limitContainsVariableExpOrLog reports whether expr applies exp, log or ln to
// something that depends on variable.
func limitContainsVariableExpOrLog(expr ast.Expr, variable string) bool {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return n != nil && limitContainsVariableExpOrLog(n.Expr, variable)
	case *ast.BinaryExpr:
		return n != nil && (limitContainsVariableExpOrLog(n.Left, variable) || limitContainsVariableExpOrLog(n.Right, variable))
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
		case "exp", "log", "ln":
			if len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				return true
			}
		}
		for _, arg := range n.Args {
			if limitContainsVariableExpOrLog(arg, variable) {
				return true
			}
		}
	}
	return false
}

// limitInfinityDifferenceOfSquareRoots decides sqrt(a) - sqrt(b), with a and b
// rational and of positive leading coefficient, through the exact identity
//
//	sqrt(a) - sqrt(b) = (a - b) / (sqrt(a) + sqrt(b)),
//
// valid wherever a, b >= 0 and the denominator is positive. The quotient is a
// product of power laws, which limitInfinityDominance decides, so the
// indeterminate form inf - inf never has to be read off its two terms.
func limitInfinityDifferenceOfSquareRoots(e *ast.BinaryExpr, variable string, isNegInfinity bool) (string, bool) {
	if e == nil || isNegInfinity {
		return "", false
	}
	sqrtArg := func(x ast.Expr) (ast.Expr, bool) {
		c, ok := x.(*ast.CallExpr)
		if !ok || c == nil || c.Callee == nil || len(c.Args) != 1 || !strings.EqualFold(strings.TrimSpace(c.Callee.Name), "sqrt") {
			return nil, false
		}
		return c.Args[0], true
	}
	var first, second ast.Expr
	switch e.Op {
	case ast.BinarySub:
		first, second = e.Left, e.Right
	case ast.BinaryAdd:
		neg, ok := e.Right.(*ast.UnaryExpr)
		if !ok || neg == nil || neg.Op != ast.UnaryMinus {
			return "", false
		}
		first, second = e.Left, neg.Expr
	default:
		return "", false
	}
	a, okA := sqrtArg(first)
	b, okB := sqrtArg(second)
	if !okA || !okB {
		return "", false
	}
	den := ast.NewAdd(cloneExprAST(first), cloneExprAST(second))
	num := ast.NewSub(cloneExprAST(a), cloneExprAST(b))
	return limitInfinityDominance(ast.NewDiv(num, den), variable, isNegInfinity)
}

// ---------------------------------------------------------------------------
// sqrt(1/z) at infinity
// ---------------------------------------------------------------------------

// limitRewriteSqrtReciprocalAtInfinity rewrites sqrt(1/z) as 1/sqrt(z) where z is a rational
// function of the variable that is eventually positive at the requested infinity. The two sides
// differ by -1 exactly where z is a negative real (Corless-Jeffrey p.32), so on a neighbourhood
// of infinity where z > 0 the rewrite is an identity, and the growth hierarchy reads
// 1/sqrt(z) where it cannot read sqrt(1/z). The standalone normalizer no longer applies the
// rewrite unconditionally (Ferratica-jr29g), and this restores the limits it used to
// reach: sqrt(1/(x+1)) -> 0 as x -> +infinity.
func limitRewriteSqrtReciprocalAtInfinity(expr ast.Expr, variable string, negInf bool) ast.Expr {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: limitRewriteSqrtReciprocalAtInfinity(n.Expr, variable, negInf)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    n.Op,
			Left:  limitRewriteSqrtReciprocalAtInfinity(n.Left, variable, negInf),
			Right: limitRewriteSqrtReciprocalAtInfinity(n.Right, variable, negInf),
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = limitRewriteSqrtReciprocalAtInfinity(arg, variable, negInf)
		}
		if len(args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") {
			if div, ok := args[0].(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv && isOneLiteral(div.Left) &&
				limitEventuallyPositiveAtInfinity(div.Right, variable, negInf) {
				return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewCall(n.Callee.Name, div.Right))
			}
		}
		return ast.NewCall(n.Callee.Name, args...)
	default:
		return expr
	}
}

// limitEventuallyPositiveAtInfinity reports whether z, a rational function as written, is positive
// on a neighbourhood of +infinity (negInf false) or -infinity: with x = +-1/t it is c*t^k + ... and
// t -> 0+, so the sign is the sign of the leading coefficient c.
func limitEventuallyPositiveAtInfinity(z ast.Expr, variable string, negInf bool) bool {
	if !limitIsSyntacticallyRational(z) {
		return false
	}
	tVar := chooseFreshAuxVar(z, "t")
	var replacement ast.Expr = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewVariable(tVar))
	if negInf {
		replacement = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: replacement}
	}
	shifted := substituteSymbolAST(cloneExprAST(z), variable, replacement)
	sign, ok := limitSideSign(shifted, tVar, ast.NewNumberLiteral(new(big.Rat)), 1)
	return ok && sign > 0
}
