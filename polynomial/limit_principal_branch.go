package polynomial

// Principal-branch discipline of the finite-point limit engine (Ferratica-w8caq).
//
// The limit of an expression is a statement about the function it denotes: variables and
// parameters are real, every function takes its principal complex value (sqrt cut (-inf, 0], value
// from above). The FieldBuilder, built for Trager's and Risch's algorithms, works with ALGEBRAIC
// radicals instead: a generator y with y^n = f stands for some root of y^n = f, and the tower
// identifies radicals that agree up to a root of unity (sqrt(s^2) = s, sqrt(1/z) = 1/sqrt(z),
// sqrt(x)*sqrt(x+1) = sqrt(x^2+x)). Read as a limit, each of those is wrong for some real x:
// sqrt(x^2)/x at 0 from the left is -1, but the tower says 1.
//
// Two rules keep the engine on the principal branch:
//
//  1. sqrt(s^(2k)) is rewritten to abs(s)^k before anything reads the expression, whenever s is
//     provably real and the limit variable is real (a real or infinite limit point). For real s,
//     s^2 >= 0, and the principal root of a non-negative real is its non-negative root |s|
//     (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), sec. 5.2, p.32,
//     Aslaksen test 2). The result feeds the abs/sign resolution of limit_abs_sign.go, which
//     decides |s| side by side. At a NON-REAL limit point the variable is complex and s need not
//     be real: sqrt(s^2) is then sigma*s with sigma the sign of Re s(p), and nothing is rewritten
//     where Re s(p) = 0 (limit_sqrt_complex_point.go).
//  2. Every FieldBuilder the limit engine runs is built with SetBranchSafeRadicals(true)
//     (builder_branch_safe_radicals.go). A build the builder refuses with errBranchUnsafeRadical
//     makes THAT STEP decline; it is never retried in the algebraic mode.

import (
	"ferratica/ast"
	"errors"
	"math"
	"math/big"
	"strings"
)

// limitNormalize is normalizeStandaloneExpr with the branch-safe radical rewrites.
func limitNormalize(expr ast.Expr, variable string) ast.Expr {
	return normalizeStandaloneExprMode(splitIntegerPartOfNestedPowers(expr, variable), variable, true)
}

// splitIntegerPartOfNestedPowers rewrites (b^k)^r, for an integer k and a rational r that is not
// an integer and lies outside (0, 1), as (b^k)^n * (b^k)^(r - n) with n = floor(r). The identity
// B^(n + f) = B^n * B^f holds for every complex B on the principal branch, because both sides are
// exp((n + f)*log B) with one and the same log B. It leaves a fractional power in (0, 1) of the
// nested base, the form the sign analysis of point 1 reads: ((x^2)^(3/2))/x^3 becomes
// x^2*sqrt(x^2)/x^3, which is -1 on the left of 0. Without it the branch-safe mode cannot merge
// the two exponents (that would be x^3) and no step applies (Ferratica-jarcl).
func splitIntegerPartOfNestedPowers(expr ast.Expr, variable string) ast.Expr {
	one := big.NewRat(1, 1)
	return mapExprAST(expr, func(n ast.Expr) ast.Expr {
		pow, ok := n.(*ast.BinaryExpr)
		if !ok || pow.Op != ast.BinaryPow || !containsVariable(pow.Left, variable) {
			return n
		}
		inner, ok := pow.Left.(*ast.BinaryExpr)
		if !ok || inner.Op != ast.BinaryPow {
			return n
		}
		if _, isInt := spSmallInteger(inner.Right); !isInt {
			return n
		}
		lit, ok := pow.Right.(*ast.NumberLiteral)
		if !ok || lit.Value == nil || lit.Value.IsInt() {
			if div, isDiv := pow.Right.(*ast.BinaryExpr); isDiv && div.Op == ast.BinaryDiv {
				num, okN := div.Left.(*ast.NumberLiteral)
				den, okD := div.Right.(*ast.NumberLiteral)
				if okN && okD && num.Value != nil && den.Value != nil && den.Value.Sign() != 0 {
					lit, ok = ast.NewNumberLiteral(new(big.Rat).Quo(num.Value, den.Value)), true
				}
			}
			if !ok || lit == nil || lit.Value == nil || lit.Value.IsInt() {
				return n
			}
		}
		r := lit.Value
		if r.Sign() > 0 && r.Cmp(one) < 0 {
			return n
		}
		// floor(r) for a non-integer r: truncate toward zero, and step down when r is negative.
		whole := new(big.Int).Quo(r.Num(), r.Denom())
		if r.Sign() < 0 {
			whole.Sub(whole, big.NewInt(1))
		}
		frac := new(big.Rat).Sub(r, new(big.Rat).SetInt(whole))
		return ast.NewMul(
			ast.NewPower(pow.Left, ast.NewNumberLiteral(new(big.Rat).SetInt(whole))),
			ast.NewPower(pow.Left, ast.NewNumberLiteral(frac)),
		)
	})
}

// limitParseRational is parseStandaloneRational in branch-safe mode: the rational model of the
// expression holds on principal branches or the build fails with errBranchUnsafeRadical.
func limitParseRational(expr, variable string) (*RationalFunc, *FieldBuilder, error) {
	return parseStandaloneRationalMode(expr, variable, true)
}

// limitIsRationalCandidate is isSeriesRationalCandidate in branch-safe mode; a refused build is
// "not a rational candidate".
func limitIsRationalCandidate(parsed ast.Expr, variable string) (bool, error) {
	return isSeriesRationalCandidateMode(parsed, variable, true)
}

// limitEvalStatus is evalExprAtPointStatus in branch-safe mode.
func limitEvalStatus(expr ast.Expr, variable string, point ast.Expr) pointEvaluationStatus {
	return evalExprAtPointStatusMode(expr, variable, point, true)
}

// limitSimplifyString is the internal simplifier in branch-safe mode: a radical whose algebraic
// simplification is not its principal value is kept as written.
func limitSimplifyString(expr, variable string) (string, error) {
	return simplifyStringInternalMode(expr, variable, true)
}

// limitDifferentiate is DifferentiateString in branch-safe mode: a refused build is returned as an
// error, so L'Hopital declines instead of differentiating an algebraic radical.
func limitDifferentiate(expr, variable string) (string, error) {
	return differentiateStringMode(expr, variable, true)
}

// limitSeriesFallbackIsBranchSafe reports whether the series fallback may run on parsed. The Laurent
// engine behind SeriesString is shared with the public series command and builds its own towers
// (the expression, its shift to the point, its derivatives) in the algebraic mode. Those towers
// reuse the radicals of the expression, and a radical identification that is valid only up to a
// root of unity can enter only through a radical the expression already contains, so the engine is
// run only on an expression the branch-safe builder accepts as written.
func limitSeriesFallbackIsBranchSafe(parsed ast.Expr, variable string) bool {
	_, _, err := limitParseRational(ast.Format(parsed), variable)
	return !errors.Is(err, errBranchUnsafeRadical)
}

// limitRewriteSqrtOfSquares rewrites sqrt(s^(2k)) and (s^(2k))^(1/2) as abs(s)^k for provably real
// s, splitting off non-negative factors of a product (positive rational constants and even powers
// of real bases) from the radicand: sqrt(a*b) = sqrt(a)*sqrt(b) for a >= 0 (Corless-Jeffrey Thm 5,
// pp.30-31: arg(a*z) = arg z). A zero summand, which the abs/sign normalization leaves behind in
// the modulus sqrt(s^2 + 0^2), is dropped first. Nothing else is touched.
//
// This is the rule for a REAL variable: the limit variable ranges over the reals, so every
// expression built from it is real and s^2 >= 0. At a non-real limit point the variable is complex
// and the rule is different (limitRewriteSqrtOfSquaresAt, limit_sqrt_complex_point.go).
func limitRewriteSqrtOfSquares(expr ast.Expr, variable string) ast.Expr {
	return limitRewriteSqrtOfSquaresAt(expr, variable, nil)
}

// limitRewriteSqrtOfSquaresAt is limitRewriteSqrtOfSquares for a limit point: point is nil for a
// real variable (a real or infinite limit point) and the non-real point otherwise. At a non-real
// point the variable is complex, so a base that contains it is not real and the abs rewrite would
// read the identity |s| = sqrt(s^2) outside its domain; such a base is rewritten by the exact
// sign rule of limit_sqrt_complex_point.go instead, or left alone.
func limitRewriteSqrtOfSquaresAt(expr ast.Expr, variable string, point ast.Expr) ast.Expr {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: limitRewriteSqrtOfSquaresAt(n.Expr, variable, point)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		left := limitRewriteSqrtOfSquaresAt(n.Left, variable, point)
		right := limitRewriteSqrtOfSquaresAt(n.Right, variable, point)
		if n.Op == ast.BinaryPow && isRationalHalfLiteral(right) {
			if out, ok := limitSqrtOfSquaresAt(left, variable, point); ok {
				return out
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = limitRewriteSqrtOfSquaresAt(arg, variable, point)
		}
		if len(args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") {
			if out, ok := limitSqrtOfSquaresAt(args[0], variable, point); ok {
				return out
			}
		}
		return ast.NewCall(n.Callee.Name, args...)
	default:
		return expr
	}
}

// isRationalHalfLiteral reports whether expr is the exact constant 1/2 (as 1/2 or 0.5 or (1)/(2)).
func isRationalHalfLiteral(expr ast.Expr) bool {
	v, ok := evalNumericRationalConstant(expr)
	return ok && v != nil && v.Cmp(big.NewRat(1, 2)) == 0
}

// limitIsZeroSummand reports whether expr is the literal 0 or 0^k (k a positive integer literal).
func limitIsZeroSummand(expr ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return n != nil && n.Value != nil && n.Value.Sign() == 0
	case *ast.BinaryExpr:
		if n == nil || n.Op != ast.BinaryPow {
			return false
		}
		k, ok := evalNumericRationalConstant(n.Right)
		return ok && k != nil && k.IsInt() && k.Sign() > 0 && limitIsZeroSummand(n.Left)
	}
	return false
}

// limitStripZeroSummands removes summands that are exactly 0 from a sum.
func limitStripZeroSummands(expr ast.Expr) ast.Expr {
	n, ok := expr.(*ast.BinaryExpr)
	if !ok || n == nil {
		return expr
	}
	switch n.Op {
	case ast.BinaryAdd:
		if limitIsZeroSummand(n.Right) {
			return limitStripZeroSummands(n.Left)
		}
		if limitIsZeroSummand(n.Left) {
			return limitStripZeroSummands(n.Right)
		}
	case ast.BinarySub:
		if limitIsZeroSummand(n.Right) {
			return limitStripZeroSummands(n.Left)
		}
	}
	return expr
}

// limitProductFactor is one factor of a radicand with whether it divides.
type limitProductFactor struct {
	expr    ast.Expr
	divides bool
}

func limitFlattenProduct(expr ast.Expr, divides bool, out *[]limitProductFactor) {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryPlus {
			limitFlattenProduct(n.Expr, divides, out)
			return
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryMul {
			limitFlattenProduct(n.Left, divides, out)
			limitFlattenProduct(n.Right, divides, out)
			return
		}
		if n != nil && n.Op == ast.BinaryDiv {
			limitFlattenProduct(n.Left, divides, out)
			limitFlattenProduct(n.Right, !divides, out)
			return
		}
	}
	*out = append(*out, limitProductFactor{expr: expr, divides: divides})
}

// limitSqrtSplit is a radicand taken apart as coeff * (abs pieces) * (variable pieces) * rest.
type limitSqrtSplit struct {
	coeff     *big.Rat
	absPieces []ast.Expr // |base|^k for a real base: the principal root of a non-negative real
	// varPieces are base^k for an even power whose base contains the limit variable at a non-real
	// point, where the variable is complex. Their product is s, and the radicand holds s^2.
	varPieces        []ast.Expr
	restNum, restDen []ast.Expr
}

// limitSplitSqrtRadicand splits the factors of a radicand. complexPoint selects the rule for a
// base that contains the variable: at a real variable it is a real base (|base|), at a complex one
// it goes to varPieces.
func limitSplitSqrtRadicand(radicand ast.Expr, variable string, complexPoint bool) limitSqrtSplit {
	var factors []limitProductFactor
	limitFlattenProduct(limitStripZeroSummands(radicand), false, &factors)

	split := limitSqrtSplit{coeff: big.NewRat(1, 1)}
	for _, f := range factors {
		if lit, ok := f.expr.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil && lit.Value.Sign() > 0 {
			if f.divides {
				split.coeff = new(big.Rat).Quo(split.coeff, lit.Value)
			} else {
				split.coeff = new(big.Rat).Mul(split.coeff, lit.Value)
			}
			continue
		}
		if pow, ok := f.expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
			if exp, ok := evalNumericRationalConstant(pow.Right); ok && exp != nil && exp.IsInt() &&
				exp.Sign() != 0 && new(big.Int).Mod(exp.Num(), big.NewInt(2)).Sign() == 0 {
				half := new(big.Rat).Quo(exp, big.NewRat(2, 1))
				if f.divides {
					half.Neg(half)
				}
				if complexPoint && containsVariable(pow.Left, variable) {
					piece := cloneExprAST(pow.Left)
					if half.Cmp(big.NewRat(1, 1)) != 0 {
						piece = ast.NewPower(piece, ast.NewNumberLiteral(half))
					}
					split.varPieces = append(split.varPieces, piece)
					continue
				}
				if isProvablyRealValuedExpr(pow.Left) {
					var piece ast.Expr = ast.NewCall("abs", cloneExprAST(pow.Left))
					if !half.IsInt() || half.Cmp(big.NewRat(1, 1)) != 0 {
						piece = ast.NewPower(piece, ast.NewNumberLiteral(half))
					}
					split.absPieces = append(split.absPieces, piece)
					continue
				}
			}
		}
		if f.divides {
			split.restDen = append(split.restDen, f.expr)
		} else {
			split.restNum = append(split.restNum, f.expr)
		}
	}
	return split
}

// limitAssembleSqrt is coeff-root * abs pieces * (signed s, when given) * sqrt(rest).
func limitAssembleSqrt(split limitSqrtSplit, signedS ast.Expr) ast.Expr {
	var out ast.Expr
	mul := func(e ast.Expr) {
		if out == nil {
			out = e
			return
		}
		out = ast.NewMul(out, e)
	}
	if split.coeff.Cmp(big.NewRat(1, 1)) != 0 {
		mul(limitSqrtOfPositiveRational(split.coeff))
	}
	for _, piece := range split.absPieces {
		mul(piece)
	}
	if signedS != nil {
		mul(signedS)
	}
	if len(split.restNum) > 0 || len(split.restDen) > 0 {
		rest := limitMulAll(split.restNum)
		if rest == nil {
			rest = ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		if len(split.restDen) > 0 {
			rest = ast.NewDiv(rest, limitMulAll(split.restDen))
		}
		mul(ast.NewCall("sqrt", rest))
	}
	return out
}

// limitSqrtOfSquaresAt is the sqrt rewrite of one radicand; ok is false when it does not apply.
// point is nil for a real variable and the non-real limit point otherwise.
func limitSqrtOfSquaresAt(radicand ast.Expr, variable string, point ast.Expr) (ast.Expr, bool) {
	split := limitSplitSqrtRadicand(radicand, variable, point != nil)
	if len(split.varPieces) > 0 {
		return limitSqrtOfComplexSquare(split, variable, point)
	}
	if len(split.absPieces) == 0 {
		return limitSqrtOfPerfectSquareRationalAt(radicand, variable, point)
	}
	return limitAssembleSqrt(split, nil), true
}

// limitSqrtOfPerfectSquareRationalAt is the rewrite for a radicand that is a rational function of
// the variable and a perfect square in Q(params)(x) without being written as a power:
// sqrt(x^2 + 2*x + 1) = |x + 1|. The root comes from the builder's own square detection
// (tryPerfectNthRootInField). At a real variable (point nil) the root is real and the result is abs(root); at a non-real point the
// variable is complex, the root need not be real, and the result is sigma*root with the sign
// sigma of Re root(point) (limitSqrtOfComplexSquare).
func limitSqrtOfPerfectSquareRationalAt(radicand ast.Expr, variable string, point ast.Expr) (ast.Expr, bool) {
	rootAST, ok := limitPerfectSquareRoot(radicand, variable, point == nil)
	if !ok {
		return nil, false
	}
	if point == nil {
		return ast.NewCall("abs", rootAST), true
	}
	return limitSqrtOfComplexSquare(limitSqrtSplit{coeff: big.NewRat(1, 1), varPieces: []ast.Expr{rootAST}}, variable, point)
}

// limitPerfectSquareRoot is a root of a radicand that is a perfect square in Q(params)(x). With
// requireReal the root must also be provably real.
func limitPerfectSquareRoot(radicand ast.Expr, variable string, requireReal bool) (ast.Expr, bool) {
	if !containsVariable(radicand, variable) || !limitIsSyntacticallyRational(radicand) {
		return nil, false
	}
	rf, _, err := limitParseRational(ast.Format(radicand), variable)
	if err != nil || rf == nil || rf.IsZero() {
		return nil, false
	}
	root, ok, err := tryPerfectNthRootInField(rf, 2, variable)
	if err != nil || !ok || root == nil {
		return nil, false
	}
	rootAST, perr := parseStandaloneExpr(root.String())
	if perr != nil || (requireReal && !isProvablyRealValuedExpr(rootAST)) {
		return nil, false
	}
	return rootAST, true
}

func limitMulAll(factors []ast.Expr) ast.Expr {
	var out ast.Expr
	for _, f := range factors {
		if out == nil {
			out = f
		} else {
			out = ast.NewMul(out, f)
		}
	}
	return out
}

// limitSqrtOfPositiveRational is sqrt(c) for a positive rational c, exact when c is a square.
func limitSqrtOfPositiveRational(c *big.Rat) ast.Expr {
	num := new(big.Int).Sqrt(c.Num())
	den := new(big.Int).Sqrt(c.Denom())
	if new(big.Int).Mul(num, num).Cmp(c.Num()) == 0 && new(big.Int).Mul(den, den).Cmp(c.Denom()) == 0 {
		return ast.NewNumberLiteral(new(big.Rat).SetFrac(num, den))
	}
	return ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).Set(c)))
}

// limitTrigPoleAtPoint reports whether expr contains tan, sec, cot, csc, coth or csch of an
// argument at which the denominator (cos, sin, sinh) vanishes exactly at the point. The exact zero
// test is limitSubexprVanishesAtPoint; a call it cannot decide is not reported.
func limitTrigPoleAtPoint(expr ast.Expr, variable string, point ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return n != nil && limitTrigPoleAtPoint(n.Expr, variable, point)
	case *ast.BinaryExpr:
		return n != nil && (limitTrigPoleAtPoint(n.Left, variable, point) || limitTrigPoleAtPoint(n.Right, variable, point))
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		for _, arg := range n.Args {
			if limitTrigPoleAtPoint(arg, variable, point) {
				return true
			}
		}
		return limitTrigCallPoleAtPoint(n, variable, point)
	}
	return false
}

// limitTrigCallPoleAtPoint reports whether the single call c is a tan, sec, cot, csc, coth or csch
// at a zero of its denominator.
func limitTrigCallPoleAtPoint(c *ast.CallExpr, variable string, point ast.Expr) bool {
	if c == nil || c.Callee == nil || len(c.Args) != 1 {
		return false
	}
	arg := c.Args[0]
	switch strings.ToLower(strings.TrimSpace(c.Callee.Name)) {
	case "tan", "sec":
		return limitSubexprVanishesAtPoint(ast.NewCall("cos", cloneExprAST(arg)), variable, point)
	case "cot", "csc":
		return limitSubexprVanishesAtPoint(ast.NewCall("sin", cloneExprAST(arg)), variable, point)
	case "coth", "csch":
		return limitSubexprVanishesAtPoint(ast.NewCall("sinh", cloneExprAST(arg)), variable, point)
	}
	return false
}

// limitSimpleTrigPole decides tan, sec, cot, csc, coth and csch (times a nonzero rational
// constant) at a simple pole. Each is N(u)/D(u) with N, D entire: tan = sin/cos, sec = 1/cos,
// cot = cos/sin, csc = 1/sin, coth = cosh/sinh, csch = 1/sinh. If D(u(p)) = 0, N(u(p)) != 0 and
// d/dx D(u)(p) != 0 (each certified exactly), the quotient has a simple pole at p: the one-sided
// limits are +-infinity with the sign of N(p)/D'(p) on the right and the opposite on the left, and
// the two-sided limit does not exist. Anything else is not claimed.
//
// Direct substitution declines at such a point (limitExprProvablyUndefinedAtPoint) and the series
// engine reads sec(x) about pi/2 as the value "sec(pi/2)"; this is the exact rule that was missing.
func limitSimpleTrigPole(parsed ast.Expr, variable string, point ast.Expr, dir string) (string, bool, bool) {
	call, factor, ok := limitSingleTrigCall(parsed)
	if !ok || factor.Sign() == 0 {
		return "", false, false
	}
	arg := call.Args[0]
	var numer, denom ast.Expr
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "tan":
		numer, denom = ast.NewCall("sin", cloneExprAST(arg)), ast.NewCall("cos", cloneExprAST(arg))
	case "sec":
		numer, denom = ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewCall("cos", cloneExprAST(arg))
	case "cot":
		numer, denom = ast.NewCall("cos", cloneExprAST(arg)), ast.NewCall("sin", cloneExprAST(arg))
	case "csc":
		numer, denom = ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewCall("sin", cloneExprAST(arg))
	case "coth":
		numer, denom = ast.NewCall("cosh", cloneExprAST(arg)), ast.NewCall("sinh", cloneExprAST(arg))
	case "csch":
		numer, denom = ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewCall("sinh", cloneExprAST(arg))
	default:
		return "", false, false
	}
	if !limitSubexprVanishesAtPoint(denom, variable, point) || !limitArgCertifiedNonzeroAtPoint(numer, variable, point) {
		return "", false, false
	}
	denomPrimeText, err := limitDifferentiate(ast.Format(denom), variable)
	if err != nil {
		return "", false, false
	}
	denomPrime, err := parseStandaloneExpr(denomPrimeText)
	if err != nil || !limitArgCertifiedNonzeroAtPoint(denomPrime, variable, point) {
		return "", false, false
	}
	sign := factor.Sign()
	for _, e := range []ast.Expr{numer, denomPrime} {
		value := foldKnownZeroValues(substituteSymbolAST(cloneExprAST(e), variable, cloneExprAST(point)))
		sgn, serr := realExprSign(value)
		if serr != nil || sgn == 0 {
			return "", false, false
		}
		sign *= sgn
	}
	switch dir {
	case "+":
	case "-":
		sign = -sign
	default:
		return limitDoesNotExist, true, true
	}
	if sign < 0 {
		return limitNegativeInfinity, false, true
	}
	return limitPositiveInfinity, false, true
}

// limitSingleTrigCall matches expr = c * call, call / c or -call for a tan/sec/cot/csc/coth/csch
// call and a nonzero rational constant c, returning the call and c.
func limitSingleTrigCall(expr ast.Expr) (*ast.CallExpr, *big.Rat, bool) {
	switch n := expr.(type) {
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return nil, nil, false
		}
		switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
		case "tan", "sec", "cot", "csc", "coth", "csch":
			return n, big.NewRat(1, 1), true
		}
	case *ast.UnaryExpr:
		if n == nil {
			return nil, nil, false
		}
		call, c, ok := limitSingleTrigCall(n.Expr)
		if !ok {
			return nil, nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return call, c, true
		case ast.UnaryMinus:
			return call, new(big.Rat).Neg(c), true
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, nil, false
		}
		lit := func(e ast.Expr) (*big.Rat, bool) {
			l, ok := e.(*ast.NumberLiteral)
			if !ok || l == nil || l.Value == nil || l.Value.Sign() == 0 {
				return nil, false
			}
			return l.Value, true
		}
		switch n.Op {
		case ast.BinaryMul:
			if c, ok := lit(n.Left); ok {
				if call, k, ok := limitSingleTrigCall(n.Right); ok {
					return call, new(big.Rat).Mul(c, k), true
				}
			}
			if c, ok := lit(n.Right); ok {
				if call, k, ok := limitSingleTrigCall(n.Left); ok {
					return call, new(big.Rat).Mul(c, k), true
				}
			}
		case ast.BinaryDiv:
			if c, ok := lit(n.Right); ok {
				if call, k, ok := limitSingleTrigCall(n.Left); ok {
					return call, new(big.Rat).Quo(k, c), true
				}
			}
		}
	}
	return nil, nil, false
}

// limitLeadingCoefficientsTrustworthy guards the leading-term reading of finitePointLeadingTerm
// against two ways a coefficient that is not a rational number can mislead it.
//
//   - A constant that is zero but not recognised as zero by the field. The tower keeps tan(pi/4) as
//     a generator, so 1 - tan(pi/4)^2 is a nonzero element and the valuation of sec(x)^2 at pi/2
//     came back as 0 with a finite "value" ((1+t^2)^2/(1-t^2)^2 at t = tan(pi/4)). A coefficient
//     whose numeric value is zero to 9 digits is refused, so the caller declines instead of
//     reading it as the leading term. The test only ever refuses; it never accepts a coefficient.
//   - A coefficient that still contains the shift variable: the builder's hyperbolic generators are
//     placeholders with derivative 0, which seriesBuilderHasConstantDerivation reads as constants,
//     so coth(x) at 0 came back as "coth(l)".
//
// A coefficient that is a rational number is exact and always trusted.
func limitLeadingCoefficientsTrustworthy(shiftVar string, builder *FieldBuilder, coeffs ...*RationalFunc) bool {
	for _, c := range coeffs {
		if c == nil || c.IsConstant() && c.Num != nil && c.Den != nil && c.Num.Var == "" && c.Den.Var == "" {
			continue
		}
		text := FinalizeOutput(c.Simplify().String(), OutputFinalizeOptions{
			Variable:                  shiftVar,
			Builder:                   builder,
			PreserveAdditiveConstants: true,
		})
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			return false
		}
		if containsVariable(parsed, shiftVar) {
			return false
		}
		if v, err := evalNumericExprFloat64(parsed, nil); err == nil {
			if math.IsNaN(v) || math.Abs(v) < 1e-9 {
				return false
			}
		}
	}
	return true
}
