package polynomial

// Principal square roots, logarithms and powers whose argument sits on the cut at a REAL limit
// point (Ferratica-rzjxy, Ferratica-skroc).
//
// The principal value takes the cut (-inf, 0], closed on the TOP: sqrt(-a) = +i*sqrt(a) and
// log(-a) = log(a) + i*pi for a > 0 (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2)
// (1996), p.28, and the Aslaksen tests on p.32). Direct substitution reads f(R(p)), the value from
// ABOVE the cut. That is a limit only when R approaches R(p) from above or along the cut:
//
//	sqrt((x+i)^2) at 0 came back sqrt(i^2) = i. For real x, R = x^2 - 1 + 2*i*x has Im R = 2x:
//	R is just above the cut on the right (sqrt -> +i) and just below it on the left (sqrt -> -i),
//	so the two-sided limit does not exist. log(-1+i*x) at 0 was log(-1) = i*pi for both sides
//	(the sides are +i*pi and -i*pi).
//
// The rule is local and exact (limit_cut_classify.go reads R(p) and the sign of Im R on each side
// of p from the Q(i)[t] model). If R(p) is a negative real, the sign of Im R is that of the
// leading term c*t^k of Im(N*conj(D)): sign(c) on the right and sign(c)*(-1)^k on the left. Where
// Im R > 0, arg(-R) = arg R - pi stays in (-pi, pi), so -R is off the cut and
//
//	sqrt(R) =  i*sqrt(-R)            log(R) = log(-R) + i*pi            R^e = (-R)^e * exp( i*pi*e)
//
// exactly (Corless-Jeffrey Thm 5, pp.30-31); where Im R < 0, arg(-R) = arg R + pi and the signs
// flip. -R(p) is a positive real, so the right-hand sides are analytic at p and each side is an
// ordinary one-sided limit. The two-sided limit is the common value, or "Does not exist" when the
// sides are certifiably different (combineOneSidedLimits, limitSidesCertifiedDifferent).
//
// Left as before, because the function is continuous at p:
//   - R is real-valued for real x (isProvablyRealValuedExpr, or Im(N*conj(D)) = 0): R stays on the
//     closed cut or off it, and sqrt(-1-x^2) -> i, sqrt((i*x)^2) = i*|x| -> 0;
//   - R(p) is not a negative real: 0 (sqrt is continuous at 0 from every direction, log is
//     undefined), or a point off the cut, where the function is analytic.
// For the logarithm and the powers a radicand that is above the cut on BOTH sides also keeps the
// substituted value, which is the value from above; the square root is rewritten there too.
//
// A radicand on the cut at p whose side cannot be decided (a parameter in the leading coefficient
// or in R(p), a function the rational model does not cover) BLOCKS direct substitution: the limit
// declines instead of reading one side of the cut. The inverse trigonometric and hyperbolic
// functions are declined the same way, with no per-side rewrite (limit_cut_classify.go).
//
// The infinity path substitutes x = 1/t (or -1/t) and takes t -> 0 from the right, so it runs this
// resolution too: log(-1+i/x) at -infinity is -i*pi, as sqrt(-1+i/x) is -i.
//
// Scope: a real finite point. A non-real point is the complex-variable rule of
// limit_sqrt_complex_point.go, and its decline of an argument on the cut (limitCutBlocksAtNonRealPoint).

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

// limitCutKind selects the rewrite of a negative-real cut.
type limitCutKind int

const (
	limitCutKindSqrt limitCutKind = iota
	limitCutKindLog
	limitCutKindPower
)

func limitCutImaginaryUnit() ast.Expr {
	return ast.NewComplex(big.NewFloat(0), big.NewFloat(1))
}

// limitCutRewrite is f(R) on the side where Im R has the given sign, in terms of -R, whose value at
// the point is a positive real. exponent is the exponent of a power (a clone is used).
func limitCutRewrite(kind limitCutKind, radicand, exponent ast.Expr, sign int) ast.Expr {
	neg := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(radicand)}
	signed := func(e ast.Expr) ast.Expr {
		if sign < 0 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
		}
		return e
	}
	switch kind {
	case limitCutKindLog:
		turn := ast.NewMul(limitCutImaginaryUnit(), ast.NewVariable("pi"))
		if sign < 0 {
			return ast.NewSub(ast.NewCall("log", neg), turn)
		}
		return ast.NewAdd(ast.NewCall("log", neg), turn)
	case limitCutKindPower:
		turn := ast.NewMul(ast.NewMul(limitCutImaginaryUnit(), ast.NewVariable("pi")), cloneExprAST(exponent))
		return ast.NewMul(ast.NewPower(neg, cloneExprAST(exponent)), ast.NewCall("exp", signed(turn)))
	}
	return signed(ast.NewMul(limitCutImaginaryUnit(), ast.NewCall("sqrt", neg)))
}

// limitResolveCutRootsOnSide replaces every principal square root, logarithm and rational power
// whose argument sits on the cut at the real point by the value it takes on the given side (side > 0
// right, side < 0 left), innermost first, so an outer argument is classified with the inner
// functions already replaced. blocked reports a function whose side is not decided, or an inverse
// function on its cut; replaced counts the rewrites.
func limitResolveCutRootsOnSide(expr ast.Expr, variable string, point ast.Expr, side int) (out ast.Expr, replaced int, blocked bool) {
	negReal := func(radicand, exponent ast.Expr, kind limitCutKind, rebuilt ast.Expr) (ast.Expr, int, bool) {
		verdict := limitCutArgVerdict(radicand, variable, point, limitCutSpecNegReal, true)
		switch verdict.status {
		case limitCutBlocked:
			return rebuilt, 0, true
		case limitCutResolved:
			// The substituted value is the value from above: right as it stands where Im R > 0 on both
			// sides (log, powers; the square root has always been rewritten there).
			if kind != limitCutKindSqrt && verdict.right > 0 && verdict.left > 0 {
				return rebuilt, 0, false
			}
			sign := verdict.right
			if side < 0 {
				sign = verdict.left
			}
			return limitCutRewrite(kind, radicand, exponent, sign), 1, false
		}
		return rebuilt, 0, false
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr, 0, false
		}
		inner, count, blk := limitResolveCutRootsOnSide(n.Expr, variable, point, side)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, count, blk
	case *ast.BinaryExpr:
		if n == nil {
			return expr, 0, false
		}
		left, lc, lb := limitResolveCutRootsOnSide(n.Left, variable, point, side)
		right, rc, rb := limitResolveCutRootsOnSide(n.Right, variable, point, side)
		rebuilt := &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
		if n.Op == ast.BinaryPow && limitCutIsRationalNonIntegerExponent(right) {
			kind := limitCutKindPower
			if isRationalHalfLiteral(right) {
				kind = limitCutKindSqrt
			}
			value, count, blk := negReal(left, right, kind, rebuilt)
			return value, lc + rc + count, lb || rb || blk
		}
		return rebuilt, lc + rc, lb || rb
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr, 0, false
		}
		args := make([]ast.Expr, len(n.Args))
		total, blocked := 0, false
		for i, arg := range n.Args {
			var c int
			var b bool
			args[i], c, b = limitResolveCutRootsOnSide(arg, variable, point, side)
			total += c
			blocked = blocked || b
		}
		rebuilt := ast.NewCall(n.Callee.Name, args...)
		if len(args) != 1 {
			return rebuilt, total, blocked
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "sqrt":
			value, count, blk := negReal(args[0], nil, limitCutKindSqrt, rebuilt)
			return value, total + count, blocked || blk
		case "log", "ln":
			value, count, blk := negReal(args[0], nil, limitCutKindLog, rebuilt)
			return value, total + count, blocked || blk
		}
		if spec, ok := limitCutInverseSpec(name); ok {
			// Declined, never rewritten: the value of the function on its cut is one side only.
			if limitCutArgVerdict(args[0], variable, point, spec, true).status != limitCutNone {
				blocked = true
			}
		}
		return rebuilt, total, blocked
	}
	return expr, 0, false
}

// limitResolveCutRootsFinitePoint decides the limit of an expression with principal roots,
// logarithms and powers that sit on the cut at the real point by one-sided resolution (see the
// file comment), and declines an inverse function on its cut. handled is
// false when no root needed it, in which case nothing was decided and the caller continues; once
// handled the answer (or the decline error) is final. nonRealPoint is limitNonRealFinitePoint of the
// point: a non-real point is the complex-variable rule and never reaches here.
func limitResolveCutRootsFinitePoint(parsed ast.Expr, variable string, point, nonRealPoint ast.Expr, dir string, budget int, traceCtx *limitTraceContext) (out string, sidesCertified bool, handled bool, err error) {
	if point == nil || nonRealPoint != nil {
		return "", false, false, nil
	}
	var right, left ast.Expr
	rightCount, leftCount := 0, 0
	blocked := false
	if dir != "-" {
		var b bool
		right, rightCount, b = limitResolveCutRootsOnSide(parsed, variable, point, 1)
		blocked = blocked || b
	}
	if dir != "+" {
		var b bool
		left, leftCount, b = limitResolveCutRootsOnSide(parsed, variable, point, -1)
		blocked = blocked || b
	}
	if blocked {
		return "", false, true, errLimitUndetermined
	}
	if rightCount+leftCount == 0 {
		return "", false, false, nil
	}
	out, sidesCertified, err = limitFinitePointFromSides(right, left, variable, point, dir, budget, traceCtx, limitSideNarration{
		title:  "Cut resolution",
		right:  "On the right of the point every principal root, power or logarithm on its cut sits on one side of it, so it is replaced by its value there.",
		left:   "On the left of the point every principal root, power or logarithm on its cut sits on one side of it, so it is replaced by its value there.",
		same:   "Every principal root, power or logarithm on its cut sits on the same side of it on both sides of the point, so it is replaced by its value there.",
		differ: "A principal root, power or logarithm on its cut changes side at the point, so the two one-sided limits are computed separately.",
		result: "Compared the right-hand limit ",
	})
	if err == nil {
		out = limitCanonicalComplexConstant(out)
	}
	return out, sidesCertified, true, err
}

// limitCanonicalComplexConstant prints a limit result that is an exact Gaussian rational in the
// output style (sqrt(-(i^2))*i -> i, 1 + (1)*i -> 1 + i). The value is the exact collapse of the
// text (limitGaussianCollapse), whose only branch decision is the exact sign of the imaginary part
// of a Gaussian rational under a square root; nothing is read numerically and the exact complex
// evaluator, whose principal square root chooses its branch with an 80-digit evaluation, is not
// involved. A text that does not collapse (exp((1/3)*i*pi), (sqrt(2))*i) is returned as it is.
func limitCanonicalComplexConstant(text string) string {
	trimmed := strings.TrimSpace(text)
	switch trimmed {
	case "", limitPositiveInfinity, limitNegativeInfinity, limitDoesNotExist:
		return text
	}
	parsed, err := parseStandaloneExpr(trimmed)
	if err != nil || !containsComplexLiteralOrI(parsed) {
		return text
	}
	re, im, ok := limitGaussianCollapse(parsed)
	if !ok {
		return text
	}
	return limitFormatGaussian(re, im)
}
