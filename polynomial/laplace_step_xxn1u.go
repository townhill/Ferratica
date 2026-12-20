package polynomial

// Ferratica-xxn1u: support of steps, impulses and absolute values on the range of the
// one-sided Laplace transform F(s) = integral_0^oo f(t) exp(-s*t) dt.
//
// The second shift theorem L{g(t) H(t-c)} = exp(-c*s) L{g(t+c)} holds only for c >= 0. A step
// H(a*t+b) with rational a != 0 and c = -b/a is, for t > 0,
//
//	a > 0, c <= 0:  1                  (the factor is dropped)
//	a > 0, c >  0:  H(t-c)             (second shift theorem)
//	a < 0, c <= 0:  0
//	a < 0, c >  0:  1 - H(t-c)
//
// and dirac(a*t+b) = dirac(t-c)/|a|, which contributes 0 when c < 0 (the impulse lies outside
// [0, oo)). Every sign is decided on exact rationals. A shift that is not a rational number (a
// symbol, pi, sqrt(2)) is not matched here, so such an input is declined: its sign is unknown or
// would need a proof this file does not have.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// laplaceStepCallName reports the spellings of the unit step.
func laplaceStepCallName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "u", "step", "heaviside":
		return true
	}
	return false
}

// laplaceImpulseCallName reports the spellings of the Dirac impulse.
func laplaceImpulseCallName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "delta", "dirac", "impulse":
		return true
	}
	return false
}

// laplaceAffineCall matches name(a*t+b) with rational a != 0 and returns a and c = -b/a.
func laplaceAffineCall(expr ast.Expr, timeVar string, accept func(string) bool) (slope, location *big.Rat, ok bool) {
	call, isCall := expr.(*ast.CallExpr)
	if !isCall || call == nil || call.Callee == nil || len(call.Args) != 1 || !accept(call.Callee.Name) {
		return nil, nil, false
	}
	arg := normalizeStandaloneExpr(cloneExprAST(call.Args[0]), timeVar)
	a, b, okAffine := affineCoeff(arg, timeVar)
	if !okAffine || a == nil || b == nil || a.Sign() == 0 {
		return nil, nil, false
	}
	c := new(big.Rat).Quo(new(big.Rat).Neg(b), a)
	return a, c, true
}

// laplaceStepAt builds H(t - c).
func laplaceStepAt(name, timeVar string, c *big.Rat) ast.Expr {
	return ast.NewCall(name, ast.NewSub(ast.NewVariable(timeVar), ast.NewNumberLiteral(new(big.Rat).Set(c))))
}

// laplaceWithoutFactor returns the product of the factors other than factors[i] (1 if none).
func laplaceWithoutFactor(factors []ast.Expr, i int) ast.Expr {
	rest := make([]ast.Expr, 0, len(factors))
	rest = append(rest, factors[:i]...)
	rest = append(rest, factors[i+1:]...)
	return rebuildMul(rest)
}

// laplaceStepSupportRule rewrites the first step factor that is not already H(t-c) with c > 0
// into its value on t > 0 (see the table at the top of the file) and transforms the result.
func laplaceStepSupportRule(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	factors := flattenMul(expr)
	for i, factor := range factors {
		a, c, ok := laplaceAffineCall(factor, timeVar, laplaceStepCallName)
		if !ok {
			continue
		}
		canonical := a.Cmp(big.NewRat(1, 1)) == 0 && c.Sign() > 0
		if canonical {
			continue
		}
		rest := laplaceWithoutFactor(factors, i)
		name := factor.(*ast.CallExpr).Callee.Name
		switch {
		case a.Sign() > 0 && c.Sign() <= 0:
			out, err := laplaceExprString(rest, timeVar, transformVar)
			return out, true, err
		case a.Sign() > 0:
			out, err := laplaceExprString(ast.NewMul(rest, laplaceStepAt(name, timeVar, c)), timeVar, transformVar)
			return out, true, err
		case c.Sign() <= 0:
			return "0", true, nil
		default:
			whole := ast.NewSub(cloneExprAST(rest), ast.NewMul(rest, laplaceStepAt(name, timeVar, c)))
			out, err := laplaceExprString(whole, timeVar, transformVar)
			return out, true, err
		}
	}
	return "", false, nil
}

// laplaceImpulseTransform is L{dirac(a*t+b)} = exp(-c*s)/|a| for c = -b/a > 0, and 0 for c < 0.
// At c = 0 the transform keeps this package's convention L{dirac(t)} = 1 (the impulse at the
// origin counts in full, as in polynomialPartToDistributionString for the inverse transform).
func laplaceImpulseTransform(expr ast.Expr, timeVar, transformVar string) (string, bool) {
	a, c, ok := laplaceAffineCall(expr, timeVar, laplaceImpulseCallName)
	if !ok {
		return "", false
	}
	if c.Sign() < 0 {
		return "0", true
	}
	out := "1"
	if c.Sign() > 0 {
		out = "exp(-(" + c.RatString() + ")*" + transformVar + ")"
	}
	scale := new(big.Rat).Inv(new(big.Rat).Abs(a))
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		return out, true
	}
	if c.Sign() == 0 {
		return scale.RatString(), true
	}
	return "(" + scale.RatString() + ")*" + out, true
}

// laplaceAbsRule replaces a factor abs(a*t+b), a and b rational, by what it equals on t > 0:
// a*t+b when a, b >= 0, -(a*t+b) when a, b <= 0, and otherwise (the sign changes at c = -b/a > 0)
// sgn(a)*(a*t+b)*(2*H(t-c) - 1). The absolute value of anything else is declined.
func laplaceAbsRule(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	factors := flattenMul(expr)
	for i, factor := range factors {
		isAbs := func(name string) bool { return strings.EqualFold(strings.TrimSpace(name), "abs") }
		a, c, ok := laplaceAffineCall(factor, timeVar, isAbs)
		if !ok {
			continue
		}
		// abs(a*t+b) = |a|*abs(t-c), and rest*|a|*(t-c) is written out as a difference of two
		// products so that the product rules below see no sum among the factors.
		rest := laplaceWithoutFactor(factors, i)
		scale := ast.NewNumberLiteral(new(big.Rat).Abs(a))
		body := ast.NewMul(ast.NewMul(cloneExprAST(scale), ast.NewVariable(timeVar)), cloneExprAST(rest))
		if c.Sign() != 0 {
			offset := ast.NewNumberLiteral(new(big.Rat).Mul(new(big.Rat).Abs(a), c))
			body = ast.NewSub(body, ast.NewMul(offset, rest))
		}
		// body is rest*|a|*(t-c): |a|*(t-c) is nonnegative for t >= c and nonpositive for t <= c.
		if c.Sign() > 0 {
			step := laplaceStepAt("heaviside", timeVar, c)
			positive := ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewMul(cloneExprAST(body), step))
			out, err := laplaceExprString(ast.NewSub(positive, body), timeVar, transformVar)
			return out, true, err
		}
		out, err := laplaceExprString(body, timeVar, transformVar)
		return out, true, err
	}
	return "", false, nil
}

// laplaceCanonicalRationalRule is the last resort for a rational function of t that no rule read
// as written, such as (t+3)^2 or t*t (what g(t+c) looks like after the second shift theorem): it
// is put in the simplifier's canonical form and transformed once more. Only a rational function
// is rewritten, because the simplifier may turn anything else into a form the table lacks, and
// the rule applies only when the canonical form is a fixed point other than the input, so it
// cannot recur.
func laplaceCanonicalRationalRule(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	if !exprRationalInVariable(expr, timeVar) {
		return "", false, nil
	}
	parsed, err := parseStandaloneExpr(simplifyStandaloneFormattedExpr(expr, timeVar))
	if err != nil {
		return "", false, nil
	}
	canonical := normalizeStandaloneExpr(parsed, timeVar)
	if ast.Format(canonical) == ast.Format(expr) {
		return "", false, nil
	}
	// The canonical form must be a fixed point of the simplifier; otherwise two forms could
	// alternate for ever.
	again, err := parseStandaloneExpr(simplifyStandaloneFormattedExpr(canonical, timeVar))
	if err != nil || ast.Format(normalizeStandaloneExpr(again, timeVar)) != ast.Format(canonical) {
		return "", false, nil
	}
	out, err := laplaceExprString(canonical, timeVar, transformVar)
	if err != nil {
		return "", false, nil
	}
	return out, true, nil
}
