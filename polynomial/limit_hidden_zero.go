package polynomial

// Constants that are 0 by an identity the field of the builder does not see. Before an expression is
// evaluated at the point of a limit, every quantity it divides by must be known not to vanish there.
// D. Gruntz, On Computing Limits in a Symbolic Manipulation System, Diss. ETH 11432 (1996), section 7.2
// (pp. 106-111), gives the examples: w/((1+w)*2^(1/4)*(2^(1/2)+2) - (8+6*2^(1/2))^(1/2)) at 0 is 0/0,
// and reads as 0 when the denominator is taken for a nonzero constant.

import (
	"math/big"

	"ferratica/ast"
)

// constantSeemsZero reports that e, with its symbols generic, vanishes at 200 of 256 bits
// (constantZeroVerdict). That is evidence and no proof: it may withhold an answer, never give one.
func constantSeemsZero(e ast.Expr) bool {
	return isSumWithNumericConstant(e) && afNodeCount(e) <= hiddenZeroMaxNodes && constantZeroVerdict(e, nil) == afZero
}

// constantProvedZeroByIdentity reports that e is 0 and that one of two exact computations proves it: the
// normal form of dfEnv, which writes the logarithm of a rational over the primes, and the minimal
// polynomial over Q of a real algebraic number (cvBuild). false claims nothing.
func constantProvedZeroByIdentity(e ast.Expr) bool {
	if !constantSeemsZero(e) {
		return false // the cheap test comes first; a true zero passes it
	}
	zero := false
	dfTry(func() { zero = newDfEnv().fromAST(e).isZero() })
	if zero {
		return true
	}
	number, err := cvBuild(e)
	return err == nil && number.isZero()
}

// foldProvedZeros replaces the largest subexpressions of e that are 0 by an identity between numbers.
func foldProvedZeros(e ast.Expr) ast.Expr {
	if !isSumWithNumericConstant(e) {
		return e
	}
	if constantProvedZeroByIdentity(e) {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: foldProvedZeros(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: foldProvedZeros(n.Left), Right: foldProvedZeros(n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = foldProvedZeros(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// withoutHiddenZeros is foldProvedZeros on text, which stays as it is when there is nothing to fold.
func withoutHiddenZeros(expr string) string {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil || !isSumWithNumericConstant(parsed) {
		return expr
	}
	before := ast.Format(parsed)
	if after := ast.Format(foldProvedZeros(parsed)); after != before {
		return after
	}
	return expr
}

// limitCoefficientSeemsZero reports a coefficient that the field of builder takes for nonzero and that
// constantSeemsZero does not.
func limitCoefficientSeemsZero(c *RationalFunc, variable string, builder *FieldBuilder) bool {
	if c == nil || c.IsConstant() && c.Num != nil && c.Den != nil && c.Num.Var == "" && c.Den.Var == "" {
		return false
	}
	parsed, err := parseStandaloneExpr(FinalizeOutput(c.Simplify().String(), OutputFinalizeOptions{
		Variable:                  variable,
		Builder:                   builder,
		PreserveAdditiveConstants: true,
	}))
	return err == nil && constantSeemsZero(parsed)
}
