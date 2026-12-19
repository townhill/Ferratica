package polynomial

import (
	"errors"
	"fmt"

	"ferratica/ast"
)

// Series and Laurent expansions of an expression whose radical is not a principal root in the
// differential field built from it (Ferratica-1u0k4).
//
// The Laurent engine behind SeriesString, LaurentSeriesString, ResidueString and PoleOrderString
// expands in a differential field, where sqrt(x^2) and x are one element. As functions on principal
// branches they are not: on the reals sqrt(x^2) = |x|, and on C it is x for Re x > 0 and -x for
// Re x < 0 (Corless-Jeffrey 1996, Sec 5.2, p.32). The engine therefore returned -1 + (x + 1) for
// sqrt(x^2) at -1, where the function is 1 - (x + 1), a Taylor series x at 0, where |x| has none,
// and the residue 1 for 1/sqrt(z^2) at 0, which has no Laurent expansion on any punctured disk:
// a function analytic there that equals 1/z on the positive real axis is 1/z throughout, and
// 1/sqrt(z^2) is -1/z on the negative real axis.
//
// An expression is at risk when the branch-safe field builder refuses it as written
// (limitSeriesFallbackIsBranchSafe), or when it contains the square root of an even power, which
// the real-variable rule limitRewriteSqrtOfSquares reads as an absolute value. For such an
// expression the engine's answer is not used:
//
//   - series (a real variable). The power-series engine of series_taylor.go is tried first: it
//     expands a radical from the principal root of its constant term and declines when that term
//     vanishes, so its answer is the principal value near a point where the radicand is not zero.
//     Otherwise, at a real point, each |u| is resolved on the right and on the left of the point
//     (limitResolveAbsSignOnSide) and the two resolved expressions are expanded. A two-sided
//     series exists exactly when the two expansions agree (sqrt(x^4) = x^2 at 0); when they differ
//     the command says so and prints both. Anything else is declined.
//   - laurent_series, residue, pole_order, singularity_type (a complex variable). Declined. The
//     one-sided rule above is a statement about the real axis and says nothing about a punctured
//     disk, and the power-series engine does not check that the constant term of a radicand stays
//     off the cut (sqrt(z^2) at z = i has radicand -1 and is discontinuous there).

// ErrSeriesBranchDeclined reports that no expansion was returned because the expression has a
// radical whose principal value is not the field element the series engine expands.
var ErrSeriesBranchDeclined = errors.New("no expansion on the principal branch")

// seriesBranchHazard reports whether the Laurent engine's field model of parsed may differ from
// its principal value. absForm is the expression with every sqrt of an even power written as an
// absolute value, and hasAbs says that rewrite introduced one.
func seriesBranchHazard(parsed ast.Expr, variable string) (absForm ast.Expr, hasAbs, hazard bool) {
	normalized := limitNormalize(parsed, variable)
	absForm = limitRewriteSqrtOfSquares(normalized, variable)
	hasAbs = !containsAbsLikeCall(parsed) && containsAbsLikeCall(absForm)
	return absForm, hasAbs, hasAbs || !limitSeriesFallbackIsBranchSafe(normalized, variable)
}

// seriesOnPrincipalBranch is the series of an at-risk expression (see above). handled is false
// when the expression is not at risk and the caller continues with the engine.
func seriesOnPrincipalBranch(expr string, parsed ast.Expr, variable, pointExpr string, pointAST ast.Expr, orderExpr string) (out string, handled bool, err error) {
	absForm, hasAbs, hazard := seriesBranchHazard(parsed, variable)
	if !hazard {
		return "", false, nil
	}
	if out, err := seriesPowerEngineString(expr, variable, pointExpr, orderExpr); err == nil {
		return out, true, nil
	}
	decline := func(why string) (string, bool, error) {
		return "", true, fmt.Errorf("series: %w: %s", ErrSeriesBranchDeclined, why)
	}
	if !hasAbs || containsComplexLiteralOrI(pointAST) {
		return decline(fmt.Sprintf("a radical of %s is not single-valued near %s = %s", expr, variable, pointExpr))
	}
	right, _ := limitResolveAbsSignOnSide(absForm, variable, pointAST, 1)
	left, _ := limitResolveAbsSignOnSide(absForm, variable, pointAST, -1)
	if containsAbsLikeCall(right) || containsAbsLikeCall(left) {
		return decline(fmt.Sprintf("the sign of the expression under a square root of %s is not decided near %s = %s", expr, variable, pointExpr))
	}
	if _, _, again := seriesBranchHazard(right, variable); again {
		return decline(fmt.Sprintf("a radical of %s is not single-valued near %s = %s", expr, variable, pointExpr))
	}
	if _, _, again := seriesBranchHazard(left, variable); again {
		return decline(fmt.Sprintf("a radical of %s is not single-valued near %s = %s", expr, variable, pointExpr))
	}
	rightSeries, err := SeriesString(ast.Format(right), variable, pointExpr, orderExpr)
	if err != nil {
		return "", true, err
	}
	leftSeries, err := SeriesString(ast.Format(left), variable, pointExpr, orderExpr)
	if err != nil {
		return "", true, err
	}
	if rightSeries == leftSeries {
		return rightSeries, true, nil
	}
	return decline(fmt.Sprintf("%s has no two-sided series at %s = %s: it is %s on the right and %s on the left",
		expr, variable, pointExpr, rightSeries, leftSeries))
}

// laurentBranchDecline is the error for an at-risk expression in the Laurent commands, and nil
// for an expression the engine may expand.
func laurentBranchDecline(expr string, parsed ast.Expr, variable string, pointAST ast.Expr) error {
	if _, _, hazard := seriesBranchHazard(parsed, variable); !hazard {
		return nil
	}
	return fmt.Errorf("%w: a radical of %s is not single-valued on a punctured disk about %s = %s, so its Laurent data there is not certified",
		ErrSeriesBranchDeclined, expr, variable, ast.Format(pointAST))
}
