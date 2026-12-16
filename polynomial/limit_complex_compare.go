package polynomial

// Comparing complex one-sided limits (Ferratica-rzjxy, Ferratica-skroc).
//
// The two one-sided limits of a principal function on its cut are complex constants (+i and -i,
// +i*pi and -i*pi, i*sqrt(a^2+1) and -i*sqrt(a^2+1)). combineOneSidedLimits needs to know whether
// they are equal, certifiably different, or undecided. Only EXACT rules and rigorous enclosures
// decide, applied in this order (limitComplexCompareAST):
//
//  1. Gaussian rationals, with the square roots that collapse to one (limitGaussianCollapse):
//     equal or different exactly.
//  2. Phases rho*exp(r*i*pi), rho and r rational (limitPhaseForm): equal iff the moduli agree and
//     r1 - r2 is an even integer, different otherwise; against a Gaussian rational, exact for 2r an
//     integer and different otherwise (Niven's theorem).
//  3. Formal equality in Gaussian rational functions of pi, e and the parameters (limitFormalEqual).
//  4. The real and imaginary parts, split without a branch choice (limitRealImagSplit), with
//     DISJOINT rigorous enclosures (constantsProvablyDiffer, constant_enclosure.go).
//  5. The difference proved nonzero for every real parameter (limitConstantProvablyNonzero).
//
// Anything else is undecided, and the limit declines. A fixed-precision value proves nothing:
// (sqrt(10^200+2*10^100+1) - 10^100 - 1)*10^100 is exactly 0, yet 256-bit arithmetic puts it far
// from 0 (PR #292 review). Nor does the exact complex evaluator (evalStandaloneComplexConstExpr):
// it chooses the branch of a principal square root with realExprSign, an 80-digit evaluation, so
// sqrt(-1+i*(sqrt(1+q)-1-q/10)) and sqrt(-1+i*(q/(sqrt(1+q)+1)-q/10)), exactly equal for
// q = 10^-200, come out different. It is not used here.

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

type limitComplexCompare int

const (
	limitComplexUndecided limitComplexCompare = iota
	limitComplexEqual
	limitComplexDiffer
)

// limitCompareMaxDepth bounds the recursion of the nonzero proof into the comparison of what is
// left of two terms after their common factors are removed (limitCommonFactorSumNonzero): each
// level has strictly fewer factors, and the bound makes termination independent of that.
const limitCompareMaxDepth = 3

// limitComplexTextsCompare compares two limit results that are complex constants.
func limitComplexTextsCompare(a, b string) limitComplexCompare {
	pa, err := parseStandaloneExpr(strings.TrimSpace(a))
	if err != nil {
		return limitComplexUndecided
	}
	pb, err := parseStandaloneExpr(strings.TrimSpace(b))
	if err != nil {
		return limitComplexUndecided
	}
	return limitComplexCompareAST(pa, pb, 0)
}

// limitComplexCompareAST compares two complex constants by the exact rules above.
func limitComplexCompareAST(pa, pb ast.Expr, depth int) limitComplexCompare {
	ar, ai, gaussA := limitGaussianCollapse(pa)
	br, bi, gaussB := limitGaussianCollapse(pb)
	if gaussA && gaussB {
		if ar.Cmp(br) == 0 && ai.Cmp(bi) == 0 {
			return limitComplexEqual
		}
		return limitComplexDiffer
	}
	rhoA, rA, phaseA := limitPhaseForm(pa)
	rhoB, rB, phaseB := limitPhaseForm(pb)
	switch {
	case phaseA && phaseB:
		return limitPhasesCompare(rhoA, rA, rhoB, rB)
	case phaseA && gaussB:
		return limitPhaseVsGaussian(rhoA, rA, br, bi)
	case phaseB && gaussA:
		return limitPhaseVsGaussian(rhoB, rB, ar, ai)
	}
	if limitFormalEqual(pa, pb) {
		return limitComplexEqual
	}
	if sa, ok := limitRealImagSplit(pa); ok {
		if sb, ok := limitRealImagSplit(pb); ok && limitSplitsProvablyDiffer(sa, sb) {
			return limitComplexDiffer
		}
	}
	if depth < limitCompareMaxDepth && limitConstantNonzero(ast.NewSub(pa, pb), depth) {
		return limitComplexDiffer
	}
	return limitComplexUndecided
}

// limitSidesCertifiedDifferent reports whether the right-hand and left-hand limits the engine
// computed, rightOut and leftOut, are different constants: their difference must be proved nonzero
// for every real parameter. It decides i*sqrt(a^2+1) against -i*sqrt(a^2+1), where the parameter
// keeps the structural comparison from applying. Only the computed limits are compared, never values
// re-read from the one-sided expressions, so nothing rests on their continuity at the point. The
// difference is proved nonzero as written or after the branch-safe builder (limitParseRational,
// through tryEvaluateFiniteLimitDirect: both texts are constants) has collected it, as for
// i*pi + log(-(i^2)) against (-i)*pi + log(-(i^2)), whose difference is 2*i*pi.
func limitSidesCertifiedDifferent(rightOut, leftOut, variable string, point ast.Expr) bool {
	parse := func(text string) (ast.Expr, bool) {
		text = strings.TrimSpace(text)
		switch text {
		case "", limitDoesNotExist, limitPositiveInfinity, limitNegativeInfinity:
			return nil, false
		}
		parsed, err := parseStandaloneExpr(text)
		if err != nil || containsVariable(parsed, variable) {
			return nil, false
		}
		return parsed, true
	}
	right, okR := parse(rightOut)
	left, okL := parse(leftOut)
	if !okR || !okL {
		return false
	}
	diff := ast.NewSub(right, left)
	if limitConstantProvablyNonzero(diff) {
		return true
	}
	text, ok := tryEvaluateFiniteLimitDirect(diff, variable, point)
	if !ok {
		return false
	}
	collected, err := parseStandaloneExpr(text)
	return err == nil && limitConstantProvablyNonzero(collected)
}

// limitConstantProvablyNonzero proves that a constant expression in real parameters is nonzero for
// every real value of them: nonzero literals, i, pi and e, products and quotients of such, powers
// and square roots of them, exp, and anything whose real or imaginary part is a polynomial of
// proved strict sign (limitModelValueNonzero). Nothing else is claimed.
func limitConstantProvablyNonzero(e ast.Expr) bool { return limitConstantNonzero(e, 0) }

// limitConstantNonzero is limitConstantProvablyNonzero at a recursion depth (limitCompareMaxDepth).
func limitConstantNonzero(e ast.Expr, depth int) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n != nil && n.Value != nil && n.Value.Sign() != 0
	case *ast.ComplexLiteral:
		return n != nil && !n.IsZero()
	case *ast.Symbol:
		if n == nil {
			return false
		}
		// pi and e exactly as the builder spells them; E and Pi are parameters and may be 0.
		return isImaginaryUnitSymbolName(n.Name) || n.Name == "pi" || isEulerSymbolName(n.Name)
	case *ast.UnaryExpr:
		return n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) && limitConstantNonzero(n.Expr, depth)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			if limitConstantNonzero(n.Left, depth) && limitConstantNonzero(n.Right, depth) {
				return true
			}
		case ast.BinaryPow:
			if _, ok := evalNumericRationalConstant(n.Right); ok && limitConstantNonzero(n.Left, depth) {
				return true
			}
		case ast.BinaryAdd, ast.BinarySub:
			if limitCommonFactorSumNonzero(n, depth) {
				return true
			}
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt", "cbrt":
			if limitConstantNonzero(n.Args[0], depth) {
				return true
			}
		case "exp":
			return true
		}
	}
	return limitModelValueNonzero(e)
}

// limitFlattenFactors collects the factors of a product, with a unary minus as a factor -1.
func limitFlattenFactors(e ast.Expr, out *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			*out = append(*out, ast.NewNumberLiteral(big.NewRat(-1, 1)))
			limitFlattenFactors(n.Expr, out)
			return
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryMul {
			limitFlattenFactors(n.Left, out)
			limitFlattenFactors(n.Right, out)
			return
		}
	}
	*out = append(*out, e)
}

// limitCommonFactorSumNonzero proves that A*u - A*v (or A*u + A*v) is nonzero: the factors the two
// terms share multiply to a constant proved nonzero, and what is left of the terms, u and v (or u
// and -v), are constants that limitComplexCompareAST certifies different. It is how
// cbrt(a^2+1)*exp(i*pi/3) - cbrt(a^2+1)*exp(-i*pi/3) is shown nonzero for every real a.
func limitCommonFactorSumNonzero(n *ast.BinaryExpr, depth int) bool {
	if depth >= limitCompareMaxDepth {
		return false
	}
	var left, right []ast.Expr
	limitFlattenFactors(n.Left, &left)
	limitFlattenFactors(n.Right, &right)
	used := make([]bool, len(right))
	var common, leftRest []ast.Expr
	for _, lf := range left {
		matched := false
		for j, rf := range right {
			if !used[j] && formatExprKey(lf) == formatExprKey(rf) && !limitIsConstantNumber(lf) {
				used[j], matched = true, true
				common = append(common, lf)
				break
			}
		}
		if !matched {
			leftRest = append(leftRest, lf)
		}
	}
	if len(common) == 0 {
		return false
	}
	var rightRest []ast.Expr
	for j, rf := range right {
		if !used[j] {
			rightRest = append(rightRest, rf)
		}
	}
	for _, c := range common {
		if !limitConstantNonzero(c, depth) {
			return false
		}
	}
	one := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	product := func(factors []ast.Expr) ast.Expr {
		if len(factors) == 0 {
			return one
		}
		return limitMulAll(factors)
	}
	u, v := product(leftRest), product(rightRest)
	if n.Op == ast.BinaryAdd {
		v = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: v}
	}
	return limitComplexCompareAST(u, v, depth+1) == limitComplexDiffer
}

// limitIsConstantNumber reports whether e is a plain numeric literal: shared literal factors such
// as 2 are not matched as "common" (they could be split between the two terms either way).
func limitIsConstantNumber(e ast.Expr) bool {
	_, ok := e.(*ast.NumberLiteral)
	return ok
}
