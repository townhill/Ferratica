package polynomial

import (
	"math"
	"math/big"
	"sort"

	"ferratica/ast"
)

// Answers that are wrong beyond a zero of a radicand with a repeated factor.
//
// R^(1/q) for R = c*Q^q is lambda*Q, and lambda, an element with lambda^q = c, is constant between two neighbouring real
// zeros of Q but not across them (Corless-Jeffrey, The Unwinding Number, Thm 5(c) p.31). The field builder reads such a
// root as Q times one constant: (1/2)*log(x + 7/2) for 1/(x+((x+7)^4)^(1/4)) is right for x > -7 only. Every fixed real
// sample of the other refuters (ihRealAxisPoints, radicalTransportSamples) can lie on the side where that is right, and for
// c+x they lie there for the parameter values they use. guardBranchBlindAnswer knows square roots only.
//
// So the answer is compared with the integrand in every interval between the real zeros of the radicands, and beyond the
// outermost ones. This happens only when some radicand has a repeated factor: no factor can be taken out of another radical.

const (
	// exactRootSeparation: two zeros of polynomials with rational coefficients nearer than this share of their size count as
	// one. They are correct to the last digits of a float64.
	exactRootSeparation = 1e-9
	// maxKinkRadicandDegree bounds the polynomials whose zeros are sought (CLAUDE.md Sec 7, a work cap): the zeros of a larger
	// one are not found, which refutes nothing.
	maxKinkRadicandDegree = 48
)

// refutedBetweenRadicandZeros looks for an interval between the zeros of the radicands of the integrand on which the
// derivative of the answer is not the integrand, at one binding of the parameters. A disagreement counts when 256 bits
// confirm it at two points of one interval. There is no float64 screen: far out, exp(x) is 0 there.
func (s smallDifferenceSearch) refutedBetweenRadicandZeros(binding map[string]complex128, roots []rsBlockRoots) (x, residual float64, wrong bool) {
	budget := preExactBigBudget{samples: -1}
	for _, interval := range radicandKinkIntervals(s.integrand, s.variable, binding) {
		found := 0
		for _, at := range interval {
			if budget.spent() {
				return 0, 0, false
			}
			rel, ok := s.disagreesAt(at, binding, roots, &budget)
			if !ok {
				continue
			}
			if found++; found == 2 {
				return at, rel, true
			}
		}
	}
	return 0, 0, false
}

// disagreesAt compares both sides at the real point x. A difference of any size counts when the roundings and the lifted
// values cannot explain it. One above preExactRefuterBigTol also counts by the rules of refutedOnRealLine, which allow
// lifted values with smaller errors; they know nothing of the errors of a root sum.
func (s smallDifferenceSearch) disagreesAt(x float64, binding map[string]complex128, roots []rsBlockRoots, budget *preExactBigBudget) (float64, bool) {
	sample, ok := s.at(complex(x, 0), binding, roots)
	if !ok {
		return 0, false
	}
	rel, differs := sample.differs()
	budget.kernels.charge(sample, sample.den != nil)
	if differs {
		return rel, true
	}
	if len(s.blocks) > 0 || sample.den == nil || sample.den.Sign() == 0 {
		return 0, false
	}
	if rel, ok = sample.rel(); !ok || rel <= preExactRefuterBigTol {
		return 0, false
	}
	coarse, ok := preExactBigCompareMode(sample.answer, sample.integrand, s.variable, binding, complex(x, 0), true)
	rel, ok = budget.confirms(coarse, ok)
	return rel, ok && coarse.disagreesWithFineNoise()
}

// answerFailsBetweenRadicandZeros is refutedBetweenRadicandZeros for a route that checks its answer at fixed samples.
func answerFailsBetweenRadicandZeros(expr, answer, variable string) bool {
	answerAST, integrand := mustParseOrNil(answer), mustParseOrNil(expr)
	if answerAST == nil || integrand == nil {
		return false
	}
	s := smallDifferenceSearch{answer: rewriteHyperbolicReciprocals(answerAST), integrand: rewriteHyperbolicReciprocals(integrand), variable: variable}
	for _, binding := range radicalTransportBindings(radicalTransportParams(variable, integrand, answerAST)) {
		if _, _, wrong := s.refutedBetweenRadicandZeros(binding, nil); wrong {
			return true
		}
	}
	return false
}

// radicandKinkIntervals returns samples between the real zeros and poles of the radicands of e, interval by interval, when
// one of the radicands has a repeated factor, and nil otherwise.
func radicandKinkIntervals(e ast.Expr, variable string, binding map[string]complex128) [][]float64 {
	var radicands []ast.Expr
	seen := map[string]bool{}
	var collect func(ast.Expr) ast.Expr
	collect = func(n ast.Expr) ast.Expr {
		if radicand, _, _, _, ok := radicalOfVariable(n, variable); ok {
			if key := formatExpr(radicand); !seen[key] {
				seen[key] = true
				radicands = append(radicands, radicand)
			}
		}
		return mapChildren(n, collect)
	}
	collect(e)
	// The zeros are sought after a repeated factor is found: most integrands have none, and the search is the costly part.
	var squarefree []uPoly
	var others []ast.Expr
	repeated := false
	for _, radicand := range radicands {
		leaves, _ := flattenProductChain(radicand)
		for _, leaf := range leaves {
			base := leaf.expr
			if power, ok := base.(*ast.BinaryExpr); ok && power.Op == ast.BinaryPow {
				if k, isRational := evalNumericRationalConstant(power.Right); isRational {
					base = power.Left
					repeated = repeated || containsVariable(base, variable) && new(big.Rat).Abs(k).Cmp(big.NewRat(1, 1)) > 0
				}
			}
			if !containsVariable(base, variable) {
				continue
			}
			if polynomial, ok := polynomialAtBinding(base, variable, binding); ok {
				part, multiple := squarefreePart(polynomial)
				repeated = repeated || multiple
				squarefree = append(squarefree, part)
			} else {
				others = append(others, base)
			}
		}
	}
	if !repeated {
		return nil
	}
	var roots []float64
	separation := exactRootSeparation
	for _, part := range squarefree {
		roots = append(roots, simpleRealRoots(part)...)
	}
	for _, other := range others {
		if found := realRootsUpToDegree(other, variable, binding, maxKinkRadicandDegree); len(found) > 0 {
			roots, separation = append(roots, found...), realRootSeparation // these are approximations
		}
	}
	return samplesBetween(roots, separation)
}

// polynomialAtBinding reads e as a polynomial with rational coefficients, the parameters at the exact values of the numbers in binding.
func polynomialAtBinding(e ast.Expr, variable string, binding map[string]complex128) (uPoly, bool) {
	bound := e
	for name, value := range binding {
		r := new(big.Rat).SetFloat64(real(value))
		if r == nil || imag(value) != 0 {
			return nil, false
		}
		bound = substituteSymbolAST(bound, name, ast.NewNumberLiteral(r))
	}
	p, ok := uPolyFromASTWithGenerator(bound, func(n ast.Expr) bool {
		symbol, ok := n.(*ast.Symbol)
		return ok && symbol != nil && symbol.Name == variable
	}, maxKinkRadicandDegree)
	return p, ok && uDeg(p) >= 1
}

// squarefreePart returns p/gcd(p, p'), and whether p has a repeated factor.
func squarefreePart(p uPoly) (part uPoly, multiple bool) {
	g := uGCD(p, uDeriv(p))
	if uDeg(g) < 1 {
		return p, false
	}
	part, _ = uDivMod(p, g)
	return part, true
}

// simpleRealRoots returns the real zeros of a squarefree polynomial in increasing order. The signs between the zeros of the
// derivative are exact, so that a zero is not lost to rounding.
func simpleRealRoots(p uPoly) []float64 {
	coefficients := make([]float64, len(p))
	for i, c := range p {
		coefficients[i], _ = c.Float64()
	}
	derivative := make([]float64, 0, len(p))
	for i := 1; i < len(p); i++ {
		derivative = append(derivative, float64(i)*coefficients[i])
	}
	bound := rootSizeBound(coefficients)
	if math.IsNaN(bound) || math.IsInf(bound, 0) {
		return nil
	}
	negative := func(x float64) bool { return uEval(p, new(big.Rat).SetFloat64(x)).Sign() < 0 }
	return signChangesBetween(negative, append(realSignChanges(derivative), bound), -bound)
}

// samplesBetween returns three samples of every interval between neighbouring roots, and beyond the outermost ones. Two
// roots nearer than the share separation of their size count as one.
func samplesBetween(roots []float64, separation float64) [][]float64 {
	if len(roots) == 0 {
		return nil
	}
	sort.Float64s(roots)
	first, last := roots[0], roots[len(roots)-1]
	below, above := 1+math.Abs(first), 1+math.Abs(last)
	samples := [][]float64{{first - 0.13*below, first - 0.71*below, first - 2.3*below}}
	for i := 1; i < len(roots); i++ {
		if width := roots[i] - roots[i-1]; width > separation*(1+math.Abs(roots[i])) {
			samples = append(samples, []float64{roots[i-1] + 0.21*width, roots[i-1] + 0.52*width, roots[i-1] + 0.83*width})
		}
	}
	return append(samples, []float64{last + 0.13*above, last + 0.71*above, last + 2.3*above})
}
