package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Endpoint subtraction across a discontinuity of the antiderivative (Ferratica-jv44s).
//
// The Fundamental Theorem of Calculus gives int_a^b f = F(b) - F(a) for an F that is CONTINUOUS on
// [a, b] with F' = f off a finite set. The fallback of definite_integrate.go checked f for
// singularities on the interval and never F. The integrator's verified primitive of
// sqrt((x-1)^2) = |x - 1| is F = sqrt((x-1)^2)/(x-1)*(x^2/2 - x), that is sign(x - 1)*(x^2/2 - x):
// F' = f on both sides of 1, and F jumps from 1/2 to -1/2 there. F(2) - F(0) = 0 for an integral
// that is 1.
//
// With finitely many jumps c_1 < ... < c_k of F inside (a, b), and f continuous on [a, b],
//
//	int_a^b f = F(b-) - F(a+) - sum_j (F(c_j+) - F(c_j-)),
//
// the theorem applied on each [c_j, c_{j+1}] to the continuous extension of F. This file locates
// the points where F can fail to be continuous and evaluates that formula with one-sided limits.
// It is exact or it declines:
//
//   - the candidate points are the zeros of F's divisors, of the bases of its negative powers and
//     of the arguments of sign. Each such expression must be a polynomial in the variable with
//     rational coefficients whose zeros in [a, b] are all rational (rational roots are divided out
//     and the cofactor must be free of zeros there by definitePolynomialMayVanishOnInterval);
//   - a logarithm whose argument may be non-positive on the interval, a tan, cot, sec or csc of
//     the variable, a gamma-family function whose argument may be non-positive, or bounds that are
//     not rational, decline: the zeros of such an expression are not located here;
//   - a function that is constant between its steps (heaviside, floor, ceiling, round, trunc, frac,
//     mod) and a function by cases decline: the integrand is cut at their jumps instead
//     (definiteByCases), and so is a sum term by term;
//   - coth and csch contribute the zeros of their argument (their poles for a real argument);
//   - every one-sided limit must be found by the limit engine and be finite.
//
// The value is then compared with a numerical quadrature of f. That comparison can only reject:
// a disagreement declines, and agreement proves nothing.

// definiteAntiderivativeNeedsJumpAnalysis reports whether F may be discontinuous or undefined
// somewhere on the closed interval between the bounds, by the rules the fallback applies to the
// integrand, and additionally for a call that jumps: sign, which is discontinuous where its argument
// vanishes, and the functions of definiteCallJumps. The integrator treats all of them as constants, so
// that heaviside(x-1/2)*exp(x) is its antiderivative of the same expression: right between the jumps
// only.
func definiteAntiderivativeNeedsJumpAnalysis(primitive ast.Expr, variable string, lowerExpr, upperExpr ast.Expr) bool {
	if definiteFallbackRequiresLimitAnalysis(primitive, variable, lowerExpr, upperExpr) {
		return true
	}
	found := false
	mapExprAST(primitive, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil && (isSignLikeName(call.Callee.Name) || definiteCallJumps(call)) && containsSymbolName(call, variable) {
			found = true
		}
		return n
	})
	return found
}

// definiteCallJumps reports a call that jumps at points which definiteAntiderivativeJumpCandidates does
// not locate: heaviside, floor, ceiling, round, trunc, frac, mod and a function by cases.
func definiteCallJumps(call *ast.CallExpr) bool {
	switch stepFunctionName(call) {
	case "heaviside", "floor", "ceiling", "round", "trunc", "frac", "mod":
		return true
	}
	return ast.IsPiecewiseCall(call)
}

// definiteRationalZerosOnInterval returns the zeros of a polynomial expression in [lower, upper],
// and ok = false when the expression is not a polynomial with rational coefficients or when it
// may have a zero there that is not rational.
func definiteRationalZerosOnInterval(expr ast.Expr, variable string, lower, upper *big.Rat) ([]*big.Rat, bool) {
	poly, ok := definitePolynomialCoeffs(expr, variable)
	if !ok {
		return nil, false
	}
	poly = definitePolyTrim(poly)
	deg := definitePolyDegree(poly)
	if deg <= 0 {
		// A nonzero constant has no zero; a zero divisor is not a jump to correct.
		return nil, deg == 0 && definitePolyCoeff(poly, 0).Sign() != 0
	}
	if deg > 12 {
		return nil, false
	}
	// Integer coefficients c_0..c_deg, by clearing denominators.
	scale := big.NewInt(1)
	for i := 0; i <= deg; i++ {
		d := definitePolyCoeff(poly, i).Denom()
		g := new(big.Int).GCD(nil, nil, scale, d)
		scale.Mul(scale, new(big.Int).Quo(d, g))
	}
	coeffs := make([]*big.Int, deg+1)
	for i := range coeffs {
		c := new(big.Rat).Mul(definitePolyCoeff(poly, i), new(big.Rat).SetInt(scale))
		coeffs[i] = new(big.Int).Set(c.Num())
	}
	var zeros []*big.Rat
	// x = 0 as a root, with multiplicity.
	for len(coeffs) > 1 && coeffs[0].Sign() == 0 {
		coeffs = coeffs[1:]
		if len(zeros) == 0 {
			zeros = append(zeros, new(big.Rat))
		}
	}
	eval := func(cs []*big.Int, x *big.Rat) *big.Rat {
		acc := new(big.Rat)
		for i := len(cs) - 1; i >= 0; i-- {
			acc.Mul(acc, x)
			acc.Add(acc, new(big.Rat).SetInt(cs[i]))
		}
		return acc
	}
	// Rational root theorem: p/q with p | c_0 and q | c_n. Only small divisor sets are searched.
	divisors := func(n *big.Int) ([]int64, bool) {
		a := new(big.Int).Abs(n)
		if !a.IsInt64() || a.Int64() > 1_000_000 {
			return nil, false
		}
		v := a.Int64()
		var out []int64
		for d := int64(1); d*d <= v; d++ {
			if v%d == 0 {
				out = append(out, d)
				if d != v/d {
					out = append(out, v/d)
				}
			}
		}
		return out, true
	}
	cofactor := coeffs
	if len(cofactor) > 1 {
		ps, okP := divisors(cofactor[0])
		qs, okQ := divisors(cofactor[len(cofactor)-1])
		if !okP || !okQ {
			return nil, false
		}
		seen := map[string]bool{}
		for _, p := range ps {
			for _, q := range qs {
				for _, sgn := range []int64{1, -1} {
					cand := big.NewRat(sgn*p, q)
					if seen[cand.RatString()] {
						continue
					}
					seen[cand.RatString()] = true
					hit := false
					for len(cofactor) > 1 && eval(cofactor, cand).Sign() == 0 {
						// Divide by (q*x - p) exactly: synthetic division by (x - cand) over Q,
						// then rescale to integers.
						next := make([]*big.Rat, len(cofactor)-1)
						carry := new(big.Rat)
						for i := len(cofactor) - 1; i >= 1; i-- {
							carry.Mul(carry, cand)
							carry.Add(carry, new(big.Rat).SetInt(cofactor[i]))
							next[i-1] = new(big.Rat).Set(carry)
						}
						den := big.NewInt(1)
						for _, c := range next {
							g := new(big.Int).GCD(nil, nil, den, c.Denom())
							den.Mul(den, new(big.Int).Quo(c.Denom(), g))
						}
						cofactor = make([]*big.Int, len(next))
						for i, c := range next {
							cofactor[i] = new(big.Rat).Mul(c, new(big.Rat).SetInt(den)).Num()
						}
						hit = true
					}
					if hit {
						zeros = append(zeros, cand)
					}
				}
			}
		}
	}
	rest := map[int]*big.Rat{}
	for i, c := range cofactor {
		if c.Sign() != 0 {
			rest[i] = new(big.Rat).SetInt(c)
		}
	}
	if definitePolyDegree(rest) > 0 && definitePolynomialMayVanishOnInterval(rest, lower, upper) {
		return nil, false
	}
	var inside []*big.Rat
	for _, z := range zeros {
		if definiteRatInClosedInterval(z, lower, upper) {
			inside = append(inside, z)
		}
	}
	return inside, true
}

// definiteAntiderivativeJumpCandidates lists the points of [lower, upper] where the primitive may
// be discontinuous, sorted, and ok = false when they cannot all be located (see the file comment).
func definiteAntiderivativeJumpCandidates(primitive ast.Expr, variable string, lower, upper *big.Rat) ([]*big.Rat, bool) {
	ok := true
	seen := map[string]bool{}
	var points []*big.Rat
	addZeros := func(e ast.Expr) {
		if !containsSymbolName(e, variable) {
			return
		}
		zeros, located := definiteRationalZerosOnInterval(e, variable, lower, upper)
		if !located {
			ok = false
			return
		}
		for _, z := range zeros {
			if !seen[z.RatString()] {
				seen[z.RatString()] = true
				points = append(points, z)
			}
		}
	}
	mapExprAST(primitive, func(n ast.Expr) ast.Expr {
		switch node := n.(type) {
		case *ast.BinaryExpr:
			switch node.Op {
			case ast.BinaryDiv:
				addZeros(node.Right)
			case ast.BinaryPow:
				if exp, isRat := asRatDefinite(node.Right); isRat && exp.Sign() < 0 {
					addZeros(node.Left)
				} else if !isRat && containsSymbolName(node.Right, variable) {
					ok = false
				}
			}
		case *ast.CallExpr:
			if node.Callee == nil || len(node.Args) == 0 || !containsSymbolName(node, variable) {
				break
			}
			name := strings.ToLower(strings.TrimSpace(node.Callee.Name))
			switch {
			case definiteCallJumps(node):
				ok = false
			case name == "log" || name == "ln":
				if definiteExprMayBeNonPositiveOnInterval(node.Args[0], variable, lower, upper) {
					ok = false
				}
			case name == "tan" || name == "cot" || name == "sec" || name == "csc":
				ok = false
			case name == "coth" || name == "csch":
				// Poles at the zeros of a real argument.
				addZeros(node.Args[0])
			case definiteCallIsGammaFamily(name):
				if definiteExprMayBeNonPositiveOnInterval(node.Args[len(node.Args)-1], variable, lower, upper) {
					ok = false
				}
			case isSignLikeName(name):
				addZeros(node.Args[0])
			}
		}
		return n
	})
	if !ok {
		return nil, false
	}
	sort.Slice(points, func(i, j int) bool { return points[i].Cmp(points[j]) < 0 })
	return points, true
}

// definiteFiniteLimitText is a finite limit value read from the limit engine's answer.
func definiteFiniteLimitText(primitive, variable string, point *big.Rat, dir string) (string, bool) {
	out, err := LimitString(primitive, variable, "("+point.RatString()+")", dir)
	if err != nil {
		return "", false
	}
	out = strings.TrimSpace(out)
	switch out {
	case "", limitPositiveInfinity, "+" + limitPositiveInfinity, limitNegativeInfinity, limitDoesNotExist, "undefined":
		return "", false
	}
	parsed, perr := parseStandaloneExpr(out)
	if perr != nil || containsSymbolName(parsed, variable) || strings.Contains(out, "Infinity") {
		return "", false
	}
	return out, true
}

// definiteIntegralByJumpCorrection evaluates int_lower^upper f from a primitive that may be
// discontinuous on the interval (see the file comment). ok = false declines.
func definiteIntegralByJumpCorrection(integrand, primitive, variable string, lowerExpr, upperExpr ast.Expr, tracer Tracer) (string, bool) {
	lower, lowerOK := asRatDefinite(lowerExpr)
	upper, upperOK := asRatDefinite(upperExpr)
	if !lowerOK || !upperOK {
		return "", false
	}
	sign := 1
	a, b := lower, upper
	switch a.Cmp(b) {
	case 0:
		return "0", true
	case 1:
		a, b, sign = upper, lower, -1
	}
	parsedPrimitive, err := parseStandaloneExpr(primitive)
	if err != nil {
		return "", false
	}
	points, ok := definiteAntiderivativeJumpCandidates(parsedPrimitive, variable, a, b)
	if !ok {
		return "", false
	}
	atB, ok := definiteFiniteLimitText(primitive, variable, b, "-")
	if !ok {
		return "", false
	}
	atA, ok := definiteFiniteLimitText(primitive, variable, a, "+")
	if !ok {
		return "", false
	}
	tracer.AddStep("Upper endpoint", fmt.Sprintf("The antiderivative may be discontinuous on the interval, so its left-hand limit at %s = %s is used.", variable, b.RatString()), atB)
	tracer.AddStep("Lower endpoint", fmt.Sprintf("Right-hand limit at %s = %s.", variable, a.RatString()), atA)
	total := "(" + atB + ") - (" + atA + ")"
	for _, c := range points {
		if c.Cmp(a) <= 0 || c.Cmp(b) >= 0 {
			continue
		}
		right, okR := definiteFiniteLimitText(primitive, variable, c, "+")
		left, okL := definiteFiniteLimitText(primitive, variable, c, "-")
		if !okR || !okL {
			return "", false
		}
		tracer.AddStep("Interior point", fmt.Sprintf("One-sided limits of the antiderivative at %s = %s: the jump (right minus left) is subtracted.", variable, c.RatString()), "("+right+") - ("+left+")")
		total += " - ((" + right + ") - (" + left + "))"
	}
	if sign < 0 {
		total = "-(" + total + ")"
	}
	parsedTotal, err := parseStandaloneExpr(total)
	if err != nil {
		return "", false
	}
	// Branch-safe: an odd root of a negative constant is principal, not real (Ferratica-2je1n).
	result := simplifyStandaloneFormattedExprMode(parsedTotal, variable, true)
	if !definiteValueAgreesWithQuadrature(integrand, variable, lower, upper, result) {
		return "", false
	}
	return result, true
}

// definiteValueAgreesWithQuadrature compares an exact value with an adaptive quadrature of the
// integrand. It returns false only on a clear disagreement; when either number is unavailable
// nothing is concluded and it returns true.
func definiteValueAgreesWithQuadrature(integrand, variable string, lower, upper *big.Rat, value string) bool {
	lo, hi, f, err := parseQuadrature1D(integrand, variable, lower.RatString(), upper.RatString())
	if err != nil {
		return true
	}
	flip := 1.0
	if lo > hi {
		lo, hi, flip = hi, lo, -1
	}
	approx, err := adaptiveQuadrature(f, lo, hi, 1e-8, 40)
	if err != nil || math.IsNaN(approx) || math.IsInf(approx, 0) {
		return true
	}
	approx *= flip
	ev, err := NewAnswerEvaluator(value, "")
	if err != nil {
		return true
	}
	ev.EvaluateSteps()
	v := ev.Eval(map[string]complex128{})
	if v.Err != "" {
		return true
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return math.Abs(re-approx) <= 1e-4*(1+math.Abs(approx)) && math.Abs(im) <= 1e-4*(1+math.Abs(approx))
}
