package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// This file implements the plan-R1.2 genus-0 certificate
// (implementation_plan_research_grade_certificates_knapsack_cyclotomic.md): integrands whose
// fractional powers are all powers of ONE shifted linear base (x - a) live on a RATIONAL
// curve (y^D = (x-a)^k has genus 0), and the exact substitution u = (x-a)^(1/q),
// x = u^q + a, dx = q*u^(q-1) du reduces them to a rational integral — a complete decision
// procedure, exactly like the lcm-radical route for the bare variable. The A3 Kummer piece
// (1/(x^2+x+2))*((1+x)^2)^(1/3) is the motivating corpus case.

// maxShiftedLinearPowerRoot caps the substitution order (cost bound only; rational
// integration is complete).
const maxShiftedLinearPowerRoot = 12

// polyMVIsShiftedLinearPower reports whether p = (x - a)^k exactly (monic, k >= 1) for some
// rational a, returning the shift. k = deg p; the candidate root is recovered from the
// subleading coefficient and verified by exact reconstruction, so the test never
// false-positives.
func polyMVIsShiftedLinearPower(p *PolyMV, variable string) (*big.Rat, int, bool) {
	if p == nil || p.IsZero() || variable == "" {
		return nil, 0, false
	}
	pof := convertPolyMVToPolyOverField(p, variable)
	if pof == nil {
		return nil, 0, false
	}
	k := pof.Degree()
	if k < 1 {
		return nil, 0, false
	}
	lc := pof.LeadingCoeff()
	if lc == nil || !lc.IsOne() {
		return nil, 0, false
	}
	// p = (x-a)^k  =>  coeff of x^(k-1) is -k*a.
	var sub *RationalFunc
	for t := pof.Head; t != nil; t = t.Next {
		if t.Exp == k-1 {
			sub = t.Coeff
		}
	}
	if k == 1 {
		// linear monic: x + c => a = -c.
		a := big.NewRat(0, 1)
		if pof.Const != nil && pof.Const.Num != nil && pof.Const.Num.IsConstant() && pof.Const.Num.Const != nil {
			if pof.Const.Den == nil || !pof.Const.Den.IsOne() {
				return nil, 0, false
			}
			a = new(big.Rat).Neg(pof.Const.Num.Const)
		} else if pof.Const != nil && !pof.Const.IsZero() {
			return nil, 0, false
		}
		return a, 1, true
	}
	aRat := big.NewRat(0, 1)
	if sub != nil && !sub.IsZero() {
		if sub.Den == nil || !sub.Den.IsOne() || sub.Num == nil || !sub.Num.IsConstant() || sub.Num.Const == nil {
			return nil, 0, false
		}
		aRat = new(big.Rat).Quo(sub.Num.Const, big.NewRat(-int64(k), 1))
	}
	// Verify exactly: p == (x - a)^k.
	x := NewPolyVar(variable)
	shift := x.Sub(NewPolyConst(aRat))
	if polyMVPow(shift, k).Sub(p).IsZero() {
		return aRat, k, true
	}
	return nil, 0, false
}

// shiftedLinearPowerExponent recognizes e as a pure fractional power of a shifted linear
// base: ((x-a)^j)^(c/d), sqrt((x-a)^j), nested combinations — returning the shift a and the
// total exponent (as a rational p/q in lowest terms with respect to the base (x-a)).
func shiftedLinearPowerExponent(e ast.Expr, variable string) (shift *big.Rat, exp *big.Rat, ok bool) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryPow {
			r, isLit := astLiteralRationalShifted(n.Right)
			if !isLit {
				return nil, nil, false
			}
			a, baseExp, okBase := shiftedLinearPowerExponent(n.Left, variable)
			if !okBase {
				// The base may be a raw polynomial that is a shifted power, e.g.
				// (x^2+2x+1)^(1/3).
				aRat, k, okPoly := shiftedBaseFromASTPolynomial(n.Left, variable)
				if !okPoly {
					return nil, nil, false
				}
				return aRat, new(big.Rat).Mul(big.NewRat(int64(k), 1), r), true
			}
			return a, new(big.Rat).Mul(baseExp, r), true
		}
	case *ast.CallExpr:
		if n != nil && n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
			a, baseExp, okBase := shiftedLinearPowerExponent(n.Args[0], variable)
			if !okBase {
				aRat, k, okPoly := shiftedBaseFromASTPolynomial(n.Args[0], variable)
				if !okPoly {
					return nil, nil, false
				}
				return aRat, new(big.Rat).Quo(big.NewRat(int64(k), 1), big.NewRat(2, 1)), true
			}
			return a, new(big.Rat).Quo(baseExp, big.NewRat(2, 1)), true
		}
	default:
		if aRat, k, okPoly := shiftedBaseFromASTPolynomial(e, variable); okPoly {
			return aRat, big.NewRat(int64(k), 1), true
		}
	}
	return nil, nil, false
}

// shiftedBaseFromASTPolynomial converts e to a polynomial and tests (x-a)^k with a != 0
// (the bare-variable case belongs to the lcm-radical route).
func shiftedBaseFromASTPolynomial(e ast.Expr, variable string) (*big.Rat, int, bool) {
	if e == nil || !containsVariable(e, variable) {
		return nil, 0, false
	}
	builder := NewFieldBuilder(variable)
	num, den, err := builder.BuildFraction(e)
	if err != nil || num == nil || den == nil || !den.IsOne() {
		return nil, 0, false
	}
	numMV, okConv := num.ToPolyMVOK()
	if !okConv || numMV == nil {
		return nil, 0, false
	}
	a, k, ok := polyMVIsShiftedLinearPower(numMV, variable)
	if !ok || a == nil || a.Sign() == 0 {
		return nil, 0, false
	}
	return a, k, ok
}

func astLiteralRationalShifted(e ast.Expr) (*big.Rat, bool) {
	return astLiteralRationalForShift(e)
}

func astLiteralRationalForShift(e ast.Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil {
			return new(big.Rat).Set(n.Value), true
		}
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			if v, ok := astLiteralRationalForShift(n.Expr); ok {
				return new(big.Rat).Neg(v), true
			}
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryDiv {
			a, okA := astLiteralRationalForShift(n.Left)
			b, okB := astLiteralRationalForShift(n.Right)
			if okA && okB && b.Sign() != 0 {
				return new(big.Rat).Quo(a, b), true
			}
		}
	}
	return nil, false
}

// collectShiftedLinearPowers walks the expression; every FRACTIONAL power of the variable
// must be a pure power of one shared shifted base (x - a). Returns the shift and the lcm q
// of the exponent denominators. Integer-exponent polynomial occurrences of x are fine (they
// rewrite to polynomials in u). Transcendental calls containing x, fractional powers of
// other bases, and mixed shifts disqualify.
func collectShiftedLinearPowers(expr ast.Expr, variable string) (shift *big.Rat, q int, found bool, ok bool) {
	q = 1
	var walk func(e ast.Expr) bool
	walk = func(e ast.Expr) bool {
		switch n := e.(type) {
		case nil, *ast.NumberLiteral:
			return true
		case *ast.Symbol:
			return true
		case *ast.UnaryExpr:
			return walk(n.Expr)
		case *ast.BinaryExpr:
			if n == nil {
				return false
			}
			if n.Op == ast.BinaryPow {
				if containsVariable(n.Right, variable) {
					return false
				}
				r, isLit := astLiteralRationalForShift(n.Right)
				if isLit && r.IsInt() {
					return walk(n.Left) // integer power: polynomial-preserving
				}
				if a, exp, okP := shiftedLinearPowerExponent(n, variable); okP {
					if shift == nil {
						shift = a
					} else if shift.Cmp(a) != 0 {
						return false // mixed shifts: not a single rational curve
					}
					den := int(exp.Denom().Int64())
					if !exp.Denom().IsInt64() || den <= 0 {
						return false
					}
					if den > 1 {
						found = true
					}
					q = lcmInt(q, den)
					return true
				}
				if !containsVariable(n.Left, variable) {
					return true
				}
				return false
			}
			return walk(n.Left) && walk(n.Right)
		case *ast.CallExpr:
			if n == nil || n.Callee == nil {
				return false
			}
			if strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				if a, exp, okP := shiftedLinearPowerExponent(n, variable); okP {
					if shift == nil {
						shift = a
					} else if shift.Cmp(a) != 0 {
						return false
					}
					den := int(exp.Denom().Int64())
					if !exp.Denom().IsInt64() || den <= 0 {
						return false
					}
					if den > 1 {
						found = true
					}
					q = lcmInt(q, den)
					return true
				}
				return false
			}
			for _, arg := range n.Args {
				if containsVariable(arg, variable) {
					return false
				}
			}
			return true
		default:
			return !containsVariable(e, variable)
		}
	}
	okWalk := walk(expr)
	return shift, q, found, okWalk
}

// rewriteShiftedLinearPowers rewrites the expression under u = (x-a)^(1/q): every detected
// fractional power becomes the integer power u^(exp*q), and every remaining bare-variable
// occurrence becomes (u^q + a).
func rewriteShiftedLinearPowers(expr ast.Expr, variable, uVar string, shift *big.Rat, q int) (ast.Expr, bool) {
	xReplacement := &ast.BinaryExpr{
		Op:    ast.BinaryAdd,
		Left:  &ast.BinaryExpr{Op: ast.BinaryPow, Left: &ast.Symbol{Name: uVar}, Right: ast.NewNumberLiteral(big.NewRat(int64(q), 1))},
		Right: ast.NewNumberLiteral(shift),
	}
	powerOfU := func(exp *big.Rat) (ast.Expr, bool) {
		total := new(big.Rat).Mul(exp, big.NewRat(int64(q), 1))
		if !total.IsInt() {
			return nil, false
		}
		k := total.Num().Int64()
		switch {
		case k == 0:
			return ast.NewNumberLiteral(big.NewRat(1, 1)), true
		case k == 1:
			return &ast.Symbol{Name: uVar}, true
		default:
			return &ast.BinaryExpr{Op: ast.BinaryPow, Left: &ast.Symbol{Name: uVar}, Right: ast.NewNumberLiteral(big.NewRat(k, 1))}, true
		}
	}
	var rec func(e ast.Expr) (ast.Expr, bool)
	rec = func(e ast.Expr) (ast.Expr, bool) {
		if a, exp, okP := shiftedLinearPowerExponent(e, variable); okP && a.Cmp(shift) == 0 {
			return powerOfU(exp)
		}
		switch n := e.(type) {
		case nil:
			return nil, false
		case *ast.NumberLiteral:
			return n, true
		case *ast.Symbol:
			if n.Name == variable {
				return xReplacement, true
			}
			return n, true
		case *ast.UnaryExpr:
			inner, ok := rec(n.Expr)
			if !ok {
				return nil, false
			}
			return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
		case *ast.BinaryExpr:
			left, okL := rec(n.Left)
			right, okR := rec(n.Right)
			if !okL || !okR {
				return nil, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				ra, ok := rec(arg)
				if !ok {
					return nil, false
				}
				args[i] = ra
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}, true
		default:
			if containsVariable(e, variable) {
				return nil, false
			}
			return e, true
		}
	}
	return rec(expr)
}

// tryIntegrateShiftedLinearPowerRadical integrates R(x, ((x-a)^k)^(c/d)) by the exact
// rational substitution u = (x-a)^(1/q) (q = lcm of the exponent denominators):
//
//	∫ R dx = q ∫ R(u^q + a, u^(k*c*q/d)) · u^(q-1) du,
//
// a rational integral. Acceptance is two-tier, mirroring the lcm-radical route: a compact
// root-sum result is accepted only with the exact rational core's certificate
// (rational-base-case); explicit results must pass the branch-safe numeric finite
// difference.
func tryIntegrateShiftedLinearPowerRadical(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	shift, q, found, ok := collectShiftedLinearPowers(expr, variable)
	if !ok || !found || shift == nil || shift.Sign() == 0 || q < 2 || q > maxShiftedLinearPowerRoot {
		return "", false
	}
	const uVar = "__w"
	rewritten, ok := rewriteShiftedLinearPowers(expr, variable, uVar, shift, q)
	if !ok {
		return "", false
	}
	body := strings.TrimSpace(formatExpr(rewritten))
	if body == "" {
		return "", false
	}
	// Scope: this route earns its keep on DENOMINATOR-bearing integrands (rational log
	// parts on the genus-0 curve). Pure polynomial combinations of x and the radical are
	// already integrated by the existing binomial routes with canonical display shapes
	// (e.g. t*(1+t)^(1/4)); claiming them here would only change the output form.
	uBuilder := NewFieldBuilder(uVar)
	if uNum, uDen, err := uBuilder.BuildFraction(rewritten); err != nil || uNum == nil || uDen == nil {
		return "", false
	} else if uDen.Degree() <= 0 {
		return "", false
	}
	integrandU := fmt.Sprintf("(%s)*%d*%s^%d", body, q, uVar, q-1)
	outU, err := IntegrateExpr(integrandU, uVar, nil)
	if err != nil || outU == nil {
		return "", false
	}
	primitiveU := outU.Formatted
	if strings.TrimSpace(primitiveU) == "" || strings.Contains(primitiveU, "Non-elementary integral") {
		return "", false
	}
	rationalCoreCertified := outU.Certificate != nil && outU.Certificate.Method == "rational-base-case"

	// Back-substitute u -> ((x - a)^(1/q)), FULLY parenthesized: an unparenthesized
	// replacement inside u^k would re-parse as (x-a)^(1/q)^k with the wrong associativity
	// (caught by the numeric check below during development — it produced (1/2)(x-2)^2
	// instead of (3/2)(x-2)^(2/3)).
	substitution := fmt.Sprintf("((%s - (%s))^(1/%d))", variable, shift.RatString(), q)
	if shift.Sign() < 0 {
		neg := new(big.Rat).Neg(shift)
		substitution = fmt.Sprintf("((%s + %s)^(1/%d))", variable, neg.RatString(), q)
	}
	// Token-safe verbatim replacement ONLY: SubstituteString mangles fractional-power
	// exponent arithmetic during its internal simplification (measured:
	// (3/2)*((x-2)^(1/3))^2 came back as (1/2)*(x-2)^2 — caught by the symbolic
	// verification below). The aux variable is unique, so plain replacement is exact.
	primitiveX := strings.ReplaceAll(primitiveU, uVar, substitution)
	if strings.TrimSpace(primitiveX) == "" {
		return "", false
	}
	primitiveX = normalizeKeptPatternResult(primitiveX)
	// Acceptance: compact root-sum results — which no verifier can read — are accepted only
	// with the exact rational core's certificate on the u-side primitive (exact substitution
	// + complete rational integration + token-safe back-substitution). EXPLICIT results must
	// ALWAYS pass the branch-safe numeric finite difference: the string back-substitution is
	// a real seam (see the parenthesization note above), so the certificate alone must not
	// vouch for a readable display form it can check.
	if strings.Contains(primitiveX, "Σ") {
		if !rationalCoreCertified {
			return "", false
		}
		return primitiveX, true
	}
	// Symbolic differentiation first (no branch-domain issues; these results are small) —
	// EXCEPT in the 0965 regime (inverse-trig/log over a degree->=3 radical), where building
	// the verification field blows up super-polynomially (measured: arctan over cbrt hung in
	// CheckPrimitiveDependency); there the branch-safe numeric check below is the only
	// affordable gate. Then the numeric finite difference; decline if neither confirms.
	if len(primitiveX) <= 2000 {
		if resAST, errs := parser.Parse(primitiveX); len(errs) == 0 && resAST != nil &&
			!resultHasTranscendentalOverHighDegreeRadical(resAST, variable) {
			if ver := VerifyByDifferentiation(formatExpr(expr), primitiveX, variable); ver.AcceptsUnskipped() {
				return primitiveX, true
			}
		}
	}
	if !separableRadicalNumericallyVerifies(primitiveX, expr, variable) {
		return "", false
	}
	return primitiveX, true
}
