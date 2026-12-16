package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// canonicalizeParametricImaginaryEulerLog rewrites additive terms of the shape
//
//	K · log(M²),   K = c/√(neg)  (or c·√(neg)),   neg manifestly negative for
//	                                              positive parameter values,
//
// into the real arctan form. Writing √(neg) = i·s with s = √(−neg) real, the coefficient
// is pure imaginary, K = i·β, and splitting M = A + √(neg)·B (A, B real, exact division in
// Q(params)(x,√Q)[J]/(J²−neg)):
//
//	K·log(M²) = 2iβ·log(A + i·s·B) = 2iβ·log|M| − 2β·arctan(s·B/A) + const.
//
// A real antiderivative exists exactly when the Euler norm |M|² = A² − neg·B² is free of
// the integration variable (the norm identity of the Euler substitution), which makes the
// dropped 2iβ·log|M| term a CONSTANT; the check is enforced symbolically. β = −c/s for the
// denominator spelling (β = c·s for the numerator spelling), so the emitted term is
// (2c/s)·arctan(s·B/A) (resp. (−2c·s)·arctan(s·B/A)).
//
// This is the parametric companion of the concrete biquadratic conjugate-pair fold
// (Ferratica-awce → s8ki): the RUBI/Hearn family emits e.g.
// ∫r/√(−α²+2e·r²−2k·r⁴) dr = (−1)/(4√(−2k))·log((2e−2√(−2k)(√Q−√(−2k)r²))²), which is
// exact in the splitting field but complex-spelled for the k>0 convention; the rewrite
// yields the real (1/(2√(2k)))·arctan(...) form. The caller must verify the final result
// (numerically, positive parameter bindings) before adopting it; on any structural
// mismatch the original term is kept.
func canonicalizeParametricImaginaryEulerLog(out, variable string) (string, bool) {
	parsed, errs := parser.Parse(out)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	terms := splitStandaloneAdditiveTerms(parsed)
	if len(terms) == 0 {
		return "", false
	}
	changed := false
	rendered := make([]string, 0, len(terms))
	for _, term := range terms {
		if newTerm, ok := rewriteImaginaryEulerLogTerm(term, variable); ok {
			rendered = append(rendered, "("+newTerm+")")
			changed = true
			continue
		}
		// Terms carrying a manifestly-negative radical that do NOT match the rewrite
		// stay complex-spelled; canonicalization would then be incomplete, so decline
		// the whole rewrite rather than emit a mixed real/complex sum.
		if exprContainsManifestlyNegativeSqrt(term) {
			return "", false
		}
		rendered = append(rendered, "("+strings.TrimSpace(formatExpr(term))+")")
	}
	if !changed {
		return "", false
	}
	return strings.Join(rendered, " + "), true
}

// rewriteImaginaryEulerLogTerm matches one additive term K·log(M²) with K = c/√(neg) or
// c·√(neg) and returns the real arctan form, or ok=false.
func rewriteImaginaryEulerLogTerm(term ast.Expr, variable string) (string, bool) {
	nums, dens, sign := collectMulFactors(term)
	c := big.NewRat(int64(sign), 1)
	var negExpr ast.Expr // the manifestly negative radicand
	sqrtInNumerator := false
	var logArg ast.Expr

	classify := func(f ast.Expr, inDen bool) bool {
		if r, ok := extractNumericConstant(f); ok {
			if r.Sign() == 0 {
				return false
			}
			if inDen {
				c.Quo(c, r)
			} else {
				c.Mul(c, r)
			}
			return true
		}
		if call, ok := f.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 {
			switch strings.ToLower(call.Callee.Name) {
			case "sqrt":
				if negExpr != nil || !manifestlyNegativeForPositiveParams(call.Args[0]) {
					return false
				}
				negExpr = call.Args[0]
				sqrtInNumerator = !inDen
				return true
			case "log":
				if inDen || logArg != nil {
					return false
				}
				logArg = call.Args[0]
				return true
			}
		}
		return false
	}
	for _, f := range nums {
		if !classify(f, false) {
			return "", false
		}
	}
	for _, f := range dens {
		if !classify(f, true) {
			return "", false
		}
	}
	if negExpr == nil || logArg == nil || c.Sign() == 0 {
		return "", false
	}
	// log argument must be an exact square M².
	pow, okPow := logArg.(*ast.BinaryExpr)
	if !okPow || pow.Op != ast.BinaryPow {
		return "", false
	}
	if e, okE := extractNumericConstant(pow.Right); !okE || e.Cmp(big.NewRat(2, 1)) != 0 {
		return "", false
	}
	M := pow.Left

	// Split M = A + J·B with J = sqrt(negExpr) by exact structural arithmetic in
	// R[J]/(J² − neg): components are carried as expression strings, so no CAS pass is
	// needed and the split cannot fail to cancel.
	negStr := strings.TrimSpace(formatExpr(negExpr))
	aRaw, bRaw, okSplit := eulerPairSplit(M, negStr)
	if !okSplit || strings.TrimSpace(bRaw) == "" || strings.TrimSpace(bRaw) == "0" {
		return "", false
	}

	// Euler norm identity: |M|² = A² − neg·B² must be x-free (it is then a CONSTANT for
	// the whole branch, so dropping the 2iβ·log|M| part only shifts the antiderivative).
	// Expand before simplifying: the CAS pass alone can leave a distributed-in-x product
	// (e.g. 8·(2r²e−α²−2r⁴k)·k) unopened, which would spuriously fail the x-freeness test.
	normRaw := "(" + aRaw + ")^2 - (" + negStr + ")*(" + bRaw + ")^2"
	normStr, nErr := SimplifyString(normRaw, variable)
	if nErr != nil || strings.TrimSpace(normStr) == "" {
		return "", false
	}
	// The CAS pass alone can leave a distributed-in-x product (e.g.
	// 8·(2r²e−α²−2r⁴k)·k) unopened, spuriously failing the x-freeness test below;
	// expand and re-simplify to a canonical additive form first.
	if normParsed, npErrs0 := parser.Parse(normStr); len(npErrs0) == 0 && normParsed != nil {
		if expanded, xerr := expandStandaloneExprAST(normParsed); xerr == nil && expanded != nil {
			if again, aerr := SimplifyString(strings.TrimSpace(formatExpr(expanded)), variable); aerr == nil && strings.TrimSpace(again) != "" {
				normStr = again
			}
		}
	}
	normAST, npErrs := parser.Parse(normStr)
	if len(npErrs) > 0 || normAST == nil || containsVariable(normAST, variable) {
		return "", false
	}

	// Tidy the structurally-built components for display (they carry (0)-laden
	// scaffolding from the pair arithmetic); keep the raw strings when the CAS pass
	// fails. Adoption is gated by the caller's verification either way.
	if aSimp, err := SimplifyString(aRaw, variable); err == nil && strings.TrimSpace(aSimp) != "" {
		aRaw = strings.TrimSpace(aSimp)
	}
	if bSimp, err := SimplifyString(bRaw, variable); err == nil && strings.TrimSpace(bSimp) != "" {
		bRaw = strings.TrimSpace(bSimp)
	}

	// s = sqrt(−neg): render −neg positively (e.g. (−2)·k → 2·k).
	posStr, pErr := SimplifyString("-("+negStr+")", variable)
	if pErr != nil || strings.TrimSpace(posStr) == "" {
		return "", false
	}
	sStr := "sqrt(" + strings.TrimSpace(posStr) + ")"

	// Coefficient of the arctan: −2β with K = i·β.
	//   sqrt in denominator: K = c/(i·s) → β = −c/s → −2β = 2c/s.
	//   sqrt in numerator:   K = c·i·s   → β = c·s   → −2β = −2c·s.
	var coeff string
	if sqrtInNumerator {
		negTwoC := new(big.Rat).Mul(big.NewRat(-2, 1), c)
		coeff = "(" + ratLit(negTwoC) + ")*" + sStr
	} else {
		twoC := new(big.Rat).Mul(big.NewRat(2, 1), c)
		coeff = "(" + ratLit(twoC) + ")/(" + sStr + ")"
	}
	return coeff + "*arctan((" + sStr + "*(" + strings.TrimSpace(bRaw) + "))/(" + strings.TrimSpace(aRaw) + "))", true
}

// eulerPairSplit writes e as A + J·B with J = sqrt(negStr) by exact arithmetic in
// R[J]/(J² − neg), carrying the components as expression strings. Subexpressions that do
// not contain the target radical are pure-real atoms; Mul uses
// (a₁+Jb₁)(a₂+Jb₂) = (a₁a₂ + neg·b₁b₂) + J(a₁b₂ + a₂b₁); Div requires a real denominator;
// Pow supports small positive integer exponents by repeated multiplication.
func eulerPairSplit(e ast.Expr, negStr string) (re, im string, ok bool) {
	var containsTarget func(ast.Expr) bool
	containsTarget = func(n ast.Expr) bool {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && strings.ToLower(v.Callee.Name) == "sqrt" && len(v.Args) == 1 &&
				strings.TrimSpace(formatExpr(v.Args[0])) == negStr {
				return true
			}
			for _, a := range v.Args {
				if containsTarget(a) {
					return true
				}
			}
			return false
		case *ast.UnaryExpr:
			return containsTarget(v.Expr)
		case *ast.BinaryExpr:
			return containsTarget(v.Left) || containsTarget(v.Right)
		default:
			return false
		}
	}
	mulPair := func(a1, b1, a2, b2 string) (string, string) {
		reOut := "(" + a1 + ")*(" + a2 + ") + (" + negStr + ")*(" + b1 + ")*(" + b2 + ")"
		imOut := "(" + a1 + ")*(" + b2 + ") + (" + a2 + ")*(" + b1 + ")"
		return reOut, imOut
	}
	var split func(ast.Expr) (string, string, bool)
	split = func(n ast.Expr) (string, string, bool) {
		if !containsTarget(n) {
			s := strings.TrimSpace(formatExpr(n))
			if s == "" {
				return "", "", false
			}
			return s, "0", true
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			// containsTarget && a call: must be the target radical itself (a target
			// buried under any other function head cannot be split linearly).
			if v.Callee != nil && strings.ToLower(v.Callee.Name) == "sqrt" && len(v.Args) == 1 &&
				strings.TrimSpace(formatExpr(v.Args[0])) == negStr {
				return "0", "1", true
			}
			return "", "", false
		case *ast.UnaryExpr:
			a, b, okU := split(v.Expr)
			if !okU {
				return "", "", false
			}
			if v.Op == ast.UnaryMinus {
				return "-(" + a + ")", "-(" + b + ")", true
			}
			return a, b, true
		case *ast.BinaryExpr:
			switch v.Op {
			case ast.BinaryAdd, ast.BinarySub:
				a1, b1, ok1 := split(v.Left)
				a2, b2, ok2 := split(v.Right)
				if !ok1 || !ok2 {
					return "", "", false
				}
				op := " + "
				if v.Op == ast.BinarySub {
					op = " - "
				}
				return "(" + a1 + ")" + op + "(" + a2 + ")", "(" + b1 + ")" + op + "(" + b2 + ")", true
			case ast.BinaryMul:
				a1, b1, ok1 := split(v.Left)
				a2, b2, ok2 := split(v.Right)
				if !ok1 || !ok2 {
					return "", "", false
				}
				reOut, imOut := mulPair(a1, b1, a2, b2)
				return reOut, imOut, true
			case ast.BinaryDiv:
				if containsTarget(v.Right) {
					return "", "", false // complex denominators are out of scope
				}
				a1, b1, ok1 := split(v.Left)
				den := strings.TrimSpace(formatExpr(v.Right))
				if !ok1 || den == "" {
					return "", "", false
				}
				return "(" + a1 + ")/(" + den + ")", "(" + b1 + ")/(" + den + ")", true
			case ast.BinaryPow:
				exp, okE := extractSimpleRationalLiteral(v.Right)
				if !okE || exp == nil || !exp.IsInt() || exp.Sign() <= 0 || !exp.Num().IsInt64() {
					return "", "", false
				}
				k := exp.Num().Int64()
				if k > 4 {
					return "", "", false
				}
				a, b, okB := split(v.Left)
				if !okB {
					return "", "", false
				}
				accRe, accIm := a, b
				for i := int64(1); i < k; i++ {
					accRe, accIm = mulPair(accRe, accIm, a, b)
				}
				return accRe, accIm, true
			}
			return "", "", false
		default:
			return "", "", false
		}
	}
	return split(e)
}

// manifestlyNegativeForPositiveParams reports whether expr is structurally negative when
// every free symbol takes a positive value: a negative rational times a product of symbols
// and positive rationals (e.g. (−2)·k, −k, −(3·a·b)). Conservative — anything else is not
// manifest.
func manifestlyNegativeForPositiveParams(expr ast.Expr) bool {
	sign := 1
	var walk func(ast.Expr) bool
	walk = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.NumberLiteral:
			if n.Value == nil || n.Value.Sign() == 0 {
				return false
			}
			if n.Value.Sign() < 0 {
				sign = -sign
			}
			return true
		case *ast.Symbol:
			return n.Name != "" // positive by convention
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				sign = -sign
			}
			return walk(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
				return walk(n.Left) && walk(n.Right)
			}
			return false
		default:
			return false
		}
	}
	return walk(expr) && sign < 0
}

// exprContainsManifestlyNegativeSqrt reports whether expr contains sqrt(neg) with a
// manifestly negative radicand — i.e. an imaginary constant under the positive-parameter
// convention.
func exprContainsManifestlyNegativeSqrt(expr ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 &&
				manifestlyNegativeForPositiveParams(n.Args[0]) {
				found = true
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(expr)
	return found
}
