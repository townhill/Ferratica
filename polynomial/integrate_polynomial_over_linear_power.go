package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegratePolynomialOverLinearPower integrates N(x)/(α+β·x)^n where N is a polynomial in x
// (coefficients may contain free parameters), α,β are x-free with β ≠ 0, and n ≥ 1 an integer.
// Substituting x = (w-α)/β turns N into a polynomial M(w) directly (its own coefficients ARE the
// Taylor coefficients c_k of N in powers of w = α+β·x), so every term integrates by the power
// rule, with the single k = n−1 term contributing c_{n−1}·log(w)/β. No partial fractions, no
// multivariate GCD combine: the known cross-variable GCD gap (bead y1od) makes the generic exact
// core swell super-exponentially on exactly this parametric family ((c+d*x)^10/(a+b*x)^10
// exceeded 2h in the exact core's combine step; this route is a handful of exact field
// operations plus one polynomial substitution/build).
func tryIntegratePolynomialOverLinearPower(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	// PARAMETRIC-ONLY GATE: purely numeric rationals stay on the existing numeric routes with
	// their canonical display forms; this handler targets exactly the parametric family that
	// crushes the exact core's partial-fraction combine step.
	if !exprHasFreeParameters(expr, variable) {
		return "", false
	}

	// Path 1 (clean): the denominator is LITERALLY (α+β·x)^n as written (the common RUBI
	// shape). α and β are read directly off the source text via linearRadicandAffineCoeffs, so
	// they are honest polynomials in the parameters (never a division-introduced fraction), and
	// den = w^n exactly with no separate unit factor to reconstruct.
	if numExpr, alphaStr, betaStr, n, ok := detectLiteralNumOverLinearPowerDenominator(expr, variable); ok {
		if out, ok2 := integratePolynomialOverLinearPowerCore(expr, variable, numExpr, alphaStr, betaStr, n, nil); ok2 {
			return out, true
		}
		// Fall through to the general path below rather than declining outright: a literal-shape
		// match that failed to verify might still be reachable via the fully-expanded route.
	}

	// Path 2 (general fallback): the denominator is algebraically a single linear power but not
	// literally spelled that way (e.g. already expanded). α is recovered from den's own top two
	// coefficients via a single exact field division (β fixed to 1 WLOG; den's true β^n is
	// absorbed into the extra unit factor u passed through to the core below).
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
		return "", false
	}
	num := convertPolyMVToPolyOverField(rf.Num, variable)
	den := convertPolyMVToPolyOverField(rf.Den, variable)
	if num == nil || den == nil || den.IsZero() || den.Degree() < 1 || num.IsZero() {
		return "", false
	}
	if num.Degree() > 64 {
		return "", false
	}
	if _, ok := solePlainLinearSquarefreeFactor(den); !ok {
		return "", false
	}
	n := den.Degree()
	cn := den.LeadingCoeff()
	if cn == nil || cn.IsZero() {
		return "", false
	}
	var alpha *RationalFunc
	if n == 1 {
		alpha = den.Const
		if alpha == nil {
			alpha = rationalZero
		}
		alpha = alpha.Div(cn).Simplify()
	} else {
		cnm1 := coeffAtPolyOverField(den, n-1)
		alpha = cnm1.Div(NewRationalFuncFromInt(n).Mul(cn)).Simplify()
	}
	if alpha == nil {
		return "", false
	}
	// L = x+α (β fixed to 1); verify den = u·L^n exactly via a single power-and-compare
	// reconstruction (not iterative — safe from the naive-fraction-arithmetic compounding this
	// handler exists to avoid).
	L := NewPolyOverFieldMonomial(variable, rationalOne, 1)
	if !alpha.IsZero() {
		L = L.Add(NewPolyOverFieldConst(alpha))
	}
	lPow := NewPolyOverFieldConst(rationalOne)
	for i := 0; i < n; i++ {
		lPow = lPow.Mul(L)
	}
	uPoly, remPoly, divErr := PolyDivide(den, lPow)
	if divErr != nil || uPoly == nil || remPoly == nil || !remPoly.IsZero() || uPoly.Degree() != 0 {
		return "", false
	}
	u := uPoly.LeadingCoeff()
	if u == nil || u.IsZero() {
		return "", false
	}
	numAST, numErrs := parser.Parse(num.String())
	if len(numErrs) > 0 || numAST == nil {
		return "", false
	}
	out, ok := integratePolynomialOverLinearPowerCore(expr, variable, numAST, alpha.String(), "1", n, u)
	if !ok {
		return "", false
	}
	return out, true
}

// integratePolynomialOverLinearPowerCore performs the substitution x=(w-α)/β on numExpr, reads
// the resulting polynomial's own coefficients as N's Taylor coefficients c_k in powers of
// w=α+β·x, assembles the antiderivative Σ c_k/(uExtra·β)·∫w^(k-n) dw (uExtra folds in any extra
// x-free unit factor the caller's denominator carried beyond β^n; pass nil for uExtra=1), and
// verifies the result by differentiation before returning it.
func integratePolynomialOverLinearPowerCore(origExpr ast.Expr, variable string, numExpr ast.Expr, alphaStr, betaStr string, n int, uExtra *RationalFunc) (string, bool) {
	if numExpr == nil || variable == "" || n < 1 {
		return "", false
	}

	wVar := freshVariableName("wLinPow", origExpr)
	xOfWStr := fmt.Sprintf("(((%s) - (%s))/(%s))", wVar, alphaStr, betaStr)
	xOfWAST, xErrs := parser.Parse(xOfWStr)
	if len(xErrs) > 0 || xOfWAST == nil {
		return "", false
	}
	substitutedNum := substituteSymbolAST(numExpr, variable, xOfWAST)

	wBuilder := NewFieldBuilder(wVar)
	mrf, mErr := wBuilder.BuildNormalized(substitutedNum)
	if mErr != nil || mrf == nil || wBuilder.Field == nil || len(wBuilder.Field.Extensions) != 0 {
		return "", false
	}
	mPoly := convertPolyMVToPolyOverField(mrf.Num, wVar)
	mDenPoly := convertPolyMVToPolyOverField(mrf.Den, wVar)
	if mPoly == nil || mPoly.IsZero() || mDenPoly == nil || mDenPoly.Degree() != 0 {
		return "", false
	}
	mDenConst := mDenPoly.LeadingCoeff()
	if mDenConst == nil || mDenConst.IsZero() {
		return "", false
	}
	if mPoly.Degree() > 128 {
		return "", false
	}

	// β as a RationalFunc (x-free, built from its own clean source text — no GCD involved).
	betaAST, betaErrs := parser.Parse(betaStr)
	if len(betaErrs) > 0 || betaAST == nil {
		return "", false
	}
	betaBuilder := NewFieldBuilder(variable)
	betaRF, betaErr := betaBuilder.BuildNormalized(betaAST)
	if betaErr != nil || betaRF == nil || betaBuilder.Field == nil || len(betaBuilder.Field.Extensions) != 0 || betaRF.IsZero() {
		return "", false
	}

	// expr·dx = [M(w)/mDenConst] / [uExtra·w^n] · dw/β = M(w)/(mDenConst·uExtra·β·w^n) dw.
	uTotal := mDenConst.Mul(betaRF)
	if uExtra != nil && !uExtra.IsZero() {
		uTotal = uTotal.Mul(uExtra)
	}
	uTotal = uTotal.Simplify()
	if uTotal == nil || uTotal.IsZero() {
		return "", false
	}

	// w = α + β·x, tidied via a parse/rewriteNeutralElements/formatExpr pass.
	wStr := fmt.Sprintf("((%s) + (%s)*%s)", alphaStr, betaStr, variable)
	if wAST, wErrs := parser.Parse(wStr); len(wErrs) == 0 && wAST != nil {
		if tidied := strings.TrimSpace(formatExpr(rewriteNeutralElements(wAST))); tidied != "" {
			wStr = tidied
		}
	}

	terms := make([]string, 0, mPoly.Degree()+2)
	for k := 0; k <= mPoly.Degree(); k++ {
		ck := coeffAtPolyOverField(mPoly, k)
		if ck == nil || ck.IsZero() {
			continue
		}
		ckOverU := ck.Div(uTotal).Simplify()
		if ckOverU == nil || ckOverU.IsZero() {
			continue
		}
		e := k - n + 1
		if e == 0 {
			// The k = n-1 term contributes c_{n-1}·log(w).
			terms = append(terms, fmt.Sprintf("(%s)*log(%s)", ckOverU.String(), wStr))
			continue
		}
		coeffRF := ckOverU.Div(NewRationalFuncFromInt(e)).Simplify()
		if coeffRF == nil || coeffRF.IsZero() {
			continue
		}
		coeffStr := coeffRF.String()
		var term string
		switch {
		case e == 1:
			term = fmt.Sprintf("(%s)*(%s)", coeffStr, wStr)
		case e == -1:
			// Never emit a fraction raised to a negative power: build the negative-exponent
			// term as a plain division by the positive power instead.
			term = fmt.Sprintf("(%s)/(%s)", coeffStr, wStr)
		case e > 0:
			term = fmt.Sprintf("(%s)*(%s)^%d", coeffStr, wStr, e)
		default:
			term = fmt.Sprintf("(%s)/(%s)^%d", coeffStr, wStr, -e)
		}
		terms = append(terms, term)
	}
	if len(terms) == 0 {
		return "", false
	}

	sumStr := strings.Join(terms, " + ")
	outAST, outErrs := parser.Parse(sumStr)
	if len(outErrs) > 0 || outAST == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(rewriteNeutralElements(outAST)))
	if out == "" {
		return "", false
	}
	// Restore any symbolic constants (e.g. a bare "e" or "pi" parameter name) that BuildNormalized
	// mapped to internal constant variables while building M(w) or β.
	if substituted := strings.TrimSpace(wBuilder.FormatWithSubstitution(out)); substituted != "" {
		out = substituted
	}
	if substituted := strings.TrimSpace(betaBuilder.FormatWithSubstitution(out)); substituted != "" {
		out = substituted
	}

	ver := verifyByDifferentiationGuarded(formatExpr(origExpr), out, variable)
	if !ver.AcceptsUnskipped() {
		return "", false
	}

	return out, true
}

// detectLiteralNumOverLinearPowerDenominator reports whether expr is literally Num/(Base)^n or
// Num/Base (n=1), with Base affine in x (x-free coefficients, β≠0, itself radical-free). Returns
// the numerator sub-AST and (α,β) as their own source-text expressions on success.
func detectLiteralNumOverLinearPowerDenominator(expr ast.Expr, variable string) (numExpr ast.Expr, alphaStr, betaStr string, n int, ok bool) {
	be, isBin := expr.(*ast.BinaryExpr)
	if !isBin || be.Op != ast.BinaryDiv {
		return nil, "", "", 0, false
	}
	baseExpr := be.Right
	n = 1
	if pw, isPow := be.Right.(*ast.BinaryExpr); isPow && pw.Op == ast.BinaryPow {
		nRat, litOK := extractSimpleRationalLiteral(pw.Right)
		if !litOK || nRat == nil || !nRat.IsInt() {
			return nil, "", "", 0, false
		}
		nInt := nRat.Num()
		if nInt.Sign() <= 0 || nInt.Cmp(big.NewInt(64)) > 0 {
			return nil, "", "", 0, false
		}
		n = int(nInt.Int64())
		baseExpr = pw.Left
	}
	alphaStr, betaStr, affineOK := linearRadicandAffineCoeffs(baseExpr, variable)
	if !affineOK {
		return nil, "", "", 0, false
	}
	// The numerator must be a genuine POLYNOMIAL in the variable (parametric coefficients allowed):
	// this handler's Taylor-shift identity ∫N/(α+βx)^n only holds for polynomial N. A numerator
	// carrying a radical or other function of the variable — e.g. x^3*sqrt(c*x^2) — must NOT be
	// accepted here: substituting x=(w-α)/β into sqrt(c*x^2) leaves sqrt(c*x^2)/x = sqrt(c)·sgn(x),
	// which differentiates to 0 symbolically (so verifyByDifferentiationGuarded rubber-stamps a
	// wrong primitive) yet fails branch-safe numeric instantiation. numeratorIsPolynomialInVar
	// builds the numerator over the parameter field and requires an extension-free,
	// constant-denominator (i.e. polynomial) result.
	if !numeratorIsPolynomialInVar(be.Left, variable) {
		return nil, "", "", 0, false
	}
	return be.Left, alphaStr, betaStr, n, true
}

// numeratorIsPolynomialInVar reports whether numExpr is a polynomial in variable over the
// parameter field: BuildNormalized yields an extension-free rational function whose denominator is
// x-free (a constant in variable). Radicals or transcendental functions of the variable introduce
// an algebraic/transcendental extension or an x-dependent denominator and are rejected.
func numeratorIsPolynomialInVar(numExpr ast.Expr, variable string) bool {
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(numExpr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
		return false
	}
	den := convertPolyMVToPolyOverField(rf.Den, variable)
	return den != nil && !den.IsZero() && den.Degree() == 0
}

// solePlainLinearSquarefreeFactor reports whether den's squarefree decomposition contains
// EXACTLY ONE non-constant factor, and that factor is linear (degree 1) in den's variable —
// i.e. den is a constant multiple of a single linear power L^n. The caller still verifies the
// exact power-and-compare reconstruction den = u·L^n before trusting this shape match.
func solePlainLinearSquarefreeFactor(den *PolyOverField) (*PolyOverField, bool) {
	factors, err := Squarefree(den)
	if err != nil || len(factors) == 0 {
		return nil, false
	}
	var linear *PolyOverField
	for _, f := range factors {
		if f == nil || f.IsZero() {
			return nil, false
		}
		if f.Degree() <= 0 {
			continue
		}
		if linear != nil {
			// A second distinct non-constant squarefree factor: den is not a single linear
			// power (e.g. two distinct linear factors, or a higher-degree irreducible factor).
			return nil, false
		}
		if f.Degree() != 1 {
			return nil, false
		}
		linear = f
	}
	if linear == nil {
		return nil, false
	}
	return linear, true
}
