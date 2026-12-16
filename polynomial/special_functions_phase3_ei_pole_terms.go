package polynomial

// The antiderivative of exp(lambda*x) times a certified affine partial-fraction decomposition
// (special_functions_phase3_ei_partial_fraction.go): the polynomial part by parts, and one Ei term for each pole
// whose Ei coefficient does not vanish (special_term_coefficients.go, Ferratica-h3ae8). With no Ei term left
// the answer is elementary.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// formatHyperexpAffinePartialFractionIntegral writes the antiderivative of the certified decomposition, with one Ei term
// for each pole whose Ei coefficient does not vanish. When every coefficient vanishes the answer is elementary.
func formatHyperexpAffinePartialFractionIntegral(data *hyperexpAffinePartialFractionData, rateExpr, carrierExpr ast.Expr, variable string) (string, bool) {
	if data == nil || !data.certified || data.pf == nil || len(data.pf.Terms) != len(data.factors) {
		return "", false
	}
	terms, rational := hyperexpPolynomialPartTerms(data, rateExpr, carrierExpr, variable)
	eiTerms := 0
	for i, pfTerm := range data.pf.Terms {
		pole, ok := hyperexpAffinePoleTerms(data, data.factors[i], pfTerm.Numerators, rateExpr, carrierExpr, variable)
		if !ok {
			return "", false
		}
		terms = append(append(terms, pole.ei...), pole.elementary...)
		rational = append(rational, pole.rational...)
		eiTerms += len(pole.ei)
	}
	if len(terms) == 0 {
		return "", false
	}
	outAST := rewriteNeutralElements(joinAdditiveExprs(terms))
	if eiTerms == 0 {
		// The answer is t*R for one rational function R: write it so.
		if r, ok := newEgCtx(variable, joinAdditiveExprs(rational)).simp(joinAdditiveExprs(rational)); ok {
			outAST = rewriteNeutralElements(ast.NewMul(r, cloneExprAST(carrierExpr)))
		}
	}
	out := strings.TrimSpace(formatExpr(outAST))
	if out == "" {
		return "", false
	}
	if data.builder != nil {
		if substituted := strings.TrimSpace(data.builder.FormatWithSubstitution(out)); substituted != "" {
			out = substituted
		}
	}
	return normalizeKeptPatternResult(out), true
}

// builderTookASymbolName reports that fb gave one of its constants the name of a symbol of e.
func builderTookASymbolName(fb *FieldBuilder, e ast.Expr) bool {
	if fb == nil {
		return false
	}
	names := map[string]bool{}
	collectSymbolNames(e, names)
	for name := range names {
		if _, taken := fb.VarToExpr[name]; taken {
			return true
		}
	}
	return false
}

// hyperexpPolynomialPartTerms is int t*A dx = t*sum_j (-1)^j*A^(j)/lambda^(j+1) for the polynomial part A. rational
// holds the same terms without the factor t.
func hyperexpPolynomialPartTerms(data *hyperexpAffinePartialFractionData, rateExpr, carrierExpr ast.Expr, variable string) (terms, rational []ast.Expr) {
	if data.pf.PolynomialPart == nil {
		return terms, rational
	}
	for degree := 0; degree <= data.pf.PolynomialPart.Degree(); degree++ {
		coeff := multiLinearPowerReduceCoefficient(coeffAtPolyOverField(data.pf.PolynomialPart, degree), data.atoms)
		coeffAST, ok := rationalFuncDisplayAST(coeff)
		if !ok || coeff == nil || coeff.IsZero() {
			continue
		}
		falling := big.NewInt(1)
		for j := 0; j <= degree; j++ {
			if j > 0 {
				falling.Mul(falling, big.NewInt(int64(degree-j+1)))
			}
			piece := func(carrier ast.Expr) ast.Expr {
				numerator := ast.NewMul(cloneExprAST(coeffAST), carrier)
				if falling.Cmp(big.NewInt(1)) != 0 {
					numerator = ast.NewMul(ast.NewNumberLiteral(new(big.Rat).SetInt(falling)), numerator)
				}
				if xPower := degree - j; xPower > 0 {
					numerator = ast.NewMul(numerator, positiveIntegerPowerAST(ast.NewVariable(variable), xPower))
				}
				out := ast.Expr(ast.NewDiv(numerator, positiveIntegerPowerAST(rateExpr, j+1)))
				if j%2 == 1 {
					out = negateExprAST(out)
				}
				return out
			}
			terms = append(terms, piece(cloneExprAST(carrierExpr)))
			rational = append(rational, piece(ast.NewNumberLiteral(big.NewRat(1, 1))))
		}
	}
	return terms, rational
}

// hyperexpPoleTerms are the terms of one pole: its Ei term, none when the coefficient vanishes, and the terms t*E/W^k.
// rational holds the terms E/W^k.
type hyperexpPoleTerms struct {
	ei, elementary, rational []ast.Expr
}

// hyperexpAffinePoleTerms integrates t*sum_m c_m/W^m, W = alpha + beta*x, by the recurrence of
// tryIntegrateHyperexpRationalLinearPoleEi solved for the powers of W:
//
//	int t/W^m dx = lambda^(m-1)/((m-1)!*beta^(m-1))*K_1(W)
//	               - sum_{0<k<m} (k-1)!*lambda^(m-1-k)/((m-1)!*beta^(m-k)) * t/W^k.
//
// K_1 is the same function for every order m, so its coefficients are added.
func hyperexpAffinePoleTerms(data *hyperexpAffinePartialFractionData, factor multiLinearPowerFactor, numerators []*PolyOverField, rateExpr, carrierExpr ast.Expr, variable string) (hyperexpPoleTerms, bool) {
	var out hyperexpPoleTerms
	alphaAST, okA := rationalFuncDisplayAST(factor.alpha)
	betaAST, okB := rationalFuncDisplayAST(factor.beta)
	if !okA || !okB || factor.beta == nil || factor.beta.IsZero() || len(numerators) != factor.n {
		return out, false
	}
	var eiCoeffs []ast.Expr
	for order, numeratorPoly := range numerators {
		poleOrder := order + 1
		if numeratorPoly == nil || numeratorPoly.IsZero() {
			continue
		}
		if numeratorPoly.Degree() > 0 {
			return out, false
		}
		coeff := multiLinearPowerReduceCoefficient(coeffAtPolyOverField(numeratorPoly, 0), data.atoms)
		if coeff == nil || coeff.IsZero() {
			continue
		}

		eiScale := coeff.Div(powRationalFunc(factor.beta, poleOrder)).Div(factorialRationalFunc(poleOrder - 1)).Simplify()
		eiScaleAST, ok := data.coefficientAST(multiLinearPowerReduceCoefficient(eiScale, data.atoms))
		if !ok {
			return out, false
		}
		eiCoeffs = append(eiCoeffs, ast.NewMul(eiScaleAST, positiveIntegerPowerAST(rateExpr, poleOrder-1)))

		for k := 1; k < poleOrder; k++ {
			corrScale := coeff.Mul(factorialRationalFunc(k - 1)).
				Div(factorialRationalFunc(poleOrder - 1)).
				Div(powRationalFunc(factor.beta, poleOrder-k)).Neg().Simplify()
			corrScaleAST, ok := rationalFuncDisplayAST(multiLinearPowerReduceCoefficient(corrScale, data.atoms))
			if !ok {
				return out, false
			}
			corrTerm := func(carrier ast.Expr) ast.Expr {
				corrNumerator := ast.NewMul(cloneExprAST(corrScaleAST), carrier)
				if ratePower := poleOrder - 1 - k; ratePower > 0 {
					corrNumerator = ast.NewMul(corrNumerator, positiveIntegerPowerAST(rateExpr, ratePower))
				}
				return ast.NewDiv(corrNumerator, positiveIntegerPowerAST(factor.baseAST, k))
			}
			out.elementary = append(out.elementary, corrTerm(cloneExprAST(carrierExpr)))
			out.rational = append(out.rational, corrTerm(ast.NewNumberLiteral(big.NewRat(1, 1))))
		}
	}
	if len(eiCoeffs) == 0 {
		return out, true
	}
	eiCoeff, vanishes := sumOfCoefficients(eiCoeffs, variable)
	if vanishes {
		return out, true
	}
	ei := ast.Expr(ast.NewCall("Ei", ast.NewDiv(
		ast.NewMul(cloneExprAST(rateExpr), cloneExprAST(factor.baseAST)),
		cloneExprAST(betaAST),
	)))
	// t(-alpha/beta) is 1 for alpha = 0: matchHyperexpCarrier takes exp(k*x) and base^(k*x) only.
	if !factor.alpha.IsZero() {
		rootAST := negateExprAST(ast.NewDiv(cloneExprAST(alphaAST), cloneExprAST(betaAST)))
		shift := rewriteNeutralElements(substituteSymbolAST(cloneExprAST(carrierExpr), variable, rootAST))
		ei = ast.NewMul(shift, ei)
	}
	out.ei = append(out.ei, ast.NewMul(eiCoeff, ei))
	return out, true
}

// coefficientAST writes a coefficient with the constants of the integrand. The builder names log(2) and pi after itself
// (clog_21, c1), and the carrier's rate does not, so a sum of the two has to be read in one spelling.
func (data *hyperexpAffinePartialFractionData) coefficientAST(value *RationalFunc) (ast.Expr, bool) {
	if value == nil {
		return nil, false
	}
	if data.builder == nil {
		return rationalFuncDisplayAST(value)
	}
	parsed, errs := parser.Parse(data.builder.FormatWithSubstitution(value.String()))
	return parsed, len(errs) == 0 && parsed != nil
}
