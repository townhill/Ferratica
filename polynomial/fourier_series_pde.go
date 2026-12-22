package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// FourierSeriesString builds the classical 2*pi-periodic Fourier series data
// on [-pi, pi], returning coefficient formulas, exact coefficient values when
// the existing definite-integral layer can certify them, and the truncated
// partial sum through order N.
func FourierSeriesString(expr, variable, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	order, err := parseNonNegativeIntExpr(orderExpr, "series order")
	if err != nil {
		return "", err
	}
	decomp, _ := decomposeFourierSeriesExpr(expr, variable)

	lines := []string{
		"period = 2*pi",
		"interval = [-pi, pi]",
		"series_form = a_0/2 + sum_{k>=1}(a_k*cos(k*" + variable + ") + b_k*sin(k*" + variable + "))",
		"a_k_formula = (1/pi)*int(f(" + variable + ")*cos(k*" + variable + "), " + variable + ", -pi, pi)",
		"b_k_formula = (1/pi)*int(f(" + variable + ")*sin(k*" + variable + "), " + variable + ", -pi, pi)",
	}

	a0Formula := "(1/pi)*defint((" + expr + "), " + variable + ", -pi, pi)"
	a0Value := a0Formula
	if decomp != nil {
		a0Value = ratToFourierText(new(big.Rat).Mul(decomp.constant, big.NewRat(2, 1)))
		if a0Value == "" {
			a0Value = "0"
		}
	}
	lines = append(lines,
		"a_0_formula = "+a0Formula,
		"a_0 = "+a0Value,
	)

	partialSumAST, err := parseStandaloneExpr("(1/2)*(" + a0Value + ")")
	if err != nil {
		return "", err
	}
	for n := 1; n <= order; n++ {
		cosBasis := fmt.Sprintf("cos(%d*%s)", n, variable)
		sinBasis := fmt.Sprintf("sin(%d*%s)", n, variable)

		aFormula := fmt.Sprintf("(1/pi)*defint((%s)*(%s), %s, -pi, pi)", expr, cosBasis, variable)
		aValue := aFormula
		if decomp != nil {
			if coeff, ok := decomp.cos[n]; ok {
				aValue = ratToFourierText(coeff)
			} else {
				aValue = "0"
			}
		}

		bFormula := fmt.Sprintf("(1/pi)*defint((%s)*(%s), %s, -pi, pi)", expr, sinBasis, variable)
		bValue := bFormula
		if decomp != nil {
			if coeff, ok := decomp.sin[n]; ok {
				bValue = ratToFourierText(coeff)
			} else {
				bValue = "0"
			}
		}

		lines = append(lines,
			fmt.Sprintf("a_%d_formula = %s", n, aFormula),
			fmt.Sprintf("a_%d = %s", n, aValue),
			fmt.Sprintf("b_%d_formula = %s", n, bFormula),
			fmt.Sprintf("b_%d = %s", n, bValue),
		)

		if strings.TrimSpace(aValue) != "0" {
			coeffAST, err := parseStandaloneExpr(aValue)
			if err != nil {
				return "", err
			}
			basisAST, err := parseStandaloneExpr(cosBasis)
			if err != nil {
				return "", err
			}
			partialSumAST = ast.NewAdd(partialSumAST, ast.NewMul(coeffAST, basisAST))
		}
		if strings.TrimSpace(bValue) != "0" {
			coeffAST, err := parseStandaloneExpr(bValue)
			if err != nil {
				return "", err
			}
			basisAST, err := parseStandaloneExpr(sinBasis)
			if err != nil {
				return "", err
			}
			partialSumAST = ast.NewAdd(partialSumAST, ast.NewMul(coeffAST, basisAST))
		}
	}

	lines = append(lines, fmt.Sprintf("partial_sum_%d = %s", order, formatTimeDomainOutputAST(partialSumAST, variable)))
	return strings.Join(lines, "\n"), nil
}

// FourierConvolutionString constructs the full-line convolution of two
// functions and, when the existing Fourier tables support both factors, also
// reports the frequency-domain product and any certified inverse transform of
// that product.
//
// The integration variable and the frequency variable are added by the answer, so they are taken
// from what the two functions leave unused: tau, then sigma, then tau1, tau2, ..., and w, then
// w1, w2, .... An integration variable that is given must not occur in either function.
func FourierConvolutionString(leftExpr, rightExpr, timeVar string, optTau ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	if len(optTau) > 1 {
		return "", fmt.Errorf("usage: fourier_conv(f, g, t[, tau])")
	}
	tauGiven := ""
	if len(optTau) == 1 {
		tauGiven = strings.TrimSpace(optTau[0])
		if tauGiven == timeVar {
			return "", fmt.Errorf("integration variable must differ from %s", timeVar)
		}
	}
	used := identifiersIn(leftExpr, rightExpr)
	used[timeVar] = true
	tauVar, err := madeUpSymbol("fourier_conv", "integration variable", tauGiven, used, "tau", "sigma")
	if err != nil {
		return "", err
	}
	freqVar := firstUnusedSymbol(used, "w")

	leftTau, err := fourierSubstituteRaw(leftExpr, timeVar, ast.NewVariable(tauVar))
	if err != nil {
		return "", err
	}
	rightShift, err := fourierSubstituteRaw(rightExpr, timeVar, ast.NewSub(ast.NewVariable(timeVar), ast.NewVariable(tauVar)))
	if err != nil {
		return "", err
	}

	lines := []string{
		"convolution = int((" + leftTau + ")*(" + rightShift + "), " + tauVar + ", -inf, inf)",
		"theorem = fourier(f * g) = fourier(f)*fourier(g)",
	}

	leftFourier, leftErr := FourierString(leftExpr, timeVar, freqVar)
	rightFourier, rightErr := FourierString(rightExpr, timeVar, freqVar)
	if leftErr == nil && rightErr == nil {
		product, err := multiplyStandaloneStrings(leftFourier, rightFourier, freqVar)
		if err != nil {
			return "", err
		}
		lines = append(lines,
			"left_transform = "+leftFourier,
			"right_transform = "+rightFourier,
			"transform_product = "+product,
		)
		if closedForm, ierr := InverseFourierString(product, freqVar, timeVar); ierr == nil {
			lines = append(lines, "closed_form = "+closedForm)
		}
	}

	return strings.Join(lines, "\n"), nil
}

// FourierPDESolveString reports the classical whole-line wave and heat
// solutions obtained by Fourier transform in Dettman §8.6.
//
// The speed or diffusivity a is a constant: an expression in x or t is declined, since the
// formulas do not hold for it. The integration variable is added by the answer, so it is taken
// from what the input leaves unused: xi (wave) or tau (heat), then u, then xi1, xi2, ....
func FourierPDESolveString(kind, aExpr, dataExpr, xVar, tVar string, extras ...string) (string, error) {
	xVar = normalizeStandaloneVariable(xVar, "x")
	tVar = normalizeStandaloneVariable(tVar, "t")
	mode := normalizeBoundaryToken(kind)
	if mode != "wave" && mode != "heat" {
		return "", fmt.Errorf("pde_solve_fourier currently supports kind = wave or heat")
	}
	if mode == "wave" && len(extras) != 1 {
		return "", fmt.Errorf("usage: pde_solve_fourier(wave, a, f(x), x, t, g(x))")
	}
	if mode == "heat" && len(extras) != 0 {
		return "", fmt.Errorf("usage: pde_solve_fourier(heat, a, f(x), x, t)")
	}
	if xVar == tVar {
		return "", fmt.Errorf("pde_solve_fourier requires distinct space and time variables")
	}

	aText := strings.TrimSpace(aExpr)
	aAST, err := parseStandaloneExpr(aText)
	if err != nil {
		return "", fmt.Errorf("pde_solve_fourier: a: %w", err)
	}
	if containsVariable(aAST, xVar) || containsVariable(aAST, tVar) {
		return "", fmt.Errorf("pde_solve_fourier: a must be constant: the whole-line formulas do not hold for a = %s, which depends on %s or %s", aText, xVar, tVar)
	}
	if aAST.IsZero() {
		return "", fmt.Errorf("pde_solve_fourier: a must not be zero")
	}
	// aText stands in the answer inside parentheses, except as the base of a^2.
	aBase := aText
	if !plainFactorText.MatchString(aBase) {
		aBase = "(" + aBase + ")"
	}

	used := identifiersIn(append([]string{aExpr, dataExpr}, extras...)...)
	used[xVar], used[tVar] = true, true

	switch mode {
	case "wave":
		aTimesT := ast.NewMul(aAST, ast.NewVariable(tVar))
		fPlus, err := fourierSubstituteRaw(dataExpr, xVar, ast.NewAdd(ast.NewVariable(xVar), aTimesT))
		if err != nil {
			return "", err
		}
		fMinus, err := fourierSubstituteRaw(dataExpr, xVar, ast.NewSub(ast.NewVariable(xVar), aTimesT))
		if err != nil {
			return "", err
		}
		xiVar := firstUnusedSymbol(used, "xi", "u")
		gXi, err := fourierSubstituteRaw(extras[0], xVar, ast.NewVariable(xiVar))
		if err != nil {
			return "", err
		}
		lower := xVar + " - (" + aText + ")*" + tVar
		upper := xVar + " + (" + aText + ")*" + tVar
		solution := "(1/2)*((" + fPlus + ") + (" + fMinus + ")) + (1/(2*(" + aText + ")))*int(" + gXi + ", " + xiVar + ", " + lower + ", " + upper + ")"
		return strings.Join([]string{
			"problem = whole-line wave equation",
			"equation = u_tt = (" + aBase + "^2)*u_xx",
			"initial_displacement = " + dataExpr,
			"initial_velocity = " + extras[0],
			"solution = " + solution,
		}, "\n"), nil

	default: // heat
		tauVar := firstUnusedSymbol(used, "tau", "u")
		fTau, err := fourierSubstituteRaw(dataExpr, xVar, ast.NewVariable(tauVar))
		if err != nil {
			return "", err
		}
		kernel := "exp(-((" + xVar + " - " + tauVar + ")^2)/(4*(" + aBase + "^2)*" + tVar + "))"
		solution := "(1/(2*(" + aText + ")*sqrt(pi*" + tVar + ")))*int((" + fTau + ")*(" + kernel + "), " + tauVar + ", -inf, inf)"
		return strings.Join([]string{
			"problem = whole-line heat equation",
			"equation = u_t = (" + aBase + "^2)*u_xx",
			"initial_temperature = " + dataExpr,
			"solution = " + solution,
		}, "\n"), nil
	}
}

func fourierSubstituteRaw(exprRaw, variable string, replacement ast.Expr) (string, error) {
	parsed, err := parseStandaloneExpr(exprRaw)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	return ast.Format(substituteSymbolAST(parsed, variable, replacement)), nil
}

type fourierSeriesDecomposition struct {
	constant *big.Rat
	cos      map[int]*big.Rat
	sin      map[int]*big.Rat
}

func decomposeFourierSeriesExpr(exprRaw, variable string) (*fourierSeriesDecomposition, bool) {
	parsed, err := parseStandaloneExpr(exprRaw)
	if err != nil {
		return nil, false
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	out := &fourierSeriesDecomposition{
		constant: new(big.Rat),
		cos:      map[int]*big.Rat{},
		sin:      map[int]*big.Rat{},
	}
	terms := make([]ast.Expr, 0)
	flattenAddTerms(parsed, &terms)
	for _, term := range terms {
		if !decomposeFourierSeriesTerm(term, variable, out) {
			return nil, false
		}
	}
	return out, true
}

func decomposeFourierSeriesTerm(term ast.Expr, variable string, out *fourierSeriesDecomposition) bool {
	if unary, ok := term.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		negOne := &ast.NumberLiteral{Value: big.NewRat(-1, 1)}
		term = ast.NewMul(negOne, unary.Expr)
	}
	factors := flattenMul(term)
	coeff := big.NewRat(1, 1)
	nonconst := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if rat, ok := evalNumericRat(factor); ok && rat != nil {
			coeff = new(big.Rat).Mul(coeff, rat)
			continue
		}
		nonconst = append(nonconst, factor)
	}
	switch len(nonconst) {
	case 0:
		out.constant = new(big.Rat).Add(out.constant, coeff)
		return true
	case 1:
		if kind, freq, ok := matchFourierBasisTerm(nonconst[0], variable); ok {
			target := out.cos
			if kind == "sin" {
				target = out.sin
			}
			if existing, ok := target[freq]; ok {
				target[freq] = new(big.Rat).Add(existing, coeff)
			} else {
				target[freq] = new(big.Rat).Set(coeff)
			}
			return true
		}
	}
	return false
}

func matchFourierBasisTerm(expr ast.Expr, variable string) (string, int, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", 0, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "cos" && name != "sin" {
		return "", 0, false
	}
	freq, ok := matchPositiveIntegerFrequency(call.Args[0], variable)
	if !ok {
		return "", 0, false
	}
	return name, freq, true
}

func matchPositiveIntegerFrequency(expr ast.Expr, variable string) (int, bool) {
	switch n := expr.(type) {
	case *ast.Symbol:
		if n != nil && n.Name == variable {
			return 1, true
		}
	case *ast.BinaryExpr:
		if n == nil || n.Op != ast.BinaryMul {
			return 0, false
		}
		if rat, ok := evalNumericRat(n.Left); ok && rat != nil && rat.IsInt() && rat.Sign() > 0 {
			if sym, ok := n.Right.(*ast.Symbol); ok && sym != nil && sym.Name == variable {
				return int(new(big.Int).Quo(rat.Num(), rat.Denom()).Int64()), true
			}
		}
		if rat, ok := evalNumericRat(n.Right); ok && rat != nil && rat.IsInt() && rat.Sign() > 0 {
			if sym, ok := n.Left.(*ast.Symbol); ok && sym != nil && sym.Name == variable {
				return int(new(big.Int).Quo(rat.Num(), rat.Denom()).Int64()), true
			}
		}
	}
	return 0, false
}

func ratToFourierText(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.Sign() == 0 {
		return "0"
	}
	return r.RatString()
}
