package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

type expLogLaurentASTTerm struct {
	coeff  ast.Expr
	xPower int
	logArg ast.Expr
}

type expLogLaurentIntegralTerm struct {
	coeff  string
	xPower int
	logArg string
	isEi   bool
}

type logLaurentSubstitutionTerm struct {
	coeff    ast.Expr
	xPower   int
	logPower int
}

func tryIntegrateLogLaurentEiSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	terms, ok := collectLogLaurentSubstitutionTerms(expr, variable)
	if !ok || len(terms) == 0 {
		return "", false
	}
	needsEi := false
	for _, term := range terms {
		if term.logPower < 0 && term.xPower < -1 {
			needsEi = true
			break
		}
	}
	if !needsEi {
		return "", false
	}

	// The integral of one rate is a sum over the powers of log(x), and every negative power ends in the same Ei term.
	byRate := map[int][]expLogLaurentIntegralTerm{}
	var rates []int
	for _, term := range terms {
		rate := term.xPower + 1
		if rate >= 0 {
			// Non-negative rates include the logarithmic-integral display family
			// (e.g. 1/log(x)=Ei(log(x))=li(x)), which is intentionally owned by
			// the Li layer.  Rate zero is elementary and owned by the chain-rule
			// log-power paths.
			return "", false
		}
		data, ok := integrateExpMonomial(fmt.Sprintf("%d", rate), formatRateLogArgument(rate, variable), "u", term.logPower)
		if !ok {
			return "", false
		}
		coeff := cleanSymbolicTerm(formatExpr(rewriteNeutralElements(term.coeff)))
		if coeff == "" || coeff == "0" {
			continue
		}
		if _, seen := byRate[rate]; !seen {
			rates = append(rates, rate)
		}
		byRate[rate] = append(byRate[rate], scaleExpLogLaurentIntegralTerms(data, coeff)...)
	}
	var pieces []string
	hasEi := false
	for _, rate := range rates {
		merged, keepsEi := mergeEiTerms(byRate[rate], variable)
		hasEi = hasEi || keepsEi
		pieces = append(pieces, formatLogLaurentSubstitutionIntegralTerms(merged, rate, variable)...)
	}
	// Without an Ei term the integral is elementary. The route declines, and the primitive Risch algorithm of the exact core
	// answers it (unlike the affine-pole Ei route, no input is known where the core stalls on these).
	if len(pieces) == 0 || !hasEi {
		return "", false
	}
	candidate := normalizeKeptPatternResult(strings.Join(pieces, " + "))
	if ver := VerifyByDifferentiation(formatExpr(expr), candidate, variable); !ver.AcceptsUnskipped() {
		return "", false
	}
	return candidate, true
}

func tryIntegrateExpLogLaurentEiRecurrence(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	residual, expArg, ok := splitSingleExpCarrier(expr)
	if !ok || residual == nil || expArg == nil {
		return "", false
	}
	rateExpr, ok := matchHomogeneousLinearCoeff(expArg, variable)
	if !ok || rateExpr == nil {
		return "", false
	}
	rate := cleanSymbolicTerm(formatExpr(rateExpr))
	if rate == "" || rate == "0" {
		return "", false
	}
	terms, ok := collectExpLogLaurentTerms(residual, variable)
	if !ok || len(terms) == 0 {
		return "", false
	}
	hasLog := false
	for _, term := range terms {
		if term.logArg != nil {
			hasLog = true
			break
		}
	}
	if !hasLog {
		return "", false
	}

	expArgStr := cleanSymbolicTerm(formatExpr(expArg))
	var out []expLogLaurentIntegralTerm
	for _, term := range terms {
		coeff := cleanSymbolicTerm(formatExpr(rewriteNeutralElements(term.coeff)))
		if coeff == "" || coeff == "0" {
			continue
		}
		var data []expLogLaurentIntegralTerm
		if term.logArg != nil {
			xPowerInLog, ok := logArgumentVariablePower(term.logArg, variable)
			if !ok || term.xPower < 0 || xPowerInLog == 0 {
				return "", false
			}
			data, ok = integrateExpMonomialTimesLog(rate, expArgStr, variable, term.xPower, cleanSymbolicTerm(formatExpr(term.logArg)), xPowerInLog)
			if !ok {
				return "", false
			}
		} else {
			data, ok = integrateExpMonomial(rate, expArgStr, variable, term.xPower)
			if !ok {
				return "", false
			}
		}
		out = append(out, scaleExpLogLaurentIntegralTerms(data, coeff)...)
	}
	merged, keepsEi := mergeEiTerms(out, variable)
	if !keepsEi && containsEiTerm(out) {
		// The Ei terms cancel: the integral is elementary. The route declines, and the hyperexponential Risch algorithm of
		// the exact core answers it.
		return "", false
	}
	formatted := formatExpLogLaurentIntegralTerms(merged, expArgStr, variable)
	if formatted == "" {
		return "", false
	}
	return normalizeKeptPatternResult(formatted), true
}

func collectLogLaurentSubstitutionTerms(expr ast.Expr, variable string) ([]logLaurentSubstitutionTerm, bool) {
	switch e := expr.(type) {
	case nil:
		return nil, false
	case *ast.NumberLiteral:
		return []logLaurentSubstitutionTerm{{coeff: e}}, true
	case *ast.Symbol:
		if e.Name == variable {
			return []logLaurentSubstitutionTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1)), xPower: 1}}, true
		}
		return []logLaurentSubstitutionTerm{{coeff: e}}, true
	case *ast.UnaryExpr:
		terms, ok := collectLogLaurentSubstitutionTerms(e.Expr, variable)
		if !ok {
			return nil, false
		}
		if e.Op == ast.UnaryMinus {
			for i := range terms {
				terms[i].coeff = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), terms[i].coeff)
			}
		}
		return terms, true
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, ok := collectLogLaurentSubstitutionTerms(e.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := collectLogLaurentSubstitutionTerms(e.Right, variable)
			if !ok {
				return nil, false
			}
			if e.Op == ast.BinarySub {
				for i := range right {
					right[i].coeff = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), right[i].coeff)
				}
			}
			return append(left, right...), true
		case ast.BinaryMul:
			left, ok := collectLogLaurentSubstitutionTerms(e.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := collectLogLaurentSubstitutionTerms(e.Right, variable)
			if !ok {
				return nil, false
			}
			return multiplyLogLaurentSubstitutionTerms(left, right), true
		case ast.BinaryDiv:
			left, ok := collectLogLaurentSubstitutionTerms(e.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := collectLogLaurentSubstitutionTerms(e.Right, variable)
			if !ok || len(right) != 1 {
				return nil, false
			}
			out := make([]logLaurentSubstitutionTerm, 0, len(left))
			for _, lt := range left {
				out = append(out, logLaurentSubstitutionTerm{
					coeff:    ast.NewDiv(lt.coeff, right[0].coeff),
					xPower:   lt.xPower - right[0].xPower,
					logPower: lt.logPower - right[0].logPower,
				})
			}
			return out, true
		case ast.BinaryPow:
			if n, ok := integerLiteralValue(e.Right); ok {
				if sym, ok := e.Left.(*ast.Symbol); ok && sym != nil && sym.Name == variable {
					return []logLaurentSubstitutionTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1)), xPower: n}}, true
				}
				if isLogOfVariable(e.Left, variable) {
					return []logLaurentSubstitutionTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1)), logPower: n}}, true
				}
				if isConstantWrtVar(e.Left, variable) {
					return []logLaurentSubstitutionTerm{{coeff: e}}, true
				}
				base, ok := collectLogLaurentSubstitutionTerms(e.Left, variable)
				if !ok {
					return nil, false
				}
				if n < 0 {
					if len(base) != 1 {
						return nil, false
					}
					term := base[0]
					var coeff ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
					for i := 0; i < -n; i++ {
						coeff = ast.NewDiv(coeff, term.coeff)
					}
					return []logLaurentSubstitutionTerm{{
						coeff:    rewriteNeutralElements(coeff),
						xPower:   term.xPower * n,
						logPower: term.logPower * n,
					}}, true
				}
				if n <= 8 {
					out := []logLaurentSubstitutionTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1))}}
					for i := 0; i < n; i++ {
						out = multiplyLogLaurentSubstitutionTerms(out, base)
					}
					return out, true
				}
			}
			if isConstantWrtVar(e, variable) {
				return []logLaurentSubstitutionTerm{{coeff: e}}, true
			}
			return nil, false
		}
	case *ast.CallExpr:
		if isLogOfVariable(e, variable) {
			return []logLaurentSubstitutionTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1)), logPower: 1}}, true
		}
		if isConstantWrtVar(e, variable) {
			return []logLaurentSubstitutionTerm{{coeff: e}}, true
		}
	}
	return nil, false
}

func multiplyLogLaurentSubstitutionTerms(left, right []logLaurentSubstitutionTerm) []logLaurentSubstitutionTerm {
	out := make([]logLaurentSubstitutionTerm, 0, len(left)*len(right))
	for _, lt := range left {
		for _, rt := range right {
			out = append(out, logLaurentSubstitutionTerm{
				coeff:    ast.NewMul(lt.coeff, rt.coeff),
				xPower:   lt.xPower + rt.xPower,
				logPower: lt.logPower + rt.logPower,
			})
		}
	}
	return out
}

func splitSingleExpCarrier(expr ast.Expr) (ast.Expr, ast.Expr, bool) {
	type signedFactor struct {
		expr ast.Expr
		sign int
	}
	var factors []signedFactor
	var collect func(ast.Expr, int)
	collect = func(e ast.Expr, sign int) {
		if e == nil {
			return
		}
		if b, ok := e.(*ast.BinaryExpr); ok && b != nil {
			switch b.Op {
			case ast.BinaryMul:
				collect(b.Left, sign)
				collect(b.Right, sign)
				return
			case ast.BinaryDiv:
				collect(b.Left, sign)
				collect(b.Right, -sign)
				return
			}
		}
		factors = append(factors, signedFactor{expr: e, sign: sign})
	}
	collect(expr, 1)

	var expArg ast.Expr
	var nums, dens []ast.Expr
	for _, factor := range factors {
		if arg, ok := eiPhase3ExpArgument(factor.expr); ok {
			if expArg != nil {
				return nil, nil, false
			}
			if factor.sign < 0 {
				expArg = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), arg)
			} else {
				expArg = arg
			}
			continue
		}
		if factor.sign >= 0 {
			nums = append(nums, factor.expr)
		} else {
			dens = append(dens, factor.expr)
		}
	}
	if expArg == nil {
		return nil, nil, false
	}
	num := buildMulFromFactors(nums)
	if len(dens) == 0 {
		return rewriteNeutralElements(num), rewriteNeutralElements(expArg), true
	}
	den := buildMulFromFactors(dens)
	return rewriteNeutralElements(ast.NewDiv(num, den)), rewriteNeutralElements(expArg), true
}

func collectExpLogLaurentTerms(expr ast.Expr, variable string) ([]expLogLaurentASTTerm, bool) {
	switch e := expr.(type) {
	case nil:
		return nil, false
	case *ast.NumberLiteral:
		return []expLogLaurentASTTerm{{coeff: e}}, true
	case *ast.Symbol:
		if e.Name == variable {
			return []expLogLaurentASTTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1)), xPower: 1}}, true
		}
		return []expLogLaurentASTTerm{{coeff: e}}, true
	case *ast.UnaryExpr:
		terms, ok := collectExpLogLaurentTerms(e.Expr, variable)
		if !ok {
			return nil, false
		}
		if e.Op == ast.UnaryMinus {
			for i := range terms {
				terms[i].coeff = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), terms[i].coeff)
			}
		}
		return terms, true
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, ok := collectExpLogLaurentTerms(e.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := collectExpLogLaurentTerms(e.Right, variable)
			if !ok {
				return nil, false
			}
			if e.Op == ast.BinarySub {
				for i := range right {
					right[i].coeff = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), right[i].coeff)
				}
			}
			return append(left, right...), true
		case ast.BinaryMul:
			left, ok := collectExpLogLaurentTerms(e.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := collectExpLogLaurentTerms(e.Right, variable)
			if !ok {
				return nil, false
			}
			return multiplyExpLogLaurentTerms(left, right)
		case ast.BinaryDiv:
			left, ok := collectExpLogLaurentTerms(e.Left, variable)
			if !ok {
				return nil, false
			}
			right, ok := collectExpLogLaurentTerms(e.Right, variable)
			if !ok || len(right) != 1 || right[0].logArg != nil {
				return nil, false
			}
			out := make([]expLogLaurentASTTerm, 0, len(left))
			for _, lt := range left {
				out = append(out, expLogLaurentASTTerm{
					coeff:  ast.NewDiv(lt.coeff, right[0].coeff),
					xPower: lt.xPower - right[0].xPower,
					logArg: lt.logArg,
				})
			}
			return out, true
		case ast.BinaryPow:
			if n, ok := integerLiteralValue(e.Right); ok {
				if sym, ok := e.Left.(*ast.Symbol); ok && sym != nil && sym.Name == variable {
					return []expLogLaurentASTTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1)), xPower: n}}, true
				}
				if isConstantWrtVar(e.Left, variable) {
					return []expLogLaurentASTTerm{{coeff: e}}, true
				}
				if n >= 0 && n <= 8 {
					base, ok := collectExpLogLaurentTerms(e.Left, variable)
					if !ok {
						return nil, false
					}
					out := []expLogLaurentASTTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1))}}
					for i := 0; i < n; i++ {
						var mulOK bool
						out, mulOK = multiplyExpLogLaurentTerms(out, base)
						if !mulOK {
							return nil, false
						}
					}
					return out, true
				}
			}
			if isConstantWrtVar(e, variable) {
				return []expLogLaurentASTTerm{{coeff: e}}, true
			}
			return nil, false
		}
	case *ast.CallExpr:
		name := ""
		if e.Callee != nil {
			name = strings.ToLower(strings.TrimSpace(e.Callee.Name))
		}
		if (name == "log" || name == "ln") && len(e.Args) == 1 {
			return []expLogLaurentASTTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1)), logArg: e.Args[0]}}, true
		}
		if isConstantWrtVar(e, variable) {
			return []expLogLaurentASTTerm{{coeff: e}}, true
		}
	}
	return nil, false
}

func multiplyExpLogLaurentTerms(left, right []expLogLaurentASTTerm) ([]expLogLaurentASTTerm, bool) {
	out := make([]expLogLaurentASTTerm, 0, len(left)*len(right))
	for _, lt := range left {
		for _, rt := range right {
			if lt.logArg != nil && rt.logArg != nil {
				return nil, false
			}
			logArg := lt.logArg
			if logArg == nil {
				logArg = rt.logArg
			}
			out = append(out, expLogLaurentASTTerm{
				coeff:  ast.NewMul(lt.coeff, rt.coeff),
				xPower: lt.xPower + rt.xPower,
				logArg: logArg,
			})
		}
	}
	return out, true
}

func matchHomogeneousLinearCoeff(expr ast.Expr, variable string) (ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name == variable {
			return ast.NewNumberLiteral(big.NewRat(1, 1)), true
		}
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			c, ok := matchHomogeneousLinearCoeff(e.Expr, variable)
			if !ok {
				return nil, false
			}
			return rewriteNeutralElements(ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), c)), true
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul:
			var factors []ast.Expr
			collectMulFactorsSimple(e, &factors)
			var coeffs []ast.Expr
			seenVar := false
			for _, factor := range factors {
				if sym, ok := factor.(*ast.Symbol); ok && sym != nil && sym.Name == variable {
					if seenVar {
						return nil, false
					}
					seenVar = true
					continue
				}
				if nestedCoeff, ok := matchHomogeneousLinearCoeff(factor, variable); ok {
					if seenVar {
						return nil, false
					}
					seenVar = true
					coeffs = append(coeffs, nestedCoeff)
					continue
				}
				if exprDependsOnVariable(factor, variable) {
					return nil, false
				}
				coeffs = append(coeffs, factor)
			}
			if !seenVar {
				return nil, false
			}
			return rewriteNeutralElements(buildMulFromFactors(coeffs)), true
		case ast.BinaryDiv:
			numCoeff, ok := matchHomogeneousLinearCoeff(e.Left, variable)
			if !ok || exprDependsOnVariable(e.Right, variable) {
				return nil, false
			}
			return rewriteNeutralElements(ast.NewDiv(numCoeff, e.Right)), true
		}
	}
	return nil, false
}

func logArgumentVariablePower(expr ast.Expr, variable string) (int, bool) {
	type signedFactor struct {
		expr ast.Expr
		sign int
	}
	var factors []signedFactor
	var collect func(ast.Expr, int)
	collect = func(e ast.Expr, sign int) {
		if b, ok := e.(*ast.BinaryExpr); ok && b != nil {
			switch b.Op {
			case ast.BinaryMul:
				collect(b.Left, sign)
				collect(b.Right, sign)
				return
			case ast.BinaryDiv:
				collect(b.Left, sign)
				collect(b.Right, -sign)
				return
			}
		}
		factors = append(factors, signedFactor{expr: e, sign: sign})
	}
	collect(expr, 1)

	power := 0
	for _, factor := range factors {
		pow, ok := variablePowerFactor(factor.expr, variable)
		if ok {
			power += factor.sign * pow
			continue
		}
		if exprDependsOnVariable(factor.expr, variable) {
			return 0, false
		}
	}
	return power, true
}

func variablePowerFactor(expr ast.Expr, variable string) (int, bool) {
	if sym, ok := expr.(*ast.Symbol); ok && sym != nil && sym.Name == variable {
		return 1, true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if sym, ok := pow.Left.(*ast.Symbol); ok && sym != nil && sym.Name == variable {
			n, ok := integerLiteralValue(pow.Right)
			return n, ok
		}
	}
	return 0, false
}

func integrateExpMonomial(rate, expArg, variable string, power int) ([]expLogLaurentIntegralTerm, bool) {
	if power == -1 {
		return []expLogLaurentIntegralTerm{{coeff: "1", isEi: true}}, true
	}
	if power >= 0 {
		out := make([]expLogLaurentIntegralTerm, 0, power+1)
		for j := 0; j <= power; j++ {
			falling := 1
			for k := 0; k < j; k++ {
				falling *= power - k
			}
			coeff := coeffDiv(fmt.Sprintf("%d", falling), coeffPow(rate, j+1))
			if j%2 == 1 {
				coeff = coeffNeg(coeff)
			}
			out = append(out, expLogLaurentIntegralTerm{coeff: coeff, xPower: power - j})
		}
		return out, true
	}
	next, ok := integrateExpMonomial(rate, expArg, variable, power+1)
	if !ok {
		return nil, false
	}
	out := []expLogLaurentIntegralTerm{{
		coeff:  coeffDiv("1", fmt.Sprintf("%d", power+1)),
		xPower: power + 1,
	}}
	scale := coeffDiv(coeffNeg(rate), fmt.Sprintf("%d", power+1))
	out = append(out, scaleExpLogLaurentIntegralTerms(next, scale)...)
	return out, true
}

func integrateExpMonomialTimesLog(rate, expArg, variable string, power int, logArg string, logXPower int) ([]expLogLaurentIntegralTerm, bool) {
	base, ok := integrateExpMonomial(rate, expArg, variable, power)
	if !ok {
		return nil, false
	}
	out := make([]expLogLaurentIntegralTerm, 0, len(base)*2)
	for _, term := range base {
		if term.isEi {
			return nil, false
		}
		withLog := term
		withLog.logArg = logArg
		out = append(out, withLog)

		correction, ok := integrateExpMonomial(rate, expArg, variable, term.xPower-1)
		if !ok {
			return nil, false
		}
		scale := coeffMul(coeffNeg(fmt.Sprintf("%d", logXPower)), term.coeff)
		out = append(out, scaleExpLogLaurentIntegralTerms(correction, scale)...)
	}
	return out, true
}

func scaleExpLogLaurentIntegralTerms(terms []expLogLaurentIntegralTerm, scale string) []expLogLaurentIntegralTerm {
	out := make([]expLogLaurentIntegralTerm, 0, len(terms))
	for _, term := range terms {
		term.coeff = coeffMul(scale, term.coeff)
		out = append(out, term)
	}
	return out
}

func formatExpLogLaurentIntegralTerms(terms []expLogLaurentIntegralTerm, expArg, variable string) string {
	var parts []string
	for _, term := range terms {
		coeff := strings.TrimSpace(term.coeff)
		if coeff == "" || coeff == "0" {
			continue
		}
		if term.isEi {
			parts = append(parts, formatSymbolicProduct(coeff, "Ei("+expArg+")"))
			continue
		}
		factors := []string{"exp(" + expArg + ")"}
		if xp := formatPowerFactor(variable, term.xPower); xp != "" {
			factors = append(factors, xp)
		}
		if term.logArg != "" {
			factors = append(factors, "log("+term.logArg+")")
		}
		parts = append(parts, formatSymbolicProduct(append([]string{coeff}, factors...)...))
	}
	if len(parts) == 0 {
		return ""
	}
	return strings.Join(parts, " + ")
}

func formatLogLaurentSubstitutionIntegralTerms(terms []expLogLaurentIntegralTerm, rate int, variable string) []string {
	out := make([]string, 0, len(terms))
	for _, term := range terms {
		coeff := strings.TrimSpace(term.coeff)
		if coeff == "" || coeff == "0" {
			continue
		}
		if term.isEi {
			out = append(out, formatSymbolicProduct(coeff, "Ei("+formatRateLogArgument(rate, variable)+")"))
			continue
		}
		factors := []string{coeff}
		if xp := formatPowerFactor(variable, rate); xp != "" {
			factors = append(factors, xp)
		}
		if up := formatPowerFactor("log("+variable+")", term.xPower); up != "" {
			factors = append(factors, up)
		}
		out = append(out, formatSymbolicProduct(factors...))
	}
	return out
}

func formatRateLogArgument(rate int, variable string) string {
	switch rate {
	case 1:
		return "log(" + variable + ")"
	case -1:
		return "-log(" + variable + ")"
	default:
		return fmt.Sprintf("%d*log(%s)", rate, variable)
	}
}

func formatPowerFactor(variable string, power int) string {
	switch {
	case power == 0:
		return ""
	case power == 1:
		return variable
	case power > 1:
		return fmt.Sprintf("%s^%d", variable, power)
	case power == -1:
		return "1/" + variable
	default:
		return fmt.Sprintf("1/%s^%d", variable, -power)
	}
}

func formatSymbolicProduct(factors ...string) string {
	cleaned := make([]string, 0, len(factors))
	for _, factor := range factors {
		factor = strings.TrimSpace(factor)
		if factor == "" || factor == "1" {
			continue
		}
		cleaned = append(cleaned, "("+factor+")")
	}
	if len(cleaned) == 0 {
		return "1"
	}
	return strings.Join(cleaned, "*")
}

func coeffPow(base string, power int) string {
	base = strings.TrimSpace(base)
	if power <= 0 {
		return "1"
	}
	if power == 1 {
		return base
	}
	return fmt.Sprintf("(%s)^%d", base, power)
}

func coeffNeg(s string) string {
	s = strings.TrimSpace(s)
	if s == "" || s == "0" {
		return "0"
	}
	if strings.HasPrefix(s, "-") {
		return strings.TrimPrefix(s, "-")
	}
	return "-(" + s + ")"
}

func coeffMul(parts ...string) string {
	cleaned := make([]string, 0, len(parts))
	sign := 1
	for _, part := range parts {
		part = strings.TrimSpace(part)
		if part == "" || part == "1" {
			continue
		}
		if part == "0" {
			return "0"
		}
		if part == "-1" {
			sign *= -1
			continue
		}
		cleaned = append(cleaned, "("+part+")")
	}
	if len(cleaned) == 0 {
		if sign < 0 {
			return "-1"
		}
		return "1"
	}
	out := strings.Join(cleaned, "*")
	if sign < 0 {
		return "-(" + out + ")"
	}
	return out
}

func coeffDiv(num, den string) string {
	num = strings.TrimSpace(num)
	den = strings.TrimSpace(den)
	if num == "" || num == "0" {
		return "0"
	}
	if den == "" || den == "1" {
		return num
	}
	if den == "-1" {
		return coeffNeg(num)
	}
	return "(" + num + ")/(" + den + ")"
}
