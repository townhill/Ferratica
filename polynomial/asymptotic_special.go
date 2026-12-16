package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// WatsonLemmaString applies Watson's lemma to F(t)=f(t^a)t^b using the
// Maclaurin coefficients of f at the origin.
func WatsonLemmaString(fExpr, germVar, aExpr, bExpr, asymVar, orderExpr string) (string, error) {
	germVar = normalizeStandaloneVariable(germVar, "x")
	asymVar = normalizeStandaloneVariable(asymVar, "z")
	order, err := parseNonNegativeIntExpr(orderExpr, "Watson lemma order")
	if err != nil {
		return "", err
	}

	aRat, err := parseStandalonePositiveRationalConstant(aExpr, "Watson lemma exponent a")
	if err != nil {
		return "", err
	}
	bRat, err := parseStandaloneRationalConstant(bExpr, "Watson lemma exponent b")
	if err != nil {
		return "", err
	}
	if bRat.Cmp(big.NewRat(-1, 1)) <= 0 {
		return "", fmt.Errorf("Watson lemma exponent b must satisfy b > -1")
	}

	terms := make([]string, 0, order+1)
	for n := 0; n <= order; n++ {
		coeff, err := SeriesCoeffString(fExpr, germVar, "0", strconv.Itoa(n))
		if err != nil {
			return "", fmt.Errorf("Watson lemma requires f to be analytic at 0: %w", err)
		}
		if strings.TrimSpace(coeff) == "" || strings.TrimSpace(coeff) == "0" {
			continue
		}

		gammaArg := new(big.Rat).Mul(new(big.Rat).SetInt(big.NewInt(int64(n))), aRat)
		gammaArg.Add(gammaArg, bRat)
		gammaArg.Add(gammaArg, big.NewRat(1, 1))

		termCoeff := coeff
		gammaText := exactPositiveGammaText(gammaArg)
		if gammaText != "1" {
			termCoeff, err = multiplyStandaloneStrings(termCoeff, gammaText, asymVar)
			if err != nil {
				return "", err
			}
		}
		powerText := inversePowerText(asymVar, gammaArg)
		term := termCoeff
		if powerText != "1" {
			term, err = multiplyStandaloneStrings(termCoeff, powerText, asymVar)
			if err != nil {
				return "", err
			}
		}
		if strings.TrimSpace(term) != "" && strings.TrimSpace(term) != "0" {
			terms = append(terms, term)
		}
	}

	if len(terms) == 0 {
		terms = append(terms, "0")
	}

	remainderExp := new(big.Rat).Mul(new(big.Rat).SetInt(big.NewInt(int64(order+1))), aRat)
	remainderExp.Add(remainderExp, bRat)
	remainderExp.Add(remainderExp, big.NewRat(1, 1))
	expansion, err := formatAsymptoticTermSum(terms)
	if err != nil {
		return "", err
	}
	return expansion + "\nremainder = " + asymptoticBigORational(asymVar, remainderExp), nil
}

// asymptoticSignedTerm is one summand of an asymptotic expansion whose sign is
// held structurally (neg) beside a magnitude AST, never inside the text.
type asymptoticSignedTerm struct {
	neg bool
	mag ast.Expr
}

// formatAsymptoticTermSum renders the sum of the given standalone term
// strings. Every term is parsed, its sign is read off the AST, and the sum is
// formatted once with ast.Format, so negating a term never reaches into the
// parentheses of a multi-term coefficient (Ferratica-9hefj).
//
// The previous implementation joined the terms with " + " and repaired the
// signs by text substitution ("+ (-" -> "- ("). That flips only the FIRST sign
// inside the parentheses, so the term (-a - 1)/z^2 came out as -(a - 1)/z^2
// instead of -(a + 1)/z^2. A sign here is always one of: a syntactic leading
// minus (Unary minus, a negative literal, a negative numeric factor) or the
// leading summand of a numerator sum. For a sum the whole numerator is negated
// summand by summand, i.e. -(s_1 + ... + s_k) = (-s_1) + ... + (-s_k), which is
// exact; nothing is guessed from text.
func formatAsymptoticTermSum(terms []string) (string, error) {
	signed := make([]asymptoticSignedTerm, 0, len(terms))
	for _, text := range terms {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			return "", fmt.Errorf("asymptotic term %q does not parse: %w", text, err)
		}
		neg, mag := splitAsymptoticTermSign(parsed)
		signed = append(signed, asymptoticSignedTerm{neg: neg, mag: rewriteNeutralElements(mag)})
	}
	return renderAsymptoticSignedSum(signed), nil
}

// splitAsymptoticTermSign returns (neg, mag) with e = (-1)^neg * mag exactly.
// A quotient takes its sign from its numerator, and a numerator or other sum
// is negative when its leading summand is, in which case mag is the sum with
// every summand negated.
func splitAsymptoticTermSign(e ast.Expr) (bool, ast.Expr) {
	if div, ok := e.(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv {
		if neg, num := splitAsymptoticTermSign(div.Left); neg {
			return true, ast.NewDiv(num, cloneExprAST(div.Right))
		}
		return false, e
	}
	var summands []asymptoticSignedTerm
	flattenAsymptoticSignedSum(e, false, &summands)
	if len(summands) == 1 {
		return summands[0].neg, summands[0].mag
	}
	if len(summands) > 1 && summands[0].neg {
		for i := range summands {
			summands[i].neg = !summands[i].neg
		}
		return true, buildAsymptoticSignedSum(summands)
	}
	return false, e
}

// flattenAsymptoticSignedSum appends the summands of e, each with its sign
// relative to neg. It distributes only through top-level +, - and unary +/-;
// a product or quotient is a single summand whose own syntactic minus (if any)
// is moved into the sign.
func flattenAsymptoticSignedSum(e ast.Expr, neg bool, out *[]asymptoticSignedTerm) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryAdd {
			flattenAsymptoticSignedSum(n.Left, neg, out)
			flattenAsymptoticSignedSum(n.Right, neg, out)
			return
		}
		if n != nil && n.Op == ast.BinarySub {
			flattenAsymptoticSignedSum(n.Left, neg, out)
			flattenAsymptoticSignedSum(n.Right, !neg, out)
			return
		}
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryPlus {
			flattenAsymptoticSignedSum(n.Expr, neg, out)
			return
		}
		if n != nil && n.Op == ast.UnaryMinus {
			flattenAsymptoticSignedSum(n.Expr, !neg, out)
			return
		}
	}
	if mag, ok := stripStandaloneSyntacticMinus(e); ok {
		*out = append(*out, asymptoticSignedTerm{neg: !neg, mag: mag})
		return
	}
	*out = append(*out, asymptoticSignedTerm{neg: neg, mag: e})
}

// buildAsymptoticSignedSum rebuilds the left-associated AST sum of summands.
func buildAsymptoticSignedSum(summands []asymptoticSignedTerm) ast.Expr {
	if len(summands) == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	var acc ast.Expr
	if summands[0].neg {
		acc = negateAsymptoticTermAST(summands[0].mag)
	} else {
		acc = cloneExprAST(summands[0].mag)
	}
	for _, s := range summands[1:] {
		if s.neg {
			acc = ast.NewSub(acc, cloneExprAST(s.mag))
		} else {
			acc = ast.NewAdd(acc, cloneExprAST(s.mag))
		}
	}
	return acc
}

// negateAsymptoticTermAST negates a term, pushing the minus into the numerator
// of a quotient so that it prints as -(a+1)/z^2 rather than -((a+1)/z^2).
func negateAsymptoticTermAST(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryDiv {
			return ast.NewDiv(negateAsymptoticTermAST(n.Left), cloneExprAST(n.Right))
		}
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			return cloneExprAST(n.Expr)
		}
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil {
			return ast.NewNumberLiteral(new(big.Rat).Neg(n.Value))
		}
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(e)}
}

// renderAsymptoticSignedSum prints "t_1 - t_2 + t_3 ..." with each magnitude
// formatted by ast.Format. The only text assembled here is the separator
// between top-level summands, chosen from the structural sign.
func renderAsymptoticSignedSum(terms []asymptoticSignedTerm) string {
	if len(terms) == 0 {
		return "0"
	}
	var b strings.Builder
	for i, t := range terms {
		body := ast.Format(t.mag)
		if i == 0 {
			if t.neg {
				body = ast.Format(negateAsymptoticTermAST(t.mag))
			}
			b.WriteString(body)
			continue
		}
		if bin, ok := t.mag.(*ast.BinaryExpr); ok && bin != nil && (bin.Op == ast.BinaryAdd || bin.Op == ast.BinarySub) {
			body = "(" + body + ")"
		}
		if t.neg {
			b.WriteString(" - ")
		} else {
			b.WriteString(" + ")
		}
		b.WriteString(body)
	}
	return b.String()
}

// AiryAiString returns the Airy-Ai definition data and its large-argument
// asymptotic expansion.
func AiryAiString(argExpr string, optArgs ...string) (string, error) {
	return airyFunctionString("ai", argExpr, optArgs...)
}

// AiryBiString returns the Airy-Bi definition data and its large-argument
// asymptotic expansion.
func AiryBiString(argExpr string, optArgs ...string) (string, error) {
	return airyFunctionString("bi", argExpr, optArgs...)
}

// FresnelCString returns the Fresnel-C definition data and its large-x
// asymptotic expansion.
func FresnelCString(argExpr string, optArgs ...string) (string, error) {
	return fresnelFunctionString("c", argExpr, optArgs...)
}

// FresnelSString returns the Fresnel-S definition data and its large-x
// asymptotic expansion.
func FresnelSString(argExpr string, optArgs ...string) (string, error) {
	return fresnelFunctionString("s", argExpr, optArgs...)
}

// SteepestDescentString exposes Dettman's leading simple-saddle steepest
// descent template for integrals g(t) exp(z h(t)) near a certified saddle.
func SteepestDescentString(gExpr, hExpr, variable, saddleExpr, asymVar string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: steepest_descent(g, h, t, t0, z[, endpoint|interior])")
	}
	mode := "endpoint"
	if len(optArgs) == 1 {
		mode = strings.ToLower(strings.Trim(strings.TrimSpace(optArgs[0]), `"'`))
	}
	if mode != "endpoint" && mode != "interior" {
		return "", fmt.Errorf("steepest descent mode must be endpoint or interior")
	}
	variable = normalizeStandaloneVariable(variable, "t")
	asymVar = normalizeStandaloneVariable(asymVar, "z")

	data, err := stationaryPointData(gExpr, hExpr, variable, saddleExpr)
	if err != nil {
		return "", err
	}
	if !isStandaloneZeroString(data.HPrimeAt) {
		return "", fmt.Errorf("steepest descent requires a certified saddle: h'(%s) simplified to %s", data.Point, data.HPrimeAt)
	}
	if isStandaloneZeroString(data.HSecondAt) {
		return "", fmt.Errorf("steepest descent requires h''(%s) != 0", data.Point)
	}

	denomFactor := "-2"
	if mode == "interior" {
		denomFactor = "-1"
	}
	leading := "(" + data.GAt + ")*exp((" + asymVar + ")*(" + data.HAt + "))*sqrt(pi/(" + denomFactor + "*(" + asymVar + ")*(" + data.HSecondAt + ")))"
	if mode == "interior" {
		leading = "(" + data.GAt + ")*exp((" + asymVar + ")*(" + data.HAt + "))*sqrt(2*pi/(-(" + asymVar + ")*(" + data.HSecondAt + ")))"
	}

	lines := []string{
		"method = steepest descent",
		"source = Dettman Ch.10, simple saddle / descent-path reduction",
		"integral = integral_C (" + data.G + ")*exp((" + asymVar + ")*(" + data.H + ")) d" + variable,
		"mode = " + mode,
		"saddle = " + data.Point,
		"h'(point) = " + data.HPrimeAt,
		"h''(point) = " + data.HSecondAt,
		"g(point) = " + data.GAt,
		"h(point) = " + data.HAt,
		"leading = " + leading,
		"conditions = analytic g,h near the saddle; contour deformable to a descent path with Im(h) constant and Re(h) decreasing away from the saddle; " + asymVar + " -> infinity in the admissible sector",
	}
	return strings.Join(lines, "\n"), nil
}

// StationaryPhaseString exposes Dettman's leading stationary-phase template
// for g(t) exp(i*x*h(t)) at a certified nondegenerate stationary point.
func StationaryPhaseString(gExpr, hExpr, variable, pointExpr, asymVar string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: stationary_phase(g, h, t, a, x[, endpoint|interior])")
	}
	mode := "endpoint"
	if len(optArgs) == 1 {
		mode = strings.ToLower(strings.Trim(strings.TrimSpace(optArgs[0]), `"'`))
	}
	if mode != "endpoint" && mode != "interior" {
		return "", fmt.Errorf("stationary phase mode must be endpoint or interior")
	}
	variable = normalizeStandaloneVariable(variable, "t")
	asymVar = normalizeStandaloneVariable(asymVar, "x")

	data, err := stationaryPointData(gExpr, hExpr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	if !isStandaloneZeroString(data.HPrimeAt) {
		return "", fmt.Errorf("stationary phase requires h'(%s)=0; h' simplified to %s", data.Point, data.HPrimeAt)
	}
	if isStandaloneZeroString(data.HSecondAt) {
		return "", fmt.Errorf("stationary phase requires h''(%s) != 0", data.Point)
	}

	second := data.HSecondAt
	phase := "exp(i*pi/4)"
	signNote := "assuming h''(point) > 0 as in Dettman's endpoint theorem"
	if sign, ok := exactRationalSignString(second); ok {
		if sign < 0 {
			second = "(-(" + second + "))"
			phase = "exp(-i*pi/4)"
			signNote = "h''(point) < 0; conjugate phase used"
		} else {
			signNote = "h''(point) > 0"
		}
	}

	leading := "sqrt(pi)*(" + data.GAt + ")*exp(i*(" + asymVar + ")*(" + data.HAt + "))*" + phase + "/sqrt(2*(" + asymVar + ")*(" + second + "))"
	if mode == "interior" {
		leading = "sqrt(2*pi)*(" + data.GAt + ")*exp(i*(" + asymVar + ")*(" + data.HAt + "))*" + phase + "/sqrt((" + asymVar + ")*(" + second + "))"
	}

	lines := []string{
		"method = stationary phase",
		"source = Dettman Ch.10, nondegenerate stationary point",
		"integral = integral (" + data.G + ")*exp(i*(" + asymVar + ")*(" + data.H + ")) d" + variable,
		"mode = " + mode,
		"stationary_point = " + data.Point,
		"h'(point) = " + data.HPrimeAt,
		"h''(point) = " + data.HSecondAt,
		"g(point) = " + data.GAt,
		"h(point) = " + data.HAt,
		"leading = " + leading,
		"conditions = g continuous near the point; h real C^2 with no other stationary point in the relevant interval; " + asymVar + " -> +infinity real; " + signNote,
	}
	return strings.Join(lines, "\n"), nil
}

// BesselJStationaryPhaseString returns Dettman's stationary-phase leading
// formula for fixed integer order n and x -> +infinity.
func BesselJStationaryPhaseString(orderExpr, argExpr string) (string, error) {
	orderAST, err := parseStandaloneExpr(orderExpr)
	if err != nil {
		return "", err
	}
	argAST, err := parseStandaloneExpr(argExpr)
	if err != nil {
		return "", err
	}
	orderVar := normalizeStandaloneVariable(guessStandaloneVariable(orderAST), "n")
	argVar := normalizeStandaloneVariable(guessStandaloneVariable(argAST), "x")
	orderText := simplifyStandaloneFormattedExpr(normalizeStandaloneExpr(orderAST, orderVar), orderVar)
	argText := simplifyStandaloneFormattedExpr(normalizeStandaloneExpr(argAST, argVar), argVar)
	leading := "sqrt(2/(pi*(" + argText + ")))*cos((" + argText + ") - ((" + orderText + ")*pi)/2 - pi/4)"
	lines := []string{
		"method = stationary phase",
		"source = Dettman Ch.10 Example 10.3.4",
		"function = BesselJ(" + orderText + ", " + argText + ")",
		"stationary_point = pi/2 for h(theta) = -sin(theta)",
		"leading = " + leading,
		"conditions = fixed integer order " + orderText + "; " + argText + " -> +infinity real",
	}
	return strings.Join(lines, "\n"), nil
}

func airyFunctionString(kind, argExpr string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		if kind == "bi" {
			return "", fmt.Errorf("usage: airy_bi(z[, N])")
		}
		return "", fmt.Errorf("usage: airy_ai(z[, N])")
	}
	order := 1
	if len(optArgs) == 1 {
		parsedOrder, err := parseNonNegativeIntExpr(optArgs[0], "Airy asymptotic order")
		if err != nil {
			return "", err
		}
		order = parsedOrder
	}

	baseVar := "z"
	argAST, err := parseStandaloneExpr(argExpr)
	if err != nil {
		return "", err
	}
	baseVar = normalizeStandaloneVariable(guessStandaloneVariable(argAST), "z")
	argAST = normalizeStandaloneExpr(argAST, baseVar)
	argText := simplifyStandaloneFormattedExpr(argAST, baseVar)

	name := "AiryAi"
	if kind == "bi" {
		name = "AiryBi"
	}
	main, rem := airyAsymptoticExpression(kind, argText, order)
	lines := []string{
		"function = " + name + "(" + argText + ")",
		"ode = y'' - z*y = 0",
		"asymptotic = " + main,
		"remainder = " + rem,
		"sector = |arg z| <= pi/3 - delta",
	}
	return strings.Join(lines, "\n"), nil
}

func fresnelFunctionString(kind, argExpr string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		if kind == "s" {
			return "", fmt.Errorf("usage: fresnel_s(x[, N])")
		}
		return "", fmt.Errorf("usage: fresnel_c(x[, N])")
	}
	order := 1
	if len(optArgs) == 1 {
		parsedOrder, err := parseNonNegativeIntExpr(optArgs[0], "Fresnel asymptotic order")
		if err != nil {
			return "", err
		}
		order = parsedOrder
	}

	baseVar := "x"
	argAST, err := parseStandaloneExpr(argExpr)
	if err != nil {
		return "", err
	}
	baseVar = normalizeStandaloneVariable(guessStandaloneVariable(argAST), "x")
	argAST = normalizeStandaloneExpr(argAST, baseVar)
	argText := simplifyStandaloneFormattedExpr(argAST, baseVar)

	name := "FresnelC"
	definition := "integral_0^(" + argText + ") cos(t^2) dt"
	if kind == "s" {
		name = "FresnelS"
		definition = "integral_0^(" + argText + ") sin(t^2) dt"
	}

	main, rem := fresnelAsymptoticExpression(kind, argText, order)
	lines := []string{
		"function = " + name + "(" + argText + ")",
		"definition = " + definition,
		"asymptotic = " + main,
		"remainder = " + rem,
		"regime = " + argText + " -> +infinity (real)",
	}
	return strings.Join(lines, "\n"), nil
}

func airyAsymptoticExpression(kind, argText string, order int) (string, string) {
	prefactor := "exp(-((2/3)*((" + argText + ")^(3/2))))/(2*sqrt(pi)*((" + argText + ")^(1/4)))"
	if kind == "bi" {
		prefactor = "exp((2/3)*((" + argText + ")^(3/2)))/(sqrt(pi)*((" + argText + ")^(1/4)))"
	}

	terms := []string{"1"}
	uk := big.NewRat(1, 1)
	threeHalves := big.NewRat(3, 2)
	scale := big.NewRat(1, 1)
	for k := 1; k <= order; k++ {
		recurrence := new(big.Rat).SetFrac(
			big.NewInt(int64((6*k-5)*(6*k-3)*(6*k-1))),
			big.NewInt(int64((2*k-1)*216*k)),
		)
		uk.Mul(uk, recurrence)
		scale.Mul(scale, threeHalves)
		coeff := new(big.Rat).Mul(uk, scale)
		if kind == "ai" && k%2 == 1 {
			coeff.Neg(coeff)
		}
		exp := new(big.Rat).SetFrac(big.NewInt(int64(3*k)), big.NewInt(2))
		terms = append(terms, rationalInversePowerTerm(coeff, argText, exp))
	}

	main := prefactor
	series := normalizeSeriesSigns(strings.Join(terms, " + "))
	if strings.TrimSpace(series) != "1" {
		main += "*(" + series + ")"
	}
	nextExp := new(big.Rat).SetFrac(big.NewInt(int64(3*(order+1))), big.NewInt(2))
	return main, asymptoticBigORational(argText, nextExp)
}

func fresnelAsymptoticExpression(kind, argText string, order int) (string, string) {
	terms := []string{"sqrt(pi/8)"}
	for n := 0; n <= order; n++ {
		qCoeff := fresnelQCoeff(n)
		pCoeff := fresnelPCoeff(n)
		if kind == "c" {
			terms = append(terms,
				trigInversePowerTerm(qCoeff, "sin", argText, 4*n+1),
				trigInversePowerTerm(new(big.Rat).Neg(pCoeff), "cos", argText, 4*n+3),
			)
		} else {
			terms = append(terms,
				trigInversePowerTerm(new(big.Rat).Neg(qCoeff), "cos", argText, 4*n+1),
				trigInversePowerTerm(new(big.Rat).Neg(pCoeff), "sin", argText, 4*n+3),
			)
		}
	}
	filtered := make([]string, 0, len(terms))
	for _, term := range terms {
		if strings.TrimSpace(term) != "" && strings.TrimSpace(term) != "0" {
			filtered = append(filtered, term)
		}
	}
	return normalizeSeriesSigns(strings.Join(filtered, " + ")), asymptoticBigORational(argText, big.NewRat(int64(4*order+5), 1))
}

func fresnelQCoeff(n int) *big.Rat {
	if n < 0 {
		return big.NewRat(0, 1)
	}
	doubleFact := oddDoubleFactorial(4*n - 1)
	den := new(big.Int).Lsh(big.NewInt(1), uint(2*n+1))
	coeff := new(big.Rat).SetFrac(doubleFact, den)
	if n%2 == 1 {
		coeff.Neg(coeff)
	}
	return coeff
}

func fresnelPCoeff(n int) *big.Rat {
	if n < 0 {
		return big.NewRat(0, 1)
	}
	doubleFact := oddDoubleFactorial(4*n + 1)
	den := new(big.Int).Lsh(big.NewInt(1), uint(2*n+2))
	coeff := new(big.Rat).SetFrac(doubleFact, den)
	if n%2 == 1 {
		coeff.Neg(coeff)
	}
	return coeff
}

func oddDoubleFactorial(n int) *big.Int {
	if n <= 0 {
		return big.NewInt(1)
	}
	out := big.NewInt(1)
	for k := 1; k <= n; k += 2 {
		out.Mul(out, big.NewInt(int64(k)))
	}
	return out
}

func rationalInversePowerTerm(coeff *big.Rat, base string, exp *big.Rat) string {
	if coeff == nil || coeff.Sign() == 0 {
		return ""
	}
	abs := new(big.Rat).Abs(coeff)
	den := "((" + base + ")^(" + exp.RatString() + "))"
	core := "1/" + den
	if abs.Cmp(big.NewRat(1, 1)) != 0 {
		core = "(" + abs.RatString() + ")/" + den
	}
	if coeff.Sign() < 0 {
		return "-" + core
	}
	return core
}

func trigInversePowerTerm(coeff *big.Rat, trig, base string, power int) string {
	if coeff == nil || coeff.Sign() == 0 {
		return ""
	}
	abs := new(big.Rat).Abs(coeff)
	trigExpr := trig + "((" + base + ")^2)"
	den := "((" + base + ")^" + strconv.Itoa(power) + ")"
	core := trigExpr + "/" + den
	if abs.Cmp(big.NewRat(1, 1)) != 0 {
		core = "(" + abs.RatString() + ")*" + trigExpr + "/" + den
	}
	if coeff.Sign() < 0 {
		return "-" + core
	}
	return core
}

func asymptoticBigORational(base string, exp *big.Rat) string {
	if exp == nil {
		return "O(1)"
	}
	return "O(1/((" + base + ")^(" + exp.RatString() + ")))"
}

func inversePowerText(base string, exp *big.Rat) string {
	if exp == nil || exp.Sign() == 0 {
		return "1"
	}
	return "1/((" + base + ")^(" + exp.RatString() + "))"
}

func exactPositiveGammaText(arg *big.Rat) string {
	if arg == nil {
		return "1"
	}
	if arg.Sign() <= 0 {
		return "Gamma(" + arg.RatString() + ")"
	}
	if arg.IsInt() {
		n := new(big.Int).Set(arg.Num())
		if n.Sign() <= 0 {
			return "Gamma(" + arg.RatString() + ")"
		}
		nMinusOne := new(big.Int).Sub(n, big.NewInt(1))
		if !nMinusOne.IsInt64() {
			return "Gamma(" + arg.RatString() + ")"
		}
		return new(big.Rat).SetInt(factorialBigInt(int(nMinusOne.Int64()))).RatString()
	}
	if arg.Denom().Cmp(big.NewInt(2)) == 0 {
		numMinusOne := new(big.Int).Sub(new(big.Int).Set(arg.Num()), big.NewInt(1))
		if numMinusOne.Sign() >= 0 && numMinusOne.Bit(0) == 0 {
			halfIndex := new(big.Int).Div(numMinusOne, big.NewInt(2))
			if !halfIndex.IsInt64() {
				return "Gamma(" + arg.RatString() + ")"
			}
			n := int(halfIndex.Int64())
			numer := factorialBigInt(2 * n)
			denom := new(big.Int).Lsh(big.NewInt(1), uint(2*n))
			denom.Mul(denom, factorialBigInt(n))
			coeff := new(big.Rat).SetFrac(numer, denom)
			if coeff.Cmp(big.NewRat(1, 1)) == 0 {
				return "sqrt(pi)"
			}
			return "(" + coeff.RatString() + ")*sqrt(pi)"
		}
	}
	return "Gamma(" + arg.RatString() + ")"
}

type stationaryAsymptoticData struct {
	G         string
	H         string
	Point     string
	GAt       string
	HAt       string
	HPrimeAt  string
	HSecondAt string
}

func stationaryPointData(gExpr, hExpr, variable, pointExpr string) (*stationaryAsymptoticData, error) {
	pointAST, err := parseStandaloneExpr(pointExpr)
	if err != nil {
		return nil, err
	}
	pointAST = normalizeStandaloneExpr(pointAST, variable)
	pointText := simplifyStandaloneFormattedExpr(pointAST, variable)

	gAST, err := parseStandaloneExpr(gExpr)
	if err != nil {
		return nil, err
	}
	hAST, err := parseStandaloneExpr(hExpr)
	if err != nil {
		return nil, err
	}
	gNorm := rewriteNeutralElements(normalizeStandaloneExpr(gAST, variable))
	hNorm := rewriteNeutralElements(normalizeStandaloneExpr(hAST, variable))
	gText := ast.Format(gNorm)
	hText := ast.Format(hNorm)

	hPrime := computeDerivative(hNorm, variable)
	if strings.TrimSpace(hPrime) == "" {
		return nil, fmt.Errorf("failed to differentiate h with respect to %s", variable)
	}
	hPrimeAST, err := parseStandaloneExpr(hPrime)
	if err != nil {
		return nil, err
	}
	hPrimeAST = rewriteNeutralElements(normalizeStandaloneExpr(hPrimeAST, variable))
	hPrime = ast.Format(hPrimeAST)
	hSecond := computeDerivative(hPrimeAST, variable)
	if strings.TrimSpace(hSecond) == "" {
		return nil, fmt.Errorf("failed to differentiate h' with respect to %s", variable)
	}

	gAt, err := evaluateStandaloneAt(gText, variable, pointAST)
	if err != nil {
		return nil, fmt.Errorf("failed to evaluate g at %s: %w", pointText, err)
	}
	hAt, err := evaluateStandaloneAt(hText, variable, pointAST)
	if err != nil {
		return nil, fmt.Errorf("failed to evaluate h at %s: %w", pointText, err)
	}
	hPrimeAt, err := evaluateStandaloneAt(hPrime, variable, pointAST)
	if err != nil {
		return nil, fmt.Errorf("failed to evaluate h' at %s: %w", pointText, err)
	}
	hSecondAt, err := evaluateStandaloneAt(hSecond, variable, pointAST)
	if err != nil {
		return nil, fmt.Errorf("failed to evaluate h'' at %s: %w", pointText, err)
	}

	return &stationaryAsymptoticData{
		G:         gText,
		H:         hText,
		Point:     pointText,
		GAt:       gAt,
		HAt:       hAt,
		HPrimeAt:  hPrimeAt,
		HSecondAt: hSecondAt,
	}, nil
}

func evaluateStandaloneAt(expr, variable string, point ast.Expr) (string, error) {
	out, err := substituteSingleVarIntoString(expr, variable, cloneExprAST(point))
	if err != nil {
		return "", err
	}
	simplified, err := SimplifyString(out, variable)
	if err == nil {
		out = simplified
	}
	return strings.TrimSpace(out), nil
}

func isStandaloneZeroString(raw string) bool {
	s := strings.TrimSpace(raw)
	if s == "0" || s == "(0)" {
		return true
	}
	rat, ok := exactRationalFromString(s)
	return ok && rat.Sign() == 0
}

func exactRationalSignString(raw string) (int, bool) {
	rat, ok := exactRationalFromString(raw)
	if !ok || rat == nil {
		return 0, false
	}
	return rat.Sign(), true
}

func exactRationalFromString(raw string) (*big.Rat, bool) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, false
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	rat, ok := evalNumericRationalConstant(parsed)
	if !ok || rat == nil {
		return nil, false
	}
	return new(big.Rat).Set(rat), true
}

func parseStandaloneRationalConstant(raw, label string) (*big.Rat, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	rat, ok := evalNumericRationalConstant(parsed)
	if !ok || rat == nil {
		return nil, fmt.Errorf("%s must be an exact rational constant", label)
	}
	return new(big.Rat).Set(rat), nil
}

func parseStandalonePositiveRationalConstant(raw, label string) (*big.Rat, error) {
	rat, err := parseStandaloneRationalConstant(raw, label)
	if err != nil {
		return nil, err
	}
	if rat.Sign() <= 0 {
		return nil, fmt.Errorf("%s must be positive", label)
	}
	return rat, nil
}

func matchAiryCall(expr ast.Expr) (ast.Expr, string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, "", false
	}
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "airy", "airy_ai", "airyai", "ai":
		return call.Args[0], "ai", true
	case "airy_bi", "airybi", "bi":
		return call.Args[0], "bi", true
	default:
		return nil, "", false
	}
}

func matchFresnelAsymptoticCall(expr ast.Expr) (ast.Expr, string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, "", false
	}
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "fresnelc", "fresnel_c":
		return call.Args[0], "c", true
	case "fresnels", "fresnel_s":
		return call.Args[0], "s", true
	default:
		return nil, "", false
	}
}
