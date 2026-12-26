package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// The Laplace transform of a periodic function from the integral over one period, for functions whose
// integral the antiderivative of the plain route does not give: with steps, absolute values and cases.

// laplacePeriodicByIntegral is integral_0^p f(t)*exp(-s*t) dt / (1 - exp(-p*s)) for s > 0 and p > 0,
// with the integral of defint. It declines when the integral needs more than that of its symbols.
func laplacePeriodicByIntegral(expr, timeVar, transformVar string, period ast.Expr) (string, error) {
	var report *DefiniteIntegralReport
	var err error
	periodText := ast.Format(period)
	withoutAssumptions([]string{timeVar}, func() {
		v := newDfEnv()
		dfTry(v.knowAssumptions)
		given := v.facts.list
		for _, positive := range []string{transformVar, periodText} {
			if form, ok := v.readForm(positive); ok && !form.isConstant() {
				given = append(slices.Clone(given), dfFact{form, dfPos})
			}
		}
		integrand := "exp(-" + transformVar + "*" + timeVar + ")*(" + expr + ")"
		report, err = definiteIntegrateGiven(integrand, timeVar, "0", periodText, given, NoOpTracer{})
	})
	switch {
	case err != nil:
		return "", declineCommand("the integral over one period was not found: %v", err)
	case report.Convergence == DefiniteDivergent:
		return "", declineCommand("the integral over one period diverges")
	case len(report.Conditions) > 0:
		return "", declineCommand("the integral over one period holds only for %s", strings.Join(report.Conditions, " and "))
	}
	return laplacePeriodicQuotient(report.Value, transformVar, period)
}

// laplacePeriodicQuotient writes value/(1 - exp(-p*s)) in lowest terms. The exponentials of the value
// are powers of X = exp(-p*s/n) for some whole n when the function changes at rational parts of the
// period; the quotient is then a rational function of X, which is factored.
func laplacePeriodicQuotient(value, transformVar string, period ast.Expr) (string, error) {
	parsed, err := parseStandaloneExpr(value)
	if err != nil {
		return "", err
	}
	plain := "(" + value + ")/(1 - exp(-" + dsolveProductText(ast.Format(period), transformVar) + "))"
	names := map[string]bool{}
	collectSymbolNames(parsed, names)
	collectSymbolNames(period, names)
	head := "X"
	for i := 1; names[head]; i++ {
		head = fmt.Sprintf("X%d", i)
	}
	n := big.NewInt(1)
	rates := map[string]*big.Rat{} // by the text of the exponential: its argument over -p*s
	plainOnly := false
	walkCalls(parsed, func(call *ast.CallExpr) {
		if call.Callee.Name != "exp" || len(call.Args) != 1 || !containsVariable(call.Args[0], transformVar) {
			return
		}
		ratio, err := symbolicDiv(ast.Format(call.Args[0]), "-("+ast.Format(period)+")*"+transformVar)
		if err != nil {
			plainOnly = true
			return
		}
		e, err := parseStandaloneExpr(ratio)
		if err != nil {
			plainOnly = true
			return
		}
		q, ok := evalNumericRat(e)
		if !ok || q.Sign() < 0 {
			plainOnly = true
			return
		}
		rates[ast.Format(call)] = q
		n = lcmBig(n, q.Denom())
	})
	if plainOnly || !n.IsInt64() || n.Int64() > 60 {
		return plain, nil
	}
	inX := mapExprAST(parsed, func(e ast.Expr) ast.Expr {
		if call, ok := e.(*ast.CallExpr); ok {
			if q := rates[ast.Format(call)]; q != nil {
				return ast.NewPower(ast.NewVariable(head), ast.NewNumberLiteral(new(big.Rat).Mul(q, new(big.Rat).SetInt(n))))
			}
		}
		return e
	})
	factored, err := FactorExprString("(" + ast.Format(inX) + ")/(1 - " + head + "^" + n.String() + ")")
	if err != nil {
		return plain, nil
	}
	if len(factored.Factors) == 0 {
		return factored.Unit, nil
	}
	unit, ok := new(big.Rat).SetString(factored.Unit)
	if !ok {
		return plain, nil
	}
	exponential := func(k int) (string, error) {
		rate, err := SimplifyExactString(fmt.Sprintf("-%d/%s*(%s)*%s", k, n, ast.Format(period), transformVar))
		return "exp(" + rate + ")", err
	}
	var numerator, denominator, plainDenominator []string
	for _, f := range factored.Factors {
		text, negated, err := laplaceFactorInExponential(f.Factor, head, exponential)
		if err != nil {
			return plain, nil
		}
		if negated && f.Multiplicity%2 != 0 {
			unit.Neg(unit)
		}
		power := f.Multiplicity
		if power < 0 {
			power = -power
		}
		if e, err := parseStandaloneExpr(text); err == nil && (power > 1 || len(dsolveAdditiveTermsAST(e)) > 1) {
			if _, atom := e.(*ast.Symbol); !atom {
				text = "(" + text + ")"
			}
		}
		if power > 1 {
			text = fmt.Sprintf("%s^%d", text, power)
		}
		switch {
		case f.Multiplicity > 0:
			numerator = append(numerator, text)
		case strings.Contains(text, "exp("):
			denominator = append(denominator, text)
		default:
			plainDenominator = append(plainDenominator, text)
		}
	}
	denominator = append(plainDenominator, denominator...)
	if unit.Denom().Cmp(big.NewInt(1)) != 0 {
		denominator = append([]string{unit.Denom().String()}, denominator...)
	}
	sign := ""
	if unit.Sign() < 0 {
		sign = "-"
	}
	if top := new(big.Int).Abs(unit.Num()); top.Cmp(big.NewInt(1)) != 0 || len(numerator) == 0 {
		numerator = append([]string{top.String()}, numerator...)
	}
	out := sign + strings.Join(numerator, "*")
	switch len(denominator) {
	case 0:
		return out, nil
	case 1:
		return out + "/" + denominator[0], nil
	}
	return out + "/(" + strings.Join(denominator, "*") + ")", nil
}

// laplaceFactorInExponential writes a factor in X with the powers of X as exponentials, from the lowest
// power up, and with the sign that makes the first term positive: 1 - exp(-s) for X - 1.
func laplaceFactorInExponential(factor, head string, exponential func(int) (string, error)) (text string, negated bool, err error) {
	parsed, err := parseStandaloneExpr(factor)
	if err != nil || !containsSymbolName(parsed, head) {
		return factor, false, err
	}
	type piece struct {
		degree int
		dsSigned
	}
	var pieces []piece
	for _, term := range dsolveAdditiveTermsAST(parsed) {
		p := piece{}
		if minus, ok := term.(*ast.UnaryExpr); ok && minus.Op == ast.UnaryMinus {
			p.negative, term = true, minus.Expr
		}
		var rest []string
		for _, f := range dsolveMulFactors(term) {
			base, power := f, 1
			if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
				if q, ok := evalNumericRat(bin.Right); ok && q.IsInt() && q.Num().IsInt64() {
					base, power = bin.Left, int(q.Num().Int64())
				}
			}
			switch {
			case isSymbol(base, head):
				p.degree += power
			case containsSymbolName(f, head):
				return "", false, fmt.Errorf("%s is not a polynomial in %s", factor, head)
			default:
				rest = append(rest, ast.Format(f))
			}
		}
		if p.degree > 0 {
			power, err := exponential(p.degree)
			if err != nil {
				return "", false, err
			}
			rest = append(rest, power)
		}
		p.body = strings.Join(rest, "*")
		pieces = append(pieces, p)
	}
	slices.SortStableFunc(pieces, func(a, b piece) int { return a.degree - b.degree })
	negated = pieces[0].negative
	signed := make([]dsSigned, len(pieces))
	for i, p := range pieces {
		signed[i] = dsSigned{negative: p.negative != negated, body: p.body}
	}
	return dsSignedSum(signed), negated, nil
}
