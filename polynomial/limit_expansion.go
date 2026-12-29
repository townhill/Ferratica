package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"time"

	"ferratica/ast"
)

// Limits of algebraic functions, by the expansion in fractional powers that defint uses at a singular
// end (definite_local.go), and limits at infinity of absolute values.
//
// sqrt(x^2+1)/x has no expansion in whole powers of 1/x that the differential field can tell from
// its conjugate, and sqrt(1/t)/(sqrt(1/t)+1) = 1 - sqrt(t) + ... has none in whole powers of t. Until
// Ferratica-wvefs the limit of the second was read off an "expansion" 1 + O(t), which is false,
// although its first term is the limit; the series command now refuses it. Here the variable is written
// as 1/t, -1/t, s + t or s - t with t -> 0+, and each root is expanded as
//
//	(c*t^p*(1 + w))^r = c^r*t^(p*r)*(1 + r*w + ...),  w -> 0,
//
// on its principal branch: c^r is the principal power, and for c < 0 the side of the cut is that of w
// (Corless and Jeffrey, The Unwinding Number, 1996, p.28 and Theorem 5). The sign of the variable at
// -oo is in c, so sqrt(x^2+1)/x tends to -1 there. A leading coefficient counts as nonzero only when
// its sign is certified.

// errLimitCondition is the decline of a limit that was found only under a condition on the symbols.
var errLimitCondition = fmt.Errorf("%w: it was found only under a condition on the symbols", errLimitUndetermined)

// errLimitNotReal is the decline of a limit at a point where the expansion shows that the function is
// unbounded, and not that its leading term is real, as for sqrt(x) at -oo. There is no finite limit then,
// and the limit command has no infinity but oo and -oo.
var errLimitNotReal = fmt.Errorf("%w: the function is unbounded there and was not shown to tend to oo or -oo", errLimitUndetermined)

// limitMaxRootExponent bounds the numerator and denominator of an exponent that is expanded.
const limitMaxRootExponent = 1000

// limitRenamedPrefix marks a symbol that is read under another name; no input can contain it.
const limitRenamedPrefix = "\x02"

// limitByExpansion is the limit of expr at point, or at +oo or -oo for a nil point. dir is "+", "-" or
// "" for a finite point: a two-sided limit needs the same value on both sides. The error wraps
// errLimitCondition when the calculation had to assume the sign of a symbol, and is errLimitUndetermined
// for every other decline.
func limitByExpansion(expr, point ast.Expr, variable, dir string, negInfinity bool) (string, error) {
	roots := false
	if !limitIsAlgebraicIn(expr, variable, &roots) || !roots {
		return "", errLimitUndetermined
	}
	return limitExpanded(expr, point, variable, dir, negInfinity, newDfEnv)
}

// limitGrowthBudget is the time for limitByGrowth.
const limitGrowthBudget = 5 * time.Second

// limitByGrowth is the limit at +oo, or at -oo, of any function that the expansion reads: products and
// quotients of powers, logarithms, exponentials and factorials are compared by their size. The limit
// command asks for it last. With an exponent that is not a number, b^u is exp(u*log(b)), and a factorial
// or Gamma(u) grows by Stirling's formula (dsEnv.callAtInfinity). The variable is a positive real number,
// or a negative one for -oo.
func limitByGrowth(expr, variable string, negInfinity bool) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", errLimitUndetermined
	}
	return limitExpanded(factorialsAsGamma(parsed, variable), nil, variable, "", negInfinity, func() *dfEnv {
		v := newDfEnv()
		v.until = time.Now().Add(limitGrowthBudget)
		v.keepAbs = true
		x := dfSymbolForm(dfVariableName)
		if negInfinity {
			x = v.neg(x)
		}
		v.know(x, dfPos)
		return v
	})
}

// factorialsAsGamma writes the factorials and binomial coefficients that depend on the variable with Gamma.
func factorialsAsGamma(expr ast.Expr, variable string) ast.Expr {
	return mapExprAST(expr, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || !containsVariable(n, variable) {
			return n
		}
		factorial := func(u ast.Expr) ast.Expr {
			return ast.NewCall("gamma", ast.NewAdd(u, ast.NewNumberLiteral(big.NewRat(1, 1))))
		}
		switch {
		case call.Callee.Name == "factorial" && len(call.Args) == 1:
			return factorial(call.Args[0])
		case call.Callee.Name == "binomial" && len(call.Args) == 2:
			top, bottom := call.Args[0], call.Args[1]
			return ast.NewDiv(factorial(top), ast.NewMul(factorial(bottom), factorial(ast.NewSub(top, bottom))))
		}
		return n
	})
}

// limitExpanded is the work of limitByExpansion and limitByGrowth; newEnv gives the facts.
func limitExpanded(expr, point ast.Expr, variable, dir string, negInfinity bool, newEnv func() *dfEnv) (string, error) {
	return limitExpandedBy(expr, point, variable, dir, negInfinity, newEnv, func(v *dfEnv, expr ast.Expr, at *dfForm, direction int64) dsLimit {
		return v.limit(v.fromAST(expr), dfVariableName, at, direction)
	})
}

// limitExpandedBy asks take for the limit of expr, a function of dfVariableName, at a point or for a nil
// point at infinity, from the right or at +oo for the direction 1 and from the left or at -oo for -1.
func limitExpandedBy(expr, point ast.Expr, variable, dir string, negInfinity bool, newEnv func() *dfEnv,
	take func(v *dfEnv, expr ast.Expr, at *dfForm, direction int64) dsLimit) (string, error) {
	if point != nil && (!isProvablyRealValuedExpr(point) || containsVariable(point, variable)) {
		return "", errLimitUndetermined
	}
	// E, Pi and PI are symbols for the limit engine and constants for the forms, so they are read under
	// other names. An answer that needs nothing of a real symbol holds for either meaning.
	names := map[string]bool{}
	collectSymbolNames(expr, names)
	if point != nil {
		collectSymbolNames(point, names)
	}
	var renamed []string
	for name := range names {
		if _, differs := builderFreeSymbolName(name); differs && name != variable {
			renamed = append(renamed, name)
			expr = substituteSymbolAST(cloneExprAST(expr), name, &ast.Symbol{Name: limitRenamedPrefix + name})
			if point != nil {
				point = substituteSymbolAST(cloneExprAST(point), name, &ast.Symbol{Name: limitRenamedPrefix + name})
			}
		}
	}
	restore := func(text string) string {
		for _, name := range renamed {
			text = strings.ReplaceAll(text, limitRenamedPrefix+name, name)
		}
		return text
	}

	expr = substituteSymbolAST(cloneExprAST(expr), variable, &ast.Symbol{Name: dfVariableName})
	side := func(direction int64) (*dfEnv, dsLimit, error) {
		v := newEnv()
		known := len(v.facts.assumed)
		var out dsLimit
		_, ok := dfTry(func() {
			var at *dfForm
			if point != nil {
				at = v.fromAST(point)
			}
			out = take(v, expr, at, direction)
		})
		switch {
		case !ok:
			return nil, dsLimit{}, errLimitUndetermined
		case len(v.facts.assumed) > known:
			return nil, dsLimit{}, limitConditionError(v, restore)
		case out.value == nil && out.sign == 0:
			return nil, dsLimit{}, errLimitNotReal
		}
		return v, out, nil
	}

	show := func(v *dfEnv, out dsLimit) string {
		if out.sign > 0 {
			return limitPositiveInfinity
		}
		if out.sign < 0 {
			return limitNegativeInfinity
		}
		if q, ok := out.value.rat(); ok {
			return q.RatString()
		}
		return restore(v.format(out.value))
	}

	first := int64(1)
	if negInfinity || dir == "-" {
		first = -1
	}
	v, out, err := side(first)
	if err != nil {
		return "", err
	}
	if point == nil || dir != "" {
		return show(v, out), nil
	}
	w, below, err := side(-1)
	switch {
	case err != nil:
		return "", err
	case out.value != nil && below.value != nil:
		if out.value.equal(below.value) {
			return show(v, out), nil
		}
		// Two forms that differ may still be the same number.
		a, errA := parseStandaloneExpr(show(v, out))
		b, errB := parseStandaloneExpr(show(w, below))
		if errA != nil || errB != nil || limitHasParameter(a) || limitHasParameter(b) || !isProvablyRealValuedExpr(a) || !isProvablyRealValuedExpr(b) {
			return "", errLimitUndetermined
		}
		if sign, err := realExprSign(ast.NewSub(a, b)); err != nil || sign == 0 {
			return "", errLimitUndetermined
		}
		return limitDoesNotExist, nil
	case out.sign == below.sign:
		return show(v, out), nil
	}
	return limitDoesNotExist, nil
}

// limitConditionError names the condition that a calculation had to assume.
func limitConditionError(v *dfEnv, restore func(string) string) error {
	var relations []string
	if _, ok := dfTry(func() { _, relations = v.conditions() }); !ok || len(relations) == 0 {
		return errLimitCondition
	}
	for i, relation := range relations {
		relations[i] = restore(relation)
	}
	return &limitConditional{relations} // limit_cases.go
}

// limitIsAlgebraicIn reports whether expr depends on the variable only through + - * /, rational
// powers, sqrt, cbrt and abs. roots is set when one of the last four is not a whole power.
func limitIsAlgebraicIn(expr ast.Expr, variable string, roots *bool) bool {
	if !containsVariable(expr, variable) {
		return true
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) && limitIsAlgebraicIn(n.Expr, variable, roots)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return limitIsAlgebraicIn(n.Left, variable, roots) && limitIsAlgebraicIn(n.Right, variable, roots)
		case ast.BinaryPow:
			q, ok := evalNumericRationalConstant(n.Right)
			bound := big.NewInt(limitMaxRootExponent)
			if !ok || q.Num().CmpAbs(bound) > 0 || q.Denom().Cmp(bound) > 0 {
				return false
			}
			*roots = *roots || !q.IsInt()
			return limitIsAlgebraicIn(n.Left, variable, roots)
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if name != "sqrt" && name != "cbrt" && !isAbsLikeName(name) {
			return false
		}
		*roots = true
		return limitIsAlgebraicIn(n.Args[0], variable, roots)
	}
	return false
}

// limitAtInfinityOfAbs is the limit of abs(u) at infinity from that of u: the absolute value is
// continuous, so it is abs(L) for a finite limit L, whatever the sign of L, and oo when u tends to oo or
// -oo. A limit of u that does not exist or was not found decides nothing.
func limitAtInfinityOfAbs(expr ast.Expr, variable string, isNegInfinity bool, traceCtx *limitTraceContext) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 || !isAbsLikeName(call.Callee.Name) || !containsVariable(call.Args[0], variable) {
		return "", false
	}
	inner, ok := limitAtInfinityOfAbs(call.Args[0], variable, isNegInfinity, nil)
	if !ok {
		var err error
		inner, err = limitAtInfinityString(limitNormalize(call.Args[0], variable), variable, isNegInfinity)
		if err != nil {
			return "", false
		}
	}
	out, ok := limitAbsOfLimit(inner)
	if ok {
		traceLimitStep(traceCtx, "Continuity of the absolute value", "The limit of abs(u) is the absolute value of the limit of u, "+inner+".", out)
	}
	return out, ok
}

// limitAbsOfLimit is the absolute value of a limit as the engine prints it.
func limitAbsOfLimit(text string) (string, bool) {
	switch text {
	case limitPositiveInfinity, limitNegativeInfinity:
		return limitPositiveInfinity, true
	case limitDoesNotExist, "":
		return "", false
	}
	value, err := parseStandaloneExpr(text)
	if err != nil {
		return "", false
	}
	if q, ok := evalNumericRationalConstant(value); ok {
		return new(big.Rat).Abs(q).RatString(), true
	}
	if limitHasParameter(value) {
		if !realOnRealLine(value, nil) {
			return "", false
		}
		return formatExpr(ast.NewCall("abs", value)), true
	}
	if isProvablyRealValuedExpr(value) {
		if sign, err := realExprSign(value); err == nil && sign > 0 {
			return text, true
		}
	}
	value = simplifyAbsLikeASTArg(value)
	out := formatExpr(value)
	v := newDfEnv()
	dfTry(func() { out = v.format(v.fromAST(value)) })
	return out, true
}

// limitHasParameter reports whether a limit depends on a symbol. E, Pi and PI are symbols here, which
// may be 0 or negative: only e and pi are the constants.
func limitHasParameter(value ast.Expr) bool {
	names := map[string]bool{}
	collectSymbolNames(value, names)
	for name := range names {
		if name != "e" && name != "pi" && !isImaginaryUnitSymbolName(name) {
			return true
		}
	}
	return false
}

// limitStepText is what the steps say about a limit found by an expansion.
type limitStepText struct{ title, description string }

var limitExpansionStep = limitStepText{"Expansion in fractional powers",
	"Divided by the leading power under each root, with the sign of the variable, and expanded every root on its principal branch."}

// limitWithExpansion is a limit at a finite point by the rules, or else by expansion. The rules without
// the series search come first, so that a limit they find keeps its form. The series search comes last:
// it can take long, and it finds no function that has only an expansion in fractional powers.
func limitWithExpansion(traceCtx *limitTraceContext, rules func(*limitTraceContext) (string, error), expansion func() (string, limitStepText, error)) (string, error) {
	if traceCtx != nil && traceCtx.disableComplexHeuristics { // the probe of laurent_series.go
		return rules(traceCtx)
	}
	expanded, step, expansionErr := expansion()
	notReal := errors.Is(expansionErr, errLimitNotReal)
	if expansionErr != nil && !notReal {
		out, err := rules(traceCtx)
		if err != nil && errors.Is(expansionErr, errLimitCondition) {
			err = expansionErr // a condition says more than "undetermined"
		}
		return out, err
	}
	fast := limitTraceContext{}
	if traceCtx != nil {
		fast = *traceCtx
	}
	fast.disableSeriesFallback = true
	if out, err := rules(&fast); err == nil {
		return out, nil
	}
	if notReal {
		return "", expansionErr
	}
	traceLimitStep(traceCtx, step.title, step.description, expanded)
	return expanded, nil
}
