package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Series, Laplace transforms, sums, vector derivatives and rewritings of functions by cases.

// ---- one operation on each value ----

// MapCasesString applies an operation to an expression, and to each value of one that holds functions
// by cases. The conditions stay as they are.
func MapCasesString(expr string, operation func(string) (string, error)) (string, error) {
	e, ok := readCases(expr)
	if !ok {
		return operation(expr)
	}
	cases, err := pwLift(e, decideConstants)
	if err != nil {
		return "", err
	}
	for i, c := range cases {
		if c.value == nil {
			continue
		}
		text, err := operation(ast.Format(c.value))
		if err != nil {
			return "", fmt.Errorf("in the case %s: %w", ast.Format(c.value), err)
		}
		if cases[i].value, err = parseStandaloneExpr(text); err != nil {
			return "", fmt.Errorf("the result %s in the case %s could not be read back: %w", text, ast.Format(c.value), err)
		}
	}
	return pwText(casesExpression(joinCases(cases)), decideConstants)
}

// ---- series ----

// caseAround is the value of e on a neighbourhood of the point. It is an error when the cases change at
// the point, or when that is not decided.
func caseAround(e ast.Expr, variable, pointExpr string) (value ast.Expr, err error) {
	kind, _, err := parseLimitPoint(pointExpr, variable)
	if err != nil {
		return nil, err
	}
	if kind != limitPointFinite {
		if value = valueBeside(e, variable, pointExpr, "", kind); value == nil {
			return nil, fmt.Errorf("the case that applies near %s is not known", pointExpr)
		}
		return value, nil
	}
	err = fmt.Errorf("the case that applies around %s = %s is not known", variable, pointExpr)
	withoutAssumptions([]string{variable}, func() {
		v := newPwEnv()
		var p *dfForm
		var r dfRange
		if _, ok := dfTry(func() {
			var read bool
			if p, read = v.readForm(pointExpr); !read || p.isConstant() && !v.isReal(p) {
				v.fail("the point is not real")
			}
			one := dfRatForm(big.NewRat(1, 1))
			r = dfRange{v.sub(p, one), v.add(p, one)}
		}); !ok {
			return
		}
		line, why := cutLine(v, e, variable, r, p)
		if line == nil {
			err = fmt.Errorf("%w: %s", err, why)
			return
		}
		cells := line.merged(false)
		for i := 0; i < len(cells); i += 2 {
			c := cells[i]
			if v.sub(p, c.r.lo).isZero() || v.sub(p, c.r.hi).isZero() {
				err = fmt.Errorf("the cases change at %s = %s", variable, strings.TrimSpace(pointExpr))
				return
			}
			if v.contains(c.r, p) {
				if value = c.value; value == nil {
					err = fmt.Errorf("the function is undefined around %s = %s", variable, strings.TrimSpace(pointExpr))
				} else {
					err = nil
				}
				return
			}
		}
	})
	return value, err
}

func seriesByCases(e ast.Expr, variable, pointExpr, orderExpr string) (text string, ramification int, err error) {
	value, err := caseAround(e, variable, pointExpr)
	if err != nil {
		return "", 1, fmt.Errorf("no series: %w", err)
	}
	if !containsVariable(value, variable) {
		return ast.Format(value), 1, nil
	}
	return SeriesFractionalString(ast.Format(value), variable, pointExpr, orderExpr)
}

// ---- Laplace transforms ----

// laplaceByCases is the transform of a function by cases of t > 0. With the values f_0, f_1, ... on the
// intervals between 0 < p_1 < p_2 < ..., the function is f_0 + the sum of (f_k - f_(k-1))(t) for t > p_k,
// and the transform of g(t) for t > p is exp(-p*s) times that of g(t + p) (the second shift theorem).
// Each f_k - f_(k-1) is then used beyond the end of its case, so it must be continuous there.
func laplaceByCases(e ast.Expr, timeVar, transformVar string) (result string, err error) {
	withoutAssumptions([]string{timeVar}, func() {
		v := newPwEnv()
		line, why := cutLine(v, e, timeVar, dfRange{lo: dfRatForm(new(big.Rat))})
		if line == nil {
			err = fmt.Errorf("no transform by cases: %s", why)
			return
		}
		cells := line.merged(true)
		var terms []string
		var before ast.Expr
		for i := 0; i < len(cells); i += 2 {
			c := cells[i]
			if c.value == nil {
				err = fmt.Errorf("the function is undefined on part of %s > 0", timeVar)
				return
			}
			if i+2 < len(cells) && !continuousBeyond(c.value, timeVar, c.r) {
				err = fmt.Errorf("no transform by cases: %s was not shown to be continuous for all %s > %s", ast.Format(c.value), timeVar, v.format(c.r.lo))
				return
			}
			jump, factor := c.value, ""
			if before != nil {
				start := v.constantAST(c.r.lo)
				jump = substituteSymbolAST(ast.NewSub(c.value, before), timeVar, ast.NewAdd(ast.NewVariable(timeVar), start))
				factor = fmt.Sprintf("exp(-(%s)*%s)*", ast.Format(start), transformVar)
			}
			text := ast.Format(jump)
			if before != nil {
				text = ast.Format(splitOffsets(v, jump, timeVar))
			}
			text = plainForm(text)
			before = c.value
			if text == "0" {
				continue
			}
			var one string
			if one, err = laplaceTermwise(text, timeVar, transformVar); err != nil {
				return
			}
			terms = append(terms, factor+"("+one+")")
		}
		if len(terms) == 0 {
			result = "0"
			return
		}
		result = strings.Join(terms, "+")
		if simple, simpleErr := SimplifyExactString(result); simpleErr == nil && len(simple) <= len(result) {
			result = simple
		}
		result = TidyDisplayString(result)
	})
	return result, err
}

// laplaceTermwise adds the transforms of the terms, when that is shorter than the transform of the sum.
//
// Constants such as sin(1) are symbols meanwhile: the simplifier would write them by tan(1/2).
func laplaceTermwise(text, timeVar, transformVar string) (string, error) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return "", err
	}
	names := map[string]bool{timeVar: true, transformVar: true}
	collectSymbolNames(parsed, names)
	constants := map[string]string{}
	text = ast.Format(mapExprAST(parsed, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || c.Callee == nil || !slices.Contains([]string{"sin", "cos", "sinh", "cosh", "exp"}, c.Callee.Name) {
			return n
		}
		symbols := map[string]bool{}
		collectSymbolNames(c, symbols)
		if len(symbols) > 0 {
			return n
		}
		own := ast.Format(c)
		for name, value := range constants {
			if value == own {
				return ast.NewVariable(name)
			}
		}
		name := ""
		for i := len(constants); name == "" || names[name]; i++ {
			name = fmt.Sprintf("constant%d", i)
		}
		names[name], constants[name] = true, own
		return ast.NewVariable(name)
	}))
	out, err := laplaceSum(text, timeVar, transformVar)
	if err != nil || len(constants) == 0 {
		return out, err
	}
	return SubsExprString(out, constants)
}

func laplaceSum(text, timeVar, transformVar string) (string, error) {
	whole, wholeErr := LaplaceString(text, timeVar, transformVar)
	terms := dsolveAdditiveTerms(text)
	if len(terms) < 2 {
		return whole, wholeErr
	}
	parts := make([]string, len(terms))
	for i, t := range terms {
		one, err := LaplaceString(ast.Format(t), timeVar, transformVar)
		if err != nil {
			return whole, wholeErr
		}
		parts[i] = "(" + one + ")"
	}
	if sum := plainForm(strings.Join(parts, "+")); wholeErr != nil || len(sum) < len(whole) {
		return sum, nil
	}
	return whole, nil
}

// plainForm is the shorter of the exact simplification and the sum in which like terms are collected.
// The simplifier writes sines and cosines of several arguments by the tangent of half of one, which no
// table has.
func plainForm(text string) string {
	if rest, ok := strings.CutPrefix(text, "0-"); ok {
		text = "-" + rest
	}
	best := text
	halves := func(s string) int { return strings.Count(s, "tan(") }
	better := func(candidate string) {
		if rest, ok := strings.CutPrefix(candidate, "0-"); ok {
			candidate = "-" + rest
		}
		if h, b := halves(candidate), halves(best); h < b || h == b && len(candidate) < len(best) {
			best = candidate
		}
	}
	if simple, err := SimplifyExactString(text); err == nil {
		better(simple)
	}
	if parsed, err := parseStandaloneExpr(text); err == nil {
		dfTry(func() {
			v := newDfEnv()
			better(v.format(v.fromAST(parsed)))
		})
	}
	return best
}

// splitOffsets writes sin, cos, sinh, cosh and exp of a*t + b by those of a*t and of b, which are the
// forms that the tables of transforms have.
func splitOffsets(v *dfEnv, e ast.Expr, variable string) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || c.Callee == nil || len(c.Args) != 1 {
			return n
		}
		split := map[string]string{
			"sin": "sin(U)*cos(B)+cos(U)*sin(B)", "cos": "cos(U)*cos(B)-sin(U)*sin(B)", "exp": "exp(U)*exp(B)",
			"sinh": "sinh(U)*cosh(B)+cosh(U)*sinh(B)", "cosh": "cosh(U)*cosh(B)+sinh(U)*sinh(B)",
		}[c.Callee.Name]
		if split == "" {
			return n
		}
		out := n
		dfTry(func() {
			slope, offset, linear := v.linearIn(v.fromAST(c.Args[0]), variable)
			if !linear || offset.isZero() || slope.isZero() {
				return
			}
			u := "(" + v.format(v.mul(slope, dfSymbolForm(variable))) + ")"
			text := strings.NewReplacer("(U)", u, "(B)", "("+v.format(offset)+")").Replace(split)
			if parsed, err := parseStandaloneExpr(text); err == nil {
				out = foldNumbersAndSteps(parsed)
			}
		})
		return out
	})
}

// continuousBeyond reports a value that is continuous on the interval and on everything above it.
func continuousBeyond(value ast.Expr, variable string, r dfRange) bool {
	if definiteExprEntireByStructure(value) {
		return true
	}
	continuous := false
	dfTry(func() {
		v := newPwEnv()
		v.facts.variable = variable
		f := v.substitute(v.fromAST(value), variable, dfSymbolForm(dfVariableName))
		if v.hasParameters(f) {
			return
		}
		list, blocked := v.criticalFunctions(f)
		if blocked != "" {
			return
		}
		from := dfRange{lo: r.lo}
		for _, c := range list {
			if len(v.zerosOn(c.g, from)) > 0 {
				return
			}
			if at := v.endValue(f, r.lo, 1); at.value == nil {
				return
			}
		}
		continuous = true
	})
	return continuous
}

// ---- sums ----

// sumCasesMaxTerms bounds the terms that are added one by one.
const sumCasesMaxTerms = sumDirectMaxTerms

// sumTermByTerm adds the terms of a finite sum with integer limits. Each is evaluated exactly.
func sumTermByTerm(e ast.Expr, k string, lo, hi int64) (string, error) {
	if hi < lo {
		return "", fmt.Errorf("the upper limit is below the lower one")
	}
	if hi-lo >= sumCasesMaxTerms {
		return "", fmt.Errorf("more than %d terms", sumCasesMaxTerms)
	}
	v := newPwEnv()
	total := new(big.Rat)
	var others []string // terms that are not rational numbers, with how often each comes
	count := map[string]int64{}
	for n := lo; n <= hi; n++ {
		term := substituteSymbolAST(e, k, ast.NewNumberLiteral(big.NewRat(n, 1)))
		term = foldNumbersAndSteps(pwReduce(term, func(c ast.Expr) pwTruth { return decideComparison(v, c) }))
		if q, im, ok := evalGaussianConstant(term); ok && q.im.Sign() == 0 && !im {
			total.Add(total, q.re)
			continue
		}
		if isPwUndefined(term) || exprMentionsSymbol(term, pwUndefinedName) || withoutValue(term) {
			return "", fmt.Errorf("the summand has no value at %s = %d", k, n)
		}
		text := ast.Format(term)
		if count[text]++; count[text] == 1 {
			others = append(others, text)
		}
	}
	if len(others) == 0 {
		return total.RatString(), nil
	}
	if len(others) > 200 {
		return "", errors.New("too many terms without a common form")
	}
	parts := []string{total.RatString()}
	for _, text := range others {
		parts = append(parts, fmt.Sprintf("%d*(%s)", count[text], text))
	}
	return SimplifyExactString(strings.Join(parts, "+"))
}

// stepSummand reads a summand with step functions, those that can be are written by cases.
func stepSummand(term string) (ast.Expr, bool) {
	e, err := parseStandaloneExpr(term)
	if err != nil || !holdsCall(e, func(c *ast.CallExpr) bool { return stepFunctionName(c) != "" }) {
		return nil, false
	}
	if cases, ok := stepsAsCases(e, "abs", "sign", "max", "min", "heaviside"); ok {
		return cases, true
	}
	return e, true
}

// sumByCases adds a summand with cases. With integer limits it adds the terms. For an upper limit oo, or
// one with a symbol, the terms up to the last point where a case changes are added, and the rest,
// where one value holds, is a sum without cases.
func sumByCases(e ast.Expr, k, lo, hi string) (*SumReport, error) {
	loAST, err := parseStandaloneExpr(lo)
	if err != nil {
		return nil, err
	}
	from := sumIntegerLiteral(loAST)
	if from == nil {
		return nil, fmt.Errorf("a summand by cases needs an integer lower limit")
	}
	infinite := sumIsInfinity(hi)
	if infinite < 0 {
		return nil, fmt.Errorf("an upper limit of -oo is not supported")
	}
	if infinite == 0 {
		hiAST, err := parseStandaloneExpr(hi)
		if err != nil {
			return nil, err
		}
		if to := sumIntegerLiteral(hiAST); to != nil {
			value, err := sumTermByTerm(e, k, *from, *to)
			if err != nil {
				return nil, err
			}
			return &SumReport{Result: value}, nil
		}
		if containsVariable(hiAST, k) {
			return nil, fmt.Errorf("the upper limit depends on the summation index %s", k)
		}
	}
	report := &SumReport{}
	withoutAssumptions([]string{k}, func() {
		v := newPwEnv()
		line, why := cutLine(v, e, k, dfRange{lo: dfRatForm(big.NewRat(*from-1, 1))})
		if line == nil {
			err = fmt.Errorf("no sum by cases: %s", why)
			return
		}
		last := line.merged(false)
		tail := last[len(last)-1]
		start := *from
		if tail.r.lo != nil && len(last) > 1 {
			n, ok := v.floorOf(tail.r.lo)
			if !ok || !n.IsInt64() || n.Int64()-*from >= sumCasesMaxTerms {
				err = fmt.Errorf("no sum by cases: the last point where the cases change was not placed between two integers")
				return
			}
			if after := n.Int64() + 1; after > start {
				start = after
			}
		}
		if tail.value == nil {
			err = fmt.Errorf("the summand is undefined for large %s", k)
			return
		}
		head := "0"
		if start > *from {
			if head, err = sumTermByTerm(e, k, *from, start-1); err != nil {
				return
			}
		}
		rest := &SumReport{Result: "0"}
		if infinite > 0 {
			rest.Convergence = SumConvergent
		}
		if !v.isZeroValue(tail.value) {
			if rest, err = SumClosedFormString(ast.Format(tail.value), k, fmt.Sprint(start), hi); err != nil {
				return
			}
		}
		*report = *rest
		if infinite == 0 && start > *from {
			report.Conditions = append(slices.Clone(rest.Conditions), fmt.Sprintf("%s >= %d", strings.TrimSpace(hi), start-1))
		}
		if head == "0" || rest.Convergence == SumDivergent || rest.Convergence == SumOscillating {
			return
		}
		report.Result = "(" + rest.Result + ")+(" + head + ")"
		if simple, simpleErr := SimplifyExactString(report.Result); simpleErr == nil {
			report.Result = simple
		}
	})
	if err != nil {
		return nil, err
	}
	return report, nil
}

// ---- gradient, hessian, jacobian ----

// FieldDerivatives are the derivatives of one or more functions, a row for each.
type FieldDerivatives struct {
	Rows [][]string
	// Excluded is that of DiffResult.
	Excluded []string
}

// fieldByEntries reports an expression that the collector of gradient cannot read as one function.
func fieldByEntries(e ast.Expr, vars []string) bool {
	return holdsCases(e) || diffHoldsSteps(e, vars) || holdsCall(e, func(c *ast.CallExpr) bool {
		name := stepFunctionName(c)
		return name == "max" || name == "min"
	})
}

func (f *FieldDerivatives) entry(e ast.Expr, vars ...string) (string, error) {
	vars = slices.Clone(vars)
	slices.Sort(vars)
	text, excluded, err := diffEntry(e, vars)
	if err != nil {
		return "", err
	}
	for _, p := range excluded {
		left, right, _ := strings.Cut(p, " = ")
		if !slices.Contains(f.Excluded, p) && !slices.Contains(f.Excluded, right+" = "+left) {
			f.Excluded = append(f.Excluded, p)
		}
	}
	// Neighbouring cases may have the same derivative.
	return MapCasesString(text, func(value string) (string, error) { return value, nil })
}

// JacobianByCases is JacobianStrings, and GradientStrings of one function, for functions by cases too.
func JacobianByCases(list string, vars []string) (*FieldDerivatives, error) {
	parsed, err := parseStandaloneExpr(list)
	if err != nil {
		return nil, err
	}
	entries := []ast.Expr{parsed}
	if call, ok := parsed.(*ast.CallExpr); ok && ast.IsListCall(call) {
		entries = call.Args
	}
	if !slices.ContainsFunc(entries, func(e ast.Expr) bool { return fieldByEntries(e, vars) }) {
		rows, err := JacobianStrings(list, vars)
		return &FieldDerivatives{Rows: rows}, err
	}
	out := &FieldDerivatives{}
	for _, e := range entries {
		if diffHoldsList(e) {
			return nil, fmt.Errorf("the entries of the list must be functions, not lists")
		}
		row := make([]string, len(vars))
		for i, x := range vars {
			if row[i], err = out.entry(e, x); err != nil {
				return nil, err
			}
		}
		out.Rows = append(out.Rows, row)
	}
	return out, nil
}

// GradientByCases is GradientStrings for functions by cases too: one row.
func GradientByCases(expr string, vars []string) (*FieldDerivatives, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	if !diffHoldsList(parsed) && fieldByEntries(parsed, vars) {
		return JacobianByCases(expr, vars)
	}
	row, err := GradientStrings(expr, vars)
	return &FieldDerivatives{Rows: [][]string{row}}, err
}

// HessianByCases is HessianStrings for functions by cases too. The mixed derivatives are computed once.
func HessianByCases(expr string, vars []string) (*FieldDerivatives, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	if diffHoldsList(parsed) || !fieldByEntries(parsed, vars) {
		rows, err := HessianStrings(expr, vars)
		return &FieldDerivatives{Rows: rows}, err
	}
	out := &FieldDerivatives{Rows: make([][]string, len(vars))}
	for i := range vars {
		out.Rows[i] = make([]string, len(vars))
		for j := range vars {
			if j < i {
				out.Rows[i][j] = out.Rows[j][i]
			} else if out.Rows[i][j], err = out.entry(parsed, vars[i], vars[j]); err != nil {
				return nil, err
			}
		}
	}
	return out, nil
}
