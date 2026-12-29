package polynomial

import (
	"math/big"
	"slices"
	"sort"
	"strings"

	"ferratica/ast"
)

// The rules behind a derivative, for `diff --steps`.
//
// diffStepWalker goes down an expression by the rules that standaloneRealDiff applies. What a step
// states is always the derivative that this differentiator gives for that part, printed as diff prints
// it, so the step at the top states the result of diff itself. Every rule is checked: the derivatives of
// the parts, combined by the rule, must be the stated one (sameDerivative). Where one is not, or where
// the derivative was not found by these rules, DiffSteps gives nothing: a wrong step is worse than none.
//
// WITHOUT STEPS: a function without a definition; floor, ceiling, round, trunc, frac, mod, sign and
// heaviside, which jump; re, im, conjugate and the absolute value of what is not known to be real, which
// obey no chain rule (abs_derivative.go); a function of which two arguments hold the variable; a function
// by cases inside another expression, or in several variables; lists and matrices; and an expression with
// more than diffStepsMaxNodes parts.

// diffStepsMaxNodes bounds the steps of one request (CLAUDE.md §7: past it there are no steps, never
// some of them). The correct version would have no bound but time.
const diffStepsMaxNodes = 2000

// The rules, as DiffStep.Rule names them.
const (
	DiffRuleConstant       = "constant"
	DiffRuleVariable       = "variable"
	DiffRuleConstantFactor = "constant_factor"
	DiffRuleSum            = "sum"
	DiffRuleProduct        = "product"
	DiffRuleQuotient       = "quotient"
	DiffRulePower          = "power"       // x^a, a without the variable
	DiffRuleExponential    = "exponential" // exp(x) and a^x
	DiffRuleChain          = "chain"
	DiffRuleTable          = "table" // a known function of the variable alone
	DiffRuleCases          = "cases"
	DiffRuleSimplify       = "simplify" // Result is Of, written another way
)

// DiffStep is one rule applied to one part of an expression: the derivative of Of is Result.
type DiffStep struct {
	Rule string `json:"rule"`
	// Variable is that of the derivative, on the entries of the list only.
	Variable string `json:"variable,omitempty"`
	// Condition is where a child of a step by cases holds; the last case may have none.
	Condition string `json:"condition,omitempty"`
	Of        string `json:"of"`
	OfLaTeX   string `json:"of_latex,omitempty"`
	// Rewritten is Of in the form that the rule was applied to, where that is another one:
	// exp(x*log(x)) for x^x.
	Rewritten      string `json:"rewritten,omitempty"`
	RewrittenLaTeX string `json:"rewritten_latex,omitempty"`
	// Factor is that of constant_factor.
	Factor      string `json:"factor,omitempty"`
	FactorLaTeX string `json:"factor_latex,omitempty"`
	// Outer and Inner are those of chain, and InnerName the symbol that stands for Inner in Outer.
	InnerName   string        `json:"inner_name,omitempty"`
	Outer       *DiffStepPart `json:"outer,omitempty"`
	Inner       *DiffStepPart `json:"inner,omitempty"`
	Result      string        `json:"result"`
	ResultLaTeX string        `json:"result_latex,omitempty"`
	Children    []*DiffStep   `json:"children,omitempty"`
}

// DiffStepPart is a function and its derivative.
type DiffStepPart struct {
	Function        string `json:"function"`
	FunctionLaTeX   string `json:"function_latex,omitempty"`
	Derivative      string `json:"derivative"`
	DerivativeLaTeX string `json:"derivative_latex,omitempty"`
}

// DiffSteps are the steps to result, which DiffPartialString gave for expr and these variables: a step
// for each derivative, in the order of variables, and after it one of DiffRuleSimplify where the engine
// printed the derivative in another form. It is nil where there are none to show.
func DiffSteps(expr string, variables []string, result string) []*DiffStep {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil || len(variables) == 0 {
		return nil
	}
	w := &diffStepWalker{}
	if len(variables) == 1 {
		step := w.top(parsed, variables[0])
		if step == nil || step.Result != result {
			return nil
		}
		return []*DiffStep{step}
	}
	if holdsCases(parsed) || !obeysDiffRules(parsed) {
		return nil
	}
	c, err := newDiffCollector([]ast.Expr{parsed}, variables)
	if err != nil {
		return nil
	}
	texts, err := c.successiveDerivatives(parsed, variables)
	if err != nil {
		return nil
	}
	texts[len(texts)-1] = result
	var steps []*DiffStep
	for i, variable := range variables {
		step := w.top(parsed, variable)
		if step == nil {
			return nil
		}
		steps = append(steps, step)
		if parsed, err = parseStandaloneExpr(texts[i]); err != nil {
			return nil
		}
		if step.Result != texts[i] {
			before, err := parseStandaloneExpr(step.Result)
			if err != nil || !sameDerivative(before, parsed) {
				return nil
			}
			simplified := DiffSimplifyStep(step.Result, texts[i])
			simplified.Variable = variable
			steps = append(steps, simplified)
		}
	}
	return steps
}

// DiffSimplifyStep is the step that writes a derivative another way.
func DiffSimplifyStep(from, to string) *DiffStep {
	step := &DiffStep{Rule: DiffRuleSimplify, Of: from, Result: to}
	step.OfLaTeX, _ = ResultLaTeX(from)
	step.ResultLaTeX, _ = ResultLaTeX(to)
	return step
}

// successiveDerivatives are the texts of the derivatives in the first variable, the first two, and so on.
func (c *dcCollector) successiveDerivatives(e ast.Expr, variables []string) (texts []string, err error) {
	defer dcGuard(&err)
	s := c.read(diffRadicalForm(e))
	for _, v := range variables {
		s = c.diff(s, v)
		texts = append(texts, c.text(s))
	}
	return texts, nil
}

// diffStepWalker counts the steps it makes, and knows the symbols of the whole expression.
type diffStepWalker struct {
	nodes int
	names map[string]bool
}

// obeysDiffRules reports that e, which has no cases, calls no function without a definition and none
// whose derivative is a distribution.
func obeysDiffRules(e ast.Expr) bool {
	return !diffNeedsCollector(e) && !diffHoldsList(e) && !holdsCall(e, func(c *ast.CallExpr) bool {
		return c.Callee != nil && (isSignLikeName(c.Callee.Name) || strings.EqualFold(c.Callee.Name, "heaviside"))
	})
}

// top is the step of a whole expression, nil where it has none.
func (w *diffStepWalker) top(e ast.Expr, variable string) *DiffStep {
	e = mapExprAST(e, func(n ast.Expr) ast.Expr {
		if u, ok := n.(*ast.UnaryExpr); ok && u.Op == ast.UnaryPlus {
			return u.Expr
		}
		return n
	})
	if diffHoldsSteps(e, []string{variable}) {
		return nil
	}
	w.names = map[string]bool{variable: true}
	collectSymbolNames(e, w.names)
	var step *DiffStep
	form, rewritten := e, false
	if call, ok := e.(*ast.CallExpr); ok && slices.Contains([]string{"max", "min"}, stepFunctionName(call)) && containsVariable(e, variable) {
		form, rewritten = stepsAsCases(e, "max", "min")
	}
	switch call, ok := form.(*ast.CallExpr); {
	case ok && ast.IsPiecewiseCall(call):
		if step = w.cases(call, variable); step != nil {
			step.setOf(e)
			if rewritten {
				step.setRewritten(form)
			}
		}
	case !holdsCases(form) && obeysDiffRules(form):
		step, _ = w.walk(form, variable)
	}
	if step != nil {
		step.Variable = variable
	}
	return step
}

func (s *DiffStep) setOf(e ast.Expr) {
	s.Of = diffStepText(e)
	s.OfLaTeX, _ = ResultLaTeX(s.Of)
}

func (s *DiffStep) setRewritten(e ast.Expr) {
	s.Rewritten = diffStepText(e)
	s.RewrittenLaTeX, _ = ResultLaTeX(s.Rewritten)
}

// diffStepText prints an expression as it stands.
func diffStepText(e ast.Expr) string {
	var b strings.Builder
	if holdsCases(e) || ast.IsCondition(e) || !writeTidyDisplay(&b, e, tidyCtxLowest) {
		return ast.Format(e)
	}
	return b.String()
}

func diffStepPart(e, derivative ast.Expr) *DiffStepPart {
	p := &DiffStepPart{Function: diffStepText(e), Derivative: diffDisplayText(derivative)}
	p.FunctionLaTeX, _ = ResultLaTeX(p.Function)
	p.DerivativeLaTeX, _ = ResultLaTeX(p.Derivative)
	return p
}

// diffDisplayText prints a derivative as diffEntryByRules does.
func diffDisplayText(d ast.Expr) string {
	return TidyDisplayString(ast.Format(rewriteNeutralElements(d)))
}

// engineDerivative is the derivative that diff prints (diffExprText), before printing.
func engineDerivative(e ast.Expr, variable string) (ast.Expr, bool) {
	d, err := standaloneRealDiff{generalPower: true, complexAbs: true}.diff(diffRadicalForm(e), variable)
	return d, err == nil
}

// walk is the step of e and the engine's derivative of it. The step is nil when e, or a part of it, has none.
func (w *diffStepWalker) walk(e ast.Expr, variable string) (*DiffStep, ast.Expr) {
	if w.nodes++; w.nodes > diffStepsMaxNodes {
		return nil, nil
	}
	derivative, ok := engineDerivative(e, variable)
	if !ok {
		return nil, nil
	}
	step, combined := w.rule(e, variable)
	if step == nil || combined != nil && !sameDerivative(combined, derivative) {
		return nil, nil
	}
	step.setOf(e)
	step.Result = diffDisplayText(derivative)
	step.ResultLaTeX, _ = ResultLaTeX(step.Result)
	return step, derivative
}

// rule is the step without Of and Result, and the derivative that the rule makes of those of the parts:
// nil for the rules without parts, whose derivative is the engine's by definition.
func (w *diffStepWalker) rule(e ast.Expr, variable string) (*DiffStep, ast.Expr) {
	if !containsVariable(e, variable) {
		return &DiffStep{Rule: DiffRuleConstant}, nil
	}
	if constants, varying := constantFactors(e, variable); len(constants) > 0 {
		factor := productAST(constants)
		child, d := w.walk(productAST(varying), variable)
		if child == nil {
			return nil, nil
		}
		step := &DiffStep{Rule: DiffRuleConstantFactor, Factor: TidyDisplayString(ast.Format(factor)), Children: []*DiffStep{child}}
		step.FactorLaTeX, _ = ResultLaTeX(step.Factor)
		return step, ast.NewMul(factor, d)
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return &DiffStep{Rule: DiffRuleVariable}, nil
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return w.sum(n, variable)
		case ast.BinaryMul:
			return w.product(n, variable)
		case ast.BinaryDiv:
			return w.quotient(n, variable)
		case ast.BinaryPow:
			return w.power(n, variable)
		}
	case *ast.CallExpr:
		return w.call(n, variable)
	}
	return nil, nil
}

// constantFactors splits a product, a quotient by a constant or a negation into the factors with and
// without the variable.
func constantFactors(e ast.Expr, variable string) (constants, varying []ast.Expr) {
	if !containsVariable(e, variable) {
		return []ast.Expr{e}, nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		constants, varying = constantFactors(n.Expr, variable)
		return append([]ast.Expr{ast.NewNumberLiteral(big.NewRat(-1, 1))}, constants...), varying
	case *ast.BinaryExpr:
		switch {
		case n.Op == ast.BinaryMul:
			constants, varying = constantFactors(n.Left, variable)
			c, v := constantFactors(n.Right, variable)
			return append(constants, c...), append(varying, v...)
		case n.Op == ast.BinaryDiv && !containsVariable(n.Right, variable):
			constants, varying = constantFactors(n.Left, variable)
			return append(constants, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), n.Right)), varying
		}
	}
	return nil, []ast.Expr{e}
}

// diffTerm is a term of a sum, or one that is subtracted.
type diffTerm struct {
	expr  ast.Expr
	minus bool
}

func diffTerms(e ast.Expr, minus bool) []diffTerm {
	if n, ok := e.(*ast.BinaryExpr); ok && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
		return append(diffTerms(n.Left, minus), diffTerms(n.Right, minus != (n.Op == ast.BinarySub))...)
	}
	return []diffTerm{{e, minus}}
}

func addTerm(sum ast.Expr, t diffTerm) ast.Expr {
	switch {
	case sum == nil && t.minus:
		return negateExpr(t.expr)
	case sum == nil:
		return t.expr
	case t.minus:
		return ast.NewSub(sum, t.expr)
	}
	return ast.NewAdd(sum, t.expr)
}

// sum differentiates the terms one by one, and those without the variable together.
func (w *diffStepWalker) sum(e ast.Expr, variable string) (*DiffStep, ast.Expr) {
	step := &DiffStep{Rule: DiffRuleSum}
	var constant, combined ast.Expr
	at := 0 // where the constant term stands
	for _, t := range diffTerms(e, false) {
		if !containsVariable(t.expr, variable) {
			if constant == nil {
				at = len(step.Children)
			}
			constant = addTerm(constant, t)
			continue
		}
		child, d := w.walk(t.expr, variable)
		if child == nil {
			return nil, nil
		}
		step.Children = append(step.Children, child)
		combined = addTerm(combined, diffTerm{d, t.minus})
	}
	if constant != nil {
		child, _ := w.walk(constant, variable)
		if child == nil {
			return nil, nil
		}
		step.Children = slices.Insert(step.Children, at, child)
	}
	return step, combined
}

func (w *diffStepWalker) product(e ast.Expr, variable string) (*DiffStep, ast.Expr) {
	_, factors := constantFactors(e, variable)
	step := &DiffStep{Rule: DiffRuleProduct}
	var combined ast.Expr
	for i, f := range factors {
		child, d := w.walk(f, variable)
		if child == nil {
			return nil, nil
		}
		step.Children = append(step.Children, child)
		term := slices.Clone(factors)
		term[i] = d
		combined = addTerm(combined, diffTerm{expr: productAST(term)})
	}
	return step, combined
}

func (w *diffStepWalker) quotient(n *ast.BinaryExpr, variable string) (*DiffStep, ast.Expr) {
	above, da := w.walk(n.Left, variable)
	if above == nil {
		return nil, nil
	}
	below, db := w.walk(n.Right, variable)
	if below == nil {
		return nil, nil
	}
	square := ast.NewPower(n.Right, ast.NewNumberLiteral(big.NewRat(2, 1)))
	return &DiffStep{Rule: DiffRuleQuotient, Children: []*DiffStep{above, below}},
		ast.NewDiv(ast.NewSub(ast.NewMul(da, n.Right), ast.NewMul(n.Left, db)), square)
}

func (w *diffStepWalker) power(n *ast.BinaryExpr, variable string) (*DiffStep, ast.Expr) {
	switch below, above := containsVariable(n.Left, variable), containsVariable(n.Right, variable); {
	case below && above:
		inner := ast.NewMul(n.Right, ast.NewCall("log", n.Left))
		step, combined := w.chain(func(u ast.Expr) ast.Expr { return ast.NewCall("exp", u) }, inner, variable)
		if step != nil {
			step.setRewritten(ast.NewCall("exp", inner))
		}
		return step, combined
	case below && isSymbolNamed(n.Left, variable):
		return &DiffStep{Rule: DiffRulePower}, nil
	case below:
		return w.chain(func(u ast.Expr) ast.Expr { return ast.NewPower(u, n.Right) }, n.Left, variable)
	case isSymbolNamed(n.Right, variable):
		return &DiffStep{Rule: DiffRuleExponential}, nil
	}
	return w.chain(func(u ast.Expr) ast.Expr { return ast.NewPower(n.Left, u) }, n.Right, variable)
}

func (w *diffStepWalker) call(n *ast.CallExpr, variable string) (*DiffStep, ast.Expr) {
	if n.Callee == nil || needsRealVariableRules(n, variable) {
		return nil, nil
	}
	if strings.EqualFold(n.Callee.Name, "cbrt") {
		form := rewriteCbrtCallsToPowers(n)
		step, combined := w.rule(form, variable)
		if step != nil {
			step.setRewritten(form)
		}
		return step, combined
	}
	at := -1
	for i, a := range n.Args {
		if !containsVariable(a, variable) {
			continue
		}
		if at >= 0 {
			return nil, nil
		}
		at = i
	}
	if isSymbolNamed(n.Args[at], variable) {
		if strings.EqualFold(n.Callee.Name, "exp") {
			return &DiffStep{Rule: DiffRuleExponential}, nil
		}
		return &DiffStep{Rule: DiffRuleTable}, nil
	}
	return w.chain(func(u ast.Expr) ast.Expr {
		args := slices.Clone(n.Args)
		args[at] = u
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}, n.Args[at], variable)
}

// chain is the step of outer(inner). The derivative of outer is the engine's, in a symbol of its own.
func (w *diffStepWalker) chain(outer func(ast.Expr) ast.Expr, inner ast.Expr, variable string) (*DiffStep, ast.Expr) {
	child, di := w.walk(inner, variable)
	if child == nil {
		return nil, nil
	}
	name := "u"
	for _, other := range []string{"v", "w", "t", "s"} {
		if w.names[name] {
			name = other
		}
	}
	for w.names[name] {
		name += "u"
	}
	f := outer(ast.NewVariable(name))
	df, ok := engineDerivative(f, name)
	if !ok {
		return nil, nil
	}
	return &DiffStep{Rule: DiffRuleChain, InnerName: name, Outer: diffStepPart(f, df), Inner: diffStepPart(inner, di), Children: []*DiffStep{child}},
		ast.NewMul(substituteSymbolAST(df, name, inner), di)
}

// cases is the step of a function by cases: the derivative of each value, where its condition holds.
func (w *diffStepWalker) cases(call *ast.CallExpr, variable string) *DiffStep {
	step := &DiffStep{Rule: DiffRuleCases}
	var derivatives []ast.Case
	for _, c := range ast.PiecewiseCases(call) {
		if holdsCases(c.Value) || !obeysDiffRules(c.Value) || holdsCall(c.Value, func(c *ast.CallExpr) bool { return slices.Contains([]string{"max", "min"}, stepFunctionName(c)) }) {
			return nil
		}
		child, d := w.walk(c.Value, variable)
		if child == nil {
			return nil
		}
		if c.Condition != nil {
			child.Condition = diffStepText(c.Condition)
		}
		step.Children = append(step.Children, child)
		derivatives = append(derivatives, ast.Case{Value: d, Condition: c.Condition})
	}
	text, _, err := diffByCases(call, []string{variable})
	if err != nil {
		return nil
	}
	result, err := parseStandaloneExpr(text)
	if err != nil || !agreeAtPoints(ast.NewPiecewise(derivatives), result) {
		return nil
	}
	step.Result = text
	step.ResultLaTeX, _ = ResultLaTeX(text)
	return step
}

// sameDerivative checks that two expressions are the same function: by their texts, by the identities of
// diff_collect.go, or else by their values at a few points. The last is no proof. It guards the rules above,
// each of which is an identity, against a wrong reading of the expression.
func sameDerivative(a, b ast.Expr) bool {
	if diffDisplayText(a) == diffDisplayText(b) {
		return true
	}
	if zero, err := collectedDifferenceIsZero(a, b); err == nil && zero {
		return true
	}
	return agreeAtPoints(a, b)
}

func collectedDifferenceIsZero(a, b ast.Expr) (zero bool, err error) {
	c, err := newDiffCollector([]ast.Expr{a, b}, nil)
	if err != nil {
		return false, err
	}
	defer dcGuard(&err)
	return c.plus(c.read(diffRadicalForm(a)), c.read(diffRadicalForm(b)), big.NewRat(-1, 1)).isZero(), nil
}

const (
	diffStepsDigits    = 20 // of the values that are compared
	diffStepsMinPoints = 3  // where both expressions have a value
)

// agreeAtPoints compares two expressions at real points on both sides of 0, to 12 digits.
func agreeAtPoints(a, b ast.Expr) bool {
	first, err := NewDigitsEvaluator(ast.Format(a), "")
	if err != nil {
		return false
	}
	second, err := NewDigitsEvaluator(ast.Format(b), "")
	if err != nil {
		return false
	}
	names := map[string]bool{}
	collectSymbolNames(a, names)
	collectSymbolNames(b, names)
	symbols := make([]string, 0, len(names))
	for name := range names {
		if !diffConstantName(name) {
			symbols = append(symbols, name)
		}
	}
	sort.Strings(symbols)
	found := 0
	for i, x := range []int64{137, 41, 283, -59, 719, -311, 1097, -907} {
		point := map[string]Coordinate{}
		for j, name := range symbols {
			value := big.NewRat(x+int64(37*j*(i+1)), int64(100+7*j))
			point[name] = Coordinate{expr: ast.NewNumberLiteral(value)}
		}
		switch same, both := sameValue(first.Eval(point, diffStepsDigits), second.Eval(point, diffStepsDigits)); {
		case both && !same:
			return false
		case both:
			found++
		}
	}
	return found >= diffStepsMinPoints
}

func sameValue(a, b DigitsValue) (same, both bool) {
	if a.Kind != ValueFound || b.Kind != ValueFound {
		return false, false
	}
	size, distance := new(big.Float), new(big.Float)
	for _, part := range [][2]string{{a.Re, b.Re}, {a.Im, b.Im}} {
		x, _, errX := big.ParseFloat(part[0], 10, 128, big.ToNearestEven)
		y, _, errY := big.ParseFloat(part[1], 10, 128, big.ToNearestEven)
		if errX != nil || errY != nil {
			return false, false
		}
		for _, v := range []*big.Float{x, y} {
			if v := new(big.Float).Abs(v); v.Cmp(size) > 0 {
				size = v
			}
		}
		if d := new(big.Float).Sub(x, y); d.Abs(d).Cmp(distance) > 0 {
			distance = d
		}
	}
	return distance.Cmp(size.Mul(size, big.NewFloat(1e-12))) <= 0, true
}

// RenderDiffSteps writes the steps as text, a line for each, the parts below the whole.
func RenderDiffSteps(steps []*DiffStep) string {
	var b strings.Builder
	var write func(s *DiffStep, variable, pad string)
	write = func(s *DiffStep, variable, pad string) {
		b.WriteString(pad + strings.ReplaceAll(s.Rule, "_", " ") + ": ")
		if s.Rule == DiffRuleSimplify {
			b.WriteString(s.Of + " = " + s.Result + "\n")
			return
		}
		b.WriteString("d/d" + variable + " [" + s.Of + "] = " + s.Result)
		if s.Condition != "" {
			b.WriteString(" where " + s.Condition)
		}
		b.WriteString("\n")
		if s.Rewritten != "" {
			b.WriteString(pad + "  written as " + s.Rewritten + "\n")
		}
		if s.Factor != "" {
			b.WriteString(pad + "  factor " + s.Factor + "\n")
		}
		if s.Outer != nil {
			b.WriteString(pad + "  outer: d/d" + s.InnerName + " [" + s.Outer.Function + "] = " + s.Outer.Derivative + "\n")
			b.WriteString(pad + "  inner: " + s.InnerName + " = " + s.Inner.Function + ", d/d" + variable + " = " + s.Inner.Derivative + "\n")
		}
		for _, c := range s.Children {
			write(c, variable, pad+"  ")
		}
	}
	for _, s := range steps {
		write(s, s.Variable, "")
	}
	return b.String()
}
