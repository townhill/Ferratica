package polynomial

import (
	"ferratica/ast"
	"fmt"
	"strings"
)

type affineComplexForm struct {
	coeff    *complexConstExpr
	constant *complexConstExpr
}

type complexRestrictionKind int

const (
	restrictNonZero complexRestrictionKind = iota
	restrictNotInNonPositiveRealAxis
	restrictNotInNegativeRealAxis
)

type complexRestriction struct {
	kind complexRestrictionKind
	expr ast.Expr
}

type complexRegion struct {
	variable     string
	restrictions []complexRestriction
}

func newComplexRegion(variable string) complexRegion {
	return complexRegion{variable: variable}
}

func (r *complexRegion) add(kind complexRestrictionKind, expr ast.Expr) {
	if r == nil || expr == nil {
		return
	}
	key := fmt.Sprintf("%d:%s", kind, ast.Format(expr))
	for _, existing := range r.restrictions {
		if fmt.Sprintf("%d:%s", existing.kind, ast.Format(existing.expr)) == key {
			return
		}
	}
	r.restrictions = append(r.restrictions, complexRestriction{
		kind: kind,
		expr: cloneExprAST(expr),
	})
}

func (r *complexRegion) merge(other complexRegion) {
	if r == nil {
		return
	}
	for _, restriction := range other.restrictions {
		r.add(restriction.kind, restriction.expr)
	}
}

func formatStandaloneSetExpr(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	rendered := ast.Format(rewriteNeutralElements(cloneExprAST(expr)))
	return FinalizeOutput(rendered, OutputFinalizeOptions{
		Variable:                      variable,
		ApplyLegacyTrigSimplification: true,
		PreserveAdditiveConstants:     true,
	})
}

func isNamedVariable(expr ast.Expr, variable string) bool {
	sym, ok := expr.(*ast.Symbol)
	return ok && sym != nil && sym.Name == variable
}

func restrictionClauseText(kind complexRestrictionKind, expr ast.Expr, variable string) string {
	if text, ok := describeAffineBranchRestriction(kind, expr, variable); ok {
		return text
	}
	exprText := formatStandaloneSetExpr(expr, variable)
	switch kind {
	case restrictNonZero:
		return exprText + " != 0"
	case restrictNotInNonPositiveRealAxis:
		return exprText + " not in {x in R : x <= 0}"
	case restrictNotInNegativeRealAxis:
		return exprText + " not in {x in R : x < 0}"
	default:
		return exprText
	}
}

func complexUnitKey(cc *complexConstExpr) string {
	if cc == nil {
		return ""
	}
	re := realExprCanonicalString(cc.Re)
	im := realExprCanonicalString(cc.Im)
	switch {
	case re == "1" && im == "0":
		return "1"
	case re == "-1" && im == "0":
		return "-1"
	case re == "0" && im == "1":
		return "i"
	case re == "0" && im == "-1":
		return "-i"
	default:
		return ""
	}
}

func complexIsZeroExpr(cc *complexConstExpr) bool {
	if cc == nil {
		return true
	}
	return isZeroStandaloneRealExpr(cc.Re) && isZeroStandaloneRealExpr(cc.Im)
}

func extractAffineComplexForm(expr ast.Expr, variable string) (affineComplexForm, bool) {
	if expr == nil {
		return affineComplexForm{}, false
	}
	if isNamedVariable(expr, variable) {
		return affineComplexForm{
			coeff:    &complexConstExpr{Re: complexOne, Im: complexZero},
			constant: &complexConstExpr{Re: complexZero, Im: complexZero},
		}, true
	}
	if !containsVariable(expr, variable) {
		cc, err := evalStandaloneComplexConstExpr(expr)
		if err != nil {
			return affineComplexForm{}, false
		}
		return affineComplexForm{
			coeff:    &complexConstExpr{Re: complexZero, Im: complexZero},
			constant: cc,
		}, true
	}

	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil || n.Expr == nil {
			return affineComplexForm{}, false
		}
		inner, ok := extractAffineComplexForm(n.Expr, variable)
		if !ok {
			return affineComplexForm{}, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return inner, true
		case ast.UnaryMinus:
			return affineComplexForm{
				coeff:    complexNeg(inner.coeff),
				constant: complexNeg(inner.constant),
			}, true
		default:
			return affineComplexForm{}, false
		}
	case *ast.BinaryExpr:
		if n == nil || n.Left == nil || n.Right == nil {
			return affineComplexForm{}, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, ok := extractAffineComplexForm(n.Left, variable)
			if !ok {
				return affineComplexForm{}, false
			}
			right, ok := extractAffineComplexForm(n.Right, variable)
			if !ok {
				return affineComplexForm{}, false
			}
			if n.Op == ast.BinaryAdd {
				return affineComplexForm{
					coeff:    complexAdd(left.coeff, right.coeff),
					constant: complexAdd(left.constant, right.constant),
				}, true
			}
			return affineComplexForm{
				coeff:    complexSub(left.coeff, right.coeff),
				constant: complexSub(left.constant, right.constant),
			}, true
		case ast.BinaryMul:
			if !containsVariable(n.Left, variable) {
				leftConst, err := evalStandaloneComplexConstExpr(n.Left)
				if err == nil {
					right, ok := extractAffineComplexForm(n.Right, variable)
					if !ok {
						return affineComplexForm{}, false
					}
					return affineComplexForm{
						coeff:    complexMul(leftConst, right.coeff),
						constant: complexMul(leftConst, right.constant),
					}, true
				}
			}
			if !containsVariable(n.Right, variable) {
				rightConst, err := evalStandaloneComplexConstExpr(n.Right)
				if err == nil {
					left, ok := extractAffineComplexForm(n.Left, variable)
					if !ok {
						return affineComplexForm{}, false
					}
					return affineComplexForm{
						coeff:    complexMul(left.coeff, rightConst),
						constant: complexMul(left.constant, rightConst),
					}, true
				}
			}
			return affineComplexForm{}, false
		case ast.BinaryDiv:
			if containsVariable(n.Right, variable) {
				return affineComplexForm{}, false
			}
			denConst, err := evalStandaloneComplexConstExpr(n.Right)
			if err != nil {
				return affineComplexForm{}, false
			}
			left, ok := extractAffineComplexForm(n.Left, variable)
			if !ok {
				return affineComplexForm{}, false
			}
			coeff, err := complexDiv(left.coeff, denConst)
			if err != nil {
				return affineComplexForm{}, false
			}
			constant, err := complexDiv(left.constant, denConst)
			if err != nil {
				return affineComplexForm{}, false
			}
			return affineComplexForm{coeff: coeff, constant: constant}, true
		default:
			return affineComplexForm{}, false
		}
	default:
		return affineComplexForm{}, false
	}
}

func formatAffineHalfLine(baseVar string, baseExpr ast.Expr, imagExpr ast.Expr, comparator string, bound ast.Expr) string {
	boundText := simplifyRealStandaloneExpr(bound)
	imagText := simplifyRealStandaloneExpr(imagExpr)
	realText := simplifyRealStandaloneExpr(baseExpr)
	switch {
	case realText == baseVar && imagText == "0":
		return "{" + baseVar + " in R : " + baseVar + " " + comparator + " " + boundText + "}"
	case realText == "0" && imagText == baseVar:
		return "{i*" + baseVar + " : " + baseVar + " " + comparator + " " + boundText + "}"
	case imagText == "0":
		return "{" + baseVar + " + " + realText + " : " + baseVar + " " + comparator + " " + boundText + "}"
	case realText == "0":
		return "{i*(" + baseVar + " + " + imagText + ") : " + baseVar + " " + comparator + " " + boundText + "}"
	default:
		return "{" + realText + " + i*(" + imagText + ") : " + baseVar + " " + comparator + " " + boundText + "}"
	}
}

func formatGenericAffineRay(coeff, constant *complexConstExpr, comparator string) (string, bool) {
	if complexIsZeroExpr(coeff) {
		return "", false
	}
	parameter := &ast.Symbol{Name: "t"}
	numerator := complexSub(complexNeg(constant), complexFromReal(parameter))
	point, err := complexDiv(numerator, coeff)
	if err != nil {
		return "", false
	}
	point = collapseStandaloneComplexConstExpr(point)
	return "{" + formatStandaloneComplexExpr(point) + " : t " + comparator + " 0}", true
}

// A4 Section 3 uses the cut-plane domains for Log and principal powers.
// For simple affine maps az+b with a in {1,-1,i,-i}, render the corresponding
// half-line explicitly instead of leaving it as g(z) not in the branch cut.
func describeAffineBranchRestriction(kind complexRestrictionKind, expr ast.Expr, variable string) (string, bool) {
	if kind == restrictNonZero {
		return "", false
	}
	form, ok := extractAffineComplexForm(expr, variable)
	if !ok {
		return "", false
	}
	unit := complexUnitKey(form.coeff)

	comp := "<="
	if kind == restrictNotInNegativeRealAxis {
		comp = "<"
	}
	a := cloneExprAST(form.constant.Re)
	b := cloneExprAST(form.constant.Im)
	switch unit {
	case "1":
		return formatAffineHalfLine("x", &ast.Symbol{Name: "x"}, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: b}, comp, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a}), true
	case "-1":
		rightComp := ">="
		if kind == restrictNotInNegativeRealAxis {
			rightComp = ">"
		}
		return formatAffineHalfLine("x", &ast.Symbol{Name: "x"}, b, rightComp, a), true
	case "i":
		upComp := ">="
		if kind == restrictNotInNegativeRealAxis {
			upComp = ">"
		}
		return formatAffineHalfLine("y", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: b}, &ast.Symbol{Name: "y"}, upComp, a), true
	case "-i":
		leftComp := "<="
		if kind == restrictNotInNegativeRealAxis {
			leftComp = "<"
		}
		return formatAffineHalfLine("y", b, &ast.Symbol{Name: "y"}, leftComp, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a}), true
	default:
		rayComp := ">="
		if kind == restrictNotInNegativeRealAxis {
			rayComp = ">"
		}
		return formatGenericAffineRay(form.coeff, form.constant, rayComp)
	}
}

func (r complexRegion) String() string {
	if len(r.restrictions) == 0 {
		return "C"
	}
	if len(r.restrictions) == 1 {
		restriction := r.restrictions[0]
		if isNamedVariable(restriction.expr, r.variable) {
			switch restriction.kind {
			case restrictNonZero:
				return "C - {0}"
			case restrictNotInNonPositiveRealAxis:
				return "C - {x in R : x <= 0}"
			case restrictNotInNegativeRealAxis:
				return "C - {x in R : x < 0}"
			}
		}
	}
	clauses := make([]string, 0, len(r.restrictions))
	for _, restriction := range r.restrictions {
		clauses = append(clauses, restrictionClauseText(restriction.kind, restriction.expr, r.variable))
	}
	return "{" + r.variable + " in C : " + strings.Join(clauses, " and ") + "}"
}

func analyzeComplexDomainAndContinuity(expr ast.Expr, variable string) (complexRegion, complexRegion, error) {
	domain := newComplexRegion(variable)
	continuity := newComplexRegion(variable)
	if expr == nil {
		return domain, continuity, fmt.Errorf("nil expression")
	}
	if !containsVariable(expr, variable) {
		return domain, continuity, nil
	}

	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return domain, continuity, nil
	case *ast.Symbol:
		return domain, continuity, nil
	case *ast.UnaryExpr:
		if n == nil || n.Expr == nil {
			return domain, continuity, fmt.Errorf("invalid unary expression")
		}
		return analyzeComplexDomainAndContinuity(n.Expr, variable)
	case *ast.BinaryExpr:
		if n == nil || n.Left == nil || n.Right == nil {
			return domain, continuity, fmt.Errorf("invalid binary expression")
		}
		leftDomain, leftContinuity, err := analyzeComplexDomainAndContinuity(n.Left, variable)
		if err != nil {
			return domain, continuity, err
		}
		rightDomain, rightContinuity, err := analyzeComplexDomainAndContinuity(n.Right, variable)
		if err != nil {
			return domain, continuity, err
		}
		domain.merge(leftDomain)
		domain.merge(rightDomain)
		continuity.merge(leftContinuity)
		continuity.merge(rightContinuity)

		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return domain, continuity, nil
		case ast.BinaryDiv:
			domain.add(restrictNonZero, n.Right)
			continuity.add(restrictNonZero, n.Right)
			return domain, continuity, nil
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				return domain, continuity, fmt.Errorf("continuous/domain currently require constant exponents in %s^a", variable)
			}
			if rat, ok := evalNumericRat(n.Right); ok && rat != nil {
				if rat.IsInt() {
					if rat.Sign() < 0 {
						domain.add(restrictNonZero, n.Left)
						continuity.add(restrictNonZero, n.Left)
					}
					return domain, continuity, nil
				}
				if rat.Sign() > 0 {
					continuity.add(restrictNotInNegativeRealAxis, n.Left)
					return domain, continuity, nil
				}
				domain.add(restrictNonZero, n.Left)
				continuity.add(restrictNotInNonPositiveRealAxis, n.Left)
				return domain, continuity, nil
			}
			domain.add(restrictNonZero, n.Left)
			continuity.add(restrictNotInNonPositiveRealAxis, n.Left)
			return domain, continuity, nil
		default:
			return domain, continuity, fmt.Errorf("unsupported binary operator %s", n.Op)
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return domain, continuity, fmt.Errorf("unsupported function form")
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if isConfluentHypergeometricLikeName(name) {
			if len(n.Args) != 3 {
				return domain, continuity, fmt.Errorf("%s requires exactly 3 arguments", n.Callee.Name)
			}
			argDomain, argContinuity, err := analyzeComplexDomainAndContinuity(n.Args[2], variable)
			if err != nil {
				return domain, continuity, err
			}
			domain.merge(argDomain)
			continuity.merge(argContinuity)
			if isHypergeometricULikeName(name) {
				domain.add(restrictNotInNonPositiveRealAxis, n.Args[2])
				continuity.add(restrictNotInNonPositiveRealAxis, n.Args[2])
			}
			return domain, continuity, nil
		}
		if isWhittakerLikeName(name) {
			if len(n.Args) != 3 {
				return domain, continuity, fmt.Errorf("%s requires exactly 3 arguments", n.Callee.Name)
			}
			argDomain, argContinuity, err := analyzeComplexDomainAndContinuity(n.Args[2], variable)
			if err != nil {
				return domain, continuity, err
			}
			domain.merge(argDomain)
			continuity.merge(argContinuity)
			domain.add(restrictNotInNonPositiveRealAxis, n.Args[2])
			continuity.add(restrictNotInNonPositiveRealAxis, n.Args[2])
			return domain, continuity, nil
		}
		if isBesselLikeName(name) {
			if len(n.Args) != 2 {
				return domain, continuity, fmt.Errorf("%s requires exactly 2 arguments", n.Callee.Name)
			}
			argDomain, argContinuity, err := analyzeComplexDomainAndContinuity(n.Args[1], variable)
			if err != nil {
				return domain, continuity, err
			}
			domain.merge(argDomain)
			continuity.merge(argContinuity)
			if isBesselKLikeName(name) {
				domain.add(restrictNotInNonPositiveRealAxis, n.Args[1])
				continuity.add(restrictNotInNonPositiveRealAxis, n.Args[1])
			}
			return domain, continuity, nil
		}
		if isLaguerreLikeName(name) {
			if len(n.Args) != 3 {
				return domain, continuity, fmt.Errorf("%s requires exactly 3 arguments", n.Callee.Name)
			}
			argDomain, argContinuity, err := analyzeComplexDomainAndContinuity(n.Args[2], variable)
			if err != nil {
				return domain, continuity, err
			}
			domain.merge(argDomain)
			continuity.merge(argContinuity)
			return domain, continuity, nil
		}
		if len(n.Args) != 1 {
			return domain, continuity, fmt.Errorf("unsupported function form")
		}
		arg := n.Args[0]
		argDomain, argContinuity, err := analyzeComplexDomainAndContinuity(arg, variable)
		if err != nil {
			return domain, continuity, err
		}
		domain.merge(argDomain)
		continuity.merge(argContinuity)

		switch name {
		case "abs", "modulus", "conj", "conjugate", "re", "im", "exp", "sin", "cos", "sinh", "cosh":
			return domain, continuity, nil
		case "tan", "sec":
			cosArg := ast.NewCall("cos", cloneExprAST(arg))
			domain.add(restrictNonZero, cosArg)
			continuity.add(restrictNonZero, cosArg)
			return domain, continuity, nil
		case "cot", "csc":
			sinArg := ast.NewCall("sin", cloneExprAST(arg))
			domain.add(restrictNonZero, sinArg)
			continuity.add(restrictNonZero, sinArg)
			return domain, continuity, nil
		case "tanh", "sech":
			coshArg := ast.NewCall("cosh", cloneExprAST(arg))
			domain.add(restrictNonZero, coshArg)
			continuity.add(restrictNonZero, coshArg)
			return domain, continuity, nil
		case "coth", "csch":
			sinhArg := ast.NewCall("sinh", cloneExprAST(arg))
			domain.add(restrictNonZero, sinhArg)
			continuity.add(restrictNonZero, sinhArg)
			return domain, continuity, nil
		case "arg", "log":
			if !isExponentialCall(arg) { // exp has no zeros
				domain.add(restrictNonZero, arg)
			}
			continuity.add(restrictNotInNonPositiveRealAxis, arg)
			return domain, continuity, nil
		case "sqrt":
			domain.add(restrictNotInNegativeRealAxis, arg)
			continuity.add(restrictNotInNegativeRealAxis, arg)
			return domain, continuity, nil
		default:
			return domain, continuity, fmt.Errorf("unsupported complex elementary function %q", n.Callee.Name)
		}
	default:
		return domain, continuity, fmt.Errorf("unsupported expression type %T", expr)
	}
}

func evaluateConditionExprAtPoint(expr ast.Expr, variable string, point ast.Expr) (*complexConstExpr, error) {
	substituted := substituteSymbolAST(cloneExprAST(expr), variable, point)
	substituted = normalizeStandaloneExprMode(substituted, variable, true)
	return evalStandaloneComplexConstExpr(substituted)
}

func complexExprIsZero(cc *complexConstExpr) (bool, error) {
	if cc == nil {
		return false, fmt.Errorf("nil complex value")
	}
	reSign, err := realExprSign(cc.Re)
	if err != nil {
		return false, err
	}
	imSign, err := realExprSign(cc.Im)
	if err != nil {
		return false, err
	}
	return reSign == 0 && imSign == 0, nil
}

func complexExprIsOnNonPositiveRealAxis(cc *complexConstExpr) (bool, error) {
	if cc == nil {
		return false, fmt.Errorf("nil complex value")
	}
	imSign, err := realExprSign(cc.Im)
	if err != nil {
		return false, err
	}
	if imSign != 0 {
		return false, nil
	}
	reSign, err := realExprSign(cc.Re)
	if err != nil {
		return false, err
	}
	return reSign <= 0, nil
}

func complexExprIsOnNegativeRealAxis(cc *complexConstExpr) (bool, error) {
	if cc == nil {
		return false, fmt.Errorf("nil complex value")
	}
	imSign, err := realExprSign(cc.Im)
	if err != nil {
		return false, err
	}
	if imSign != 0 {
		return false, nil
	}
	reSign, err := realExprSign(cc.Re)
	if err != nil {
		return false, err
	}
	return reSign < 0, nil
}

func (r complexRegion) containsPoint(point ast.Expr) (bool, string, error) {
	for _, restriction := range r.restrictions {
		value, err := evaluateConditionExprAtPoint(restriction.expr, r.variable, point)
		if err != nil {
			return false, "", err
		}
		var allowed bool
		switch restriction.kind {
		case restrictNonZero:
			zero, err := complexExprIsZero(value)
			if err != nil {
				return false, "", err
			}
			allowed = !zero
		case restrictNotInNonPositiveRealAxis:
			onCut, err := complexExprIsOnNonPositiveRealAxis(value)
			if err != nil {
				return false, "", err
			}
			allowed = !onCut
		case restrictNotInNegativeRealAxis:
			onCut, err := complexExprIsOnNegativeRealAxis(value)
			if err != nil {
				return false, "", err
			}
			allowed = !onCut
		default:
			return false, "", fmt.Errorf("unsupported restriction kind")
		}
		if !allowed {
			return false, restrictionClauseText(restriction.kind, restriction.expr, r.variable), nil
		}
	}
	return true, "", nil
}

func DomainString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	domain, _, err := analyzeComplexDomainAndContinuity(parsed, variable)
	if err != nil {
		return "", err
	}
	return domain.String(), nil
}

func ContinuityString(expr, variable string, pointExpr ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	_, continuity, err := analyzeComplexDomainAndContinuity(parsed, variable)
	if err != nil {
		return "", err
	}
	if len(pointExpr) == 0 {
		return continuity.String(), nil
	}
	pointAST, err := parseStandaloneExpr(pointExpr[0])
	if err != nil {
		return "", err
	}
	pointAST = normalizeStandaloneExpr(pointAST, variable)
	if containsVariable(pointAST, variable) {
		return "", fmt.Errorf("continuity point must be constant with respect to %s", variable)
	}
	ok, violated, err := continuity.containsPoint(pointAST)
	if err != nil {
		return "", err
	}
	if ok {
		return "true (continuous at " + formatStandaloneSetExpr(pointAST, variable) + ")", nil
	}
	// The region is where continuity was certified; cos(sqrt(z)) is continuous beyond it.
	if discontinuousAt(parsed, variable, pointAST) {
		return "false (violates " + violated + ")", nil
	}
	return "", fmt.Errorf("continuity at %s is undecided: the point is outside the region where the function was certified continuous (%s)", formatStandaloneSetExpr(pointAST, variable), violated)
}
