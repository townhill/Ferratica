package polynomial

import (
	"errors"
	"slices"
	"strings"

	"ferratica/ast"
)

// realMemberConditions states where the values of a solution are real, for the roots that the way back
// through a system puts around an integer parameter: sin(y) = 0, x^2 = y gives x = sqrt(2*n*pi), for
// n >= 0 (Ferratica-dwbd8). The one-unknown solver has stated those of its own families in known.
//
// A root is real exactly where its radicand is >= 0, once the roots inside it are real. A value that is
// real at none of the samples, or is written with i, is a complex solution and gets no condition.
func (b *sysBack) realMemberConditions(row, integers, known []string) ([]string, error) {
	var out []string
	for _, value := range row {
		if !slices.ContainsFunc(integers, func(name string) bool { return identifiersIn(value)[name] }) || identifiersIn(value)["i"] {
			continue
		}
		parsed, err := parseStandaloneExpr(value)
		if err != nil {
			return nil, err
		}
		var conditions []string
		mapExprAST(parsed, func(n ast.Expr) ast.Expr {
			radicand, _, isRoot := splitRadical(n)
			if isRoot && err == nil {
				var c []string
				c, err = b.radicandConditions(radicand, integers)
				conditions = append(conditions, c...)
			}
			return n
		})
		if err != nil {
			return nil, err
		}
		if len(conditions) == 0 {
			continue
		}
		realMembers, agrees := b.conditionsMatchRealValues(value, conditions, known)
		if !realMembers {
			continue
		}
		if !agrees {
			return nil, errors.New("only some members of the solution " + value + " are real, and which ones was not determined")
		}
		for _, c := range conditions {
			if !slices.Contains(known, c) && !slices.Contains(out, c) {
				out = append(out, c)
			}
		}
	}
	return out, nil
}

// radicandConditions is radicand >= 0, as a bound on the integer parameter where the radicand is a
// polynomial of degree at most 2 in it with constant coefficients.
func (b *sysBack) radicandConditions(radicand ast.Expr, integers []string) ([]string, error) {
	symbols := map[string]bool{}
	collectSymbolNames(radicand, symbols)
	names, param := 0, ""
	for _, name := range sortedKeys(symbols) {
		if slices.Contains(integers, name) {
			param = name
		}
		if !exIsNumberSymbol(name) {
			names++
		}
	}
	// The conditions of an inner root hold beside this one, and make it nonnegative.
	outer := mapExprAST(radicand, func(n ast.Expr) ast.Expr {
		if _, _, isRoot := splitRadical(n); isRoot {
			return ast.NewCall("abs", n)
		}
		return n
	})
	if param == "" || nonnegativeOnRealLine(outer, sortedKeys(symbols)) {
		return nil, nil
	}
	text := ast.Format(radicand) + " >= 0"
	if names > 1 {
		return []string{text}, nil
	}
	s := &eqSolver{param: param}
	f, err := s.restrictToNonnegative(solveFamily{text: "sqrt(" + ast.Format(radicand) + ")"}, radicand)
	if errors.Is(err, ErrSolveDeclined) {
		return []string{text}, nil
	}
	if err != nil {
		return nil, err
	}
	if condition := f.condition(param); condition != "" {
		return strings.Split(condition, " and "), nil
	}
	return nil, nil
}

// conditionsMatchRealValues samples the value at real points where the known conditions hold. realMembers
// reports a real value at some of them, and agrees that the value is real exactly where conditions hold.
func (b *sysBack) conditionsMatchRealValues(value string, conditions, known []string) (realMembers, agrees bool) {
	agrees = true
	all := append(slices.Clone(conditions), known...)
	for _, point := range b.samplePoints(value+" + "+conditionTerms(all), all) {
		if !systemConditionsHold(known, point) {
			continue
		}
		v, ok := systemValue(value, point)
		if !ok {
			continue
		}
		isReal := isNumericallyReal(v)
		realMembers = realMembers || isReal
		agrees = agrees && isReal == systemConditionsHold(conditions, point)
	}
	return realMembers, agrees
}
