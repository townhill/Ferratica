package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// The value of a real-line series on the principal branch (Ferratica-wvefs).
//
// The series engine works in a differential field, where sqrt(x-1)*sqrt(x-2) and sqrt((x-1)*(x-2)) are
// one element. At x = -3 their principal values are -sqrt(20) and sqrt(20): the unwinding number of
// log(x-1) + log(x-2) is not 0 (Corless-Jeffrey 1996, Theorem 2, p.30). series, series_coeff and
// inverse_series therefore compare an expansion with the function on both sides of the point. When it is
// refuted they expand the power series root by root, or write the roots and logarithms of negative real
// arguments through positive ones, which is exact on the real line; failing both, they decline.

// seriesOnRealBranch is seriesStringUnguarded with that check.
func seriesOnRealBranch(expr, variable, pointExpr, orderExpr string) (string, error) {
	out, err := seriesStringUnguarded(expr, variable, pointExpr, orderExpr)
	if err != nil {
		return "", err
	}
	variable = normalizeStandaloneVariable(variable, "x")
	parsed, perr := parseStandaloneExpr(expr)
	point, qerr := parseStandaloneExpr(pointExpr)
	order, oerr := parseSeriesOrderExpr(orderExpr)
	if perr != nil || qerr != nil || oerr != nil || laurentPointIsInfinite(point) || !hasBranchCutCall(parsed, variable) {
		return out, nil
	}
	verdict := checkSeriesText(parsed, out, variable, point, order)
	if verdict == seriesAgrees {
		return out, nil
	}
	if verdict == seriesUnchecked {
		// The rewriting is exact, and leaves no root of a negative argument to merge.
		if rewritten := rootsOfNegativesNear(parsed, variable, point); !sameExprAST(rewritten, parsed) {
			return seriesStringUnguarded(ast.Format(rewritten), variable, pointExpr, orderExpr)
		}
		return out, nil
	}
	if text, err := seriesPowerEngineString(expr, variable, pointExpr, orderExpr); err == nil && checkSeriesText(parsed, text, variable, point, order) != seriesRefuted {
		return text, nil
	}
	rewritten := rootsOfNegativesNear(parsed, variable, point)
	if text, err := seriesStringUnguarded(ast.Format(rewritten), variable, pointExpr, orderExpr); err == nil && checkSeriesText(parsed, text, variable, point, order) != seriesRefuted {
		return text, nil
	}
	return "", seriesBranchRefusal(parsed, variable, point)
}

// realLineSeriesData is laurentSeriesDataForExpr through the given order, with that check.
func realLineSeriesData(expr string, parsed ast.Expr, variable string, point ast.Expr, order int) (*laurentSeriesData, error) {
	data, err := laurentSeriesDataForExpr(expr, parsed, variable, point, 0, order)
	if err != nil {
		return nil, err
	}
	original, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	if data.poleOrder > 0 || !hasBranchCutCall(original, variable) {
		return data, nil
	}
	check := func(data *laurentSeriesData) seriesCheck {
		return checkSeriesText(original, formatLaurentSeriesText(data.coeffs, formatSeriesBase(variable, point)), variable, point, order)
	}
	verdict := check(data)
	rewritten := rootsOfNegativesNear(original, variable, point)
	if verdict == seriesAgrees || verdict == seriesUnchecked && sameExprAST(rewritten, original) {
		return data, nil
	}
	data, err = laurentSeriesDataForExpr(ast.Format(rewritten), normalizeStandaloneExprMode(cloneExprAST(rewritten), variable, true), variable, point, 0, order)
	if err == nil && check(data) != seriesRefuted {
		return data, nil
	}
	return nil, seriesBranchRefusal(original, variable, point)
}

func seriesBranchRefusal(expr ast.Expr, variable string, point ast.Expr) error {
	return fmt.Errorf("series: %w: the expansion of %s found at %s = %s is on another branch of its roots or logarithms",
		ErrSeriesBranchDeclined, ast.Format(expr), variable, ast.Format(point))
}

type seriesCheck int

const (
	seriesUnchecked seriesCheck = iota // the 256-bit evaluator does not know a function of it
	seriesAgrees
	seriesRefuted
)

// checkSeriesText compares a printed series through the order n with the function on both sides of the
// point. Parameters get sample values of both signs, and on both sides of the point: one value that
// contradicts the series refutes it.
func checkSeriesText(expr ast.Expr, text, variable string, point ast.Expr, n int) seriesCheck {
	series, err := parseStandaloneExpr(text)
	if err != nil {
		return seriesUnchecked
	}
	symbols := map[string]bool{}
	collectSymbolNames(expr, symbols)
	collectSymbolNames(point, symbols)
	var parameters []string
	for _, name := range sortedKeys(symbols) {
		if name != variable && !exIsNumberSymbol(name) {
			parameters = append(parameters, name)
		}
	}
	signs := [][2]int64{{0, 0}}
	centers := []ast.Expr{ast.NewNumberLiteral(new(big.Rat))}
	if len(parameters) > 0 {
		signs = [][2]int64{{1, 1}, {-1, -1}, {1, -1}, {-1, 1}}
		if isConstantWithoutParameters(point, parameters) {
			centers = append(centers, point)
		}
	}
	checked := false
	for _, center := range centers {
		for _, sign := range signs {
			bind := func(e ast.Expr) ast.Expr {
				e = cloneExprAST(e)
				for k, name := range parameters {
					offset := ast.NewNumberLiteral(big.NewRat(sign[k%2]*int64(17+6*k), int64(7+2*k)))
					e = substituteSymbolAST(e, name, ast.NewAdd(cloneExprAST(center), offset))
				}
				return absOfRealAsRoot(e, variable)
			}
			f, s, at := bind(expr), bind(series), bind(point)
			for _, side := range []int64{5, -5} {
				direction := [2]int64{side, 0}
				if _, _, ok := seriesErrorNear(f, s, variable, at, direction, 14); !ok {
					continue
				}
				checked = true
				if seriesRefutedAlong(f, s, variable, at, n, direction) {
					return seriesRefuted
				}
			}
		}
	}
	if !checked {
		return seriesUnchecked
	}
	return seriesAgrees
}

func isConstantWithoutParameters(e ast.Expr, parameters []string) bool {
	for _, name := range parameters {
		if containsVariable(e, name) {
			return false
		}
	}
	return true
}

// absOfRealAsRoot writes abs(u) as sqrt(u^2) for a real u, for the 256-bit evaluator.
func absOfRealAsRoot(e ast.Expr, variable string) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "abs") || !realOnRealLine(call.Args[0], []string{variable}) {
			return n
		}
		return ast.NewCall("sqrt", ast.NewPower(call.Args[0], ast.NewNumberLiteral(big.NewRat(2, 1))))
	})
}

// rootsOfNegativesNear writes u^q as (-1)^q*(-u)^q and log(u) as log(-u) + i*pi, on principal branches,
// for each u that is real and negative at the point and real beside it.
func rootsOfNegativesNear(expr ast.Expr, variable string, point ast.Expr) ast.Expr {
	negative := func(u ast.Expr) bool {
		if !containsVariable(u, variable) || !realOnRealLine(u, []string{variable}) {
			return false
		}
		value, err := evaluateConditionExprAtPoint(u, variable, point)
		if err != nil {
			return false
		}
		sign, err := realExprSign(value.Re)
		return err == nil && sign < 0
	}
	minus := func(u ast.Expr) ast.Expr {
		return expandedNegation(u, variable)
	}
	i := func() ast.Expr { return &ast.Symbol{Name: "i"} }
	return mapExprAST(expr, func(n ast.Expr) ast.Expr {
		if factor, rest, ok := collectUnitFactors(n); ok {
			return withUnitFactor(factor, rest)
		}
		if u, ok := squareRootArgument(n); ok && negative(u) {
			return ast.NewMul(i(), ast.NewCall("sqrt", minus(u)))
		}
		if power, ok := n.(*ast.BinaryExpr); ok && power.Op == ast.BinaryPow && negative(power.Left) {
			q, rational := evalNumericRationalConstant(power.Right)
			if !rational || q.IsInt() {
				return n
			}
			root := ast.NewPower(minus(power.Left), ast.NewNumberLiteral(q))
			if q.Denom().Cmp(big.NewInt(2)) == 0 {
				return withUnitFactor(int(new(big.Int).Mod(q.Num(), big.NewInt(4)).Int64()), root)
			}
			return ast.NewMul(ast.NewPower(ast.NewNumberLiteral(big.NewRat(-1, 1)), ast.NewNumberLiteral(q)), root)
		}
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !negative(call.Args[0]) {
			return n
		}
		switch strings.ToLower(call.Callee.Name) {
		case "log", "ln":
			return ast.NewAdd(ast.NewCall("log", minus(call.Args[0])), ast.NewMul(i(), &ast.Symbol{Name: "pi"}))
		}
		return n
	})
}

// collectUnitFactors writes a product or quotient of i^a*u and i^b*v as i^(a+-b) times the rest. The
// expansion engine keeps i as a symbol and would print sqrt(2)*i^2.
func collectUnitFactors(n ast.Expr) (factor int, rest ast.Expr, ok bool) {
	product, isBinary := n.(*ast.BinaryExpr)
	if !isBinary || product.Op != ast.BinaryMul && product.Op != ast.BinaryDiv {
		return 0, nil, false
	}
	a, u := splitUnitFactor(product.Left)
	b, v := splitUnitFactor(product.Right)
	if a == 0 && b == 0 || u == nil || v == nil {
		return 0, nil, false
	}
	if product.Op == ast.BinaryDiv {
		b = 4 - b
	}
	return (a + b) % 4, &ast.BinaryExpr{Op: product.Op, Left: u, Right: v}, true
}

// splitUnitFactor reads e as i^k*rest for the forms withUnitFactor builds.
func splitUnitFactor(e ast.Expr) (int, ast.Expr) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			k, rest := splitUnitFactor(n.Expr)
			return (k + 2) % 4, rest
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul && isImaginaryUnitSymbol(n.Left) {
			return 1, n.Right
		}
	}
	return 0, e
}

func isImaginaryUnitSymbol(e ast.Expr) bool {
	symbol, ok := e.(*ast.Symbol)
	return ok && isImaginaryUnitSymbolName(symbol.Name)
}

func withUnitFactor(k int, rest ast.Expr) ast.Expr {
	if k%2 == 1 {
		rest = ast.NewMul(&ast.Symbol{Name: "i"}, rest)
	}
	if k >= 2 {
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: rest}
	}
	return rest
}

func expandedNegation(u ast.Expr, variable string) ast.Expr {
	negated := ast.NewSub(ast.NewNumberLiteral(new(big.Rat)), cloneExprAST(u))
	return normalizeStandaloneExprMode(negated, variable, true)
}
