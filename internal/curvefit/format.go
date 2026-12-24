package curvefit

import (
	"math"
	"math/big"
	"regexp"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
	"ferratica/polynomial"
)

// certainDigits writes v, whose error is at most bound, to the last decimal place whose unit is at least
// twice the bound: the text is then within one unit of its last place. The zeros at the end are digits like
// the others. A value that is 0 to that place is "0". The text is an expression of the program's syntax: a
// small or a large number is a product with a power of 10, as in the other commands.
func certainDigits(v, bound float64) string {
	if v == 0 || math.IsNaN(bound) || math.IsInf(bound, 0) {
		return "0"
	}
	place := -324
	if bound > 0 {
		place = int(math.Ceil(math.Log10(2 * bound)))
	}
	exponent := int(math.Floor(math.Log10(math.Abs(v))))
	digits := min(exponent-place+1, 17)
	if digits < 1 {
		return "0"
	}
	mantissa, power, _ := strings.Cut(strconv.FormatFloat(v, 'e', digits-1, 64), "e")
	exponent, _ = strconv.Atoi(power) // rounding may have made it one larger
	if exponent >= -5 && exponent < digits {
		return strconv.FormatFloat(v, 'f', max(digits-1-exponent, 0), 64)
	}
	return mantissa + "*10^" + strconv.Itoa(exponent)
}

var identifier = regexp.MustCompile(`[\p{L}_][\p{L}\p{N}_]*`)

// substituteText is the model with a number for each parameter, given as text to keep its digits: the tree
// holds numbers as fractions. The sign of a negative number goes into the operation it stands in, so that
// a - b*x with b = -2 is a + 2*x.
func substituteText(expr string, parameters, values []string) string {
	tree, errs := parser.Parse(expr)
	if len(errs) > 0 || tree == nil {
		return "" // it was read before
	}
	negative, digits := map[string]bool{}, map[string]string{}
	for j, name := range parameters {
		digits[name], negative[name] = strings.CutPrefix(values[j], "-")
	}
	text := polynomial.TidyDisplayString(ast.Format(signed(moveSigns(tree, negative))))
	var out strings.Builder
	end := 0
	for _, at := range identifier.FindAllStringIndex(text, -1) {
		number, ok := digits[text[at[0]:at[1]]]
		before, after := strings.TrimRight(text[:at[0]], " "), strings.TrimLeft(text[at[1]:], " ")
		if !ok || strings.HasPrefix(after, "(") { // a function of the same name
			continue
		}
		if strings.ContainsAny(number, "*/") &&
			(strings.HasSuffix(before, "^") || strings.HasSuffix(before, "/") || strings.HasPrefix(after, "^")) {
			number = "(" + number + ")"
		}
		out.WriteString(text[end:at[0]] + number)
		end = at[1]
	}
	return out.String() + text[end:]
}

// moveSigns rewrites e for symbols that stand for their absolute values, those in negative being less than 0.
// The value of e is that of the tree returned, or its opposite when minus is true.
func moveSigns(e ast.Expr, negative map[string]bool) (tree ast.Expr, minus bool) {
	switch n := e.(type) {
	case *ast.Symbol:
		return n, negative[n.Name]
	case *ast.UnaryExpr:
		inner, minus := moveSigns(n.Expr, negative)
		if n.Op == ast.UnaryMinus {
			return inner, !minus
		}
		return inner, minus
	case *ast.BinaryExpr:
		left, leftMinus := moveSigns(n.Left, negative)
		right, rightMinus := moveSigns(n.Right, negative)
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			op := ast.BinaryAdd
			if rightMinus != (n.Op == ast.BinarySub) {
				op = ast.BinarySub
			}
			return &ast.BinaryExpr{Op: op, Left: signed(left, leftMinus), Right: right}, false
		case ast.BinaryMul, ast.BinaryDiv:
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, leftMinus != rightMinus
		case ast.BinaryPow:
			power := &ast.BinaryExpr{Op: n.Op, Left: left, Right: signed(right, rightMinus)}
			if k, ok := n.Right.(*ast.NumberLiteral); ok && k.Value != nil && k.Value.IsInt() {
				return power, leftMinus && k.Value.Num().Bit(0) == 1
			}
			power.Left = signed(left, leftMinus)
			return power, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: signed(left, leftMinus), Right: signed(right, rightMinus)}, false
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = signed(moveSigns(a, negative))
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, false
	}
	return e, false
}

func signed(e ast.Expr, minus bool) ast.Expr {
	if !minus {
		return e
	}
	if k, ok := e.(*ast.NumberLiteral); ok && k.Value != nil {
		return ast.NewNumberLiteral(new(big.Rat).Neg(k.Value))
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
}
