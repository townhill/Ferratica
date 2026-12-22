package polynomial

import (
	"ferratica/ast"
	"errors"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

type complexConstExpr struct {
	Re ast.Expr
	Im ast.Expr
}

var (
	complexZero = ast.NewNumberLiteral(big.NewRat(0, 1))
	complexOne  = ast.NewNumberLiteral(big.NewRat(1, 1))
)

func complexFromReal(expr ast.Expr) *complexConstExpr {
	if expr == nil {
		expr = complexZero
	}
	return &complexConstExpr{Re: expr, Im: complexZero}
}

func complexAdd(a, b *complexConstExpr) *complexConstExpr {
	return &complexConstExpr{
		Re: ast.NewAdd(a.Re, b.Re),
		Im: ast.NewAdd(a.Im, b.Im),
	}
}

func complexSub(a, b *complexConstExpr) *complexConstExpr {
	return &complexConstExpr{
		Re: ast.NewSub(a.Re, b.Re),
		Im: ast.NewSub(a.Im, b.Im),
	}
}

func complexNeg(a *complexConstExpr) *complexConstExpr {
	return &complexConstExpr{
		Re: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a.Re},
		Im: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a.Im},
	}
}

func complexMul(a, b *complexConstExpr) *complexConstExpr {
	ac := ast.NewMul(a.Re, b.Re)
	bd := ast.NewMul(a.Im, b.Im)
	ad := ast.NewMul(a.Re, b.Im)
	bc := ast.NewMul(a.Im, b.Re)
	return &complexConstExpr{
		Re: ast.NewSub(ac, bd),
		Im: ast.NewAdd(ad, bc),
	}
}

func complexDiv(a, b *complexConstExpr) (*complexConstExpr, error) {
	den := ast.NewAdd(squareStandaloneExpr(b.Re), squareStandaloneExpr(b.Im))
	denSign, err := realExprSign(den)
	if err != nil {
		return nil, err
	}
	if denSign == 0 {
		return nil, fmt.Errorf("division by zero")
	}
	ac := ast.NewMul(a.Re, b.Re)
	bd := ast.NewMul(a.Im, b.Im)
	bc := ast.NewMul(a.Im, b.Re)
	ad := ast.NewMul(a.Re, b.Im)
	return &complexConstExpr{
		Re: ast.NewDiv(ast.NewAdd(ac, bd), den),
		Im: ast.NewDiv(ast.NewSub(bc, ad), den),
	}, nil
}

func complexDivUnchecked(a, b *complexConstExpr) *complexConstExpr {
	den := ast.NewAdd(
		squareStandaloneExpr(b.Re),
		squareStandaloneExpr(b.Im),
	)
	ac := ast.NewMul(cloneExprAST(a.Re), cloneExprAST(b.Re))
	bd := ast.NewMul(cloneExprAST(a.Im), cloneExprAST(b.Im))
	bc := ast.NewMul(cloneExprAST(a.Im), cloneExprAST(b.Re))
	ad := ast.NewMul(cloneExprAST(a.Re), cloneExprAST(b.Im))
	return &complexConstExpr{
		Re: ast.NewDiv(ast.NewAdd(ac, bd), cloneExprAST(den)),
		Im: ast.NewDiv(ast.NewSub(bc, ad), den),
	}
}

func squareStandaloneExpr(expr ast.Expr) ast.Expr {
	base := cloneExprAST(expr)
	if stripped, neg := stripStandaloneSyntacticMinus(base); neg {
		base = stripped
	}
	return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(2, 1)))
}

func complexPowInt(base *complexConstExpr, exp *big.Int) (*complexConstExpr, error) {
	if exp == nil {
		return nil, fmt.Errorf("nil exponent")
	}
	if exp.Sign() == 0 {
		return complexFromReal(complexOne), nil
	}
	if exp.Sign() < 0 {
		pos := new(big.Int).Neg(exp)
		pow, err := complexPowInt(base, pos)
		if err != nil {
			return nil, err
		}
		return complexDiv(complexFromReal(complexOne), pow)
	}
	result := complexFromReal(complexOne)
	current := base
	e := new(big.Int).Set(exp)
	for e.Sign() > 0 {
		if e.Bit(0) == 1 {
			result = complexMul(result, current)
		}
		e.Rsh(e, 1)
		if e.Sign() > 0 {
			current = complexMul(current, current)
		}
	}
	return result, nil
}

func complexExpExpr(a *complexConstExpr) *complexConstExpr {
	scale := ast.NewCall("exp", a.Re)
	return &complexConstExpr{
		Re: ast.NewMul(scale, ast.NewCall("cos", a.Im)),
		Im: ast.NewMul(scale, ast.NewCall("sin", a.Im)),
	}
}

func complexSinExpr(a *complexConstExpr) *complexConstExpr {
	return &complexConstExpr{
		Re: ast.NewMul(ast.NewCall("sin", a.Re), ast.NewCall("cosh", a.Im)),
		Im: ast.NewMul(ast.NewCall("cos", a.Re), ast.NewCall("sinh", a.Im)),
	}
}

func complexCosExpr(a *complexConstExpr) *complexConstExpr {
	return &complexConstExpr{
		Re: ast.NewMul(ast.NewCall("cos", a.Re), ast.NewCall("cosh", a.Im)),
		Im: &ast.UnaryExpr{
			Op:   ast.UnaryMinus,
			Expr: ast.NewMul(ast.NewCall("sin", a.Re), ast.NewCall("sinh", a.Im)),
		},
	}
}

func complexSinhExpr(a *complexConstExpr) *complexConstExpr {
	return &complexConstExpr{
		Re: ast.NewMul(ast.NewCall("sinh", a.Re), ast.NewCall("cos", a.Im)),
		Im: ast.NewMul(ast.NewCall("cosh", a.Re), ast.NewCall("sin", a.Im)),
	}
}

func complexCoshExpr(a *complexConstExpr) *complexConstExpr {
	return &complexConstExpr{
		Re: ast.NewMul(ast.NewCall("cosh", a.Re), ast.NewCall("cos", a.Im)),
		Im: ast.NewMul(ast.NewCall("sinh", a.Re), ast.NewCall("sin", a.Im)),
	}
}

func complexPrincipalSqrtExpr(a *complexConstExpr) (*complexConstExpr, error) {
	if a == nil {
		return nil, fmt.Errorf("nil complex expression")
	}
	if isZeroStandaloneRealExpr(a.Im) {
		sign, err := realExprSign(a.Re)
		if err != nil {
			return nil, err
		}
		if sign < 0 {
			return &complexConstExpr{
				Re: complexZero,
				Im: ast.NewCall("sqrt", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a.Re}),
			}, nil
		}
		return complexFromReal(ast.NewCall("sqrt", a.Re)), nil
	}

	imSign, err := realExprSign(a.Im)
	if err != nil {
		return nil, fmt.Errorf("principal sqrt requires a determinate imaginary-part sign: %w", err)
	}
	if imSign == 0 {
		return nil, fmt.Errorf("principal sqrt requires a determinate imaginary-part sign")
	}

	modulus := complexModulusExpr(a)
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	realPart := ast.NewCall("sqrt", ast.NewMul(half, ast.NewAdd(modulus, a.Re)))
	var imagMagnitude ast.Expr = ast.NewCall("sqrt", ast.NewMul(half, ast.NewSub(modulus, a.Re)))
	if imSign < 0 {
		imagMagnitude = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: imagMagnitude}
	}
	return &complexConstExpr{
		Re: realPart,
		Im: imagMagnitude,
	}, nil
}

func isZeroStandaloneRealExpr(expr ast.Expr) bool {
	if expr == nil {
		return true
	}
	if rat, ok := evalNumericRat(expr); ok && rat != nil {
		return rat.Sign() == 0
	}
	return realExprCanonicalString(expr) == "0"
}

func evalStandaloneComplexExpr(expr ast.Expr, allowRealSymbols bool) (*complexConstExpr, error) {
	if expr == nil {
		return nil, fmt.Errorf("nil complex expression")
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return complexFromReal(n), nil
	case *ast.ComplexLiteral:
		if n == nil {
			return nil, fmt.Errorf("nil complex literal")
		}
		re, _ := n.Real.Rat(nil)
		im, _ := n.Imag.Rat(nil)
		return &complexConstExpr{
			Re: ast.NewNumberLiteral(re),
			Im: ast.NewNumberLiteral(im),
		}, nil
	case *ast.Symbol:
		if n == nil {
			return nil, fmt.Errorf("nil symbol")
		}
		name := strings.ToLower(strings.TrimSpace(n.Name))
		switch name {
		case "i":
			return &complexConstExpr{Re: complexZero, Im: complexOne}, nil
		case "pi", "e":
			return complexFromReal(n), nil
		default:
			if allowRealSymbols {
				return complexFromReal(&ast.Symbol{Name: n.Name}), nil
			}
			return nil, fmt.Errorf("complex standalone functions require constant expressions; found symbol %q", n.Name)
		}
	case *ast.UnaryExpr:
		if n == nil || n.Expr == nil {
			return nil, fmt.Errorf("invalid unary expression")
		}
		inner, err := evalStandaloneComplexExpr(n.Expr, allowRealSymbols)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.UnaryPlus:
			return inner, nil
		case ast.UnaryMinus:
			return complexNeg(inner), nil
		default:
			return nil, fmt.Errorf("unsupported unary operator")
		}
	case *ast.BinaryExpr:
		if n == nil || n.Left == nil || n.Right == nil {
			return nil, fmt.Errorf("invalid binary expression")
		}
		left, err := evalStandaloneComplexExpr(n.Left, allowRealSymbols)
		if err != nil {
			return nil, err
		}
		right, err := evalStandaloneComplexExpr(n.Right, allowRealSymbols)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return complexAdd(left, right), nil
		case ast.BinarySub:
			return complexSub(left, right), nil
		case ast.BinaryMul:
			return complexMul(left, right), nil
		case ast.BinaryDiv:
			if allowRealSymbols {
				return complexDivUnchecked(left, right), nil
			}
			return complexDiv(left, right)
		case ast.BinaryPow:
			rat, ok := evalNumericRat(n.Right)
			if !ok || rat == nil || !rat.IsInt() {
				return nil, fmt.Errorf("complex standalone functions only support integer exponents")
			}
			return complexPowInt(left, new(big.Int).Set(rat.Num()))
		default:
			return nil, fmt.Errorf("unsupported binary operator")
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return nil, fmt.Errorf("unsupported complex function call")
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		arg, err := evalStandaloneComplexExpr(n.Args[0], allowRealSymbols)
		if err != nil {
			return nil, err
		}
		switch name {
		case "abs", "modulus":
			return complexFromReal(complexModulusExpr(arg)), nil
		case "conj", "conjugate":
			return &complexConstExpr{
				Re: arg.Re,
				Im: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: arg.Im},
			}, nil
		case "re":
			return complexFromReal(arg.Re), nil
		case "im":
			return complexFromReal(arg.Im), nil
		case "exp":
			return complexExpExpr(arg), nil
		case "sin":
			return complexSinExpr(arg), nil
		case "cos":
			return complexCosExpr(arg), nil
		case "tan":
			if allowRealSymbols {
				return complexDivUnchecked(complexSinExpr(arg), complexCosExpr(arg)), nil
			}
			return complexDiv(complexSinExpr(arg), complexCosExpr(arg))
		case "sinh":
			return complexSinhExpr(arg), nil
		case "cosh":
			return complexCoshExpr(arg), nil
		case "tanh":
			if allowRealSymbols {
				return complexDivUnchecked(complexSinhExpr(arg), complexCoshExpr(arg)), nil
			}
			return complexDiv(complexSinhExpr(arg), complexCoshExpr(arg))
		case "sqrt":
			return complexPrincipalSqrtExpr(arg)
		default:
			return nil, fmt.Errorf("unsupported complex constant function %s", name)
		}
	default:
		return nil, fmt.Errorf("unsupported complex expression type %T", expr)
	}
}

func evalStandaloneComplexConstExpr(expr ast.Expr) (*complexConstExpr, error) {
	return evalStandaloneComplexExpr(expr, false)
}

func evalStandaloneComplexSymbolicExpr(expr ast.Expr) (*complexConstExpr, error) {
	return evalStandaloneComplexExpr(expr, true)
}

func parseStandaloneComplexConst(expr string) (*complexConstExpr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	return evalStandaloneComplexConstExpr(parsed)
}

func parseStandaloneComplexSymbolic(expr string) (*complexConstExpr, ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	cc, err := evalStandaloneComplexSymbolicExpr(parsed)
	if err != nil {
		return nil, nil, err
	}
	return cc, parsed, nil
}

func formatStandaloneComplexPart(expr ast.Expr) string {
	if expr == nil {
		return "0"
	}
	cleaned := rewriteNeutralElements(cloneExprAST(expr))
	raw := ast.Format(cleaned)
	if standaloneExprHasFreeSymbols(cleaned) {
		return raw
	}
	if simplified, err := SimplifyString(raw, "x"); err == nil && strings.TrimSpace(simplified) != "" {
		return simplified
	}
	return raw
}

func standaloneExprHasFreeSymbols(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		if n == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(n.Name))
		return name != "pi" && name != "e"
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return false
	case *ast.UnaryExpr:
		if n == nil {
			return false
		}
		return standaloneExprHasFreeSymbols(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		return standaloneExprHasFreeSymbols(n.Left) || standaloneExprHasFreeSymbols(n.Right)
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		for _, arg := range n.Args {
			if standaloneExprHasFreeSymbols(arg) {
				return true
			}
		}
		return false
	default:
		return true
	}
}

func ComplexRealPartString(expr string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	cc, err := evalStandaloneComplexSymbolicExpr(parsed)
	if err != nil {
		return "", err
	}
	return formatStandaloneComplexPart(cc.Re), nil
}

func ComplexImagPartString(expr string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	cc, err := evalStandaloneComplexSymbolicExpr(parsed)
	if err != nil {
		return "", err
	}
	return formatStandaloneComplexPart(cc.Im), nil
}

func realExprSign(expr ast.Expr) (int, error) {
	if expr == nil {
		return 0, nil
	}
	if rat, ok := evalNumericRat(expr); ok && rat != nil {
		return rat.Sign(), nil
	}
	prec := decimalPrecisionBits(80)
	eps := epsilonForDecimalPlaces(60, prec)
	val, err := evalNumericExpr(expr, prec, eps)
	if err != nil {
		floatVal, floatErr := evalNumericExprFloat64(expr, nil)
		if floatErr != nil {
			return 0, err
		}
		switch {
		case floatVal > signFloatNoise:
			return 1, nil
		case floatVal < -signFloatNoise:
			return -1, nil
		}
		return signOfSmallConstant(expr)
	}
	if new(big.Float).Abs(val).Cmp(big.NewFloat(signDecimalNoise)) > 0 {
		return val.Sign(), nil
	}
	return signOfSmallConstant(expr)
}

// A value this small may be the rounding of an exact zero: cos(pi/2) evaluates to a tiny number of
// either sign, and tan was reported continuous at pi/2 (Ferratica-zokqz).
const (
	signDecimalNoise = 1e-50
	signFloatNoise   = 1e-9

	maxConstantTextInError = 120
)

var errConstantSignUndecided = errors.New("the sign of a constant is undecided")

// signOfSmallConstant decides the sign exactly: 0 by the field's zero test, + or - by a rigorous
// enclosure (constant_enclosure.go). Neither is an error, never a guess.
func signOfSmallConstant(expr ast.Expr) (int, error) {
	// 1/10^70 arrives as a long product of integers.
	if q, ok := evalNumericRationalConstant(expr); ok {
		return q.Sign(), nil
	}
	if constantProvablyZero(simplifyKnownConstantCallsAST(expr)) {
		return 0, nil
	}
	for _, prec := range constantEnclosurePrecisions {
		// boxEnclosure has a work limit but no limit on the size of the expression: the real part of
		// 1/10^70 is written out as a long product.
		iv, ok := boxEnclosure(expr, laurentGuardVariable, new(big.Rat), new(big.Rat), prec)
		if !ok {
			break
		}
		switch {
		case iv.lo.Sign() > 0:
			return 1, nil
		case iv.hi.Sign() < 0:
			return -1, nil
		case iv.lo.Sign() == 0 && iv.hi.Sign() == 0:
			return 0, nil
		}
	}
	text := ast.Format(expr)
	if len(text) > maxConstantTextInError {
		text = text[:maxConstantTextInError] + "..."
	}
	return 0, fmt.Errorf("%w: %s", errConstantSignUndecided, text)
}

func simplifyRealStandaloneExpr(expr ast.Expr) string {
	if expr == nil {
		return "0"
	}
	raw := formatExpr(rewriteNeutralElements(expr))
	out, err := SimplifyString(raw, "x")
	if err == nil && strings.TrimSpace(out) != "" {
		return out
	}
	return raw
}

func realExprCanonicalString(expr ast.Expr) string {
	if expr == nil {
		return "0"
	}
	return strings.ReplaceAll(simplifyRealStandaloneExpr(expr), " ", "")
}

func absRealStandaloneExpr(expr ast.Expr) (string, error) {
	sign, err := realExprSign(expr)
	if err != nil {
		return "", err
	}
	switch {
	case sign > 0:
		return simplifyRealStandaloneExpr(expr), nil
	case sign < 0:
		return simplifyRealStandaloneExpr(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: expr}), nil
	default:
		return "0", nil
	}
}

func principalArgStringForComplex(cc *complexConstExpr) (string, error) {
	reSign, err := realExprSign(cc.Re)
	if err != nil {
		return "", err
	}
	imSign, err := realExprSign(cc.Im)
	if err != nil {
		return "", err
	}
	if reSign == 0 && imSign == 0 {
		return "", fmt.Errorf("Arg(0) is undefined")
	}
	if imSign == 0 {
		if reSign > 0 {
			return "0", nil
		}
		return "pi", nil
	}
	if reSign == 0 {
		if imSign > 0 {
			return "pi/2", nil
		}
		return "-pi/2", nil
	}
	absIm, err := absRealStandaloneExpr(cc.Im)
	if err != nil {
		return "", err
	}
	absRe, err := absRealStandaloneExpr(cc.Re)
	if err != nil {
		return "", err
	}
	if phiRat := specialPrincipalAngleRat(absIm, absRe); phiRat != nil {
		switch {
		case reSign > 0 && imSign > 0:
			return formatPiRat(phiRat), nil
		case reSign < 0 && imSign > 0:
			return formatPiRat(new(big.Rat).Sub(big.NewRat(1, 1), phiRat)), nil
		case reSign < 0 && imSign < 0:
			return formatPiRat(new(big.Rat).Neg(new(big.Rat).Sub(big.NewRat(1, 1), phiRat))), nil
		default:
			return formatPiRat(new(big.Rat).Neg(phiRat)), nil
		}
	}
	phi := specialPrincipalAngle(absIm, absRe)
	if phi == "" {
		phi = "arctan((" + absIm + ")/(" + absRe + "))"
	}
	switch {
	case reSign > 0 && imSign > 0:
		return phi, nil
	case reSign < 0 && imSign > 0:
		return "pi - (" + phi + ")", nil
	case reSign < 0 && imSign < 0:
		return "-(pi - (" + phi + "))", nil
	default:
		return "-(" + phi + ")", nil
	}
}

func specialPrincipalAngle(absIm, absRe string) string {
	if r := specialPrincipalAngleRat(absIm, absRe); r != nil {
		return formatPiRat(r)
	}
	return ""
}

func specialPrincipalAngleRat(absIm, absRe string) *big.Rat {
	normIm := strings.ReplaceAll(strings.TrimSpace(absIm), " ", "")
	normRe := strings.ReplaceAll(strings.TrimSpace(absRe), " ", "")
	switch {
	case normIm == normRe:
		return big.NewRat(1, 4)
	case normIm == "sqrt(3)" && normRe == "1":
		return big.NewRat(1, 3)
	case normIm == "1" && normRe == "sqrt(3)":
		return big.NewRat(1, 6)
	default:
		return nil
	}
}

func complexModulusExpr(cc *complexConstExpr) ast.Expr {
	return ast.NewCall("sqrt", ast.NewAdd(
		ast.NewPower(cc.Re, ast.NewNumberLiteral(big.NewRat(2, 1))),
		ast.NewPower(cc.Im, ast.NewNumberLiteral(big.NewRat(2, 1))),
	))
}

func AbsString(expr string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(ast.NewCall("abs", parsed), "x")
	return simplifyStandaloneFormattedExpr(parsed, "x"), nil
}

func SignString(expr string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(ast.NewCall("sgn", parsed), "x")
	return simplifyStandaloneFormattedExpr(parsed, "x"), nil
}

func ModulusString(expr string) (string, error) {
	cc, _, err := parseStandaloneComplexSymbolic(expr)
	if err != nil {
		return "", err
	}
	return simplifyRealStandaloneExpr(complexModulusExpr(cc)), nil
}

func ComplexArgString(expr string) (string, error) {
	cc, parsed, err := parseStandaloneComplexSymbolic(expr)
	if err != nil {
		return "", err
	}
	if standaloneExprHasFreeSymbols(cc.Re) || standaloneExprHasFreeSymbols(cc.Im) {
		return "Arg(" + formatExpr(parsed) + ")", nil
	}
	arg, err := principalArgStringForComplex(cc)
	if err == nil {
		return arg, nil
	}
	if strings.Contains(err.Error(), "determinate") || strings.Contains(err.Error(), "expected real constant expression") || strings.Contains(err.Error(), "non-numeric expression") {
		return "Arg(" + formatExpr(parsed) + ")", nil
	}
	return "", err
}

func PolarString(expr string) (string, error) {
	cc, parsed, err := parseStandaloneComplexSymbolic(expr)
	if err != nil {
		return "", err
	}
	modulus := simplifyRealStandaloneExpr(complexModulusExpr(cc))
	arg := ""
	if standaloneExprHasFreeSymbols(cc.Re) || standaloneExprHasFreeSymbols(cc.Im) {
		arg = "Arg(" + formatExpr(parsed) + ")"
	} else {
		arg, err = principalArgStringForComplex(cc)
		if err != nil {
			if strings.Contains(err.Error(), "determinate") || strings.Contains(err.Error(), "expected real constant expression") || strings.Contains(err.Error(), "non-numeric expression") {
				arg = "Arg(" + formatExpr(parsed) + ")"
			} else {
				return "", err
			}
		}
	}
	if isZeroStandaloneRealExpr(cc.Re) && isZeroStandaloneRealExpr(cc.Im) {
		return "0", nil
	}
	if modulus == "1" {
		return "cos(" + arg + ") + i*sin(" + arg + ")", nil
	}
	return modulus + "*(cos(" + arg + ") + i*sin(" + arg + "))", nil
}

func simplifyPositiveRealPowerString(base string, n int) string {
	baseExpr, err := parseStandaloneExpr(base)
	if err == nil {
		baseExpr = normalizeStandaloneExpr(baseExpr, "x")
		if rat, ok := evalNumericRat(baseExpr); ok && rat != nil {
			switch rat.Sign() {
			case 0:
				return "0"
			default:
				if rat.Cmp(big.NewRat(1, 1)) == 0 {
					return "1"
				}
			}
		}
	}
	if n <= 1 {
		return base
	}
	expr := "(" + base + ")^(1/" + strconv.Itoa(n) + ")"
	out, err := SimplifyString(expr, "x")
	if err == nil && strings.TrimSpace(out) != "" {
		return out
	}
	return expr
}

func formatPiShift(k, n int) string {
	if k == 0 {
		return ""
	}
	r := new(big.Rat).SetFrac(big.NewInt(int64(2*k)), big.NewInt(int64(n)))
	return formatPiRat(r)
}

func formatPiRat(r *big.Rat) string {
	if r == nil || r.Sign() == 0 {
		return "0"
	}
	num := new(big.Int).Abs(r.Num())
	den := r.Denom()
	sign := ""
	if r.Sign() < 0 {
		sign = "-"
	}
	if den.Cmp(big.NewInt(1)) == 0 {
		if num.Cmp(big.NewInt(1)) == 0 {
			return sign + "pi"
		}
		return sign + num.String() + "*pi"
	}
	if num.Cmp(big.NewInt(1)) == 0 {
		return sign + "pi/" + den.String()
	}
	return sign + num.String() + "*pi/" + den.String()
}

func parsePiRatString(s string) (*big.Rat, bool) {
	norm := strings.ReplaceAll(strings.TrimSpace(s), " ", "")
	switch norm {
	case "0":
		return big.NewRat(0, 1), true
	case "pi":
		return big.NewRat(1, 1), true
	case "-pi":
		return big.NewRat(-1, 1), true
	}
	sign := int64(1)
	if strings.HasPrefix(norm, "-") {
		sign = -1
		norm = strings.TrimPrefix(norm, "-")
	}
	if norm == "" {
		return nil, false
	}
	if strings.Contains(norm, "*pi/") {
		parts := strings.Split(norm, "*pi/")
		if len(parts) != 2 {
			return nil, false
		}
		num, ok1 := new(big.Int).SetString(parts[0], 10)
		den, ok2 := new(big.Int).SetString(parts[1], 10)
		if !ok1 || !ok2 || den.Sign() == 0 {
			return nil, false
		}
		if sign < 0 {
			num.Neg(num)
		}
		return new(big.Rat).SetFrac(num, den), true
	}
	if strings.HasPrefix(norm, "pi/") {
		den, ok := new(big.Int).SetString(strings.TrimPrefix(norm, "pi/"), 10)
		if !ok || den.Sign() == 0 {
			return nil, false
		}
		num := big.NewInt(sign)
		return new(big.Rat).SetFrac(num, den), true
	}
	if strings.HasSuffix(norm, "*pi") {
		num, ok := new(big.Int).SetString(strings.TrimSuffix(norm, "*pi"), 10)
		if !ok {
			return nil, false
		}
		if sign < 0 {
			num.Neg(num)
		}
		return new(big.Rat).SetInt(num), true
	}
	return nil, false
}

func divideAngleString(theta string, n int) string {
	if n == 0 {
		return theta
	}
	if rat, ok := parsePiRatString(theta); ok {
		return formatPiRat(new(big.Rat).Quo(rat, big.NewRat(int64(n), 1)))
	}
	return "(" + theta + ")/" + strconv.Itoa(n)
}

func principalRootString(expr, indexExpr string) (string, error) {
	n, err := parsePositiveIntExpr(indexExpr, "root index")
	if err != nil {
		return "", err
	}
	cc, err := parseStandaloneComplexConst(expr)
	if err != nil {
		return "", err
	}
	reSign, err := realExprSign(cc.Re)
	if err != nil {
		return "", err
	}
	imSign, err := realExprSign(cc.Im)
	if err != nil {
		return "", err
	}
	if reSign == 0 && imSign == 0 {
		return "0", nil
	}
	modulus := simplifyRealStandaloneExpr(complexModulusExpr(cc))
	rootRadius := simplifyPositiveRealPowerString(modulus, n)
	theta, err := principalArgStringForComplex(cc)
	if err != nil {
		return "", err
	}
	angle := divideAngleString(theta, n)
	if rootRadius == "1" {
		return "cos(" + angle + ") + i*sin(" + angle + ")", nil
	}
	return rootRadius + "*(cos(" + angle + ") + i*sin(" + angle + "))", nil
}

func RootString(expr, indexExpr string) (string, error) {
	return principalRootString(expr, indexExpr)
}

func RootsString(expr, indexExpr string) (string, error) {
	n, err := parsePositiveIntExpr(indexExpr, "roots index")
	if err != nil {
		return "", err
	}
	cc, err := parseStandaloneComplexConst(expr)
	if err != nil {
		return "", err
	}
	reSign, err := realExprSign(cc.Re)
	if err != nil {
		return "", err
	}
	imSign, err := realExprSign(cc.Im)
	if err != nil {
		return "", err
	}
	if reSign == 0 && imSign == 0 {
		return "[0]", nil
	}
	modulus := simplifyRealStandaloneExpr(complexModulusExpr(cc))
	rootRadius := simplifyPositiveRealPowerString(modulus, n)
	theta, err := principalArgStringForComplex(cc)
	if err != nil {
		return "", err
	}
	parts := make([]string, 0, n)
	for k := 0; k < n; k++ {
		angle := divideAngleString(theta, n)
		if shift := formatPiShift(k, n); shift != "" && shift != "0" {
			if angle == "0" {
				angle = shift
			} else {
				angle += " + " + shift
			}
		}
		root := "cos(" + angle + ") + i*sin(" + angle + ")"
		if rootRadius != "1" {
			root = rootRadius + "*(" + root + ")"
		}
		parts = append(parts, root)
	}
	return "[" + strings.Join(parts, ", ") + "]", nil
}

func RootsOfUnityString(indexExpr string) (string, error) {
	return RootsString("1", indexExpr)
}
