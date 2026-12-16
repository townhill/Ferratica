package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// normalizeTrigCarrierAlgebraicImage reduces a substitution image in the local
// quadratic presentation K(u)[s]/(s^2-Q).  The caller supplies Q=1-u^2 for a
// sine/cosine carrier or Q=1+u^2 for a tangent carrier.  Only powers of the
// distinguished generator s=sqrt(Q) are combined; unrelated radicals are left
// untouched.  This is an algebraic-function-field normalization, not a global
// principal-branch rewrite.
func normalizeTrigCarrierAlgebraicImage(source, variable, quadratic string) (string, bool) {
	e, err := parseStandaloneExpr(source)
	if err != nil || e == nil {
		return source, false
	}
	q, err := parseStandaloneExpr(quadratic)
	if err != nil || q == nil {
		return source, false
	}

	current := e
	changed := false
	for i := 0; i < 4; i++ {
		next, ch := reduceTrigCarrierGenerator(current, q, variable)
		next = simplifyOutputAST(next, variable)
		changed = changed || ch || ast.FormatS(next) != ast.FormatS(current)
		if ast.FormatS(next) == ast.FormatS(current) {
			current = next
			break
		}
		current = next
	}

	formatted := strings.TrimSpace(formatExpr(current))
	if formatted == "" {
		return source, false
	}
	return formatted, changed || formatted != strings.TrimSpace(source)
}

func reduceTrigCarrierGenerator(e, quadratic ast.Expr, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, changed := reduceTrigCarrierGenerator(n.Expr, quadratic, variable)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, changed
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		changed := false
		for i, arg := range n.Args {
			args[i], changed = reduceTrigCarrierGeneratorAcc(arg, quadratic, variable, changed)
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(args) == 1 &&
			univariateRationalEquivalent(args[0], quadratic, variable) {
			return buildPowerWithExponent(cloneExprAST(quadratic), big.NewRat(1, 2)), true
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, changed
	case *ast.BinaryExpr:
		left, chL := reduceTrigCarrierGenerator(n.Left, quadratic, variable)
		right, chR := reduceTrigCarrierGenerator(n.Right, quadratic, variable)
		changed := chL || chR
		if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
			if distributed, ok := distributeCarrierDenominatorOverAdd(
				&ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, quadratic, variable,
			); ok {
				reduced, _ := reduceTrigCarrierGenerator(distributed, quadratic, variable)
				return reduced, true
			}
		}
		if n.Op == ast.BinaryPow {
			outer, okOuter := extractNumericConstant(right)
			if okOuter && outer.Denom().Cmp(big.NewInt(2)) == 0 {
				if split, ok := splitCarrierRationalHalfPower(left, outer, quadratic, variable); ok {
					reduced, _ := reduceTrigCarrierGenerator(split, quadratic, variable)
					return reduced, true
				}
			}
			if okOuter && outer.IsInt() {
				if base, inner, okInner := carrierQuadraticPower(left, quadratic, variable); okInner {
					return buildPowerWithExponent(base, new(big.Rat).Mul(inner, outer)), true
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, changed
		}
		if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
			rebuilt, combined := collectAndRebuildCarrierProduct(
				&ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, quadratic, variable,
			)
			return rebuilt, changed || combined
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, changed
	default:
		return e, false
	}
}

// distributeCarrierDenominatorOverAdd applies (A+B)/s=A/s+B/s only when a
// denominator factor is a power of the distinguished carrier generator. This exposes
// the coefficient-wise reduction in the two-dimensional K(u)-basis {1,s}; it is not a
// general expression expander. The term cap prevents accidental swell before reduction.
func distributeCarrierDenominatorOverAdd(e, quadratic ast.Expr, variable string) (ast.Expr, bool) {
	numerators, denominators := collectProductQuotientFactors(e)
	hasCarrierDenominator := false
	for _, factor := range denominators {
		if _, _, ok := carrierQuadraticPower(factor, quadratic, variable); ok {
			hasCarrierDenominator = true
			break
		}
	}
	if !hasCarrierDenominator {
		return e, false
	}
	for i, factor := range numerators {
		terms := splitStandaloneAdditiveTerms(factor)
		if len(terms) < 2 || len(terms) > 8 {
			continue
		}
		pieces := make([]ast.Expr, 0, len(terms))
		for _, term := range terms {
			pieceNumerators := append([]ast.Expr(nil), numerators...)
			pieceNumerators[i] = term
			pieces = append(pieces, buildRemainingExpr(pieceNumerators, denominators))
		}
		return joinStandaloneAdditiveTerms(pieces), true
	}
	return e, false
}

// splitCarrierRationalHalfPower rewrites (N/Q^k)^p as
// N^p*Q^(-k*p) when p is half-integral and Q is the distinguished carrier
// quadratic.  This is reduction in the selected local algebraic presentation;
// it is what turns, for example,
//
//	(4-5/(1-u^2))^(-3/2)/sqrt(1-u^2)
//
// into (1-u^2)/(-1-4*u^2)^(3/2).
func splitCarrierRationalHalfPower(base ast.Expr, exponent *big.Rat, quadratic ast.Expr, variable string) (ast.Expr, bool) {
	if exponent == nil || exponent.Denom().Cmp(big.NewInt(2)) != 0 {
		return nil, false
	}
	rat, ok := exprToUniRational(base, variable)
	if !ok || len(rat.num) == 0 || len(rat.den) <= 1 {
		return nil, false
	}
	numerator := uniCoefficientsExpr(variable, rat.num)
	denominator := uniCoefficientsExpr(variable, rat.den)
	if numerator == nil || denominator == nil {
		return nil, false
	}
	for k := 1; k <= 8; k++ {
		qPower := ast.Expr(cloneExprAST(quadratic))
		if k > 1 {
			qPower = ast.NewPower(qPower, ast.NewNumberLiteral(big.NewRat(int64(k), 1)))
		}
		if !univariateRationalEquivalent(denominator, qPower, variable) {
			continue
		}
		return ast.NewMul(
			ast.NewPower(numerator, ast.NewNumberLiteral(new(big.Rat).Set(exponent))),
			ast.NewPower(cloneExprAST(quadratic), ast.NewNumberLiteral(new(big.Rat).Mul(big.NewRat(int64(-k), 1), exponent))),
		), true
	}
	return nil, false
}

func uniCoefficientsExpr(variable string, coefficients []*big.Rat) ast.Expr {
	poly := uniCoeffsToPolyOverField(variable, coefficients)
	if poly == nil {
		return nil
	}
	e, err := parseStandaloneExpr(poly.String())
	if err != nil {
		return nil
	}
	return e
}

func reduceTrigCarrierGeneratorAcc(e, quadratic ast.Expr, variable string, prior bool) (ast.Expr, bool) {
	out, changed := reduceTrigCarrierGenerator(e, quadratic, variable)
	return out, prior || changed
}

type carrierProductFactor struct {
	expr        ast.Expr
	denominator bool
}

func collectAndRebuildCarrierProduct(e, quadratic ast.Expr, variable string) (ast.Expr, bool) {
	factors := make([]carrierProductFactor, 0, 8)
	exponent := big.NewRat(0, 1)
	found := 0
	var collect func(ast.Expr, bool)
	collect = func(node ast.Expr, denominator bool) {
		if bin, ok := node.(*ast.BinaryExpr); ok {
			switch bin.Op {
			case ast.BinaryMul:
				collect(bin.Left, denominator)
				collect(bin.Right, denominator)
				return
			case ast.BinaryDiv:
				collect(bin.Left, denominator)
				collect(bin.Right, !denominator)
				return
			}
		}
		if _, power, ok := carrierQuadraticPower(node, quadratic, variable); ok {
			if denominator {
				exponent.Sub(exponent, power)
			} else {
				exponent.Add(exponent, power)
			}
			found++
			return
		}
		factors = append(factors, carrierProductFactor{expr: node, denominator: denominator})
	}
	collect(e, false)
	if found == 0 || (found == 1 && exponent.Sign() != 0) {
		return e, false
	}

	if exponent.Sign() != 0 {
		factors = append(factors, carrierProductFactor{
			expr:        buildPowerWithExponent(cloneExprAST(quadratic), new(big.Rat).Abs(exponent)),
			denominator: exponent.Sign() < 0,
		})
	}
	numerator := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	denominator := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	for _, factor := range factors {
		if factor.denominator {
			denominator = multiplyCarrierFactor(denominator, factor.expr)
		} else {
			numerator = multiplyCarrierFactor(numerator, factor.expr)
		}
	}
	if denominator.IsOne() {
		return numerator, true
	}
	return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: numerator, Right: denominator}, true
}

func multiplyCarrierFactor(left, right ast.Expr) ast.Expr {
	if left == nil || left.IsOne() {
		return right
	}
	if right == nil || right.IsOne() {
		return left
	}
	return &ast.BinaryExpr{Op: ast.BinaryMul, Left: left, Right: right}
}

func carrierQuadraticPower(e, quadratic ast.Expr, variable string) (ast.Expr, *big.Rat, bool) {
	if univariateRationalEquivalent(e, quadratic, variable) {
		return cloneExprAST(quadratic), big.NewRat(1, 1), true
	}
	if call, ok := e.(*ast.CallExpr); ok && call.Callee != nil &&
		strings.EqualFold(call.Callee.Name, "sqrt") && len(call.Args) == 1 &&
		univariateRationalEquivalent(call.Args[0], quadratic, variable) {
		return cloneExprAST(quadratic), big.NewRat(1, 2), true
	}
	if power, ok := e.(*ast.BinaryExpr); ok && power.Op == ast.BinaryPow &&
		univariateRationalEquivalent(power.Left, quadratic, variable) {
		if exponent, ok := extractNumericConstant(power.Right); ok {
			return cloneExprAST(quadratic), exponent, true
		}
	}
	if binary, ok := e.(*ast.BinaryExpr); ok {
		switch binary.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			leftExp, leftOK := carrierQuadraticExponentOrOne(binary.Left, quadratic, variable)
			rightExp, rightOK := carrierQuadraticExponentOrOne(binary.Right, quadratic, variable)
			if leftOK && rightOK {
				combined := new(big.Rat).Set(leftExp)
				if binary.Op == ast.BinaryMul {
					combined.Add(combined, rightExp)
				} else {
					combined.Sub(combined, rightExp)
				}
				return cloneExprAST(quadratic), combined, true
			}
		case ast.BinaryPow:
			if innerBase, innerExp, ok := carrierQuadraticPower(binary.Left, quadratic, variable); ok {
				if outer, ok := extractNumericConstant(binary.Right); ok && outer.IsInt() {
					return innerBase, new(big.Rat).Mul(innerExp, outer), true
				}
			}
		}
	}
	return nil, nil, false
}

func carrierQuadraticExponentOrOne(e, quadratic ast.Expr, variable string) (*big.Rat, bool) {
	if e != nil && e.IsOne() {
		return big.NewRat(0, 1), true
	}
	_, exponent, ok := carrierQuadraticPower(e, quadratic, variable)
	return exponent, ok
}

func univariateRationalEquivalent(a, b ast.Expr, variable string) bool {
	ra, okA := exprToUniRational(a, variable)
	rb, okB := exprToUniRational(b, variable)
	if !okA || !okB || len(ra.den) == 0 || len(rb.den) == 0 {
		return false
	}
	left := uniTrim(uniMul(ra.num, rb.den))
	right := uniTrim(uniMul(rb.num, ra.den))
	if len(left) != len(right) {
		return false
	}
	for i := range left {
		li, ri := left[i], right[i]
		if li == nil {
			li = big.NewRat(0, 1)
		}
		if ri == nil {
			ri = big.NewRat(0, 1)
		}
		if li.Cmp(ri) != 0 {
			return false
		}
	}
	return true
}

// substituteTangentCarrier applies t=tan(theta),
// sin(theta)=t/sqrt(1+t^2), cos(theta)=1/sqrt(1+t^2), and includes
// dx=dt/(theta'*(1+t^2)).  The input must already contain only sin/cos of theta.
func substituteTangentCarrier(e ast.Expr, thetaStr, tVar string, thetaPrime *big.Rat) (string, bool) {
	if thetaPrime == nil || thetaPrime.Sign() == 0 {
		return "", false
	}
	var rewrite func(ast.Expr) (string, bool)
	rewrite = func(node ast.Expr) (string, bool) {
		switch n := node.(type) {
		case *ast.NumberLiteral, *ast.Symbol:
			return carrierImageLeafText(n), true
		case *ast.UnaryExpr:
			inner, ok := rewrite(n.Expr)
			if !ok {
				return "", false
			}
			if n.Op == ast.UnaryMinus {
				return "-(" + inner + ")", true
			}
			return "(" + inner + ")", true
		case *ast.BinaryExpr:
			left, okL := rewrite(n.Left)
			right, okR := rewrite(n.Right)
			if !okL || !okR {
				return "", false
			}
			op := map[ast.BinaryOp]string{
				ast.BinaryAdd: "+", ast.BinarySub: "-", ast.BinaryMul: "*",
				ast.BinaryDiv: "/", ast.BinaryPow: "^",
			}[n.Op]
			if op == "" {
				return "", false
			}
			return "(" + left + op + right + ")", true
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				name := strings.ToLower(n.Callee.Name)
				if name == "sin" || name == "cos" {
					if strings.TrimSpace(formatExpr(n.Args[0])) != thetaStr {
						return "", false
					}
					root := "sqrt(1+" + tVar + "^2)"
					if name == "sin" {
						return "(" + tVar + "/" + root + ")", true
					}
					return "(1/" + root + ")", true
				}
				if isCircularTrigName(name) {
					return "", false
				}
			}
			args := make([]string, len(n.Args))
			for i, arg := range n.Args {
				value, ok := rewrite(arg)
				if !ok {
					return "", false
				}
				args[i] = value
			}
			name := "?"
			if n.Callee != nil {
				name = n.Callee.Name
			}
			return name + "(" + strings.Join(args, ",") + ")", true
		default:
			return "", false
		}
	}
	body, ok := rewrite(e)
	if !ok {
		return "", false
	}
	return "(" + body + ")/((" + ratLit(thetaPrime) + ")*(1+" + tVar + "^2))", true
}
