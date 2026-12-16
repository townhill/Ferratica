package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// trigSymbolicPowerPrimitive integrates C*(e*cos(theta))^p*(a+b*sin(theta))^q
// and its sine/cosine mirror, after the elementary routes have declined.
// Put W=a+b*sin(theta), r=(p-1)/2. In U=W the differential is a constant
// times U^q*(1-U/(a+b))^r*(1-U/(a-b))^r dU. For negative integer q use U=1/W instead:
// its monomial exponent is -q-p-1 and its two slopes are a+b and a-b.
// The ratio of the ORIGINAL differential to either image has logarithmic
// derivative zero. Keeping that ratio explicitly preserves principal powers,
// even for symbolic p; no splitting of a principal power is assumed.
//
// NIST Handbook (2010), 16.13.1, printed p.413 (PDF p.11, visually checked):
// differentiating U^alpha/alpha*F1(alpha;-r,-r;alpha+1;k1*U,k2*U)
// termwise gives U^(alpha-1)*(1-k1*U)^r*(1-k2*U)^r, since
// (alpha)_N/(alpha+1)_N=alpha/(alpha+N). Analytic continuation extends
// the identity on the principal cut domain. The final original differential
// is independently checked by the caller's existing complex-AD gate.
func trigSymbolicPowerPrimitive(expr ast.Expr, variable string) (string, bool) {
	return trigAffinePowerPrimitive(expr, variable, false)
}

// trigSymbolicRDEPrimitive proves the generic symbolic-power family
// non-elementary when q is rational but not a positive integer.
// In u=sin(theta), v=(1-u^2)^r*(a+b*u)^q, r=(p-1)/2, an elementary primitive
// would require Y'+(v'/v)Y=1 with Y rational (Bronstein Thm 5.9.1, equation 5.16,
// printed p.161, chapter PDF p.33, visually checked). The indeterminate p makes
// the residues r nonrational, so v is a hyperexponential monomial. At u=+-1,
// Y must vanish. It has no finite poles: at -a/b cancellation of a pole of
// order j would require q=j, a positive integer; every other ordinary pole is
// impossible by differentiation. Thus Y is polynomial. At infinity its degree
// is 1, since the leading multiplier m+p-1+q cannot vanish. A degree-1
// polynomial cannot vanish at both +-1. The contradiction proves that this
// family can use Appell before running the general elementary search. Integer
// specializations of p and coincident poles a=+-b are outside this scope.
func trigSymbolicRDEPrimitive(expr ast.Expr, variable string) (string, bool) {
	return trigAffinePowerPrimitive(expr, variable, true)
}

func trigAffinePowerPrimitive(expr ast.Expr, variable string, nonElementaryOnly bool) (string, bool) {
	working, theta, thetaStr, beta, ok := oddParityPrepare(expr, variable)
	if !ok {
		return "", false
	}
	for _, kept := range []string{"sin", "cos"} {
		companion := "cos"
		if kept == "cos" {
			companion = "sin"
		}
		dummy := freshVariableName("U", working)
		nums, dens, _ := collectMulFactors(working)
		var p, q, w ast.Expr
		var a, b sicfCoef
		valid := true
		for side, factors := range [][]ast.Expr{nums, dens} {
			for _, factor := range factors {
				if !containsVariable(factor, variable) {
					continue
				}
				base, exponent := factor, ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
				if root, rational, symbolic, power := peelRadicalFactor(factor, variable); power {
					base = root
					if symbolic != nil {
						exponent = symbolic
					} else if rational != nil {
						exponent = ast.NewNumberLiteral(rational)
					}
				}
				if containsVariable(exponent, variable) {
					valid = false
					break
				}
				if side == 1 {
					exponent = negateExprAST(exponent)
				}
				if image, mapped := oddParitySubstituteSym(base, companion, thetaStr, dummy, variable); mapped {
					if order, monomial := trigCompanionMonomialOrder(image, dummy); monomial {
						if order != 1 {
							exponent = ast.NewMul(ast.NewNumberLiteral(big.NewRat(int64(order), 1)), exponent)
						}
						if p == nil {
							p = exponent
						} else {
							p = ast.NewAdd(p, exponent)
						}
						continue
					}
				}
				if q == nil {
					if image, mapped := oddParitySubstituteSym(base, kept, thetaStr, dummy, variable); mapped {
						if poly, polynomial := sicfPoly(image, dummy, 1); polynomial && len(poly) == 2 && sicfNonzero(poly[1]) {
							a, b, q, w = poly[0], poly[1], exponent, cloneExprAST(base)
							continue
						}
					}
				}
				valid = false
				break
			}
			if !valid {
				break
			}
		}
		if !valid || p == nil || q == nil {
			continue
		}
		if _, numeric := evalNumericRationalConstant(p); numeric {
			continue // preserve the established rational-exponent owners
		}
		if nonElementaryOnly {
			parameter, symbolic := p.(*ast.Symbol)
			declared := false
			if symbolic {
				for _, name := range extractSymbolicParams(expr, variable) {
					declared = declared || name == parameter.Name
				}
			}
			polePower, integer := evalNumericRationalConstant(q)
			if !declared || !integer || polePower.IsInt() && polePower.Sign() > 0 ||
				!sicfNonzero(sicfAdd(a, b)) || !sicfNonzero(sicfSub(a, b)) ||
				radicalStringIsZero(sicfAdd(a, b).text()) || radicalStringIsZero(sicfSub(a, b).text()) {
				continue
			}
		}
		one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
		r := ast.NewDiv(ast.NewSub(cloneExprAST(p), one()), ast.NewNumberLiteral(big.NewRat(2, 1)))
		u, alpha := w, ast.Expr(ast.NewAdd(cloneExprAST(q), one()))
		plus, minus := sicfAdd(a, b), sicfSub(a, b)
		inverse := !sicfNonzero(plus) || !sicfNonzero(minus)
		if literal, numeric := evalNumericRationalConstant(q); numeric && literal.IsInt() && literal.Sign() < 0 {
			inverse = true // avoid alpha+1 a nonpositive integer
		}
		var k1, k2 sicfCoef
		derivative := ast.Expr(ast.NewMul(cloneExprAST(beta), ast.NewCall(companion, cloneExprAST(theta))))
		if kept == "cos" {
			derivative = negateExprAST(derivative)
		}
		bAST, err := parseStandaloneExpr(b.str())
		if err != nil {
			continue
		}
		derivative = ast.NewMul(bAST, derivative)
		if inverse {
			u = ast.NewDiv(one(), cloneExprAST(w))
			alpha = negateExprAST(ast.NewAdd(cloneExprAST(q), cloneExprAST(p)))
			k1, k2 = plus, minus
			derivative = negateExprAST(ast.NewDiv(derivative, positiveIntegerPowerAST(w, 2)))
		} else {
			k1, k2 = sicfDiv(sicfInt(1), plus), sicfDiv(sicfInt(1), minus)
		}
		x1, e1 := parseStandaloneExpr(k1.str())
		x2, e2 := parseStandaloneExpr(k2.str())
		if e1 != nil || e2 != nil {
			continue
		}
		x1, x2 = ast.NewMul(x1, cloneExprAST(u)), ast.NewMul(x2, cloneExprAST(u))
		image := ast.NewMul(ast.NewPower(cloneExprAST(u), ast.NewSub(cloneExprAST(alpha), one())),
			ast.NewMul(ast.NewPower(ast.NewSub(one(), cloneExprAST(x1)), cloneExprAST(r)), ast.NewPower(ast.NewSub(one(), cloneExprAST(x2)), cloneExprAST(r))))
		unit := ast.NewDiv(cloneExprAST(expr), ast.NewMul(derivative, image))
		primitive := ast.NewMul(ast.NewDiv(ast.NewPower(cloneExprAST(u), cloneExprAST(alpha)), cloneExprAST(alpha)),
			ast.NewCall("AppellF1", cloneExprAST(alpha), negateExprAST(cloneExprAST(r)), negateExprAST(cloneExprAST(r)), ast.NewAdd(cloneExprAST(alpha), one()), x1, x2))
		return formatExpr(rewriteNeutralElements(ast.NewMul(unit, primitive))), true
	}
	return "", false
}

// trigBinomialImagePrimitive is used after the outer elementary routes have
// declined: one binomial has a 2F1 primitive, two have an AppellF1 primitive.
// assembleBinomialAntiderivative retains the existing principal-branch units.
func trigBinomialImagePrimitive(expr ast.Expr, variable string) (string, bool) {
	if answer, _, ok := appellF1BinomialProductCandidate(expr, variable); ok {
		return answer, true
	}
	in, ok := matchBinomialProductIntegrand(expr, variable)
	if !ok || len(in.bases) != 1 || !binomialFreeConstantsNondegenerate(in, variable) {
		return "", false
	}
	s, ok := binomialS(in)
	if !ok {
		return "", false
	}
	f := in.bases[0]
	special := ast.NewCall("Hypergeometric2F1", ast.NewNumberLiteral(s), negatedExponentExpr(f),
		ast.NewNumberLiteral(new(big.Rat).Add(s, big.NewRat(1, 1))), binomialRatioOf(f, variable, in.n).argument())
	primitive, ok := assembleBinomialAntiderivative(in, variable, special)
	if !ok {
		return "", false
	}
	answer := formatExpr(primitive)
	return answer, verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable).Certifies()
}
