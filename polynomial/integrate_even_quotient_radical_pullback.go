package polynomial

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateEvenQuotientRadicalPullback integrates
//
//	∫ c · ((a+b·x²)/x²)^(p/q) · (a+b·x²)^s · x^m dx,   a,b ∈ ℚ*, s ∈ (1/2)ℤ, m ∈ ℤ,
//
// by the exact pullback u^Q = (a+b·x²)/x² with Q = lcm(q, 2·denom(s), …) chosen so all
// exponents integralize:
//
//	x² = a/(u^Q−b),  a+b·x² = a·u^Q/(u^Q−b),  dx = −(Q/2)·a·u^(Q−1)/(x·(u^Q−b)²) du,
//	1/x = (u^Q−b)^(1/2)/√a.
//
// The image is const·u^j·(u^Q−b)^i with j = Q·p/q + Q·s + Q − 1 and
// i = −s − m/2 − 3/2, both required INTEGER — then the u-integral is a plain binomial
// power/Chebyshev problem the pipeline integrates. RUBI Timofeev flagship
// (Ferratica): ∫((2+x²)/x²)^(7/9)/(2+x²)^(3/2) dx (p/q=7/9, s=−3/2, m=0, Q=18)
// maps to ∫−(9/2)·u⁴ du = −(9/10)u⁵, i.e. −(9/10)(1+2/x²)^(5/18)·… the expected
// −(9/10)(1+2/x²)^(7/9)·x/√(2+x²). The result is numeric-verified before adoption.
func tryIntegrateEvenQuotientRadicalPullback(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	nums, dens, sign := collectMulFactors(expr)
	c := big.NewRat(int64(sign), 1)

	var (
		aRat, bRat *big.Rat
		pq         *big.Rat // quotient-power exponent p/q
		sExp       = big.NewRat(0, 1)
		mPow       = 0
	)

	// matchEvenQuadratic recognizes a+b·x² (a,b ≠ 0) returning (a, b).
	matchEvenQuadratic := func(e ast.Expr) (*big.Rat, *big.Rat, bool) {
		coeffs, okC := polyExprToCoeffs(e, variable)
		if !okC || len(coeffs) != 3 {
			return nil, nil, false
		}
		if coeffs[0] == nil || coeffs[0].Sign() == 0 || coeffs[2] == nil || coeffs[2].Sign() == 0 {
			return nil, nil, false
		}
		if coeffs[1] != nil && coeffs[1].Sign() != 0 {
			return nil, nil, false
		}
		return coeffs[0], coeffs[2], true
	}
	sameAB := func(a, b *big.Rat) bool {
		return aRat != nil && a.Cmp(aRat) == 0 && b.Cmp(bRat) == 0
	}
	// matchQuotientBase recognizes (a+b·x²)/x² (either spelling: Div, or expanded
	// b + a/x² is NOT handled — keep the literal quotient spelling of the audit family).
	matchQuotientBase := func(e ast.Expr) (*big.Rat, *big.Rat, bool) {
		div, okD := e.(*ast.BinaryExpr)
		if !okD || div.Op != ast.BinaryDiv {
			return nil, nil, false
		}
		den, okDen := div.Right.(*ast.BinaryExpr)
		if !okDen || den.Op != ast.BinaryPow {
			return nil, nil, false
		}
		if sym, okS := den.Left.(*ast.Symbol); !okS || sym.Name != variable {
			return nil, nil, false
		}
		if e2, okE := extractSimpleRationalLiteral(den.Right); !okE || e2 == nil || e2.Cmp(big.NewRat(2, 1)) != 0 {
			return nil, nil, false
		}
		return matchEvenQuadratic(div.Left)
	}

	classify := func(f ast.Expr, inDen bool) bool {
		flip := func(r *big.Rat) *big.Rat {
			if inDen {
				return new(big.Rat).Neg(r)
			}
			return r
		}
		if rc, ok := extractNumericConstant(f); ok {
			if rc.Sign() == 0 {
				return false
			}
			if inDen {
				c.Quo(c, rc)
			} else {
				c.Mul(c, rc)
			}
			return true
		}
		// x^k
		if sym, okS := f.(*ast.Symbol); okS && sym.Name == variable {
			if inDen {
				mPow--
			} else {
				mPow++
			}
			return true
		}
		if pw, okP := f.(*ast.BinaryExpr); okP && pw.Op == ast.BinaryPow {
			exp, okE := extractSimpleRationalLiteral(pw.Right)
			if okE && exp != nil {
				// x^k
				if sym, okS := pw.Left.(*ast.Symbol); okS && sym.Name == variable && exp.IsInt() && exp.Num().IsInt64() {
					k := int(exp.Num().Int64())
					if inDen {
						mPow -= k
					} else {
						mPow += k
					}
					return true
				}
				// ((a+b·x²)/x²)^(p/q)
				if a, b, okQB := matchQuotientBase(pw.Left); okQB && !exp.IsInt() {
					if aRat == nil {
						aRat, bRat = a, b
					} else if !sameAB(a, b) {
						return false
					}
					if pq != nil {
						return false
					}
					pq = flip(new(big.Rat).Set(exp))
					return true
				}
				// (a+b·x²)^s, s integer or half-integer
				if a, b, okEQ := matchEvenQuadratic(pw.Left); okEQ {
					den := exp.Denom().Int64()
					if den != 1 && den != 2 {
						return false
					}
					if aRat == nil {
						aRat, bRat = a, b
					} else if !sameAB(a, b) {
						return false
					}
					sExp.Add(sExp, flip(exp))
					return true
				}
			}
		}
		// sqrt(a+b·x²)
		if call, okC := f.(*ast.CallExpr); okC && call.Callee != nil &&
			strings.ToLower(call.Callee.Name) == "sqrt" && len(call.Args) == 1 {
			if a, b, okEQ := matchEvenQuadratic(call.Args[0]); okEQ {
				if aRat == nil {
					aRat, bRat = a, b
				} else if !sameAB(a, b) {
					return false
				}
				sExp.Add(sExp, flip(big.NewRat(1, 2)))
				return true
			}
		}
		// bare a+b·x² polynomial factor
		if a, b, okEQ := matchEvenQuadratic(f); okEQ {
			if aRat == nil {
				aRat, bRat = a, b
			} else if !sameAB(a, b) {
				return false
			}
			sExp.Add(sExp, flip(big.NewRat(1, 1)))
			return true
		}
		return false
	}
	for _, f := range nums {
		if !classify(f, false) {
			return "", false
		}
	}
	for _, f := range dens {
		if !classify(f, true) {
			return "", false
		}
	}
	if pq == nil || aRat == nil || c.Sign() == 0 {
		return "", false
	}

	// Q = lcm(denom(p/q), 2) so that Q·p/q and Q·s are integers (s ∈ (1/2)ℤ).
	q := pq.Denom().Int64()
	Q := q
	if Q%2 != 0 {
		Q *= 2
	}
	qpq := new(big.Rat).Mul(pq, big.NewRat(Q, 1))
	qs := new(big.Rat).Mul(sExp, big.NewRat(Q, 1))
	if !qpq.IsInt() || !qs.IsInt() || !qpq.Num().IsInt64() || !qs.Num().IsInt64() {
		return "", false
	}
	// j = Q·p/q + Q·s + Q − 1 (u-exponent), i = −s − m/2 − 3/2 ((u^Q−b)-exponent).
	j := qpq.Num().Int64() + qs.Num().Int64() + Q - 1
	iRat := new(big.Rat).Neg(sExp)
	iRat.Sub(iRat, big.NewRat(int64(mPow), 2))
	iRat.Sub(iRat, big.NewRat(3, 2))
	if !iRat.IsInt() || !iRat.Num().IsInt64() {
		return "", false
	}
	iExp := iRat.Num().Int64()

	// Constant: c · a^(s+m/2+1/2) · (−Q/2). The a-power may be half-integral — carry the
	// fractional part as sqrt(a).
	aPow := new(big.Rat).Add(sExp, big.NewRat(int64(mPow), 2))
	aPow.Add(aPow, big.NewRat(1, 2))
	constParts := []string{"(" + ratLit(new(big.Rat).Mul(c, big.NewRat(-Q, 2))) + ")"}
	twoAPow := new(big.Rat).Mul(aPow, big.NewRat(2, 1))
	if !twoAPow.IsInt() || !twoAPow.Num().IsInt64() {
		return "", false
	}
	halfSteps := twoAPow.Num().Int64() // a^(halfSteps/2)
	intPart := halfSteps / 2
	if halfSteps%2 != 0 {
		// one leftover ±sqrt(a) factor
		if halfSteps > 0 {
			constParts = append(constParts, "sqrt("+ratLit(aRat)+")")
		} else {
			constParts = append(constParts, "(1/sqrt("+ratLit(aRat)+"))")
			intPart = (halfSteps + 1) / 2
		}
	}
	if intPart != 0 {
		aInt := new(big.Rat).SetInt64(1)
		steps := intPart
		if steps < 0 {
			steps = -steps
		}
		for k := int64(0); k < steps; k++ {
			aInt.Mul(aInt, aRat)
		}
		if intPart < 0 {
			aInt.Inv(aInt)
		}
		constParts = append(constParts, "("+ratLit(aInt)+")")
	}

	uVar := freshVariableName("uEvenQuot", expr)
	uQ := uVar + "^" + strconv.FormatInt(Q, 10)
	binom := "(" + uQ + " - (" + ratLit(bRat) + "))"
	uIntegrand := strings.Join(constParts, "*") + "*" + uVar + "^(" + strconv.FormatInt(j, 10) + ")*" +
		binom + "^(" + strconv.FormatInt(iExp, 10) + ")"

	anti, err := integrateStringSentinel(uIntegrand, uVar)
	if err != nil || strings.TrimSpace(anti) == "" || strings.Contains(anti, "Non-elementary") {
		return "", false
	}
	antiAST, aErrs := parser.Parse(anti)
	if len(aErrs) > 0 || antiAST == nil {
		return "", false
	}
	backStr := "(((" + ratLit(aRat) + ") + (" + ratLit(bRat) + ")*" + variable + "^2)/" + variable + "^2)^(1/" + strconv.FormatInt(Q, 10) + ")"
	backAST, bErrs := parser.Parse(backStr)
	if len(bErrs) > 0 || backAST == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(substituteSymbolAST(antiAST, uVar, backAST)))
	if out == "" {
		return "", false
	}
	integrandStr := strings.TrimSpace(formatExpr(expr))
	params := collectFreeParams(expr, variable)
	if verifyAntiderivativeNumeric(integrandStr, out, variable, params) {
		return out, true
	}
	// The pullback derivation uses 1/x = (u^Q−b)^(1/2)/√a, i.e. the x > 0 branch: for an
	// EVEN integrand the true primitive is ODD, so the globally valid form is the odd
	// extension sgn(x)·out spelled with the even radical x/sqrt(x²) (exactly why RUBI's
	// reference carries the explicit x/sqrt(a+bx²) factor).
	carried := "((" + out + ")*" + variable + ")/sqrt(" + variable + "^2)"
	if verifyAntiderivativeNumeric(integrandStr, carried, variable, params) {
		return carried, true
	}
	return "", false
}
