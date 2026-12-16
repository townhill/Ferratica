package polynomial

import (
	"strings"

	"ferratica/ast"
)

// trigCompanionMonomialOrder recognizes C*u^n, including reciprocal trig
// presentations. Only integer n is extracted; the original powered factor is
// retained by the primitive's branch-transport unit.
func trigCompanionMonomialOrder(expr ast.Expr, variable string) (int, bool) {
	// Check before normalization: transcendental identities could otherwise
	// hide the cuts of a principal log, for example log(exp(u)).
	if !trigLinRationalPhase(expr, variable) {
		return 0, false
	}
	b := NewFieldBuilder(variable)
	r, err := b.BuildNormalized(expr)
	if err != nil || r == nil || len(b.Field.Extensions) != 0 || r.IsZero() {
		return 0, false
	}
	n := convertPolyMVToPolyOverField(r.Num, variable)
	d := convertPolyMVToPolyOverField(r.Den, variable)
	monomial := func(p *PolyOverField) bool {
		return p != nil && !p.IsZero() && (p.Degree() == 0 || p.Head != nil && p.Head.Next == nil && (p.Const == nil || p.Const.IsZero()))
	}
	if !monomial(n) || !monomial(d) {
		return 0, false
	}
	order := n.Degree() - d.Degree()
	return order, order != 0
}

// trigSymbolicRationalRDEPrimitive integrates C*(g*cos(theta)^n)^p*R(sin(theta))
// and its mirror for an indeterminate parameter p, integer n != 0, and a proper
// rational R with constant nonzero numerator and affine denominator factors.
// Certified partial fractions reduce R to the one-affine-power Appell family.
// This includes symbolic secant powers through the monomial n=-1.
//
// The pre-exact scope has a non-elementarity proof. In u=sin(theta), put
// v=(1-u^2)^((n*p-1)/2)*R(u). The nonrational residues at +-1 make v a
// hyperexponential monomial over K(u). Bronstein Theorem 5.9.1, equation 5.16
// (printed p.161, chapter PDF p.33, visually checked) requires a rational Y with
// Y'+(v'/v)*Y=1 for an elementary primitive. Since R has no finite zeros,
// every finite logarithmic residue is either a negative integer or is
// nonrational (at +-1). A pole of Y of order j would require that residue to
// equal the positive integer j, which is impossible. Thus Y is polynomial
// and must vanish at +-1. At infinity its leading multiplier is
// deg(Y)+n*p-1-deg(den R), which cannot vanish identically; hence deg(Y)=1.
// Two distinct zeros contradict that degree. Constants and numeric powers
// decline this theorem; the formula is independently checked by trySpecial.
func trigSymbolicRationalRDEPrimitive(expr ast.Expr, variable string) (string, bool) {
	working, theta, thetaStr, _, ok := oddParityPrepare(expr, variable)
	if !ok {
		return "", false
	}
	for _, kept := range []string{"sin", "cos"} {
		companion := "cos"
		if kept == "cos" {
			companion = "sin"
		}
		u := freshVariableName("trigPoleU", working)
		nums, dens, sign := collectMulFactors(working)
		var cn, cd, rn, rd []ast.Expr
		symbolic := false
		valid := true
		for side, factors := range [][]ast.Expr{nums, dens} {
			for _, factor := range factors {
				if !containsVariable(factor, variable) {
					if side == 0 {
						cn = append(cn, factor)
					} else {
						cd = append(cd, factor)
					}
					continue
				}
				if base, _, exponent, power := peelRadicalFactor(factor, variable); power && exponent != nil && !containsVariable(exponent, variable) && !symbolic {
					if parameter, isSymbol := exponent.(*ast.Symbol); isSymbol {
						switch strings.ToLower(parameter.Name) {
						case "e", "pi", "i", "infinity", "inf", "nan":
							return "", false // these names need not denote indeterminates
						}
						if image, mapped := oddParitySubstituteSym(base, companion, thetaStr, u, variable); mapped {
							if _, monomial := trigCompanionMonomialOrder(image, u); monomial {
								symbolic = true
								if side == 0 {
									cn = append(cn, factor)
								} else {
									cd = append(cd, factor)
								}
								continue
							}
						}
					}
				}
				image, mapped := oddParitySubstituteSym(factor, kept, thetaStr, u, variable)
				if !mapped || !trigLinRationalPhase(image, u) {
					valid = false
					break
				}
				if side == 0 {
					rn = append(rn, image)
				} else {
					rd = append(rd, image)
				}
			}
			if !valid {
				break
			}
		}
		if !valid || !symbolic {
			continue
		}
		num, den := buildMulFromFactors(rn), buildMulFromFactors(rd)
		residual := ast.NewDiv(num, den)
		b := NewFieldBuilder(u)
		r, err := b.BuildNormalized(residual)
		if err != nil || r == nil || len(b.Field.Extensions) != 0 || r.IsZero() {
			continue
		}
		n, d := convertPolyMVToPolyOverField(r.Num, u), convertPolyMVToPolyOverField(r.Den, u)
		if n.Degree() != 0 || d.Degree() <= 0 {
			continue // a numerator zero could permit a rational RDE pole
		}
		data, ok := buildHyperexpAffinePartialFractions(residual, num, den, u)
		if !ok || data == nil || !data.certified {
			continue
		}
		if data.pf.PolynomialPart != nil && !data.pf.PolynomialPart.IsZero() {
			continue
		}
		common := ast.Expr(ast.NewDiv(buildMulFromFactors(cn), buildMulFromFactors(cd)))
		if sign < 0 {
			common = negateExprAST(common)
		}
		var terms []ast.Expr
		for i, term := range data.pf.Terms {
			alpha, aOK := rationalFuncDisplayAST(data.factors[i].alpha)
			beta, bOK := rationalFuncDisplayAST(data.factors[i].beta)
			if !aOK || !bOK {
				valid = false
				break
			}
			for j, numerator := range term.Numerators {
				if numerator == nil || numerator.IsZero() {
					continue
				}
				if numerator.Degree() != 0 {
					valid = false
					break
				}
				coefficient, rendered := rationalFuncDisplayAST(coeffAtPolyOverField(numerator, 0))
				if !rendered {
					valid = false
					break
				}
				pole := ast.NewAdd(cloneExprAST(alpha), ast.NewMul(cloneExprAST(beta), ast.NewCall(kept, cloneExprAST(theta))))
				piece := ast.NewMul(cloneExprAST(common), ast.NewDiv(coefficient, positiveIntegerPowerAST(pole, j+1)))
				answer, integrated := trigSymbolicPowerPrimitive(piece, variable)
				if !integrated {
					valid = false
					break
				}
				primitive, parseErr := parseStandaloneExpr(answer)
				if parseErr != nil {
					valid = false
					break
				}
				terms = append(terms, primitive)
			}
			if !valid {
				break
			}
		}
		if valid && len(terms) > 0 {
			return data.builder.FormatWithSubstitution(formatExpr(joinAdditiveExprs(terms))), true
		}
	}
	return "", false
}
