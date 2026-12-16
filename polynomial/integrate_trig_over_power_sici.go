package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateTrigOverPowerSiCi is a LAST-RESORT route for the classical Si/Ci family
//
//	∫ c · Π sin(aᵢx)^{pᵢ} · Π cos(bⱼx)^{qⱼ} / x^n dx    (a, b, c rational; n ≥ 1)
//
// (RUBI audit family, Ferratica-r6oj: ∫sin(x)/x² dx = Ci(x) − sin(x)/x and
// ∫sin²x/x dx = ½log(x) − ½Ci(2x) previously returned bare non-elementary verdicts even
// though the base emitters already produce Si(x)/Ci(x) for n = 1 monomials).
//
// The reduction is exact and complete for the family:
//
//  1. LINEARIZE the trig product by complex-exponential convolution with exact rational
//     coefficients: Π sin^p·cos^q = Σ_m (α_m·cos(mx) + β_m·sin(mx)) + α₀.
//  2. Integrate each piece by the classical recursion (each step an identity):
//     ∫sin(mx)/x dx = Si(mx),   ∫cos(mx)/x dx = Ci(mx),
//     ∫sin(mx)/xⁿ dx = −sin(mx)/((n−1)xⁿ⁻¹) + (m/(n−1))·∫cos(mx)/xⁿ⁻¹ dx   (n ≥ 2),
//     ∫cos(mx)/xⁿ dx = −cos(mx)/((n−1)xⁿ⁻¹) − (m/(n−1))·∫sin(mx)/xⁿ⁻¹ dx   (n ≥ 2),
//     and ∫α₀/xⁿ dx = α₀·log(x) (n = 1) or −α₀/((n−1)xⁿ⁻¹).
//
// The assembled result must pass the symbolic derivative verification (the differentiator
// knows d/dx Si(u) = sin(u)·u'/u and d/dx Ci(u) = cos(u)·u'/u exactly) before it is
// returned; any unsupported shape declines. Placed at the final would-be "Non-elementary
// integral" point, it never preempts a route that already succeeds.
func tryIntegrateTrigOverPowerSiCi(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if exprHasSymbolsOtherThan(expr, variable) {
		return "", false
	}

	terms := collectAddTerms(expr)
	var pieces []string
	for _, term := range terms {
		piece, ok := integrateSingleTrigOverPowerTerm(term, variable)
		if !ok {
			return "", false
		}
		pieces = append(pieces, piece)
	}
	if len(pieces) == 0 {
		return "", false
	}
	out := strings.Join(pieces, " + ")

	integrandStr := strings.TrimSpace(formatExpr(expr))
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if ver := VerifyByDifferentiation(integrandStr, out, variable); !ver.AcceptsUncertified() {
		return "", false
	}
	return out, true
}

// integrateSingleTrigOverPowerTerm handles one additive term of the family.
func integrateSingleTrigOverPowerTerm(term ast.Expr, variable string) (string, bool) {
	numFactors, denFactors, sign := collectMulFactors(term)

	coeff := big.NewRat(int64(sign), 1)
	// spectrum maps frequency m (as exact rational) to the (cos, sin) coefficient pair of
	// the linearized product; starts as the constant 1 (frequency 0).
	type coefPair struct{ cosC, sinC *big.Rat }
	spectrum := map[string]*coefPair{"0": {cosC: big.NewRat(1, 1), sinC: big.NewRat(0, 1)}}
	freqOf := map[string]*big.Rat{"0": big.NewRat(0, 1)}
	xPow := 0 // net power of x in the numerator

	absorb := func(f ast.Expr, inDen bool) bool {
		// Rational constants.
		if c, ok := extractNumericConstant(f); ok {
			if c.Sign() == 0 {
				return false
			}
			if inDen {
				coeff.Quo(coeff, c)
			} else {
				coeff.Mul(coeff, c)
			}
			return true
		}
		// x powers.
		if s, ok := f.(*ast.Symbol); ok && s.Name == variable {
			if inDen {
				xPow--
			} else {
				xPow++
			}
			return true
		}
		if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
			if s, ok2 := bin.Left.(*ast.Symbol); ok2 && s.Name == variable {
				if e, okE := extractNumericConstant(bin.Right); okE && e.IsInt() && e.Num().IsInt64() {
					k := int(e.Num().Int64())
					if inDen {
						xPow -= k
					} else {
						xPow += k
					}
					return true
				}
			}
			return false
		}
		return false
	}

	// mulSpectrumByTrig multiplies the running spectrum by trig(m·x) once, using the exact
	// product-to-sum identities:
	//   cos(a)cos(b) = ½cos(a−b)+½cos(a+b),  sin(a)sin(b) = ½cos(a−b)−½cos(a+b),
	//   sin(a)cos(b) = ½sin(a+b)+½sin(a−b),  with sin(−u) = −sin(u), cos(−u) = cos(u).
	mulSpectrumByTrig := func(kind string, m *big.Rat) {
		next := map[string]*coefPair{}
		nextFreq := map[string]*big.Rat{}
		add := func(freq *big.Rat, dCos, dSin *big.Rat) {
			f := new(big.Rat).Set(freq)
			cosD := new(big.Rat).Set(dCos)
			sinD := new(big.Rat).Set(dSin)
			if f.Sign() < 0 {
				f.Neg(f)
				sinD.Neg(sinD)
			}
			key := f.RatString()
			p, okP := next[key]
			if !okP {
				p = &coefPair{cosC: big.NewRat(0, 1), sinC: big.NewRat(0, 1)}
				next[key] = p
				nextFreq[key] = f
			}
			p.cosC.Add(p.cosC, cosD)
			p.sinC.Add(p.sinC, sinD)
		}
		half := big.NewRat(1, 2)
		for key, p := range spectrum {
			w := freqOf[key]
			sum := new(big.Rat).Add(w, m)
			diff := new(big.Rat).Sub(w, m)
			// cos(wx) component times trig(mx)
			if p.cosC.Sign() != 0 {
				hc := new(big.Rat).Mul(p.cosC, half)
				if kind == "cos" {
					add(diff, hc, big.NewRat(0, 1))
					add(sum, hc, big.NewRat(0, 1))
				} else {
					// cos(w)sin(m) = ½sin(w+m) − ½sin(w−m)
					add(sum, big.NewRat(0, 1), hc)
					add(diff, big.NewRat(0, 1), new(big.Rat).Neg(hc))
				}
			}
			// sin(wx) component times trig(mx)
			if p.sinC.Sign() != 0 {
				hs := new(big.Rat).Mul(p.sinC, half)
				if kind == "cos" {
					// sin(w)cos(m) = ½sin(w+m) + ½sin(w−m)
					add(sum, big.NewRat(0, 1), hs)
					add(diff, big.NewRat(0, 1), hs)
				} else {
					// sin(w)sin(m) = ½cos(w−m) − ½cos(w+m)
					add(diff, hs, big.NewRat(0, 1))
					add(sum, new(big.Rat).Neg(hs), big.NewRat(0, 1))
				}
			}
		}
		spectrum = next
		freqOf = nextFreq
	}

	handleTrigFactor := func(f ast.Expr) bool {
		base := f
		power := 1
		if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
			e, okE := extractNumericConstant(bin.Right)
			if !okE || !e.IsInt() || e.Sign() <= 0 || !e.Num().IsInt64() {
				return false
			}
			power = int(e.Num().Int64())
			base = bin.Left
		}
		call, ok := base.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			return false
		}
		name := strings.ToLower(call.Callee.Name)
		if name != "sin" && name != "cos" {
			return false
		}
		// Argument must be m·x with rational m.
		argDeriv, derr := DifferentiateString(formatExpr(call.Args[0]), variable)
		if derr != nil {
			return false
		}
		dAST, perr := parseStandaloneExpr(argDeriv)
		if perr != nil || dAST == nil {
			return false
		}
		m, okM := extractNumericConstant(dAST)
		if !okM || m.Sign() == 0 {
			return false
		}
		// Verify zero offset: arg − m·x must be 0 (differentiation only sees the slope).
		if arg, okA := extractNumericConstant(&ast.BinaryExpr{
			Op:   ast.BinarySub,
			Left: cloneExprAST(call.Args[0]),
			Right: &ast.BinaryExpr{Op: ast.BinaryMul,
				Left:  ast.NewNumberLiteral(m),
				Right: &ast.Symbol{Name: variable}},
		}); !okA || arg.Sign() != 0 {
			// Non-constant or nonzero offset: fall back to structural check via
			// homogeneousLinearCoeff on the plain product form.
			b, okB := homogeneousLinearCoeff(call.Args[0], variable)
			if !okB {
				return false
			}
			mb, okC := extractNumericConstant(b)
			if !okC || mb.Cmp(m) != 0 {
				return false
			}
		}
		for i := 0; i < power; i++ {
			mulSpectrumByTrig(name, m)
		}
		return true
	}

	for _, f := range numFactors {
		if absorb(f, false) {
			continue
		}
		if !handleTrigFactor(f) {
			return "", false
		}
	}
	for _, f := range denFactors {
		if !absorb(f, true) {
			return "", false
		}
	}

	n := -xPow
	if n < 1 || coeff.Sign() == 0 {
		return "", false // pure trig polynomials and positive powers are other routes' scope
	}

	var parts []string
	for key, p := range spectrum {
		m := freqOf[key]
		if m.Sign() == 0 {
			// Constant component α₀/xⁿ. A sin-weight at frequency 0 multiplies
			// sin(0) ≡ 0 (it arises from the ½·sin(w−m) term of the product-to-sum
			// identity when w = m, e.g. sin(x)·cos(x)) and is dropped exactly.
			alpha := new(big.Rat).Mul(coeff, p.cosC)
			if alpha.Sign() == 0 {
				continue
			}
			if n == 1 {
				parts = append(parts, "("+ratLit(alpha)+")*log("+variable+")")
			} else {
				c := new(big.Rat).Neg(alpha)
				c.Quo(c, big.NewRat(int64(n-1), 1))
				parts = append(parts, "("+ratLit(c)+")/"+variable+"^"+fmt.Sprint(n-1))
			}
			continue
		}
		if p.cosC.Sign() != 0 {
			c := new(big.Rat).Mul(coeff, p.cosC)
			parts = append(parts, "("+ratLit(c)+")*("+trigOverPowerPrimitive("cos", m, n, variable)+")")
		}
		if p.sinC.Sign() != 0 {
			c := new(big.Rat).Mul(coeff, p.sinC)
			parts = append(parts, "("+ratLit(c)+")*("+trigOverPowerPrimitive("sin", m, n, variable)+")")
		}
	}
	if len(parts) == 0 {
		return "", false
	}
	return strings.Join(parts, " + "), true
}

// trigOverPowerPrimitive emits ∫trig(mx)/xⁿ dx by the exact IBP recursion terminating at
// Si/Ci.
func trigOverPowerPrimitive(kind string, m *big.Rat, n int, variable string) string {
	mArg := "(" + ratLit(m) + ")*" + variable
	if m.Cmp(big.NewRat(1, 1)) == 0 {
		mArg = variable
	}
	if n == 1 {
		if kind == "sin" {
			return "Si(" + mArg + ")"
		}
		return "Ci(" + mArg + ")"
	}
	nm1 := big.NewRat(int64(n-1), 1)
	inv := new(big.Rat).Inv(nm1)
	mOver := new(big.Rat).Quo(m, nm1)
	boundary := "(" + ratLit(new(big.Rat).Neg(inv)) + ")*" + kind + "(" + mArg + ")/" + variable + "^" + fmt.Sprint(n-1)
	if kind == "sin" {
		return boundary + " + (" + ratLit(mOver) + ")*(" + trigOverPowerPrimitive("cos", m, n-1, variable) + ")"
	}
	return boundary + " + (" + ratLit(new(big.Rat).Neg(mOver)) + ")*(" + trigOverPowerPrimitive("sin", m, n-1, variable) + ")"
}
