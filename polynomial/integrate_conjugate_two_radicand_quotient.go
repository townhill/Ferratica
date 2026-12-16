package polynomial

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateConjugateTwoRadicandQuotient integrates
//
//	∫ N(x, √w1, √w2, w1^(p/q), w2^(r/s)) / (D0(x) · (√w1 ± √w2)) dx
//
// where w1, w2 are DISTINCT linear radicands and the denominator carries the conjugate
// difference/sum √w1 ± √w2. Multiplying numerator and denominator by the conjugate
// √w1 ∓ √w2 clears that factor exactly (its norm w1 − w2 is a POLYNOMIAL), and expanding
// the resulting numerator distributes the integrand into a SUM of monomial two-linear-
// radicand terms F(x)·w1^a·w2^b — each of which the verified Möbius route
// tryIntegrateTwoLinearRadicandQuotient (t = (w1/w2)^(1/Q)) integrates to a real form.
//
// RUBI Timofeev flagship (Ferratica-gkqi):
// ∫x²·(1−x²)^(1/4)·√(1+x)/(√(1−x)·(√(1−x)−√(1+x))) dx — the whole integrand fed to the
// generic radical routes produces a complex splitting-field residue over the quartic
// (2x³−x⁴−2x+1)^(1/4), whereas conjugate-clearing then distributing yields
// −x/2·(1−x)^(1/4)(1+x)^(3/4) − x/2·(1+x)^(5/4)(1−x)^(−1/4), two monomials the Möbius route
// integrates to the expected real arctan/log form. The assembled sum is verified against
// the ORIGINAL integrand before being returned.
func tryIntegrateConjugateTwoRadicandQuotient(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv {
		return "", false
	}
	// Find the conjugate factor √A ± √B among the denominator's multiplicative factors.
	var denFactors []ast.Expr
	collectMulFactorsSimple(div.Right, &denFactors)
	conjIdx, aRad, bRad, plus := -1, ast.Expr(nil), ast.Expr(nil), false
	for i, f := range denFactors {
		if a, b, isPlus, okC := matchSqrtConjugatePair(f, variable); okC {
			conjIdx, aRad, bRad, plus = i, a, b, isPlus
			break
		}
	}
	if conjIdx < 0 {
		return "", false
	}

	aStr := strings.TrimSpace(formatExpr(aRad))
	bStr := strings.TrimSpace(formatExpr(bRad))
	// norm = A − B (the conjugate identity (√A−√B)(√A+√B) = A−B is invariant of the
	// matched sign; the split below applies the opposite-sign second term directly).
	norm := "((" + aStr + ")-(" + bStr + "))"

	// Remaining denominator without the conjugate factor.
	restDen := make([]string, 0, len(denFactors))
	for i, f := range denFactors {
		if i == conjIdx {
			continue
		}
		restDen = append(restDen, "("+strings.TrimSpace(formatExpr(f))+")")
	}
	restDenStr := "1"
	if len(restDen) > 0 {
		restDenStr = strings.Join(restDen, "*")
	}
	numStr := strings.TrimSpace(formatExpr(div.Left))

	// Split the conjugate into its two radical terms so each summand is a single
	// two-linear-radicand MONOMIAL: (num·√A ∓ num·√B)/(restDen·norm). Distributing the
	// numerator afterward (SimplifyString) tends to re-fuse them, so build the two
	// integrands explicitly. The ∓ sign is the conjugate's second-term sign.
	secondSign := "+"
	if !plus { // original was √A − √B, conjugate is √A + √B: both terms positive
		secondSign = "+"
	} else { // original was √A + √B, conjugate is √A − √B
		secondSign = "-"
	}
	// Build each split term as a clean single monomial F(x)·w1^p·w2^q by EXPONENT
	// bookkeeping (SimplifyString mangles fractional-power spelling into a form the
	// Möbius route cannot re-parse). Numerator factors add to p/q or the rational F;
	// denominator (restDen · norm) subtracts.
	primitives := make([]string, 0, 2)
	for idx, radStr := range []string{aStr, bStr} {
		termSign := 1
		if idx == 1 && secondSign == "-" {
			termSign = -1
		}
		mono, okM := buildLinearRadicalMonomial(numStr, radStr, restDenStr, norm, aStr, bStr, variable, termSign)
		if !okM {
			return "", false
		}
		monoAST, terr := parser.Parse(mono)
		if len(terr) > 0 || monoAST == nil {
			return "", false
		}
		prim, okT := tryIntegrateTwoLinearRadicandQuotient(monoAST, variable)
		if !okT || strings.TrimSpace(prim) == "" {
			return "", false
		}
		primitives = append(primitives, "("+prim+")")
	}
	out := strings.Join(primitives, " + ")
	integrandStr := strings.TrimSpace(formatExpr(expr))
	if !verifyAntiderivativeNumeric(integrandStr, out, variable, collectFreeParams(expr, variable)) {
		return "", false
	}
	return out, true
}

// matchSqrtConjugatePair reports whether f is √A ± √B for two distinct radicands each
// depending on the variable (plus reports which sign: true for +). Unary-minus and
// factor order are tolerated; a bare two-term Add/Sub of single sqrt calls is required.
func matchSqrtConjugatePair(f ast.Expr, variable string) (a, b ast.Expr, plus, ok bool) {
	bin, isBin := f.(*ast.BinaryExpr)
	if !isBin || (bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub) {
		return nil, nil, false, false
	}
	lm, lr, okL := splitSingleSqrtMultiple(bin.Left)
	rm, rr, okR := splitSingleSqrtMultiple(bin.Right)
	// Require each side to be exactly +1·√(linear in x); reject scaled/negated/compound
	// radicals so the conjugate is exactly √A ∓ √B and the norm A − B is a clean
	// polynomial.
	if !okL || !okR || lr == nil || rr == nil {
		return nil, nil, false, false
	}
	if !isPositiveUnit(lm) || !isPositiveUnit(rm) {
		return nil, nil, false, false
	}
	if !containsVariable(lr, variable) || !containsVariable(rr, variable) {
		return nil, nil, false, false
	}
	if strings.TrimSpace(formatExpr(lr)) == strings.TrimSpace(formatExpr(rr)) {
		return nil, nil, false, false // same radicand: not a genuine two-radicand conjugate
	}
	return lr, rr, bin.Op == ast.BinaryAdd, true
}

// buildLinearRadicalMonomial assembles ONE split term of the conjugate-cleared integrand,
//
//	termSign · numStr · √radStr / (restDenStr · norm),
//
// as a single clean monomial coeff · Frat(x) · w1^p · w2^q, where w1 = aStr and w2 = bStr are
// the two LINEAR radicands, by EXACT exponent bookkeeping rather than string simplification
// (SimplifyString re-spells fractional powers into forms the Möbius route cannot re-parse).
//
// Every multiplicative factor is decomposed as const·w1^j·w2^k: matched factors contribute
// j·e/k·e to the rational exponents p/q (e the factor's own rational exponent, negative in
// the denominator), rational constants fold into coeff, and any leftover base that still
// carries the variable must have an INTEGER exponent (else it is a THIRD independent radical
// the two-radicand route cannot handle, and the whole build declines) and joins the rational
// part Frat. Frat is the only piece simplified — it is a pure rational function, safe for
// SimplifyString. Returns ok=false if any factor is a foreign radical or a non-power call.
func buildLinearRadicalMonomial(numStr, radStr, restDenStr, norm, aStr, bStr, variable string, termSign int) (string, bool) {
	w1Poly, e1 := parseStandalonePoly(aStr, variable)
	w2Poly, e2 := parseStandalonePoly(bStr, variable)
	if e1 != nil || e2 != nil || w1Poly == nil || w2Poly == nil {
		return "", false
	}
	// Decompose a base polynomial as const·w1^j·w2^k (exact division). ok=false when a
	// variable-carrying remainder survives (base is not built from only w1, w2, constants).
	decompose := func(baseStr string) (constRat *big.Rat, j, k int, ok bool) {
		p, perr := parseStandalonePoly(baseStr, variable)
		if perr != nil || p == nil {
			return nil, 0, 0, false
		}
		rem := p
		for {
			q, r, err := PolyDivide(rem, w1Poly)
			if err != nil || q == nil || r == nil || !r.IsZero() {
				break
			}
			rem, j = q, j+1
		}
		for {
			q, r, err := PolyDivide(rem, w2Poly)
			if err != nil || q == nil || r == nil || !r.IsZero() {
				break
			}
			rem, k = q, k+1
		}
		if rem == nil || rem.Degree() > 0 {
			return nil, 0, 0, false
		}
		cr, cok := new(big.Rat).SetString(strings.TrimSpace(rem.String()))
		if !cok {
			return nil, 0, 0, false
		}
		return cr, j, k, true
	}

	coeff := big.NewRat(int64(termSign), 1)
	pRat := new(big.Rat)
	qRat := new(big.Rat)
	var constFactors, fnum, fden []string
	fail := false

	accumulate := func(baseStr string, exp *big.Rat) {
		if fail {
			return
		}
		cr, j, k, ok := decompose(baseStr)
		if ok {
			if j != 0 {
				pRat.Add(pRat, new(big.Rat).Mul(exp, big.NewRat(int64(j), 1)))
			}
			if k != 0 {
				qRat.Add(qRat, new(big.Rat).Mul(exp, big.NewRat(int64(k), 1)))
			}
			if cr.Cmp(big.NewRat(1, 1)) != 0 {
				if exp.IsInt() {
					coeff.Mul(coeff, ratPowInt(cr, int(exp.Num().Int64())))
				} else {
					constFactors = append(constFactors, "("+cr.RatString()+")^("+exp.RatString()+")")
				}
			}
			return
		}
		// Leftover carries the variable: only an INTEGER power keeps Frat rational.
		if !exp.IsInt() {
			fail = true
			return
		}
		n := exp.Num().Int64()
		if n > 0 {
			fnum = append(fnum, "(("+baseStr+"))^("+strconv.FormatInt(n, 10)+")")
		} else if n < 0 {
			fden = append(fden, "(("+baseStr+"))^("+strconv.FormatInt(-n, 10)+")")
		}
	}

	// Collect factors of the full term via nums/dens (division handled by collectMulFactors),
	// then read each factor's (base, rational exponent). radStr enters as √radStr (exp 1/2).
	termStr := "(" + numStr + ")*sqrt(" + radStr + ")/((" + restDenStr + ")*" + norm + ")"
	termAST, terr := parser.Parse(termStr)
	if len(terr) > 0 || termAST == nil {
		return "", false
	}
	nums, dens, sign := collectMulFactors(termAST)
	if sign < 0 {
		coeff.Neg(coeff)
	}
	readFactor := func(f ast.Expr, denom bool) {
		if fail {
			return
		}
		s := big.NewRat(1, 1)
		if denom {
			s = big.NewRat(-1, 1)
		}
		switch v := f.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && strings.ToLower(v.Callee.Name) == "sqrt" && len(v.Args) == 1 {
				accumulate(strings.TrimSpace(formatExpr(v.Args[0])), new(big.Rat).Mul(s, big.NewRat(1, 2)))
				return
			}
			fail = true // any other call (trig/log/…) is out of this route's scope
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if e, ok := extractSimpleRationalLiteral(v.Right); ok && e != nil {
					accumulate(strings.TrimSpace(formatExpr(v.Left)), new(big.Rat).Mul(s, e))
					return
				}
				fail = true
				return
			}
			accumulate(strings.TrimSpace(formatExpr(f)), s)
		default:
			accumulate(strings.TrimSpace(formatExpr(f)), s)
		}
	}
	for _, f := range nums {
		readFactor(f, false)
	}
	for _, f := range dens {
		readFactor(f, true)
	}
	if fail {
		return "", false
	}

	// Simplify the pure-rational part Frat = coeff · ∏fnum / ∏fden (no fractional powers,
	// so SimplifyString is safe here), then multiply the two radical powers back on.
	fratNum := append([]string{"(" + coeff.RatString() + ")"}, fnum...)
	fratStr := strings.Join(fratNum, "*")
	if len(fden) > 0 {
		fratStr = "(" + fratStr + ")/(" + strings.Join(fden, "*") + ")"
	}
	if simp, serr := SimplifyString(fratStr, variable); serr == nil && strings.TrimSpace(simp) != "" {
		fratStr = strings.TrimSpace(simp)
	}

	parts := []string{"(" + fratStr + ")"}
	parts = append(parts, constFactors...)
	if pRat.Sign() != 0 {
		parts = append(parts, "("+aStr+")^("+pRat.RatString()+")")
	}
	if qRat.Sign() != 0 {
		parts = append(parts, "("+bStr+")^("+qRat.RatString()+")")
	}
	return strings.Join(parts, "*"), true
}

func isPositiveUnit(e ast.Expr) bool {
	if e == nil {
		return true
	}
	r, ok := extractSimpleRationalLiteral(e)
	return ok && r != nil && r.Num().Int64() == 1 && r.Denom().Int64() == 1
}
