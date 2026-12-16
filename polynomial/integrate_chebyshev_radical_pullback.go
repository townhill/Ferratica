package polynomial

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateChebyshevRadicalPullback integrates
//
//	∫ c · x^m · (a + b·xⁿ)^(r/n) · N(xⁿ)/D(xⁿ) dx,   a,b ∈ ℚ*, n ≥ 3, m ≥ 0, r ∈ ℤ,
//
// by the exact pullback t = x/y, y = (a+b·xⁿ)^(1/n):
//
//	dt = (a/y^(n+1)) dx,   xⁿ = a·tⁿ/(1−b·tⁿ),   yⁿ = a/(1−b·tⁿ),   x = t·y,
//
// which turns the integrand into (c/a)·t^m·y^(m+r+n+1)·N/D dt — RATIONAL in t exactly
// when W := (m+r+n+1)/n ∈ ℤ. This is Chebyshev's third integrability case for binomial
// differentials ((m+1)/n + p ∈ ℤ with p = r/n; the first two cases are rational-power
// substitutions handled elsewhere), extended by an arbitrary rational cofactor in xⁿ,
// which the pullback maps to a rational function of tⁿ.
//
// RUBI audit flagship (Ferratica): ∫(1+x⁴)^(3/4)/(2+x⁴)² dx (m=0, r=3, n=4,
// W=2) becomes ∫dt/(2−t⁴)², whose partial fractions give the expected
// arctan/atanh(x/(2^(1/4)·(1+x⁴)^(1/4))) primitive. The back-substituted result must
// pass the branch-safe numeric derivative gate before being returned (for a,b > 0 and
// even n the pullback is a global diffeomorphism, so verification is not branch-limited).
func tryIntegrateChebyshevRadicalPullback(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	nums, dens, sign := collectMulFactors(expr)
	c := big.NewRat(int64(sign), 1)

	var (
		n       int      // root index / binomial degree
		rPow    int      // radical power: factor is y^r
		aRat    *big.Rat // binomial constant term
		bRat    *big.Rat // binomial leading term
		mPow    int      // plain x-power
		numPoly []*big.Rat
		denPoly []*big.Rat // coefficient lists in s = xⁿ
	)
	haveRadical := false

	// matchBinomialRadical recognizes (a+b·x^k)^(p/q) with reduced q ≥ 3 and returns
	// (k, a, b, r) with r = p·k/q when integral (the exponent as a power of the k-th
	// root y = (a+b·x^k)^(1/k)).
	matchBinomialRadical := func(f ast.Expr) (int, *big.Rat, *big.Rat, int, bool) {
		pow, okP := f.(*ast.BinaryExpr)
		if !okP || pow.Op != ast.BinaryPow {
			return 0, nil, nil, 0, false
		}
		exp, okE := extractSimpleRationalLiteral(pow.Right)
		if !okE || exp == nil || exp.IsInt() {
			return 0, nil, nil, 0, false
		}
		coeffs, okC := polyExprToCoeffs(pow.Left, variable)
		if !okC || len(coeffs) < 4 {
			return 0, nil, nil, 0, false
		}
		k := len(coeffs) - 1
		if coeffs[k] == nil || coeffs[k].Sign() == 0 || coeffs[0] == nil || coeffs[0].Sign() == 0 {
			return 0, nil, nil, 0, false
		}
		for i := 1; i < k; i++ {
			if coeffs[i] != nil && coeffs[i].Sign() != 0 {
				return 0, nil, nil, 0, false
			}
		}
		// r = exp·k must be an integer (y^r with y the k-th root).
		rRat := new(big.Rat).Mul(exp, big.NewRat(int64(k), 1))
		if !rRat.IsInt() || !rRat.Num().IsInt64() {
			return 0, nil, nil, 0, false
		}
		return k, coeffs[0], coeffs[k], int(rRat.Num().Int64()), true
	}

	// polyInS extracts a polynomial whose x-powers are all multiples of n, as
	// coefficients in s = xⁿ. Requires n already known.
	polyInS := func(f ast.Expr) ([]*big.Rat, bool) {
		coeffs, okC := polyExprToCoeffs(f, variable)
		if !okC {
			return nil, false
		}
		out := make([]*big.Rat, 0, (len(coeffs)+n-1)/n)
		for i, co := range coeffs {
			if co == nil || co.Sign() == 0 {
				continue
			}
			if i%n != 0 {
				return nil, false
			}
			for len(out) <= i/n {
				out = append(out, big.NewRat(0, 1))
			}
			out[i/n] = new(big.Rat).Set(co)
		}
		if len(out) == 0 {
			return nil, false
		}
		return out, true
	}
	mulSPoly := func(p, q []*big.Rat) []*big.Rat {
		if p == nil {
			return q
		}
		out := make([]*big.Rat, len(p)+len(q)-1)
		for i := range out {
			out[i] = big.NewRat(0, 1)
		}
		for i, pi := range p {
			for j, qj := range q {
				out[i+j].Add(out[i+j], new(big.Rat).Mul(pi, qj))
			}
		}
		return out
	}

	// First pass: locate the radical factor to fix n.
	for _, f := range nums {
		if k, a, b, r, ok := matchBinomialRadical(f); ok {
			if haveRadical {
				return "", false // exactly one binomial radical in scope
			}
			haveRadical, n, aRat, bRat, rPow = true, k, a, b, r
		}
	}
	for _, f := range dens {
		if k, a, b, r, ok := matchBinomialRadical(f); ok {
			if haveRadical {
				return "", false
			}
			haveRadical, n, aRat, bRat, rPow = true, k, a, b, -r
		}
	}
	if !haveRadical || n < 3 {
		return "", false
	}

	// Second pass: classify every remaining factor.
	classify := func(f ast.Expr, inDen bool) bool {
		if _, _, _, _, ok := matchBinomialRadical(f); ok {
			return true // already consumed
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
		// Plain x^k factor (numerator only).
		if !inDen {
			if s, okS := f.(*ast.Symbol); okS && s.Name == variable {
				mPow++
				return true
			}
			if pw, okP := f.(*ast.BinaryExpr); okP && pw.Op == ast.BinaryPow {
				if s, okS := pw.Left.(*ast.Symbol); okS && s.Name == variable {
					if e, okE := extractSimpleRationalLiteral(pw.Right); okE && e != nil && e.IsInt() && e.Sign() > 0 && e.Num().IsInt64() {
						mPow += int(e.Num().Int64())
						return true
					}
				}
			}
		}
		// Integer power of a polynomial in s = xⁿ (both sides), e.g. (2+x⁴)².
		base := f
		reps := 1
		if pw, okP := f.(*ast.BinaryExpr); okP && pw.Op == ast.BinaryPow {
			if e, okE := extractSimpleRationalLiteral(pw.Right); okE && e != nil && e.IsInt() && e.Sign() > 0 && e.Num().IsInt64() {
				base = pw.Left
				reps = int(e.Num().Int64())
			}
		}
		sp, okSP := polyInS(base)
		if !okSP {
			return false
		}
		for i := 0; i < reps; i++ {
			if inDen {
				denPoly = mulSPoly(denPoly, sp)
			} else {
				numPoly = mulSPoly(numPoly, sp)
			}
		}
		return true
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
	if c.Sign() == 0 {
		return "", false
	}

	// Chebyshev third-case integrability: W = (m+r+n+1)/n must be an integer.
	wNum := mPow + rPow + n + 1
	if wNum%n != 0 {
		return "", false
	}
	W := wNum / n

	// Assemble the exact t-integrand: (c/a)·t^m·(a/(1−b·tⁿ))^W·N(τ)/D(τ),
	// τ = a·tⁿ/(1−b·tⁿ).
	tVar := freshVariableName("tCheb", expr)
	tn := tVar + "^" + strconv.Itoa(n)
	oneMinus := "(1 - (" + ratLit(bRat) + ")*" + tn + ")"
	tau := "((" + ratLit(aRat) + ")*" + tn + ")/" + oneMinus
	renderS := func(coeffs []*big.Rat) string {
		if coeffs == nil {
			return "1"
		}
		parts := make([]string, 0, len(coeffs))
		for i, co := range coeffs {
			if co == nil || co.Sign() == 0 {
				continue
			}
			switch i {
			case 0:
				parts = append(parts, "("+ratLit(co)+")")
			default:
				parts = append(parts, "("+ratLit(co)+")*("+tau+")^"+strconv.Itoa(i))
			}
		}
		if len(parts) == 0 {
			return "0"
		}
		return strings.Join(parts, " + ")
	}
	cOverA := new(big.Rat).Quo(c, aRat)
	yPowW := "((" + ratLit(aRat) + ")/" + oneMinus + ")^" + strconv.Itoa(W)
	if W < 0 {
		yPowW = "(" + oneMinus + "/(" + ratLit(aRat) + "))^" + strconv.Itoa(-W)
	}
	tIntegrand := "(" + ratLit(cOverA) + ")*" + tVar + "^" + strconv.Itoa(mPow) + "*" + yPowW +
		"*((" + renderS(numPoly) + ")/(" + renderS(denPoly) + "))"

	anti, err := integrateStringSentinel(tIntegrand, tVar)
	if err != nil || strings.TrimSpace(anti) == "" || strings.Contains(anti, "Non-elementary") {
		return "", false
	}

	// Back-substitute t = x/(a+b·xⁿ)^(1/n) and verify globally.
	antiAST, aErrs := parser.Parse(anti)
	if len(aErrs) > 0 || antiAST == nil {
		return "", false
	}
	backStr := "(" + variable + ")/((" + ratLit(aRat) + ") + (" + ratLit(bRat) + ")*" + variable + "^" + strconv.Itoa(n) + ")^(1/" + strconv.Itoa(n) + ")"
	backAST, bErrs := parser.Parse(backStr)
	if len(bErrs) > 0 || backAST == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(substituteSymbolAST(antiAST, tVar, backAST)))
	if out == "" {
		return "", false
	}
	integrandStr := strings.TrimSpace(formatExpr(expr))
	if !verifyAntiderivativeNumeric(integrandStr, out, variable, collectFreeParams(expr, variable)) {
		return "", false
	}
	return out, true
}
