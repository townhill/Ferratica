package polynomial

// Trigonometric integrands that are products of powers of linear forms in one trig function
// (RUBI batch 22, family D: (a+a*sin(e+f*x))^m*(c-c*sin(e+f*x))^n, sin(a+b*x)^n, (b*cos(c+d*x))^n,
// (g*cos(e+f*x))^p*(a+a*sin(e+f*x))^m*(c-c*sin(e+f*x))^n, tan/cot/sec/csc cofactors, (A+B*sin)
// cofactors, ...), integrated to Gauss 2F1 or Appell F1.
//
// THE CHART. Let theta = e+f*x have slope beta (free of x), U = kept(theta) with kept = sin (or cos;
// the cos chart is the mirror, D cos = -beta*sin), and companion the other one. D U = beta*companion,
// so for an integrand F with companion-exponent b (all powers of companion(theta), merged),
//
//	F dx = K * U^a * (1-U)^((b-1)/2) (1+U)^((b-1)/2) * prod_j (1 - U/rho_j)^(e_j) * P(U) dU / beta,
//
// where K is locally constant: companion^b/(1-U^2)^(b/2) has logarithmic derivative zero (both are
// powers of the same value up to a sign), and likewise (alpha+beta*U)^e/(1-U/rho)^e. The primitive is
// returned as  unit * H(kept(theta))  with  unit = F/(D kept * image(kept)),  the ratio of the
// integrand to the derivative of the chart image, which has zero logarithmic derivative; it is
// printed explicitly (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), Thm 1-5,
// pp.30-31: a merged power differs from the product of powers only by a locally constant unit). The
// certificate (verifyHypergeometricAnswerByComplexAD) is what ships: a wrong unit is refuted.
//
// THE BASES. At most one linear form besides 1-U and 1+U (the Jacobian 1/companion always supplies
// both) may carry a non-integer exponent: the root of a+b*U (a merged duplicate of -1 or +1 is
// recognised exactly), or U itself (sin^n). An integer positive power of a form other than 1 +- U,
// and any polynomial of degree >= 2 with a positive integer exponent, is a polynomial cofactor P(U):
// it is rewritten exactly in the Bernstein-type basis (1+U)^i (1-U)^(d-i) (see trigChartBernstein),
// which introduces no new base. A second non-integer base (four distinct linear forms) is beyond F1
// and declined.
//
// THE PRIMITIVE of one term  c * L_i^(e_i) L_j^(e_j) L_k^(e_k)  (L = lambda+mu*U, pairwise
// non-proportional). With w = L_i (so U = (w-lambda_i)/mu_i) every other form is
// L_j = delta_j (1 - w/A_j),  delta_j = lambda_j - mu_j*lambda_i/mu_i,  A_j = -delta_j*mu_i/mu_j, and
// NIST Handbook of Mathematical Functions (2010), Ch.16 eq 16.13.1 (p.413) with
// (s)_N/(s+1)_N = s/(s+N) gives termwise
//
//	d/dw [ w^s/s F1(s; -e_j, -e_k; s+1; w/A_j, w/A_k) ] = w^(s-1) (1-w/A_j)^(e_j) (1-w/A_k)^(e_k),
//
// s = e_i+1 (not a nonpositive integer). With two forms only it is the Gauss case
// d/dw [ w^s/s 2F1(s, -e_j; s+1; w/A_j) ] = w^(s-1) (1-w/A_j)^(e_j) (NIST 15.2.1, 15.4.6, and the same
// telescoping). The ratio L_j^(e_j)/(1-w/A_j)^(e_j) is locally constant and is KEPT in the answer (an
// exact constant delta_j^(e_j) for an integer e_j). These are the identities of
// integrate_appell_three_linear.go with the substitution u = L_i.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// trigChartMaxCofactorDegree bounds the degree of the polynomial cofactor (a cost guard).
const trigChartMaxCofactorDegree = 8

// trigChartLinear is a linear form lambda+mu*U with its exponent.
type trigChartLinear struct {
	lambda, mu sicfCoef
	exp        expForm
}

// trigChartIntegrand is the parsed chart image.
type trigChartIntegrand struct {
	kept, companion string
	theta, beta     ast.Expr
	thetaStr        string
	plus, minus     expForm // exponents of (1+U), (1-U) before the polynomial cofactor
	extra           *trigChartLinear
	mono            *trigChartLinear // U^e kept apart when a second linear form a+b*U occupies extra
	cofactor        []sicfCoef       // coefficients of P(U), index = degree
	monoExp         expForm          // exponent of U (root 0), when extra is nil and kept-monomial present
	hasMono         bool
	// generic holds factors imageK^exponent that are not linear forms in U (a+b*U^2)^p, (a+b*U^4)^p: the
	// image is then delegated to the existing x-routes (binomial product, trinomial) in the variable U.
	generic  []ast.Expr
	genericU string
	// legacyBase picks the first non-integer form as w (the order before batch 24) instead of w = U first;
	// the route tries U first and falls back to this order when that answer does not certify.
	legacyBase bool
	// laurent enables the readings added for RUBI batch 24 (readLaurentFactor, readMixedSumFactor); the
	// route reads without them first, then term by term, and only then with them (trigLinearChartPrimitiveBase).
	laurent bool
}

// trigChartMonomialExp reads image = C * U^e (C free of U) as the exponent form e. ok=false for any
// other shape. An image free of U is not a monomial here.
func trigChartMonomialExp(image ast.Expr, u string) (expForm, bool) {
	if !exprDependsOnVariable(image, u) {
		return newExpForm(nil), true
	}
	switch n := image.(type) {
	case *ast.Symbol:
		if n.Name == u {
			return newExpForm(big.NewRat(1, 1)), true
		}
	case *ast.UnaryExpr:
		return trigChartMonomialExp(n.Expr, u)
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			var d *big.Rat
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt":
				d = big.NewRat(1, 2)
			case "cbrt":
				d = big.NewRat(1, 3)
			}
			if d != nil {
				inner, ok := trigChartMonomialExp(n.Args[0], u)
				if !ok {
					return expForm{}, false
				}
				return inner.scaled(d), true
			}
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			l, okL := trigChartMonomialExp(n.Left, u)
			r, okR := trigChartMonomialExp(n.Right, u)
			if okL && okR {
				return l.plus(r), true
			}
		case ast.BinaryDiv:
			l, okL := trigChartMonomialExp(n.Left, u)
			r, okR := trigChartMonomialExp(n.Right, u)
			if okL && okR {
				return l.plus(r.neg()), true
			}
		case ast.BinaryPow:
			if exprDependsOnVariable(n.Right, u) {
				return expForm{}, false
			}
			inner, ok := trigChartMonomialExp(n.Left, u)
			if !ok {
				return expForm{}, false
			}
			outer, ok := parseExpForm(n.Right)
			if !ok {
				return expForm{}, false
			}
			return trigChartFormProduct(inner, outer)
		}
	}
	return expForm{}, false
}

// trigChartFormProduct multiplies two exponent forms: exact when one is a rational constant, else
// the product is one opaque atom keyed by its text.
func trigChartFormProduct(a, b expForm) (expForm, bool) {
	if c, ok := a.constant(); ok {
		return b.scaled(c), true
	}
	if c, ok := b.constant(); ok {
		return a.scaled(c), true
	}
	return parseExpForm(ast.NewMul(a.expr(), b.expr()))
}

// trigChartAddForm adds a form to an optional accumulator.
func trigChartAddForm(acc *expForm, f expForm) {
	if acc == nil {
		return
	}
	*acc = acc.plus(f)
}

// trigChartRead parses the integrand for one chart (kept = "sin" or "cos"); ok=false declines.
func trigChartRead(working, theta ast.Expr, thetaStr string, beta ast.Expr, kept, variable string, params []string, laurent bool) (*trigChartIntegrand, bool) {
	companion := "cos"
	if kept == "cos" {
		companion = "sin"
	}
	u := freshVariableName("U", working)
	in := &trigChartIntegrand{kept: kept, companion: companion, theta: theta, beta: beta, thetaStr: thetaStr,
		plus: newExpForm(nil), minus: newExpForm(nil), monoExp: newExpForm(nil), cofactor: []sicfCoef{sicfInt(1)}, laurent: laurent}
	compExp := newExpForm(nil)
	nums, dens, _ := collectMulFactors(working)
	for side, factors := range [][]ast.Expr{nums, dens} {
		for _, factor := range factors {
			if !exprDependsOnVariable(factor, variable) {
				continue
			}
			base, exponent, ok := trigChartPeel(factor, variable)
			if !ok {
				return nil, false
			}
			if side == 1 {
				exponent = exponent.neg()
			}
			if !in.readFactor(base, exponent, kept, companion, thetaStr, u, variable, &compExp) {
				return nil, false
			}
		}
	}
	half := big.NewRat(1, 2)
	jac := compExp.plusConst(big.NewRat(-1, 1)).scaled(half)
	in.plus = in.plus.plus(jac)
	in.minus = in.minus.plus(jac)
	in.settleMonomial()
	return in, true
}

// settleMonomial files the kept monomial U^monoExp: a positive integer power beside a linear form a+b*U
// joins the polynomial cofactor, any other power is the form U (in.mono beside a+b*U, else in.extra).
func (in *trigChartIntegrand) settleMonomial() {
	if in.hasMono && in.extra != nil {
		// A positive integer power U^k beside a+b*U is a polynomial cofactor (no new base): the Laurent
		// split of (a+b*sec)^(-k) leaves U^k (readLaurentFactor).
		if c, ok := in.monoExp.constant(); ok && c.IsInt() && c.Sign() > 0 && c.Num().IsInt64() &&
			int(c.Num().Int64())+len(in.cofactor)-1 <= trigChartMaxCofactorDegree {
			for i := int64(0); i < c.Num().Int64(); i++ {
				in.cofactor = sicfPolyMul(in.cofactor, []sicfCoef{sicfInt(0), sicfInt(1)})
			}
			in.hasMono, in.monoExp = false, newExpForm(nil)
		}
	}
	if in.hasMono {
		mono := &trigChartLinear{lambda: sicfInt(0), mu: sicfInt(1), exp: in.monoExp}
		if in.extra != nil {
			// U^e beside a+b*U: five forms (U, 1+U, 1-U, a+b*U) are beyond F1, but when the exponents of 1+U and
			// 1-U are nonnegative integers the weight is a polynomial, and every monomial U^t gives two forms.
			in.mono = mono
		} else {
			in.extra = mono
		}
	}
}

// trigChartPeel splits a factor into base^exponent for a pow, sqrt or cbrt (a nested power under a
// symbolic exponent is kept as the base: (cos^-1)^n is read as the monomial cos^-1 raised to n, a
// product of powers whose value differs from cos^-n only by a locally constant unit the answer carries).
func trigChartPeel(f ast.Expr, variable string) (ast.Expr, expForm, bool) {
	switch e := f.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && len(e.Args) == 1 {
			switch strings.ToLower(e.Callee.Name) {
			case "sqrt":
				return e.Args[0], newExpForm(big.NewRat(1, 2)), true
			case "cbrt":
				return e.Args[0], newExpForm(big.NewRat(1, 3)), true
			}
		}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow && !exprDependsOnVariable(e.Right, variable) {
			ex, ok := parseExpForm(e.Right)
			return e.Left, ex, ok
		}
	}
	return f, newExpForm(big.NewRat(1, 1)), true
}

// readFactor classifies base^exponent: a companion monomial, a kept monomial, a kept polynomial, or (when
// the base is a product or quotient of such pieces, e.g. tan = sin/cos) each piece with the same
// exponent. (x*y)^p = x^p y^p holds only up to a locally constant unit, which the answer's unit carries.
func (in *trigChartIntegrand) readFactor(base ast.Expr, exponent expForm, kept, companion, thetaStr, u, variable string, compExp *expForm) bool {
	if !exprDependsOnVariable(base, variable) {
		return true
	}
	if imageC, mapped := oddParitySubstituteSym(base, companion, thetaStr, u, variable); mapped {
		mono, ok := trigChartMonomialExp(imageC, u)
		if !ok {
			return false
		}
		prod, ok := trigChartFormProduct(mono, exponent)
		if !ok {
			return false
		}
		*compExp = compExp.plus(prod)
		return true
	}
	if imageK, mapped := oddParitySubstituteSym(base, kept, thetaStr, u, variable); mapped {
		if mono, ok := trigChartMonomialExp(imageK, u); ok {
			prod, ok := trigChartFormProduct(mono, exponent)
			if !ok {
				return false
			}
			in.monoExp = in.monoExp.plus(prod)
			in.hasMono = true
			return true
		}
		if in.readPolynomialFactor(imageK, u, exponent) {
			return true
		}
		if in.laurent && in.readLaurentFactor(imageK, u, exponent) {
			return true
		}
		if sym, ok := imageK.(*ast.Symbol); ok && sym.Name == u {
			return false
		}
		in.generic = append(in.generic, ast.NewPower(cloneExprAST(imageK), exponent.expr()))
		in.genericU = u
		return true
	}
	if bin, ok := base.(*ast.BinaryExpr); ok && (bin.Op == ast.BinaryMul || bin.Op == ast.BinaryDiv) {
		right := exponent
		if bin.Op == ast.BinaryDiv {
			right = exponent.neg()
		}
		return in.readFactor(bin.Left, exponent, kept, companion, thetaStr, u, variable, compExp) &&
			in.readFactor(bin.Right, right, kept, companion, thetaStr, u, variable, compExp)
	}
	return in.laurent && in.readMixedSumFactor(base, exponent, kept, thetaStr, variable, compExp)
}

// readMixedSumFactor reads a sum in which both trig functions occur, a*sin(u) + b*tan(u) say, as a Laurent
// polynomial in S = sin u, C = cos u (readTrigLaurent2) with a common monomial S^i0 C^j0 factored out, when the
// remaining factor N is a polynomial in the kept function alone: a sin + b tan = S C^-1 (a C + b). As values
// (S^i0 C^j0 N)^e = S^(i0 e) C^(j0 e) N^e up to a locally constant unit, which the answer's unit carries.
func (in *trigChartIntegrand) readMixedSumFactor(base ast.Expr, exponent expForm, kept, thetaStr, variable string, compExp *expForm) bool {
	var theta ast.Expr
	l, ok := readTrigLaurent2(base, variable, &theta)
	if !ok || theta == nil || strings.TrimSpace(formatExpr(theta)) != thetaStr || len(l) < 2 {
		return false
	}
	keptIdx, compIdx := 1, 0 // exponent slots of (S, C)
	if kept == "sin" {
		keptIdx, compIdx = 0, 1
	}
	i0, j0 := 0, 0
	for k := range l {
		if k[0] < i0 {
			i0 = k[0]
		}
		if k[1] < j0 {
			j0 = k[1]
		}
	}
	low := [2]int{i0, j0}
	compPow := -1
	poly := make([]sicfCoef, 5)
	for i := range poly {
		poly[i] = sicfInt(0)
	}
	for k, c := range l {
		if compPow >= 0 && k[compIdx]-low[compIdx] != compPow {
			return false // N must not depend on the companion
		}
		compPow = k[compIdx] - low[compIdx]
		d := k[keptIdx] - low[keptIdx]
		if d >= len(poly) {
			return false
		}
		poly[d] = sicfAdd(poly[d], c)
	}
	low[compIdx] += compPow
	poly = sicfPolyTrim(poly)
	if len(poly) < 2 {
		return false
	}
	compShift, ok1 := trigChartFormProduct(newExpForm(big.NewRat(int64(low[compIdx]), 1)), exponent)
	keptShift, ok2 := trigChartFormProduct(newExpForm(big.NewRat(int64(low[keptIdx]), 1)), exponent)
	if !ok1 || !ok2 {
		return false
	}
	saved := *in
	if in.extra != nil {
		extra := *in.extra
		saved.extra = &extra
	}
	if !in.readPolynomialCoeffs(poly, exponent) {
		*in = saved
		return false
	}
	*compExp = compExp.plus(compShift)
	if !keptShift.isZero() {
		in.monoExp, in.hasMono = in.monoExp.plus(keptShift), true
	}
	return true
}

// readPolynomialFactor classifies base^exponent where base is a polynomial in U of degree >= 1.
func (in *trigChartIntegrand) readPolynomialFactor(image ast.Expr, u string, exponent expForm) bool {
	poly, ok := sicfPoly(image, u, 4)
	if !ok {
		return false
	}
	return in.readPolynomialCoeffs(poly, exponent)
}

// readLaurentFactor classifies base^exponent where base is a Laurent polynomial P(U)/U^j, j >= 1, with
// P(0) != 0: a+b*sec(theta) in the cos chart (a + b/U), a+b*csc(theta) in the sin chart. As values
// (P/U^j)^e = P^e U^(-j e) up to a factor whose logarithmic derivative is zero, i.e. a locally
// constant unit (Corless-Jeffrey, The Unwinding Number, Thm 1-5, pp.30-31); the answer's unit
// F/(D kept * image(kept)) carries it (see build). So P^e is read as a polynomial factor and the
// monomial U^(-j e) joins the kept monomial.
func (in *trigChartIntegrand) readLaurentFactor(image ast.Expr, u string, exponent expForm) bool {
	poly, low, ok := trigChartLaurent(image, u, 4)
	if !ok || low >= 0 || len(poly) < 2 || !sicfNonzero(poly[0]) {
		return false
	}
	shift, ok := trigChartFormProduct(newExpForm(big.NewRat(int64(low), 1)), exponent)
	if !ok {
		return false
	}
	// readPolynomialCoeffs can update the state before it declines (the cofactor degree guard); the
	// caller then tries the generic delegation, so a decline here must leave the state untouched.
	saved := *in
	if in.extra != nil {
		extra := *in.extra
		saved.extra = &extra
	}
	if !in.readPolynomialCoeffs(poly, exponent) {
		*in = saved
		// (a+b*sec(theta)^2)^p in the cos chart is (b+a*U^2)^p U^(-2p): a polynomial P of degree >= 2 under a
		// power that is not a positive integer is a generic factor P(U)^e beside the monomial, delegated to the
		// x-routes (delegatedPrimitive) as a binomial in U. (a+b*U^-2)^p itself, which the generic reading of
		// readFactor would keep, is no binomial product those routes read.
		if c, isConst := exponent.constant(); len(poly) < 3 || isConst && c.IsInt() && c.Sign() > 0 {
			return false
		}
		pAST, ok := trigChartPolyAST(poly, ast.NewVar(u), true)
		if !ok {
			return false
		}
		in.generic = append(in.generic, ast.NewPower(pAST, exponent.expr()))
		in.genericU = u
	}
	in.monoExp = in.monoExp.plus(shift)
	in.hasMono = true
	return true
}

// trigChartLaurent reads expr as a Laurent polynomial in u: expr = sum poly[k] u^(k+low). Degree span
// at most maxSpan; ok=false for anything else (a non-monomial denominator, a symbolic power).
func trigChartLaurent(expr ast.Expr, u string, maxSpan int) (poly []sicfCoef, low int, ok bool) {
	if !exprDependsOnVariable(expr, u) {
		return []sicfCoef{sicfConstOf(expr)}, 0, true
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name == u {
			return []sicfCoef{sicfInt(1)}, 1, true
		}
	case *ast.UnaryExpr:
		p, l, ok := trigChartLaurent(e.Expr, u, maxSpan)
		if !ok {
			return nil, 0, false
		}
		switch e.Op {
		case ast.UnaryMinus:
			out := make([]sicfCoef, len(p))
			for i, c := range p {
				out[i] = sicfNeg(c)
			}
			return out, l, true
		case ast.UnaryPlus:
			return p, l, true
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			lp, ll, ok1 := trigChartLaurent(e.Left, u, maxSpan)
			rp, rl, ok2 := trigChartLaurent(e.Right, u, maxSpan)
			if !ok1 || !ok2 {
				return nil, 0, false
			}
			lo := ll
			if rl < lo {
				lo = rl
			}
			lp, rp = trigChartLaurentShift(lp, ll-lo), trigChartLaurentShift(rp, rl-lo)
			out := sicfPolyTrim(sicfPolyAdd(lp, rp, e.Op == ast.BinarySub))
			if len(out)-1 > maxSpan {
				return nil, 0, false
			}
			return trigChartLaurentNormalize(out, lo)
		case ast.BinaryMul:
			lp, ll, ok1 := trigChartLaurent(e.Left, u, maxSpan)
			rp, rl, ok2 := trigChartLaurent(e.Right, u, maxSpan)
			if !ok1 || !ok2 {
				return nil, 0, false
			}
			out := sicfPolyMul(lp, rp)
			if len(out)-1 > maxSpan {
				return nil, 0, false
			}
			return trigChartLaurentNormalize(out, ll+rl)
		case ast.BinaryDiv:
			lp, ll, ok1 := trigChartLaurent(e.Left, u, maxSpan)
			rp, rl, ok2 := trigChartLaurent(e.Right, u, maxSpan)
			if !ok1 || !ok2 {
				return nil, 0, false
			}
			rp = sicfPolyTrim(rp)
			if len(rp) != 1 || !sicfNonzero(rp[0]) {
				return nil, 0, false // only a monomial denominator keeps a Laurent polynomial
			}
			out := make([]sicfCoef, len(lp))
			for i, c := range lp {
				out[i] = sicfDiv(c, rp[0])
			}
			return trigChartLaurentNormalize(out, ll-rl)
		case ast.BinaryPow:
			n, ok := evalNumericRationalConstant(e.Right)
			if !ok || !n.IsInt() || !n.Num().IsInt64() {
				return nil, 0, false
			}
			k := n.Num().Int64()
			bp, bl, ok := trigChartLaurent(e.Left, u, maxSpan)
			if !ok {
				return nil, 0, false
			}
			bp = sicfPolyTrim(bp)
			if k < 0 {
				if len(bp) != 1 || !sicfNonzero(bp[0]) || k < -int64(maxSpan) {
					return nil, 0, false
				}
				c := sicfInt(1)
				for i := int64(0); i < -k; i++ {
					c = sicfDiv(c, bp[0])
				}
				return []sicfCoef{c}, bl * int(k), true
			}
			if k > int64(maxSpan) {
				return nil, 0, false
			}
			out := []sicfCoef{sicfInt(1)}
			for i := int64(0); i < k; i++ {
				out = sicfPolyMul(out, bp)
				if len(out)-1 > maxSpan {
					return nil, 0, false
				}
			}
			return trigChartLaurentNormalize(out, bl*int(k))
		}
	}
	return nil, 0, false
}

// trigChartLaurentShift prepends k zero coefficients (multiplies by u^k, k >= 0).
func trigChartLaurentShift(p []sicfCoef, k int) []sicfCoef {
	if k <= 0 {
		return p
	}
	out := make([]sicfCoef, 0, len(p)+k)
	for i := 0; i < k; i++ {
		out = append(out, sicfInt(0))
	}
	return append(out, p...)
}

// trigChartLaurentNormalize strips zero leading-low coefficients into the shift and trims the top.
func trigChartLaurentNormalize(p []sicfCoef, low int) ([]sicfCoef, int, bool) {
	p = sicfPolyTrim(p)
	for len(p) > 1 && !sicfNonzero(p[0]) {
		p = p[1:]
		low++
	}
	return p, low, true
}

// readPolynomialCoeffs classifies P(U)^exponent for the coefficient list of P (degree >= 1).
func (in *trigChartIntegrand) readPolynomialCoeffs(poly []sicfCoef, exponent expForm) bool {
	for len(poly) > 1 && !sicfNonzero(poly[len(poly)-1]) {
		poly = poly[:len(poly)-1]
	}
	deg := len(poly) - 1
	if deg < 1 {
		return false
	}
	posInt := false
	k := 0
	if c, ok := exponent.constant(); ok && c.IsInt() && c.Sign() > 0 && c.Cmp(big.NewRat(int64(trigChartMaxCofactorDegree), 1)) <= 0 {
		posInt, k = true, int(c.Num().Int64())
	}
	if deg == 1 {
		alpha, beta := poly[0], poly[1]
		switch {
		case !sicfNonzero(sicfSub(alpha, beta)): // alpha(1+U)
			in.plus = in.plus.plus(exponent)
			return true
		case !sicfNonzero(sicfAdd(alpha, beta)): // alpha(1-U)
			in.minus = in.minus.plus(exponent)
			return true
		case !sicfNonzero(alpha): // beta*U
			in.monoExp = in.monoExp.plus(exponent)
			in.hasMono = true
			return true
		}
		if !posInt {
			mu := sicfDiv(beta, alpha)
			if in.extra != nil {
				if in.extra.mu.text() != mu.text() && sicfNonzero(sicfSub(in.extra.mu, mu)) {
					return false // a second non-integer base: four linear forms
				}
				in.extra.exp = in.extra.exp.plus(exponent)
				return true
			}
			in.extra = &trigChartLinear{lambda: sicfInt(1), mu: mu, exp: exponent}
			return true
		}
	}
	if !posInt {
		return false
	}
	for i := 0; i < k; i++ {
		in.cofactor = sicfPolyMul(in.cofactor, poly)
	}
	return len(in.cofactor)-1 <= trigChartMaxCofactorDegree
}

// trigChartBernstein rewrites P(U) = sum p_k U^k of degree d as sum_i c_i (1+U)^i (1-U)^(d-i):
// with t = (1+U)/2, P = sum a_k t^k, the Bernstein coefficients b_i = sum_{k<=i} C(i,k)/C(d,k) a_k
// satisfy P = sum_i b_i C(d,i) t^i (1-t)^(d-i), and t^i (1-t)^(d-i) = 2^-d (1+U)^i (1-U)^(d-i), so
// c_i = b_i C(d,i)/2^d. a_k = sum_{m>=k} p_m C(m,k) 2^k (-1)^(m-k) is U = 2t-1 expanded.
func trigChartBernstein(p []sicfCoef) []sicfCoef {
	d := len(p) - 1
	binom := func(n, k int) *big.Rat {
		return new(big.Rat).SetInt(new(big.Int).Binomial(int64(n), int64(k)))
	}
	a := make([]sicfCoef, d+1)
	for k := 0; k <= d; k++ {
		acc := sicfInt(0)
		for m := k; m <= d; m++ {
			r := new(big.Rat).Mul(binom(m, k), new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(k))))
			if (m-k)%2 == 1 {
				r.Neg(r)
			}
			acc = sicfAdd(acc, sicfMulRat(p[m], r))
		}
		a[k] = acc
	}
	c := make([]sicfCoef, d+1)
	twoD := new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(d)))
	for i := 0; i <= d; i++ {
		b := sicfInt(0)
		for k := 0; k <= i; k++ {
			b = sicfAdd(b, sicfMulRat(a[k], new(big.Rat).Quo(binom(i, k), binom(d, k))))
		}
		c[i] = sicfMulRat(b, new(big.Rat).Quo(binom(d, i), twoD))
	}
	return c
}

// trigChartTerm is one summand c * (1+U)^plus (1-U)^minus * extra^e with exact exponents.
type trigChartTerm struct {
	coef        sicfCoef
	plus, minus expForm
	more        []trigChartLinear // further forms of this term (the monomial U^(e+t) of monomialTerms)
}

func (in *trigChartIntegrand) terms() []trigChartTerm {
	if in.mono != nil {
		return in.monomialTerms()
	}
	d := len(in.cofactor) - 1
	if d == 0 {
		return []trigChartTerm{{coef: in.cofactor[0], plus: in.plus, minus: in.minus}}
	}
	cs := trigChartBernstein(in.cofactor)
	var out []trigChartTerm
	for i, c := range cs {
		if !sicfNonzero(c) {
			continue
		}
		out = append(out, trigChartTerm{coef: c,
			plus:  in.plus.plusConst(big.NewRat(int64(i), 1)),
			minus: in.minus.plusConst(big.NewRat(int64(d-i), 1))})
	}
	return out
}

func trigChartParse(c sicfCoef) (ast.Expr, bool) {
	e, err := parseStandaloneExpr(c.str())
	if err != nil || e == nil {
		return nil, false
	}
	return e, true
}

// trigChartLinearAST is lambda + mu*U.
func trigChartLinearAST(l trigChartLinear, uSym ast.Expr) (ast.Expr, bool) {
	lam, ok1 := trigChartParse(l.lambda)
	mu, ok2 := trigChartParse(l.mu)
	if !ok1 || !ok2 {
		return nil, false
	}
	return ast.NewAdd(lam, ast.NewMul(mu, cloneExprAST(uSym))), true
}

// trigChartTermAnswer is the primitive (in the symbol U) of one term, by the identity of the file
// header; ok=false when no base can serve as w (every exponent+1 is a nonpositive integer, or the
// term is rational).
func (in *trigChartIntegrand) termAnswer(t trigChartTerm, uSym ast.Expr) (ast.Expr, bool) {
	bases := []trigChartLinear{
		{lambda: sicfInt(1), mu: sicfInt(1), exp: t.plus},
		{lambda: sicfInt(1), mu: sicfInt(-1), exp: t.minus},
	}
	if in.extra != nil {
		bases = append(bases, *in.extra)
	}
	bases = append(bases, t.more...)
	var active []trigChartLinear
	for _, b := range bases {
		if !b.exp.isZero() {
			active = append(active, b)
		}
	}
	allInt := true
	for _, b := range active {
		if !b.exp.isRationalInteger() {
			allInt = false
		}
	}
	if len(active) == 1 && !allInt {
		// one form: int L^e dU = L^(e+1)/(mu (e+1)) (the monomial terms of a power of U beside integer powers
		// of 1 +- U, integrate_trig_log_chart.go)
		b := active[0]
		s := b.exp.plusConst(big.NewRat(1, 1))
		lAST, ok1 := trigChartLinearAST(b, uSym)
		muB, ok2 := trigChartParse(b.mu)
		if !ok1 || !ok2 || s.isZero() {
			return nil, false
		}
		return ast.NewDiv(ast.NewPower(lAST, s.expr()), ast.NewMul(muB, s.expr())), true
	}
	if len(active) < 2 || allInt {
		return nil, false
	}
	pick := -1
	// w = U first: the other forms are then lambda_j + mu_j U = lambda_j (1 - w/A_j) with A_j = -lambda_j/mu_j,
	// so the arguments are -mu_j U/lambda_j, i.e. -U and U for 1+U, 1-U: inside the unit disk for real
	// theta, where the F1 / 2F1 series converge. With w = 1+U the argument of the form U is 1+U, which reaches
	// 2 and leaves the evaluator's range.
	for i, b := range active {
		if in.legacyBase {
			break
		}
		if !sicfNonzero(b.lambda) && !b.exp.isRationalInteger() && !b.exp.plusConst(big.NewRat(1, 1)).isNonpositiveInteger() {
			pick = i
			break
		}
	}
	for i, b := range active {
		if pick >= 0 {
			break
		}
		if !b.exp.isRationalInteger() && !b.exp.plusConst(big.NewRat(1, 1)).isNonpositiveInteger() {
			pick = i
			break
		}
	}
	if pick < 0 {
		for i, b := range active {
			if !b.exp.plusConst(big.NewRat(1, 1)).isNonpositiveInteger() {
				pick = i
				break
			}
		}
	}
	if pick < 0 {
		return nil, false
	}
	wi := active[pick]
	wExpr, ok := trigChartLinearAST(wi, uSym)
	if !ok {
		return nil, false
	}
	s := wi.exp.plusConst(big.NewRat(1, 1))
	var others []trigChartLinear
	for i, b := range active {
		if i != pick {
			others = append(others, b)
		}
	}
	var args []ast.Expr
	unit := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	for _, b := range others {
		delta := sicfSub(b.lambda, sicfDiv(sicfMul(b.mu, wi.lambda), wi.mu))
		if !sicfNonzero(delta) {
			return nil, false
		}
		aj := sicfNeg(sicfDiv(sicfMul(delta, wi.mu), b.mu))
		ajExpr, ok1 := trigChartParse(aj)
		lj, ok2 := trigChartLinearAST(b, uSym)
		if !ok1 || !ok2 {
			return nil, false
		}
		args = append(args, ast.NewDiv(cloneExprAST(wExpr), ajExpr))
		arg := args[len(args)-1]
		var q ast.Expr
		if b.exp.isRationalInteger() {
			dj, ok := trigChartParse(delta)
			if !ok {
				return nil, false
			}
			q = ast.NewPower(dj, b.exp.expr())
		} else {
			q = ast.NewDiv(ast.NewPower(lj, b.exp.expr()), ast.NewPower(ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(arg)), b.exp.expr()))
		}
		unit = ast.NewMul(unit, q)
	}
	sExpr := s.expr()
	var special ast.Expr
	if len(others) == 1 {
		special = ast.NewCall("Hypergeometric2F1", cloneExprAST(sExpr), negateExprAST(others[0].exp.expr()),
			ast.NewAdd(cloneExprAST(sExpr), ast.NewNumberLiteral(big.NewRat(1, 1))), args[0])
	} else {
		special = ast.NewCall("AppellF1", cloneExprAST(sExpr), negateExprAST(others[0].exp.expr()), negateExprAST(others[1].exp.expr()),
			ast.NewAdd(cloneExprAST(sExpr), ast.NewNumberLiteral(big.NewRat(1, 1))), args[0], args[1])
	}
	muI, ok := trigChartParse(wi.mu)
	if !ok {
		return nil, false
	}
	head := ast.NewDiv(ast.NewPower(cloneExprAST(wExpr), cloneExprAST(sExpr)), ast.NewMul(muI, cloneExprAST(sExpr)))
	return ast.NewMul(unit, ast.NewMul(head, special)), true
}

// image is the chart image C(U) whose derivative-ratio unit the answer carries.
func (in *trigChartIntegrand) image(uSym ast.Expr) (ast.Expr, bool) {
	one := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	out := ast.Expr(ast.NewPower(ast.NewAdd(cloneExprAST(one), cloneExprAST(uSym)), in.plus.expr()))
	out = ast.NewMul(out, ast.NewPower(ast.NewSub(cloneExprAST(one), cloneExprAST(uSym)), in.minus.expr()))
	if in.extra != nil {
		l, ok := trigChartLinearAST(*in.extra, uSym)
		if !ok {
			return nil, false
		}
		out = ast.NewMul(out, ast.NewPower(l, in.extra.exp.expr()))
	}
	if in.mono != nil {
		out = ast.NewMul(out, ast.NewPower(cloneExprAST(uSym), in.mono.exp.expr()))
	}
	if len(in.cofactor) > 1 || !in.cofactor[0].isOne() {
		sum, ok := trigChartPolyAST(in.cofactor, uSym, false)
		if !ok {
			return nil, false
		}
		out = ast.NewMul(out, sum)
	}
	return out, true
}

// trigChartPolyAST is sum_k poly[k] U^k (with skipZero, the zero coefficients of positive degree are left out).
func trigChartPolyAST(poly []sicfCoef, uSym ast.Expr, skipZero bool) (ast.Expr, bool) {
	var sum ast.Expr
	for k, c := range poly {
		if skipZero && k > 0 && !sicfNonzero(c) {
			continue
		}
		ce, ok := trigChartParse(c)
		if !ok {
			return nil, false
		}
		term := ast.Expr(ce)
		if k > 0 {
			term = ast.NewMul(ce, ast.NewPower(cloneExprAST(uSym), ast.NewNumberLiteral(big.NewRat(int64(k), 1))))
		}
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	return sum, sum != nil
}

// trigLinearChartPrimitive is the route; it returns the certified-by-the-caller candidate string.
func trigLinearChartPrimitive(expr ast.Expr, variable string, params []string, allowSplit bool) (string, bool) {
	return trigLinearChartPrimitiveBase(expr, variable, params, allowSplit, false)
}

// trigLinearChartPrimitiveBase is trigLinearChartPrimitive with the choice of the base order (legacyBase).
func trigLinearChartPrimitiveBase(expr ast.Expr, variable string, params []string, allowSplit, legacy bool) (string, bool) {
	working, theta, thetaStr, beta, ok := oddParityPrepare(expr, variable)
	if !ok {
		return "", false
	}
	// The readings before batch 24 first (whole integrand, then term by term), the Laurent and mixed-sum
	// readings last: read whole, (a+b*sec(u))^3*(e*sin(u))^m took past 300 s where the term-by-term chart
	// takes 4 s, while (g*sec(u))^p*(a+a*sec(u))^2*(c-c*sec(u)) has no other reading.
	for _, laurent := range []bool{false, true} {
		for _, kept := range []string{"sin", "cos"} {
			in, ok := trigChartRead(working, theta, thetaStr, beta, kept, variable, params, laurent)
			if !ok {
				continue
			}
			in.legacyBase = legacy
			answer, ok := in.build(expr, working, variable)
			if ok {
				return answer, true
			}
		}
		if !laurent && allowSplit {
			if answer, ok := trigChartSumSplitAnswer(expr, variable, params); ok {
				return answer, true
			}
		}
	}
	if allowSplit {
		// The reciprocal charts csc, sec after every direct reading (integrate_trig_reciprocal_linear_chart.go).
		return trigChartReciprocalAnswer(expr, working, theta, thetaStr, beta, variable, params, legacy)
	}
	return "", false
}

func (in *trigChartIntegrand) build(expr, working ast.Expr, variable string) (string, bool) {
	uName := freshVariableName("U", working)
	uSym := ast.NewVar(uName)
	var total ast.Expr
	if len(in.generic) > 0 {
		var ok bool
		if total, ok = in.delegatedPrimitive(uName); !ok {
			return "", false
		}
	}
	for _, t := range in.terms() {
		if total != nil && len(in.generic) > 0 {
			break
		}
		primitive, ok := in.termAnswer(t, uSym)
		if !ok {
			return "", false
		}
		coef, ok := trigChartParse(t.coef)
		if !ok {
			return "", false
		}
		piece := ast.Expr(primitive)
		if !t.coef.isOne() {
			piece = ast.NewMul(coef, primitive)
		}
		if total == nil {
			total = piece
		} else {
			total = ast.NewAdd(total, piece)
		}
	}
	if total == nil && len(in.generic) == 0 {
		// U^mu (1-U^2)^nu (lambda + mu' U)^(-k): the even reduction in s = U^2 (integrate_trig_chart_even.go)
		if even, ok := in.evenizedPrimitive(uSym); ok {
			total = even
		}
	}
	if total == nil {
		return "", false
	}
	image, ok := in.image(uSym)
	if !ok {
		return "", false
	}
	for _, g := range in.generic {
		image = ast.NewMul(image, substituteSymbolAST(cloneExprAST(g), in.genericU, cloneExprAST(uSym)))
	}
	keptCall := ast.NewCall(in.kept, cloneExprAST(in.theta))
	derivative := in.keptDerivative()
	unit := ast.NewDiv(cloneExprAST(expr), ast.NewMul(derivative, substituteSymbolAST(image, uName, cloneExprAST(keptCall))))
	primitive := ast.NewMul(unit, substituteSymbolAST(total, uName, cloneExprAST(keptCall)))
	return formatExpr(rewriteNeutralElements(primitive)), true
}

// trigLinearChartFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigLinearChartFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	// Outermost request only: decomposing routes make inner requests with fresh options (no
	// nestedWork), and an F1 answer to one of their pieces displaces the elementary answer another
	// split would have found.
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	readings := trigLinearChartReadings(parsed, variable, params)
	// sin(u)*cos(u) = sin(2u)/2 in the base of a non-integer power (integrate_trig_chart_double_angle_product.go,
	// Ferratica-69lb9): the readings of the rewritten integrand come after those of the integrand as written,
	// only when none of those is accepted, and their candidates are checked against the integrand as written.
	doubled, hasDoubled := trigChartDoubleAngleProducts(parsed, variable)
	if len(readings) == 0 && !hasDoubled {
		return nil, false
	}
	// A candidate ships only if it certifies AND the independent refuter of the final veto
	// (vetoRefutedFinalOutcome, refutation_veto.go) does not disprove it: a candidate the veto would withhold
	// must not end the route while another reading answers. The readings, in order: the whole integrand
	// (w = U first), the pre-batch-24 base order, and the term-by-term chart (trigChartSumSplitAnswer), the
	// reading before batch 24 (sec(u)^n*(a+a*sec(u))^4 is read whole in the cos chart since the Laurent
	// factors; that F1 candidate is refuted and the legacy one is disproved on the real line, while the
	// expanded terms are answered in the sin chart).
	accept := func(candidate string) (*VerificationResult, bool) {
		v := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !v.Certifies() {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-linear-chart not certified on %q: %s (%s)\n", expr, candidate, v.Details)
			}
			return v, false
		}
		if refuted, detail := preExactIndependentRefutationLimits(expr, candidate, variable, params, preExactVetoLimits); refuted {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-linear-chart refuted on %q: %s\n", expr, detail)
			}
			return v, false
		}
		// Under the alias of a declared parameter e, the caller's text reads e as Euler's number and is
		// certified again (recertifyRenamedSpecialFunction): sec(e+f*x)^4*(a+a*sec(e+f*x))^m had its first
		// reading certified with ee sampled and withheld at Euler's e, while a later reading certifies there.
		if opts != nil && !certifiesWithEulerRestored(expr, candidate, variable, opts.eulerAlias) {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-linear-chart not certified with e restored on %q\n", expr)
			}
			return v, false
		}
		return v, true
	}
	tried := map[string]bool{}
	var ver *VerificationResult
	answer := ""
	acceptFirst := func(readings []func() (string, bool)) bool {
		for _, read := range readings {
			candidate, okR := read()
			if !okR || tried[candidate] {
				continue
			}
			tried[candidate] = true
			var okA bool
			if ver, okA = accept(candidate); okA {
				answer = candidate
				return true
			}
		}
		return false
	}
	doubleAngle := false
	if !acceptFirst(readings) {
		if !hasDoubled || !acceptFirst(trigLinearChartReadings(doubled, variable, params)) {
			return nil, false
		}
		doubleAngle = true
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): the substitution U = sin(theta) " +
		"(or cos(theta)) turns the integrand into a product of powers of the linear forms 1+U, 1-U and at most one more " +
		"(a polynomial cofactor is rewritten exactly in the basis (1+U)^i (1-U)^(d-i)); by NIST Handbook of Mathematical Functions (2010) " +
		"eq 16.13.1 (p.413) differentiated termwise (and 15.2.1 for two forms), with (s)_N/(s+1)_N = s/(s+N), " +
		"d/dw[w^s/s F1(s; -e_j, -e_k; s+1; w/A_j, w/A_k)] = w^(s-1) (1-w/A_j)^(e_j) (1-w/A_k)^(e_k). " +
		"The ratio of each power to its normalized form has zero logarithmic derivative, hence is locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), " +
		"and is kept as written. The answer was checked against the original integrand by branch-aware complex-AD differentiation at two parameter sets."
	if doubleAngle {
		reason += " The chart read the integrand with sin(u)*cos(u) = sin(2u)/2 (NIST Handbook 4.21.27), an identity of values."
	}
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-linear-chart", "Trigonometric Linear-Form Chart", reason), true
}

// trigLinearChartReadings lists the readings of one parse of the integrand, in order: the whole integrand (w = U
// first, else the phase shift a cos u + b sin u = R sin(u + phi0) of integrate_trig_phase_shift.go), the pre-batch-24
// base order, and the term-by-term chart. nil when the first reading gives no candidate: the later two run only
// beside it.
func trigLinearChartReadings(parsed ast.Expr, variable string, params []string) []func() (string, bool) {
	answer, ok := trigLinearChartRun(parsed, variable, params)
	if !ok {
		if answer, ok = phaseShiftChartAnswer(parsed, variable, params); !ok {
			return nil
		}
	}
	return []func() (string, bool){
		func() (string, bool) { return answer, true },
		func() (string, bool) { return trigLinearChartRunLegacy(parsed, variable, params) },
		func() (string, bool) { return trigLinearChartRunSplit(parsed, variable, params) },
	}
}

// trigLinearChartRunLegacy is trigLinearChartRun with the pre-batch-24 base order (no power substitution).
func trigLinearChartRunLegacy(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	return trigLinearChartPrimitiveBase(parsed, variable, params, true, true)
}

// trigLinearChartRunSplit is the term-by-term chart alone (trigChartSumSplitAnswer), a decline on a panic.
func trigLinearChartRunSplit(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	return trigChartSumSplitAnswer(parsed, variable, params)
}

func trigLinearChartRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-linear-chart panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	if answer, ok = trigLinearChartPrimitive(parsed, variable, params, true); ok {
		return answer, true
	}
	return trigChartPowerSubstitutionAnswer(parsed, variable, params)
}

// delegatedPrimitive integrates the chart image in U with the existing x-routes when it carries factors
// that are not linear forms ((a+b*U^2)^p after U = sin(theta)): the image is
// U^mono (1+U)^plus (1-U)^minus [extra form] P(U) prod generic, and a binomial-product or trinomial Appell
// route integrates it in U. Those routes certify their own answer against the image.
func (in *trigChartIntegrand) delegatedPrimitive(uName string) (ast.Expr, bool) {
	if len(in.cofactor) > 1 || !in.cofactor[0].isOne() || in.extra != nil && !in.hasMono || in.mono != nil {
		return nil, false
	}
	one := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	u := ast.NewVar(uName)
	// The weight (1-U)^plus (1+U)^minus. Equal exponents of zero leave no factor; a positive integer k is
	// expanded exactly, (1-U^2)^k = sum_j C(k,j) (-U^2)^j, each monomial integrated on its own (the binomial
	// product routes read one binomial base, not a polynomial of higher degree beside it); anything else is
	// kept as a base.
	var weights []delegatedWeight
	switch k, isConst := in.plus.constant(); {
	case isConst && k.Sign() == 0 && formatExpr(in.plus.expr()) == formatExpr(in.minus.expr()):
		weights = []delegatedWeight{{coef: one, factor: nil}}
	case isConst && k.IsInt() && k.Sign() > 0 && k.Cmp(big.NewRat(trigChartMaxCofactorDegree, 1)) <= 0 &&
		formatExpr(in.plus.expr()) == formatExpr(in.minus.expr()):
		for j := int64(0); j <= k.Num().Int64(); j++ {
			c := new(big.Int).Binomial(k.Num().Int64(), j)
			if j%2 == 1 {
				c.Neg(c)
			}
			weights = append(weights, delegatedWeight{coef: ast.NewNumberLiteral(new(big.Rat).SetInt(c)),
				factor: ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2*j, 1)))})
		}
	case formatExpr(in.plus.expr()) == formatExpr(in.minus.expr()):
		weights = []delegatedWeight{{coef: one, factor: ast.NewPower(ast.NewSub(cloneExprAST(one), ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2, 1)))), in.plus.expr())}}
	default:
		weights = []delegatedWeight{{coef: one, factor: ast.NewMul(ast.NewPower(ast.NewAdd(cloneExprAST(one), cloneExprAST(u)), in.plus.expr()),
			ast.NewPower(ast.NewSub(cloneExprAST(one), cloneExprAST(u)), in.minus.expr()))}}
	}
	var total ast.Expr
	for _, w := range weights {
		var image ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
		if w.factor != nil {
			image = w.factor
		}
		if in.hasMono {
			image = ast.NewMul(ast.NewPower(cloneExprAST(u), in.monoExp.expr()), image)
		}
		for _, g := range in.generic {
			image = ast.NewMul(image, substituteSymbolAST(cloneExprAST(g), in.genericU, cloneExprAST(u)))
		}
		piece, ok := delegatedImageAnswer(image, uName)
		if !ok {
			return nil, false
		}
		if len(weights) > 1 {
			piece = ast.NewMul(cloneExprAST(w.coef), piece)
		}
		if total == nil {
			total = piece
		} else {
			total = ast.NewAdd(total, piece)
		}
	}
	return total, total != nil
}

// delegatedWeight is one summand coef * factor of the expanded weight (a nil factor is 1).
type delegatedWeight struct {
	coef, factor ast.Expr
}

// delegatedImageAnswer integrates one image in U with the binomial-product or trinomial Appell routes.
func delegatedImageAnswer(image ast.Expr, uName string) (ast.Expr, bool) {
	if e, ok := delegatedInverseBinomial(image, uName); ok {
		return e, true
	}
	if answer, _, ok := symbolicBinomial2F1Candidate(image, uName); ok && strings.TrimSpace(answer) != "" {
		if e, err := parseStandaloneExpr(answer); err == nil {
			return e, true
		}
	}
	if answer, ok := binomialSymbolicDegreeCandidate(image, uName); ok && strings.TrimSpace(answer) != "" {
		if e, err := parseStandaloneExpr(answer); err == nil {
			return e, true
		}
	}
	if answer, _, ok := appellF1BinomialProductCandidate(image, uName); ok && strings.TrimSpace(answer) != "" {
		if e, err := parseStandaloneExpr(answer); err == nil {
			return e, true
		}
	}
	if answer, ok := appellF1TrinomialCandidate(image, uName); ok && strings.TrimSpace(answer) != "" {
		if e, err := parseStandaloneExpr(answer); err == nil {
			return e, true
		}
	}
	return nil, false
}
