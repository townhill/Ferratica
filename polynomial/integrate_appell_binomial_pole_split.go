package polynomial

// Powers beside an integer power of a binomial of higher degree in the denominator, in Appell F1 functions over the
// roots of the binomial (Ferratica-mpedz; RUBI 1.1 x^m*(e+f*x)^n/(a+b*x^3)).
//
// THE GAP. The Appell builders read W(x)/(a+b*y) and, by the quadratic splits, W(x)/(a+b*y^2), where W is a product of
// two powers of binomials in y = x^N. For a+b*y^d, d >= 3, only one power beside the pole was read
// (quadraticGaussSplitCandidates, in 2F1).
//
// MATHEMATICS. Let a, b != 0, rho^d = -a/b, zeta = exp(2*pi*i/d) and rho_j = rho*zeta^j. Then a + b*y^d =
// a*(1 - (y/rho)^d) has the simple roots rho_j, and
//
//	1/(a + b*y^d)^k = a^(-k) * sum_(j=0..d-1) sum_(l=1..k) c_l * (1 - y/rho_j)^(-l),
//
// c_l the coefficient of s^(-l) in the Laurent expansion of (1 - (1-s)^d)^(-k) at s = 0. Proof: with y = rho_j*(1-s)
// the left side is a^(-k)*(1 - (1-s)^d)^(-k) because rho_j^d = rho^d, so the principal part at rho_j is the inner sum
// and does not depend on j; the difference of the two sides has no pole and vanishes at infinity, so it is 0. The c_l
// are rational numbers: 1 - (1-s)^d = s*sum_i (-1)^i*binomial(d, i+1)*s^i. It is an identity of rational functions:
// no radical of the integrand is touched and any root rho serves.
//
// So int W*(a+b*y^d)^(-k) is the sum of the a^(-k)*c_l*int W*(1 - y/rho_j)^(-l). The piece is integrated ONCE for each
// l, with a symbol for the root, by the two-binomial and three-linear Appell F1 builders (NIST Handbook 16.13.1
// termwise, 16.15.1), whose answers are identities in that symbol, and rho_j is substituted in each.
//
// SCOPE. One such pole; W a product of powers of binomials in y with at least one exponent that is not a rational
// number: an algebraic function belongs to Trager's algorithm. Last resort, outermost request only, not after a proof
// of the core and not when any route left a formula. The sum is certified against the ORIGINAL integrand by
// branch-aware complex AD and checked on the real axis. A decline is "not handled", never a verdict.
//
// WORK LIMIT (CLAUDE.md section 7 override): d*k <= binomialPoleMaxTerms, since the certificate evaluates every term
// at every sample. The correct version has no bound.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	binomialPoleMethod   = "appell-f1-binomial-pole-split"
	binomialPoleMaxTerms = 24
)

// binomialPole is the factor (a + b*y^d)^(-k), y = x^n, of an integrand with the remaining factors rest.
type binomialPole struct {
	a, b    ast.Expr
	n, d, k int
	rest    ast.Expr
}

// binomialDegrees reads base as a polynomial over K: its coefficients, and the gcd of the exponents of x in it.
func binomialDegrees(base ast.Expr, variable string) (p ekPoly, step int, ok bool) {
	p, ok = powerUnitPolynomial(base, variable)
	if !ok {
		return nil, 0, false
	}
	for i := 1; i < len(p); i++ {
		if !p[i].IsZero() {
			step = intGCD(step, i)
		}
	}
	return p, step, step > 0
}

// readBinomialPole finds the pole. ok=false is "not of this shape".
func readBinomialPole(parsed ast.Expr, variable string) (*binomialPole, bool) {
	out := &binomialPole{rest: egNum(1)}
	transcendental := false
	degree := 0
	for _, f := range speFactors(parsed, false, nil) {
		keep := func() {
			if f.inverse {
				out.rest = egDiv(out.rest, cloneExprAST(f.e))
			} else {
				out.rest = egMul(out.rest, cloneExprAST(f.e))
			}
		}
		if !containsVariable(f.e, variable) {
			keep()
			continue
		}
		base, exponent, isPow := spePowerOf(f, variable)
		if !isPow {
			return nil, false
		}
		p, step, ok := binomialDegrees(base, variable)
		if !ok {
			return nil, false
		}
		if k, isInt := sfbpSmallInteger(exponent); isInt && k < 0 && p.deg() == step && step > 1 && !p[0].IsZero() {
			if degree != 0 {
				return nil, false // a second pole
			}
			a, errA := ekToAST(p[0])
			b, errB := ekToAST(p[step])
			if errA != nil || errB != nil {
				return nil, false
			}
			out.a, out.b, out.k, degree = a, b, int(-k), step
			continue
		}
		if _, rational := evalNumericRationalConstant(exponent); !rational {
			transcendental = true
		}
		if !p[0].IsZero() {
			out.n = intGCD(out.n, step) // a power of x itself does not fix N
		}
		keep()
	}
	if degree == 0 || out.n == 0 || !transcendental || degree%out.n != 0 {
		return nil, false
	}
	out.d = degree / out.n
	return out, out.d > 1 && out.d*out.k <= binomialPoleMaxTerms
}

// binomialPoleCoefficients returns c_1..c_k (index l-1) of the file comment.
func binomialPoleCoefficients(d, k int) []*big.Rat {
	// g(s) = (1 - (1-s)^d)/s and its inverse power series modulo s^k.
	g := make([]*big.Rat, k)
	for i := range g {
		g[i] = new(big.Rat).SetInt(new(big.Int).Binomial(int64(d), int64(i+1)))
		if i%2 == 1 {
			g[i].Neg(g[i])
		}
	}
	inverse := make([]*big.Rat, k)
	for n := range inverse {
		sum := new(big.Rat)
		if n == 0 {
			sum.SetInt64(1)
		}
		for i := 1; i <= n; i++ {
			sum.Sub(sum, new(big.Rat).Mul(g[i], inverse[n-i]))
		}
		inverse[n] = sum.Quo(sum, g[0])
	}
	power := make([]*big.Rat, k)
	for i := range power {
		power[i] = new(big.Rat)
	}
	power[0].SetInt64(1)
	for range k {
		next := make([]*big.Rat, k)
		for n := range next {
			next[n] = new(big.Rat)
			for i := 0; i <= n; i++ {
				next[n].Add(next[n], new(big.Rat).Mul(power[i], inverse[n-i]))
			}
		}
		power = next
	}
	c := make([]*big.Rat, k)
	for l := 1; l <= k; l++ {
		c[l-1] = power[k-l]
	}
	return c
}

// roots returns rho_0..rho_(d-1).
func (b *binomialPole) roots(eg *egCtx) []ast.Expr {
	ratio := eg.simplified(egDiv(egNeg(cloneExprAST(b.a)), cloneExprAST(b.b)))
	rho := ast.Expr(ast.NewPower(ratio, egRat(big.NewRat(1, int64(b.d)))))
	if r, isNum := evalNumericRationalConstant(ratio); isNum {
		// For an odd d the real root of a negative number is as good as the principal one.
		negative := r.Sign() < 0 && b.d%2 == 1
		magnitude := r
		if negative {
			magnitude = new(big.Rat).Neg(r)
		}
		if exact := exactPositiveRootRat(magnitude, b.d); exact != nil {
			if negative {
				exact.Neg(exact)
			}
			rho = egRat(exact)
		}
	}
	out := make([]ast.Expr, b.d)
	units := rootsOfUnityExact(b.d)
	for j := range out {
		switch {
		case units != nil:
			out[j] = egMul(cloneExprAST(rho), units[j])
		case j == 0:
			out[j] = cloneExprAST(rho)
		default:
			angle := egMul(egRat(big.NewRat(int64(2*j), int64(b.d))), egMul(sfhImag(), ast.NewVar("pi")))
			out[j] = egMul(cloneExprAST(rho), egCall("exp", angle))
		}
	}
	return out
}

// piece integrates rest*(1 - y/R)^(-l) for a symbol R.
func (b *binomialPole) piece(l int, root, variable string) (ast.Expr, bool) {
	y := ast.Expr(ast.NewVar(variable))
	if b.n > 1 {
		y = ast.NewPower(y, egNum(int64(b.n)))
	}
	linear := ast.NewSub(egNum(1), ast.NewDiv(y, ast.NewVar(root)))
	image := ast.NewDiv(cloneExprAST(b.rest), egPowInt(linear, int64(l)))
	answer, _, ok := appellF1BinomialProductCandidate(image, variable)
	if !ok || strings.TrimSpace(answer) == "" {
		if answer, ok = appellF1ThreeLinearCandidate(image, variable); !ok || strings.TrimSpace(answer) == "" {
			return nil, false
		}
	}
	return sfbpParse(answer)
}

// binomialPoleSplitAnswer is the sum of the file comment.
func binomialPoleSplitAnswer(parsed ast.Expr, variable string) (string, bool) {
	pole, ok := readBinomialPole(parsed, variable)
	if !ok {
		return "", false
	}
	eg := newEgCtx(variable, parsed)
	roots := pole.roots(eg)
	symbol := freshVariableName("rho", parsed)
	var total ast.Expr
	for i, c := range binomialPoleCoefficients(pole.d, pole.k) {
		piece, ok := pole.piece(i+1, symbol, variable)
		if !ok {
			return "", false
		}
		for _, rho := range roots {
			term := egMul(egRat(c), substituteSymbolAST(piece, symbol, cloneExprAST(rho)))
			if total == nil {
				total = term
			} else {
				total = ast.NewAdd(total, term)
			}
		}
	}
	return strings.TrimSpace(formatExpr(ast.NewDiv(total, egPowInt(cloneExprAST(pole.a), int64(pole.k))))), true
}

// binomialPoleSplitOutcome is the last-resort route of integrateExprPipeline; request is bppfLastResortRequest of the
// pipeline's frame.
func binomialPoleSplitOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request != lastResortOutermost || outcomeProvesNonElementary(failed) || !outcomeHasNoAntiderivative(failed) ||
		opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := binomialPoleSplitAnswer(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s not certified on %q: %s (%s)\n", binomialPoleMethod, expr, answer, ver.Details)
		}
		return nil, false
	}
	if bppfRefutedOnRealAxis(binomialPoleMethod, expr, answer, variable, opts, parsed) ||
		opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): the integer power of the binomial " +
		"a+b*y^d in the denominator is split by exact partial fractions over its roots, a^(-k)*sum c_l*(1-y/rho_j)^(-l), and each piece " +
		"is an Appell F1 antiderivative (NIST Handbook 16.13.1 termwise). The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, binomialPoleMethod, "Binomial Pole Split over its Roots", reason), true
}
