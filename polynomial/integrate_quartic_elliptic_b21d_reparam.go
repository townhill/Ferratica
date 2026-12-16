package polynomial

// A parametric EVEN quartic radicand reparametrized by its roots, then integrated by the quadratic-radical route
// (RUBI batch 21 family D: 1/((d+e*x^2)^2*sqrt(a+b*x^2+c*x^4)), the shifted quartics
// (a+8*x-8*x^2+4*x^3-x^4)^(k/2), (4*a*c+4*c^2*x^2+4*c*d*x^3+d^2*x^4)^(k/2), ...).
//
// THE PROBLEM. The tower route (integrate_quartic_elliptic_b21_*.go) carries the four roots of B as algebraic constants
// of a tower over Q(parameters); with five or six symbols the exact arithmetic of the Mobius chart, every operation
// followed by a multivariate gcd, runs for minutes.
//
// THE REPARAMETRIZATION. After the shift x = y + s, s = -c3/(4 c4) (an exact AST substitution), a quartic whose
// depressed form has no linear term is B = c4 (y^2 - u1)(y^2 - u2) with u1,2 = (-p +- sqrt(p^2 - 4 r))/2 (the quadratic
// formula in u = y^2; Lang, Algebra, V Sect. 3). u1, u2 are TREATED AS FREE SYMBOLS: the image integrand
// (the same integrand with every B^r replaced by c4^r (y^2-u1)^r (y^2-u2)^r) has a quartic with rational roots and is
// the product of two linear-in-u radicals, the class of quadradFallbackOutcome (integrate_quadrad_elliptic.go, NIST
// Handbook 19.2.4, 19.2.5, 19.2.7, 19.29): few symbols, no tower. u1, u2 are substituted back by the radicals above
// in the finished answer; the parameters a, b, c have disappeared into u1, u2 and c4.
//
// THE UNIT. sqrt(B) and sqrt(c4) sqrt(y^2-u1) sqrt(y^2-u2) are two roots of the same polynomial, so
// rho = sqrt(B)/(sqrt(c4) sqrt(y^2-u1) sqrt(y^2-u2)) satisfies rho^2 = 1 identically and is LOCALLY CONSTANT
// (Corless-Jeffrey, Thm 1, p.30). For odd total exponent k of B the integrand is f_user = rho^k f_image = rho f_image,
// hence F_user = rho F_image, with rho written out as a ratio of principal radicals. An exact AST identity, not a
// claim: the finished answer is certified against the ORIGINAL integrand by complex automatic differentiation,
// the radical-relation check and the real-axis check, and a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	qebRootP = "qeP"
	qebRootT = "qeT"
)

// qebPlan is the reparametrization of one even quartic radicand.
type qebPlan struct {
	baseKey  string
	base     ast.Expr // the user's radicand
	shift    ast.Expr // s, nil when 0
	lead     ast.Expr // c4
	u1, u2   ast.Expr // roots of c4 (y^2-u1)(y^2-u2) in y^2
	variable string
	pName    string // symbol of P with u1 = P^2
	tName    string // symbol of tau = u2/u1
}

func qebHasLegendre(answer string) bool {
	return strings.Contains(answer, "elliptic_f(") || strings.Contains(answer, "elliptic_e(") || strings.Contains(answer, "elliptic_pi(")
}

// quarticEvenReparamFallbackOutcome is the post-failure placement (outermost requests), AFTER the exact core. The
// route is not entered before the core: an answer carrying a Legendre integral is no proof that the integral is not
// elementary (pseudo-elliptic integrands such as (a-c*x^4)/((a*d+a*e*x^2+c*d*x^4)*sqrt(a+b*x^2+c*x^4)) reduce to
// third-kind terms whose sum is elementary), and a pre-core placement replaced the core's elementary answers with
// Legendre ones (RUBI 1.2.2.3 lines 107-110, 1.2.2.5 lines 34-35, 1.3 lines 1003, 1004, 1018, Welz 66-67).
func quarticEvenReparamFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !ceOutermostRequest(opts) {
		return nil, false
	}
	// A proved verdict stays the outcome (user decision 2026-11-25, Ferratica-d3ix8): every answer of this
	// route names a Legendre integral, and after the core's proof it must not replace the verdict
	// (x/((x+2)*sqrt(1+x^4)) is even in its quartic and reached this route once the quartic elliptic route declined).
	// The reasoning, and which routes follow it, is at quarticEllipticRoute (integrate_quartic_elliptic_b20.go).
	if outcomeProvesNonElementary(failed) {
		return nil, false
	}
	return quarticEvenReparamOutcome(expr, variable, failed, opts, user)
}

// quarticEvenReparamOutcome runs the route.
func quarticEvenReparamOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (out *IntegrationOutcome, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			out, ok = nil, false
		}
	}()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	params := qebParams(parsed, variable, opts)
	plan, okP := qebReadPlan(parsed, variable, params)
	if !okP {
		return nil, false
	}
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	if debug {
		fmt.Fprintf(os.Stderr, "quartic-even-reparam: plan for %q (shift %v)\n", expr, plan.shift != nil)
	}
	parts, okB := qebBuildParts(parsed, plan, params)
	if !okB {
		return nil, false
	}
	var ver *VerificationResult
	accept := qebAcceptor(expr, variable, params, opts, &ver)
	answer, okA := qebIntegrateParts(parts, plan, params, opts, accept)
	if !okA {
		return nil, false
	}
	reason := "The even quartic radicand (after the shift x = y + s) is c4 (y^2-u1)(y^2-u2) with u1 = P^2, u2 = P^2 tau its roots in y^2; the dimensionless image " +
		"(y = P z, parameters u1, u2 replaced by P and tau, the ratios of the rational part as fresh symbols) was integrated by the quadratic-radical elliptic route " +
		"(NIST Handbook 19.2.4, 19.2.5, 19.2.7, 19.29), its odd part by the ordinary pipeline, and the symbols substituted back; the locally constant ratio rho of the " +
		"user's radical to the product of principal radicals is kept as written. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "quartic-even-reparam", "Even Quartic by Reparametrization", reason), true
}

func qebParams(parsed ast.Expr, variable string, opts *IntegrateOptions) []string {
	if opts != nil && len(opts.Params) > 0 {
		return append([]string{}, opts.Params...)
	}
	return extractSymbolicParams(parsed, variable)
}

// qebRadicalBases collects the bases of the half-integer powers and square roots of x-dependent expressions.
func qebRadicalBases(e ast.Expr, variable string, out map[string]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
			if r, ok := ratOfExpr(n.Right); ok && !r.IsInt() {
				out[sfbpKey(n.Left)] = n.Left
			}
		}
		qebRadicalBases(n.Left, variable, out)
		qebRadicalBases(n.Right, variable, out)
	case *ast.UnaryExpr:
		qebRadicalBases(n.Expr, variable, out)
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			out[sfbpKey(n.Args[0])] = n.Args[0]
		}
		for _, a := range n.Args {
			qebRadicalBases(a, variable, out)
		}
	}
}

// qebReadPlan reads the unique radical base, requires degree 4 and an even depressed form, and builds the plan.
func qebReadPlan(parsed ast.Expr, variable string, params []string) (*qebPlan, bool) {
	bases := map[string]ast.Expr{}
	qebRadicalBases(parsed, variable, bases)
	if len(bases) != 1 {
		return nil, false
	}
	var key string
	var base ast.Expr
	for k, b := range bases {
		key, base = k, b
	}
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	coeffs, deg, ok := sharedFactorCoefficients(base, variable, eng)
	if !ok || deg != 4 {
		return nil, false
	}
	cx := newEkCtx()
	cx.e1 = false
	var k5 [5]*RationalFunc
	for i, c := range coeffs {
		kc, err := ekFromAST(cx, c, variable)
		if err != nil {
			return nil, false
		}
		k5[i] = kc
	}
	if k5[4].IsZero() {
		return nil, false
	}
	return qebDepress(cx, k5, key, base, variable)
}

func qebDepress(cx *ekCtx, c [5]*RationalFunc, key string, base ast.Expr, variable string) (*qebPlan, bool) {
	inv := ekMustInv(cx, c[4])
	mc := make([]*RationalFunc, 5)
	for i := range mc {
		mc[i] = ekMul(cx, c[i], inv)
	}
	half := func(n, d int64) *RationalFunc { return NewRationalConst(big.NewRat(n, d)) }
	h := ekMul(cx, ekNeg(mc[3]), half(1, 4))
	b3s := ekMul(cx, mc[3], mc[3])
	p := ekSub(cx, mc[2], ekMul(cx, half(3, 8), b3s))
	q := ekAdd(cx, ekSub(cx, mc[1], ekMul(cx, ekMul(cx, mc[3], mc[2]), half(1, 2))), ekMul(cx, half(1, 8), ekMul(cx, b3s, mc[3])))
	if !q.IsZero() {
		return nil, false
	}
	r := ekAdd(cx, ekSub(cx, mc[0], ekMul(cx, ekMul(cx, mc[3], mc[1]), half(1, 4))),
		ekSub(cx, ekMul(cx, half(1, 16), ekMul(cx, b3s, mc[2])), ekMul(cx, half(3, 256), ekMul(cx, b3s, b3s))))
	disc := ekSub(cx, ekMul(cx, p, p), ekMul(cx, ekConst(4), r))
	if r.IsZero() || disc.IsZero() {
		return nil, false
	}
	plan := &qebPlan{baseKey: key, base: base, variable: variable, pName: qebRootP, tName: qebRootT}
	var err error
	if !h.IsZero() {
		if plan.shift, err = ekToAST(h); err != nil {
			return nil, false
		}
	}
	return qebFillRoots(plan, c[4], p, disc)
}

func qebFillRoots(plan *qebPlan, lead, p, disc *RationalFunc) (*qebPlan, bool) {
	var err error
	if plan.lead, err = ekToAST(lead); err != nil {
		return nil, false
	}
	pA, err1 := ekToAST(p)
	dA, err2 := ekToAST(disc)
	if err1 != nil || err2 != nil {
		return nil, false
	}
	s := ast.NewCall("sqrt", dA)
	two := ast.NewInteger(big.NewInt(2))
	negP := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: pA}
	plan.u1 = ast.NewDiv(ast.NewAdd(cloneExprAST(negP), cloneExprAST(s)), cloneExprAST(two))
	plan.u2 = ast.NewDiv(ast.NewSub(cloneExprAST(negP), cloneExprAST(s)), cloneExprAST(two))
	return plan, true
}

// qebAcceptor is the full check of a candidate answer against the ORIGINAL integrand: complex-AD certificate,
// radical-relation check, real-axis refuter, Euler-alias recheck. The certificate of the accepted candidate goes to *ver.
func qebAcceptor(expr, variable string, params []string, opts *IntegrateOptions, ver **VerificationResult) func(string) bool {
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	return func(candidate string) bool {
		v := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !v.Certifies() {
			if debug {
				fmt.Fprintf(os.Stderr, "quartic-even-reparam: candidate not certified (%v)\n", v.Details)
			}
			return false
		}
		if _, bad := radicalRelationDefect(candidate, variable, params); bad {
			return false
		}
		if okReal, why := lpRealAxisAccept(expr, candidate, variable); !okReal && why != lpNoRealSample {
			if debug {
				fmt.Fprintf(os.Stderr, "quartic-even-reparam: real axis refused: %s\n", why)
			}
			return false
		}
		if opts != nil && !certifiesWithEulerRestored(expr, candidate, variable, opts.eulerAlias) {
			return false
		}
		*ver = v
		return true
	}
}
