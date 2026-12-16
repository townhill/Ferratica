package polynomial

// Two exponentials with independent rates, one of them inside a binomial (RUBI batch 21, Maxima 2.2):
//
//	F^(e*(c+d*x))*(a+b*G^(h*(f+g*x)))^n,   F^(e*(c+d*x))*H^(t*(r+s*x))/(a+b*F^(e*(c+d*x))).
//
// CLASS. K * exp(M(x)) * (a + b*exp(L(x)))^n with K, a, b, n free of x, and M, L affine in x with L' = lambda
// nonzero. A carrier is exp(w) or f^w (= exp(w*log f)); exp(M) is the product of the carriers outside the
// binomial exactly as the user wrote them (M = sum of their exponents, intercepts included), and the
// binomial is a+b*E for ONE carrier E = exp(L). With rho = M'/L' (a constant), M = rho*L + mu, so
// exp(M) = exp(mu)*exp(rho*L), and for z = -(b/a)*E (E' = lambda*E):
//
//	d/dx [ exp(rho*L) * 2F1(-n, rho; rho+1; z) ] = lambda*rho*exp(rho*L)*(1 - z)^n.
//
// Proof: 2F1 = sum_k (-n)_k rho/((rho+k) k!) z^k (NIST Handbook 15.2.1 with (rho)_k/(rho+1)_k = rho/(rho+k)),
// each term exp(rho*L) z^k = (-b/a)^k exp((rho+k) L) has derivative lambda*(rho+k) times itself, so the sum is
// lambda*rho*exp(rho*L)*sum_k (-n)_k (-z)^k/k! ... = lambda*rho*exp(rho*L)*(1-z)^n (binomial series, NIST
// 15.4.6: 2F1(-n, b; b; z) = (1-z)^n). Hence, with the user's own carriers kept in the answer,
//
//	int = K*exp(M)/(rho*lambda) * ((a+b*E)^n / (1+(b/a)*E)^n) * 2F1(-n, rho; rho+1; -(b/a)*E).
//
// The factor (a+b*E)^n/(1+(b/a)*E)^n replaces a^n: it is locally constant (its logarithmic derivative is
// zero where both powers are analytic) and equals a^n exactly where the arguments do not wrap
// (Corless-Jeffrey, The Unwinding Number, Thm 2); it is carried as written, never merged. The
// hypergeometric function is the principal branch (NIST 15.2.3, cut [1, infinity)), the convention of
// the complex-AD certificate (verifyHypergeometricAnswerByComplexAD), which checks the answer against the
// ORIGINAL integrand. Row 66 of RUBI is the case n = -1, M = L + L_H.
//
// A post-failure route, outermost request only; a decline is "not handled".

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func ebOne() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }

func ebNeg(e ast.Expr) ast.Expr {
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
}

// ebCarrierSlope returns the x-derivative (an x-free AST) of log(carrier) for e = exp(w), f^w (f free) or
// C^k (C a carrier, k free), and false when e is not such a node with w affine in the variable.
func ebCarrierSlope(e ast.Expr, variable string) (ast.Expr, bool) {
	if name, c := epCallName(e); name == "exp" && len(c.Args) == 1 && containsVariable(c.Args[0], variable) {
		alpha, _, ok := invTrigAffine(c.Args[0], variable)
		return alpha, ok
	}
	b, ok := e.(*ast.BinaryExpr)
	if !ok || b.Op != ast.BinaryPow {
		return nil, false
	}
	if !containsVariable(b.Left, variable) && containsVariable(b.Right, variable) {
		alpha, _, okA := invTrigAffine(b.Right, variable)
		if !okA {
			return nil, false
		}
		return ast.NewMul(alpha, ast.NewLog(cloneExprAST(b.Left))), true
	}
	if !containsVariable(b.Right, variable) {
		if inner, okI := ebCarrierSlope(b.Left, variable); okI {
			return ast.NewMul(cloneExprAST(b.Right), inner), true
		}
	}
	return nil, false
}

type ebBinomial struct {
	a, b    ast.Expr // a + b*E
	carrier ast.Expr
	lambda  ast.Expr
}

// ebRawBinomial is a sum of exactly two terms: free (sign applied) + depSign*dep, dep depending on x.
type ebRawBinomial struct {
	free, dep ast.Expr
	depSign   int
}

func ebReadBinomialRaw(e ast.Expr, variable string) (*ebRawBinomial, bool) {
	type term struct {
		e    ast.Expr
		sign int
	}
	var terms []term
	var collect func(ast.Expr, int)
	collect = func(n ast.Expr, s int) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			switch v.Op {
			case ast.BinaryAdd:
				collect(v.Left, s)
				collect(v.Right, s)
				return
			case ast.BinarySub:
				collect(v.Left, s)
				collect(v.Right, -s)
				return
			}
		case *ast.UnaryExpr:
			if v.Op == ast.UnaryMinus {
				collect(v.Expr, -s)
				return
			}
		}
		terms = append(terms, term{n, s})
	}
	collect(e, 1)
	if len(terms) != 2 {
		return nil, false
	}
	var free, dep *term
	for i := range terms {
		if containsVariable(terms[i].e, variable) {
			if dep != nil {
				return nil, false
			}
			dep = &terms[i]
		} else {
			free = &terms[i]
		}
	}
	if free == nil || dep == nil {
		return nil, false
	}
	fe := cloneExprAST(free.e)
	if free.sign < 0 {
		fe = ebNeg(fe)
	}
	return &ebRawBinomial{free: fe, dep: dep.e, depSign: dep.sign}, true
}

// ebReadBinomial reads a + b*E (E a carrier, a and b free of x) from a sum of exactly two terms.
func ebReadBinomial(e ast.Expr, variable string) (*ebBinomial, bool) {
	raw, ok := ebReadBinomialRaw(e, variable)
	if !ok {
		return nil, false
	}
	dep := struct {
		e    ast.Expr
		sign int
	}{raw.dep, raw.depSign}
	var num, den []ast.Expr
	epFlattenMul(dep.e, &num, &den)
	var carrier ast.Expr
	var coef []ast.Expr
	for _, f := range num {
		if containsVariable(f, variable) {
			if carrier != nil {
				return nil, false
			}
			carrier = f
		} else {
			coef = append(coef, f)
		}
	}
	for _, f := range den {
		if containsVariable(f, variable) {
			return nil, false
		}
	}
	if carrier == nil {
		return nil, false
	}
	lambda, ok := ebCarrierSlope(carrier, variable)
	if !ok {
		return nil, false
	}
	b := ast.Expr(ebOne())
	for _, c := range coef {
		b = ast.NewMul(b, cloneExprAST(c))
	}
	for _, d := range den {
		b = ast.NewDiv(b, cloneExprAST(d))
	}
	a := raw.free
	if dep.sign < 0 {
		b = ebNeg(b)
	}
	return &ebBinomial{a: a, b: b, carrier: carrier, lambda: lambda}, true
}

// ebAnswer reads the integrand and assembles the antiderivative text of the file comment.
func ebAnswer(expr ast.Expr, variable string) (string, bool) {
	var num, den []ast.Expr
	epFlattenMul(expr, &num, &den)
	var bin *ebBinomial
	var nExp ast.Expr
	var consts, mNum, mDen []ast.Expr
	var mSlope ast.Expr
	sign := func(i int, e ast.Expr) ast.Expr { // i=0 numerator, 1 denominator
		if i == 0 {
			return e
		}
		return ebNeg(e)
	}
	for part, list := range [][]ast.Expr{num, den} {
		for _, f := range list {
			if !containsVariable(f, variable) {
				if part == 0 {
					consts = append(consts, f)
				} else {
					consts = append(consts, ast.NewDiv(ebOne(), cloneExprAST(f)))
				}
				continue
			}
			if slope, ok := ebCarrierSlope(f, variable); ok {
				if part == 0 {
					mNum = append(mNum, f)
				} else {
					mDen = append(mDen, f)
				}
				s := sign(part, slope)
				if mSlope == nil {
					mSlope = s
				} else {
					mSlope = ast.NewAdd(mSlope, s)
				}
				continue
			}
			base, p := f, ast.Expr(ebOne())
			if bp, ok := f.(*ast.BinaryExpr); ok && bp.Op == ast.BinaryPow && !containsVariable(bp.Right, variable) {
				base, p = bp.Left, bp.Right
			}
			b, ok := ebReadBinomial(base, variable)
			if !ok || bin != nil {
				return "", false
			}
			bin, nExp = b, sign(part, p)
		}
	}
	if bin == nil || mSlope == nil {
		return "", false
	}
	if _, isCarrierBase := ebCarrierSlope(bin.carrier, variable); !isCarrierBase {
		return "", false
	}
	return ebAssemble(bin, nExp, consts, mNum, mDen, mSlope), true
}

func ebAssemble(bin *ebBinomial, n ast.Expr, consts, mNum, mDen []ast.Expr, mSlope ast.Expr) string {
	g := func(e ast.Expr) string { return "(" + strings.TrimSpace(formatExpr(e)) + ")" }
	prod := func(list []ast.Expr) string {
		parts := []string{"1"}
		for _, e := range list {
			parts = append(parts, g(e))
		}
		return strings.Join(parts, "*")
	}
	rho := "(" + g(mSlope) + "/" + g(bin.lambda) + ")"
	ratio := "(" + g(bin.b) + "/" + g(bin.a) + ")"
	e := g(bin.carrier)
	z := "(-" + ratio + "*" + e + ")"
	unit := g(ast.NewAdd(cloneExprAST(bin.a), ast.NewMul(cloneExprAST(bin.b), cloneExprAST(bin.carrier)))) + "^" + g(n) +
		"/(1+" + ratio + "*" + e + ")^" + g(n)
	hyp := "Hypergeometric2F1(-" + g(n) + "," + rho + "," + rho + "+1," + z + ")"
	return prod(consts) + "*" + prod(mNum) + "/(" + prod(mDen) + "*" + g(mSlope) + ")*" + unit + "*" + hyp
}

// expBinomialFallbackOutcome is the post-failure route; see the file comment.
func expBinomialFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !epQuickShape(parsed, variable) {
		return nil, false
	}
	answer, ok := ebRun(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	_, defective := radicalRelationDefect(answer, variable, extractSymbolicParams(parsed, variable))
	if !ver.Certifies() || defective {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "exp-binomial not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "K*exp(M)*(a+b*exp(L))^n with M, L affine: hypergeometric 2F1(-n, M'/L'; M'/L'+1; -(b/a)*exp(L)) (NIST Handbook 15.2.1, 15.4.6); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "exp-binomial", "Exponential Binomial 2F1 Route", reason), true
}

func ebRun(parsed ast.Expr, variable string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	return ebAnswer(sfbpNormalForm(cloneExprAST(parsed), variable), variable)
}
