package polynomial

// F^(a + b*log(U)) as a power of U (RUBI batch 21, Maxima 2.2: F^(a+b*log(c+d*x^n))*x^m and friends).
//
// For a base F free of x and an exponent w = A + sum_i B_i*log(U_i) (A, B_i free of x, U_i depending on x)
// the principal power is DEFINED as F^w = exp(w*Log F) (NIST Handbook 4.2.2/4.2.3 with the principal
// logarithm), and the principal power U^p as exp(p*Log U). Hence, as an identity of VALUES at every point,
//
//	F^w = exp(A*Log F) * prod_i exp(B_i*Log F*Log U_i) = F^A * prod_i U_i^(B_i*Log F),
//
// with no locally constant unit: both sides are the same exponential of the same sum. (A unit appears only
// if one rewrote log(c*U^n) as log(c)+n*log(U), which this route never does: each U_i stays exactly as the
// user wrote the argument of his log.) The rewritten integrand is a product of powers of x-dependent bases
// and is integrated by the full pipeline (the binomial 2F1 / Appell F1 routes, integrate_symbolic_*), and
// the result is accepted only if it is certified against the ORIGINAL integrand by complex AD. A base e
// (or exp) is treated the same way with Log e = 1. Post-failure, after constantBaseFallbackOutcome, whose
// exp(w*log F) form the pipeline cannot read when w contains a logarithm.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// elpSplitExponent splits w into its x-free part A (nil if absent) and the pairs (B_i, U_i) of its
// terms B_i*log(U_i); false when some term is neither.
func elpSplitExponent(w ast.Expr, variable string) (free ast.Expr, bs, us []ast.Expr, ok bool) {
	type term struct {
		e    ast.Expr
		sign int
	}
	var terms []term
	var collect func(ast.Expr, int)
	collect = func(n ast.Expr, s int) {
		if b, isB := n.(*ast.BinaryExpr); isB && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
			collect(b.Left, s)
			if b.Op == ast.BinarySub {
				collect(b.Right, -s)
			} else {
				collect(b.Right, s)
			}
			return
		}
		if u, isU := n.(*ast.UnaryExpr); isU && u.Op == ast.UnaryMinus {
			collect(u.Expr, -s)
			return
		}
		terms = append(terms, term{n, s})
	}
	collect(w, 1)
	for _, t := range terms {
		if !containsVariable(t.e, variable) {
			term := cloneExprAST(t.e)
			if t.sign < 0 {
				term = ebNeg(term)
			}
			if free == nil {
				free = term
			} else {
				free = ast.NewAdd(free, term)
			}
			continue
		}
		coef, logArg, isLog := elpReadLogTerm(t.e, variable)
		if !isLog {
			return nil, nil, nil, false
		}
		if t.sign < 0 {
			coef = ebNeg(coef)
		}
		bs, us = append(bs, coef), append(us, logArg)
	}
	return free, bs, us, len(us) > 0
}

// elpReadLogTerm reads B*log(U) (B free, in any order and with a free denominator).
func elpReadLogTerm(e ast.Expr, variable string) (coef, arg ast.Expr, ok bool) {
	var num, den []ast.Expr
	epFlattenMul(e, &num, &den)
	var numer, denom []ast.Expr
	for _, f := range den {
		if containsVariable(f, variable) {
			return nil, nil, false
		}
		denom = append(denom, cloneExprAST(f))
	}
	for _, f := range num {
		if name, c := epCallName(f); name == "log" && len(c.Args) == 1 && containsVariable(c.Args[0], variable) {
			if arg != nil {
				return nil, nil, false
			}
			arg = cloneExprAST(c.Args[0])
			continue
		}
		if containsVariable(f, variable) {
			return nil, nil, false
		}
		numer = append(numer, cloneExprAST(f))
	}
	coef = ebOne()
	if len(numer) > 0 {
		coef = numer[0]
		for _, f := range numer[1:] {
			coef = ast.NewMul(coef, f)
		}
	}
	for _, f := range denom {
		coef = ast.NewDiv(coef, f)
	}
	return coef, arg, arg != nil
}

// elpRewrite replaces every F^(A + sum B_i log U_i), F free of x, by F^A * prod U_i^(B_i*log F).
func elpRewrite(e ast.Expr, variable string) (ast.Expr, bool) {
	changed := false
	var rec func(ast.Expr) ast.Expr
	rec = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rec(n.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rec(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && !containsVariable(n.Left, variable) && containsVariable(n.Right, variable) {
				if out, ok := elpPower(n.Left, n.Right, variable); ok {
					changed = true
					return out
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: rec(n.Left), Right: rec(n.Right)}
		}
		return x
	}
	out := rec(e)
	return out, changed
}

func elpPower(base, w ast.Expr, variable string) (ast.Expr, bool) {
	free, bs, us, ok := elpSplitExponent(w, variable)
	if !ok {
		return nil, false
	}
	var out ast.Expr
	if free != nil {
		out = ast.NewPower(cloneExprAST(base), free)
	}
	for i := range us {
		p := bs[i]
		if s, isSym := base.(*ast.Symbol); !(isSym && s.Name == "e") {
			p = ast.NewMul(p, ast.NewLog(cloneExprAST(base)))
		}
		piece := ast.Expr(ast.NewPower(us[i], p))
		if out == nil {
			out = piece
		} else {
			out = ast.NewMul(out, piece)
		}
	}
	return out, true
}

// expLogPowerFallbackOutcome is the post-failure route; see the file comment.
func expLogPowerFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	rewritten, changed := elpRewrite(sfbpNormalForm(parsed, variable), variable)
	if !changed {
		return nil, false
	}
	text := strings.TrimSpace(formatExpr(rewritten))
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "exp-log-power: %q -> %q\n", expr, text)
	}
	answer, ok := elpIntegratePower(sfbpNormalForm(rewritten, variable), variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "exp-log-power not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "F^(A+B*log U) = F^A*U^(B*log F) as an identity of principal values (NIST Handbook 4.2.2); the power form was integrated and the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "exp-log-power", "Exponential of a Logarithm as a Power", reason), true
}

// elpIntegratePower integrates the rewritten product of powers with the symbolic-binomial 2F1 builder, then
// the Appell F1 builder. Called directly rather than through the pipeline: the pipeline's special-function
// routes decline inside a request that is not the outermost one.
func elpIntegratePower(e ast.Expr, variable string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	if ans, okS := sfbpSymbolicBinomialSpecial(e, variable); okS && strings.TrimSpace(ans) != "" {
		return ans, true
	}
	ans, _, okA := appellF1BinomialProductCandidate(e, variable)
	return ans, okA && strings.TrimSpace(ans) != ""
}
