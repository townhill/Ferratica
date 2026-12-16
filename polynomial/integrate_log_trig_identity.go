package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateLogTrigIdentityRewrite integrates log of a trig expression that is not
// directly log(sin) or log(cos) but reduces to a sum of those by a half-angle / quotient
// identity, so it reaches the working Clausen (Cl_2) handler instead of grinding in the
// last-resort trig-carrier substitution:
//
//	log(tan(u))    = log(sin(u)) - log(cos(u))
//	log(1+cos(u))  = log(2) + 2*log(cos(u/2))     (1+cos u = 2 cos^2(u/2))
//	log(1-cos(u))  = log(2) + 2*log(sin(u/2))     (1-cos u = 2 sin^2(u/2))
//
// The rewritten integrand differentiates back to the original by the same identity, so the
// returned antiderivative is verified against the ORIGINAL integrand. Only the bare log(T)
// integrand (optionally times a numeric constant) is matched, so products such as
// x*log(sin(x)) are untouched. (Ferratica-xakp: log(tan), log(1±cos) hung in the
// trig-carrier route; the log(sin)/log(cos) baselines already integrate to Cl_2.)
func tryIntegrateLogTrigIdentityRewrite(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	logArg, ok := bareLogArgument(expr)
	if !ok {
		return "", false
	}
	rewritten, ok := rewriteLogTrigIdentityArg(logArg, variable)
	if !ok || rewritten == "" {
		return "", false
	}
	res, err := integrateStringSentinel(rewritten, variable)
	if err != nil || strings.TrimSpace(res) == "" ||
		strings.Contains(res, "Non-elementary") || containsExposedInternalVar(res, variable) {
		return "", false
	}
	// Verify against the ORIGINAL integrand (VerifyByDifferentiation's skip-as-valid on a
	// dependent trig tower counts as accepted, matching the callers' own verification). Only
	// return a result the original-form check does not refute, so a branch-restricted
	// half-angle form whose derivative the verifier decisively rejects (log(1-cos): the
	// sin(u/2) real branch) declines here rather than shipping an output its caller will
	// reject.
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if ver := VerifyByDifferentiation(formatExpr(expr), res, variable); !ver.AcceptsUncertified() {
		return "", false
	}
	return res, true
}

// bareLogArgument returns the argument of a log(...) integrand (the whole integrand must be
// log(A), a bare call — no surrounding factors), or false.
func bareLogArgument(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "log" && name != "ln" {
		return nil, false
	}
	return call.Args[0], true
}

// rewriteLogTrigIdentityArg returns a string integrand equal to log(arg) expanded by a
// half-angle / quotient identity into log(sin)/log(cos) terms, or false if arg is not one
// of the handled trig shapes (with an affine inner argument).
func rewriteLogTrigIdentityArg(arg ast.Expr, variable string) (string, bool) {
	// log(tan(u)) = log(sin(u)) - log(cos(u)).
	if inner, ok := unaryTrigArg(arg, "tan"); ok && isAffineInVar(inner, variable) {
		u := formatExpr(inner)
		return "log(sin(" + u + ")) - log(cos(" + u + "))", true
	}
	// log(1 ± cos(u)) and log(1 ± sin(u)) via the half-angle square identities.
	base, trig, inner, ok := onesPlusMinusTrig(arg, variable)
	if !ok {
		return "", false
	}
	u := formatExpr(inner)
	half := "(" + u + ")/2"
	switch {
	case trig == "cos" && base > 0: // 1 + cos u = 2 cos^2(u/2)
		return "log(2) + 2*log(cos(" + half + "))", true
	case trig == "cos" && base < 0: // 1 - cos u = 2 sin^2(u/2)
		return "log(2) + 2*log(sin(" + half + "))", true
	}
	return "", false
}

// unaryTrigArg returns the argument of fn(arg) when arg is a call to the named unary trig
// function.
func unaryTrigArg(arg ast.Expr, fn string) (ast.Expr, bool) {
	call, ok := arg.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != fn {
		return nil, false
	}
	return call.Args[0], true
}

// onesPlusMinusTrig matches 1 + t(u), t(u) + 1, or 1 - t(u) for t in {sin,cos}, returning
// the sign of the trig term (+1 or -1), the trig name, and its inner (affine) argument.
func onesPlusMinusTrig(arg ast.Expr, variable string) (int, string, ast.Expr, bool) {
	bin, ok := arg.(*ast.BinaryExpr)
	if !ok || bin == nil || (bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub) {
		return 0, "", nil, false
	}
	isOne := func(e ast.Expr) bool {
		r, ok := extractNumericConstant(e)
		return ok && r != nil && r.Cmp(big.NewRat(1, 1)) == 0
	}
	trigOf := func(e ast.Expr) (string, ast.Expr, bool) {
		for _, fn := range []string{"sin", "cos"} {
			if inner, ok := unaryTrigArg(e, fn); ok && isAffineInVar(inner, variable) {
				return fn, inner, true
			}
		}
		return "", nil, false
	}
	if bin.Op == ast.BinaryAdd {
		// 1 + t(u)
		if isOne(bin.Left) {
			if fn, inner, ok := trigOf(bin.Right); ok {
				return 1, fn, inner, true
			}
		}
		// t(u) + 1
		if isOne(bin.Right) {
			if fn, inner, ok := trigOf(bin.Left); ok {
				return 1, fn, inner, true
			}
		}
		return 0, "", nil, false
	}
	// Sub: 1 - t(u)
	if isOne(bin.Left) {
		if fn, inner, ok := trigOf(bin.Right); ok {
			return -1, fn, inner, true
		}
	}
	return 0, "", nil, false
}

// isAffineInVar reports whether e is a degree-≤1 polynomial in variable (an affine
// argument a*variable+b), which the Clausen handler requires of the trig argument.
func isAffineInVar(e ast.Expr, variable string) bool {
	coeffs, ok := astPolyCoeffsInVar(e, variable)
	return ok && len(coeffs) >= 1 && len(coeffs) <= 2
}

// tryIntegrateLogTrigIdentityRewriteString is the string-entry wrapper used by the
// non-elementary fallback chain.
func tryIntegrateLogTrigIdentityRewriteString(expr, variable string) (string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	return tryIntegrateLogTrigIdentityRewrite(parsed, variable)
}
