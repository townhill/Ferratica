package polynomial

// A non-integer power of an affine base times incomplete gamma functions of a positive integer order
// (RUBI 8.6, batch 18: (d*x)^m*GAMMA(3,b*x), (c+d*x)^m*GAMMA(2,a+b*x); Ferratica-at9jm.1).
//
// MATHEMATICS. For an integer k >= 1, Gamma(k, u) = (k-1)! exp(-u) sum_{j<k} u^j/j! (NIST 8.8.9 with a = 1,
// and Gamma(1, u) = exp(-u)); the by-parts engine's normal form writes it so by the recursion 8.8.2
// (sfbpGammaIntegerClosed). The integrand is then P^r times a polynomial in x times exponentials of affine
// functions of x, with P = c + d*x (d != 0) and r not an integer. In t = P, with x = (t - c)/d and
// dx = dt/d, P^r is t^r exactly (the same expression, renamed), and every term is a constant times
// t^(r+j)*exp(alpha + beta*t), which the engine's monomial rule integrates in Gamma(r+j+1, -beta*t) with the
// locally constant unit t^s*(-beta*t)^(-s) (NIST 8.8.13, Corless-Jeffrey 1996, Thm 5; see monomialPiece).
// In the variable x itself the engine changed to the gamma function's argument a + b*x first, where P^r is a
// power of a shifted variable that no closed rule reads, and declined.
//
// PLACEMENT. Before the exact core, which integration_service.go skips on capital GAMMA anyway
// (sfbpSkipsCore), and after the pre-core by-parts route and the symbolic-power-exponential route, which
// keep what they answer: the order-1 rows ((c+d*x)^m*GAMMA(1,a+b*x) is (c+d*x)^m*exp(-a-b*x), which by
// parts reaches through its affine change). Only integrands whose normal form has no special function left
// take this route: for any other atom the remainder of by parts against P^r has no closed form here. The
// answer is accepted only by the check against the ORIGINAL integrand (inverseTrigSubstitutionCheck); a
// decline is "not handled", never a verdict.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// affinePowerBase returns the one base P = c + d*x (P != x, d free of x and nonzero) of every non-integer
// power of a function of x in e, its slope d and its value c at x = 0. ok=false when there is none, when two
// such powers have different bases, or when a base is not affine.
func affinePowerBase(e ast.Expr, variable string) (base, slope, offset ast.Expr, ok bool) {
	engine := &sfbpEngine{variable: variable, memo: map[string]ast.Expr{}}
	key := ""
	consistent := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) && !containsVariable(v.Right, variable) {
				if r, isConst := evalNumericRationalConstant(v.Right); !isConst || !r.IsInt() {
					if k := sfbpKey(v.Left); key == "" {
						key, base = k, v.Left
					} else if k != key {
						consistent = false
					}
					return
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	if base == nil || !consistent || key == variable {
		return nil, nil, nil, false
	}
	d, okD := sfbpParse(computeDerivative(base, variable))
	if !okD {
		return nil, nil, nil, false
	}
	if d = engine.tidy(d); containsVariable(d, variable) || sfbpIsZero(d) {
		return nil, nil, nil, false
	}
	c := engine.tidy(substituteSymbolAST(cloneExprAST(base), variable, sfbpZero()))
	return base, d, c, true
}

// gammaAffinePowerBasePreCoreOutcome is the route. See the file comment.
func gammaAffinePowerBasePreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (result *IntegrationOutcome, ok bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork || (!strings.Contains(expr, "GAMMA(") && !strings.Contains(expr, "Gamma(")) {
		return nil, false
	}
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "gamma-affine-power-base panic on %q: %v\n", expr, r)
			}
			result, ok = nil, false
		}
	}()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !sfbpHasAtom(parsed, variable) {
		return nil, false
	}
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	if sfbpHasAtom(normal, variable) {
		return nil, false
	}
	base, slope, offset, okB := affinePowerBase(normal, variable)
	if !okB {
		return nil, false
	}
	t := freshVariableName("t", normal)
	image := sfbpReplaceSubexpr(normal, sfbpKey(base), ast.NewVar(t))
	image = substituteSymbolAST(image, variable, ast.NewDiv(ast.NewSub(ast.NewVar(t), cloneExprAST(offset)), cloneExprAST(slope)))
	image = ast.NewDiv(image, cloneExprAST(slope))
	var params []string
	if len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	text, okR := sfbpRun(image, t, params)
	if !okR || answerHasRootSum(text) {
		return nil, false
	}
	ans := mustParseOrNil(text)
	if ans == nil {
		return nil, false
	}
	outer := &sfbpEngine{variable: variable, params: params, memo: map[string]ast.Expr{}}
	answer := strings.TrimSpace(outer.display(substituteSymbolAST(ans, t, base)))
	ver, accepted := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !accepted {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "gamma-affine-power-base not certified on %q: %s\n", expr, answer)
		}
		return nil, false
	}
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := "Gamma(k, u) of a positive integer order written as exp(-u) times a polynomial (NIST 8.8.2, 8.8.9), then " +
		"t = c + d*x, the base of the non-integer power, and each t^s*exp(alpha + beta*t) in Gamma(s+1, -beta*t) " +
		"(NIST 8.8.13); the answer was checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "gamma-affine-power-base",
		"Incomplete Gamma Function over an Affine Power Base", reason), true
}
