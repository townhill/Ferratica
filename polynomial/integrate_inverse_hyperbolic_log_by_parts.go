package polynomial

// (a+b*A)^n * log(W) / sqrt(1 + L^2)  and the acosh analogue, A = asinh(L) / acosh(L), L affine, W rational
// (RUBI 7.1.5, 7.2.5, batch 25; b25i):
//
//	(a+b*asinh(c*x))*log(h*(f+g*x)^m)/sqrt(1+c^2*x^2),   (a+b*acosh(c*x))^2*log(h*(f+g*x)^m)/sqrt(1-c^2*x^2).
//
// BY PARTS. D A = lambda/R_A with R_A = sqrt(1+L^2) (asinh) or sqrt(L-1)*sqrt(L+1) (acosh), lambda = D L, so for the
// integrand G*(a+b*A)^n*log(W)/R (R the radical as the user wrote it, R_A/R locally constant)
//
//	S = int G*(a+b*A)^n/R dx = G*R_A/(lambda*R) * (a+b*A)^(n+1)/((n+1)*b)       (the unit R_A/R is carried explicitly),
//	int S'-integrand * log(W) = S*log(W) - G*R_A/(lambda*R*(n+1)*b) * int (a+b*A)^(n+1) * D(W)/W dx,
//
// and the remainder is a rational function of x times a power of A: a request of its own, answered by the
// theta substitution and the exp-polylog route (in the polylogarithm form), so this route is the by-parts step
// only. The assembled answer is certified against the ORIGINAL integrand by complex AD; a decline is "not
// handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func inverseHyperbolicLogByPartsAnswer(expr ast.Expr, variable string, params []string) (string, bool) {
	kinds, args, okA := ihsCollectAtoms(expr, variable)
	if !okA || len(kinds) != 1 || len(args) != 1 || kinds["atanh"] {
		return "", false
	}
	engine := &ihsEngine{variable: variable, params: params}
	for k := range kinds {
		engine.kind = k
	}
	for key, a := range args {
		engine.atomKey, engine.arg = key, a
	}
	engine.tidy = &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	du, okD := sfbpParse(computeDerivative(engine.arg, variable))
	if !okD {
		return "", false
	}
	slope := engine.tidy.tidy(du)
	if containsVariable(slope, variable) || sfbpIsZero(slope) {
		return "", false
	}
	var factors []ihsFactor
	negate := false
	ihsFactors(expr, false, &negate, &factors)
	var g []ast.Expr
	var logW, radical, polyBase ast.Expr
	power := int64(0)
	for _, f := range factors {
		switch {
		case !containsVariable(f.e, variable):
			if f.den {
				g = append(g, ast.NewDiv(sfbpOne(), f.e))
			} else {
				g = append(g, f.e)
			}
		case !f.den && ihsIsLogCall(f.e) && logW == nil:
			logW = f.e.(*ast.CallExpr).Args[0]
		case f.den && radical == nil && ihsIsHalfPower(f.e):
			radical = f.e
		case !f.den && polyBase == nil && len(ihsAtomCalls(f.e)) > 0:
			base, n := f.e, int64(1)
			if b, ok := f.e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
				k, isNum := evalNumericRationalConstant(b.Right)
				if !isNum || !k.IsInt() || k.Sign() <= 0 || k.Num().Int64() > 3 {
					return "", false
				}
				base, n = b.Left, k.Num().Int64()
			}
			p, ok := engine.polyOf(base)
			if !ok || p[2] != nil || p[1] == nil || p[0] == nil {
				return "", false
			}
			polyBase, power = base, n
		default:
			return "", false
		}
	}
	if logW == nil || radical == nil || polyBase == nil {
		return "", false
	}
	p, _ := engine.polyOf(polyBase)
	b := p[1]
	if negate {
		g = append(g, sfbpNegate(sfbpOne()))
	}
	var radA ast.Expr
	one := sfbpOne()
	sq := ast.NewPower(cloneExprAST(engine.arg), sfbpRat(big.NewRat(2, 1)))
	if engine.kind == "asinh" {
		radA = ast.NewCall("sqrt", ast.NewAdd(one, sq))
	} else {
		radA = ast.NewMul(
			ast.NewCall("sqrt", ast.NewSub(cloneExprAST(engine.arg), sfbpOne())),
			ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(engine.arg), sfbpOne())))
	}
	// C = G*R_A/(lambda*R*(n+1)*b).
	gProduct := sfhMulAll(g...)
	coefficient := ast.NewDiv(
		ast.NewMul(gProduct, radA),
		ast.NewMul(ast.NewMul(slope, cloneExprAST(radical)), ast.NewMul(sfbpRat(big.NewRat(power+1, 1)), cloneExprAST(b))))
	dw := engine.tidy.tidy(ast.NewDiv(computeDerivativeAST(logW, variable), cloneExprAST(logW)))
	remainder := ast.NewMul(ast.NewPower(cloneExprAST(polyBase), sfbpRat(big.NewRat(power+1, 1))), dw)
	text := sfbpKey(remainder)
	// The remainder is a rational function of x times a power of A: the theta substitution answers it
	// (integrate_inverse_trig_substitution.go), certified inside against the remainder itself.
	tail, _, _, ok := inverseTrigSubstitutionAnswer(text, variable, params)
	if !ok || strings.TrimSpace(tail) == "" {
		return "", false
	}
	head := fmt.Sprintf("(%s)*(%s)^%d*log(%s)", sfbpKey(coefficient), sfbpKey(polyBase), power+1, sfbpKey(logW))
	return fmt.Sprintf("%s-(%s)*(%s)", head, sfbpKey(coefficient), tail), true
}

func ihsIsLogCall(e ast.Expr) bool {
	c, ok := e.(*ast.CallExpr)
	return ok && c.Callee != nil && len(c.Args) == 1 && strings.EqualFold(c.Callee.Name, "log")
}

// ihsIsHalfPower reports sqrt(B), B^(1/2) or (B^(1/2)).
func ihsIsHalfPower(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		return n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			r, ok := evalNumericRationalConstant(n.Right)
			return ok && r.Cmp(big.NewRat(1, 2)) == 0
		}
	}
	return false
}

// inverseHyperbolicLogByPartsPreCoreOutcome is the pre-core route of integrateExprPipeline: its shapes are
// answered by no earlier route.
func inverseHyperbolicLogByPartsPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(ihsAtomCalls(parsed)) == 0 || !strings.Contains(strings.ToLower(expr), "log(") {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := func() (answer string, ok bool) {
		defer func() {
			if r := recover(); r != nil {
				answer, ok = "", false
			}
		}()
		return inverseHyperbolicLogByPartsAnswer(parsed, variable, params)
	}()
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-hyperbolic-log-by-parts not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "By parts against the antiderivative of the radical factor, (a+b*A)^(n+1)/((n+1)*b*D L) times the locally constant unit R_A/R; " +
		"the remainder, a rational function times a power of A, was integrated by its own request; the answer was checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-hyperbolic-log-by-parts", "Inverse Hyperbolic Log By Parts", reason), true
}
