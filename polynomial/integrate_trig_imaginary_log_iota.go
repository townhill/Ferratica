package polynomial

// The RADICAL-SLOPE kind of the imaginary-logarithm trig route (Ferratica-o8us8.2, RUBI 4.7.5
// x^m*sin(a+log(c*x^n)*sqrt(-(1+m)^2/n^2)), sin(a+log(c*x^n)*sqrt((-1)/n^2))/x^2, ...): theta' = beta/x
// where beta = theta'*x is a constant built from PARAMETER RADICALS sqrt(R), with beta^2 = -r^2 EXACTLY for
// an r in Q(params). The theorem is in the header of integrate_trig_imaginary_log.go; this file decides
// the premise exactly and builds the printed form of the locally constant K.
//
// Why exactly and not numerically: under the principal branch n*sqrt(-1/n^2) is +i at one parameter
// sample and -i at another, so the numeric detection of trigImagLogQ (a single imaginary rational)
// declines, and over Q(params)(sqrt(R)) the question "is this Euler mode resonant?" has no answer (the
// exponent m+1+i*n*sqrt(R) vanishes on one branch of the radical only). With iota := r/beta written as an
// expression in the radical, every exponent of x is r times a rational number, an element of Q(params),
// and the resonance is decided by exact arithmetic there; the radical survives only in the constant
// coefficient iota.
//
// Decision of beta^2 = -r^2. Each x-free radical sqrt(R) or R^(k/2) (k odd) of theta, R in Q(params), is
// replaced by a fresh symbol S with S^2 = R; R^(k/2) = S^k exactly on principal branches, since
// R^(k/2) = exp((k/2) ln R) = exp((1/2) ln R)^k (NIST Handbook 4.2.26). Then beta(S) is built exactly over
// Q(params, S) by the field builder and reduced modulo S^2 - R: an element N/D, N = n0 + n1 S, D = d0 + d1 S,
// equals ((n0 d0 - n1 d1 R) + (n1 d0 - n0 d1) S)/(d0^2 - d1^2 R) (the conjugate of D), declined when
// d0^2 - d1^2 R = 0. The reduction is a ring map Q(params)[S] -> Q(params)[S]/(S^2 - R) through which
// evaluation at EITHER value of S factors, so an S-free reduced beta^2 equals beta^2 at every point,
// whether or not S^2 - R is irreducible. -beta^2 must then be a square r^2 in Q(params)
// (rationalFuncExactSquareRoot), else the route declines.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// trigIotaRadical is one x-free radical of a trig argument: the fresh symbol S standing for it, the radical
// as written in the integrand, and its radicand R in Q(params) (S^2 = R).
type trigIotaRadical struct {
	sym      string
	orig     ast.Expr
	radicand *RationalFunc
}

// trigIotaSlope is the radical-slope premise of one trig argument theta: theta' = beta/x with
// beta^2 = -r^2, r in Q(params). kFactor is the printed form of K/exp(iota*alpha) or of K/exp(iota*theta)
// (see trigIotaKExpr); alpha is non-nil when theta = alpha + gamma*log(u) with iota*gamma = rho in Q(params).
type trigIotaSlope struct {
	beta  ast.Expr // theta'*x with the radicals exactly as written in the integrand
	r     ast.Expr // r in Q(params) with beta^2 = -r^2
	alpha ast.Expr // theta - gamma*log(u), radicals as written (nil: no log form)
	logU  ast.Expr // u of the single x-dependent logarithm (with alpha)
	rho   ast.Expr // iota*gamma in Q(params) (with alpha)
}

// trigIotaIsRadical reports whether e is sqrt(R) or R^(k/2) with k odd, and returns R and k.
func trigIotaIsRadical(e ast.Expr) (ast.Expr, int64, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			return n.Args[0], 1, true
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return nil, 0, false
		}
		exp, ok := evalNumericRationalConstant(n.Right)
		if !ok || exp.Denom().Cmp(big.NewInt(2)) != 0 || !exp.Num().IsInt64() {
			return nil, 0, false
		}
		return n.Left, exp.Num().Int64(), true
	}
	return nil, 0, false
}

// trigIotaCollectRadicals replaces every x-free radical of theta by its symbol (S^k for R^(k/2)); ok=false
// when a radicand is not an element of Q(params) or theta carries the imaginary unit (that is the numeric
// unit-i kind of trigImagLogQ).
func trigIotaCollectRadicals(theta ast.Expr, variable string, params []string, used ast.Expr) (ast.Expr, []trigIotaRadical, bool) {
	if containsImaginaryUnit(theta) || trigIotaHasImaginarySymbol(theta) {
		return nil, nil, false
	}
	var rads []trigIotaRadical
	byKey := map[string]int{}
	ok := true
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		if !ok || e == nil {
			return e
		}
		if radicand, k, isRad := trigIotaIsRadical(e); isRad && !containsVariable(e, variable) {
			key := strings.TrimSpace(formatExpr(radicand))
			idx, seen := byKey[key]
			if !seen {
				rf, rok := trigIotaParamElement(radicand, variable, params)
				if !rok {
					ok = false
					return e
				}
				sym := freshVariableName(fmt.Sprintf("S%d", len(rads)+1), ast.NewMul(used, theta))
				used = ast.NewMul(used, &ast.Symbol{Name: sym})
				// The radical as written: sqrt(R) itself, or R^(1/2) for the power form.
				var orig ast.Expr = cloneExprAST(e)
				if k != 1 {
					orig = ast.NewPower(cloneExprAST(radicand), ast.NewNumberLiteral(big.NewRat(1, 2)))
				}
				rads = append(rads, trigIotaRadical{sym: sym, orig: orig, radicand: rf})
				idx = len(rads) - 1
				byKey[key] = idx
			}
			s := ast.Expr(&ast.Symbol{Name: rads[idx].sym})
			if k == 1 {
				return s
			}
			return ast.NewPower(s, ast.NewNumberLiteral(big.NewRat(k, 1)))
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return cloneExprAST(e)
	}
	out := rewrite(theta)
	if !ok || len(rads) == 0 {
		return nil, nil, false
	}
	return out, rads, true
}

// trigIotaHasImaginarySymbol reports a symbol i (or I) in e.
func trigIotaHasImaginarySymbol(e ast.Expr) bool {
	for _, name := range trigIotaSymbolNames(e) {
		if isImaginaryUnitSymbolName(name) {
			return true
		}
	}
	return false
}

// trigIotaSymbolNames lists the symbol names of e (with repetitions removed).
func trigIotaSymbolNames(e ast.Expr) []string {
	seen := map[string]bool{}
	var out []string
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.Symbol:
			if v != nil && !seen[v.Name] {
				seen[v.Name] = true
				out = append(out, v.Name)
			}
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// trigIotaParamElement builds e exactly as an element of Q(names) (no field extension, free of the
// variable, every free symbol one of names).
func trigIotaParamElement(e ast.Expr, variable string, names []string) (*RationalFunc, bool) {
	if e == nil || containsVariable(e, variable) {
		return nil, false
	}
	known := map[string]bool{}
	for _, n := range names {
		known[n] = true
	}
	for _, n := range collectFreeParams(e, variable) {
		if !known[n] {
			return nil, false
		}
	}
	bb := NewFieldBuilderWithParams(variable, names)
	rf, err := bb.BuildNormalized(e)
	if err != nil || rf == nil || bb.Field == nil || len(bb.Field.Extensions) > 0 {
		return nil, false
	}
	rf = rf.Simplify()
	if polyHasVariable(rf.Num, variable) || polyHasVariable(rf.Den, variable) {
		return nil, false
	}
	return rf, true
}

// trigIotaSplit writes p mod (S^2 - R) as even + odd*S with even, odd free of S.
func trigIotaSplit(p *PolyMV, rad trigIotaRadical) (*RationalFunc, *RationalFunc, bool) {
	coeffs, deg, ok := polyMVCoeffsByVar(p, rad.sym)
	if !ok {
		return nil, nil, false
	}
	one := NewRationalFuncFromInt(1)
	even, odd := NewRationalFuncFromInt(0), NewRationalFuncFromInt(0)
	power := one // R^(i/2) for the coefficient of S^i
	for i := 0; i <= deg; i++ {
		if i >= 2 && i%2 == 0 {
			power = power.Mul(rad.radicand).Simplify()
		}
		if coeffs[i] == nil || coeffs[i].IsZero() {
			continue
		}
		if polyHasVariable(coeffs[i], rad.sym) {
			return nil, nil, false
		}
		term := NewRationalFunc(coeffs[i], polyOne).Mul(power)
		if i%2 == 0 {
			even = even.Add(term)
		} else {
			odd = odd.Add(term)
		}
	}
	return even.Simplify(), odd.Simplify(), true
}

// trigIotaReduce reduces f modulo S^2 - R for every radical and rationalizes its denominator by the
// conjugate (header). ok=false when a conjugate norm d0^2 - d1^2 R vanishes.
func trigIotaReduce(f *RationalFunc, rads []trigIotaRadical) (*RationalFunc, bool) {
	cur := f.Simplify()
	for _, rad := range rads {
		n0, n1, ok := trigIotaSplit(cur.Num, rad)
		if !ok {
			return nil, false
		}
		d0, d1, ok := trigIotaSplit(cur.Den, rad)
		if !ok {
			return nil, false
		}
		norm := d0.Mul(d0).Sub(d1.Mul(d1).Mul(rad.radicand)).Simplify()
		if norm.IsZero() {
			return nil, false
		}
		s := NewRationalFunc(NewPolyMVTerm(rad.sym, 1), polyOne)
		even := n0.Mul(d0).Sub(n1.Mul(d1).Mul(rad.radicand))
		odd := n1.Mul(d0).Sub(n0.Mul(d1))
		cur = even.Add(odd.Mul(s)).Div(norm).Simplify()
	}
	return cur, true
}

// trigIotaFreeOf reports f free of every radical symbol.
func trigIotaFreeOf(f *RationalFunc, rads []trigIotaRadical) bool {
	for _, rad := range rads {
		if polyHasVariable(f.Num, rad.sym) || polyHasVariable(f.Den, rad.sym) {
			return false
		}
	}
	return true
}

// trigIotaRestore parses a RationalFunc and puts the radicals back exactly as written.
func trigIotaRestore(f *RationalFunc, rads []trigIotaRadical) (ast.Expr, bool) {
	e, err := parseStandaloneExpr(f.String())
	if err != nil || e == nil {
		return nil, false
	}
	return trigIotaRestoreExpr(e, rads), true
}

func trigIotaRestoreExpr(e ast.Expr, rads []trigIotaRadical) ast.Expr {
	for _, rad := range rads {
		e = substituteSymbolAST(e, rad.sym, cloneExprAST(rad.orig))
	}
	return e
}

// trigIotaSlopeOf decides the radical-slope premise of theta exactly (header); ok=false declines.
func trigIotaSlopeOf(theta ast.Expr, variable string, params []string, used ast.Expr) (*trigIotaSlope, bool) {
	thetaS, rads, ok := trigIotaCollectRadicals(theta, variable, params, used)
	if !ok {
		return nil, false
	}
	names := append([]string(nil), params...)
	for _, rad := range rads {
		names = append(names, rad.sym)
	}
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(thetaS)), variable)
	if err != nil {
		return nil, false
	}
	deriv, err := parseStandaloneExpr(dText)
	if err != nil || deriv == nil {
		return nil, false
	}
	betaRF, ok := trigIotaParamElementOfProduct(deriv, variable, names)
	if !ok || betaRF.IsZero() {
		return nil, false
	}
	reduced, ok := trigIotaReduce(betaRF, rads)
	if !ok {
		return nil, false
	}
	sq, ok := trigIotaReduce(reduced.Mul(reduced), rads)
	if !ok || !trigIotaFreeOf(sq, rads) {
		return nil, false
	}
	r, ok := rationalFuncExactSquareRoot(sq.Neg().Simplify())
	if !ok || r == nil || r.IsZero() {
		return nil, false
	}
	beta, ok := trigIotaRestore(betaRF, rads)
	if !ok {
		return nil, false
	}
	rExpr, err := parseStandaloneExpr(r.String())
	if err != nil || rExpr == nil {
		return nil, false
	}
	slope := &trigIotaSlope{beta: beta, r: rExpr}
	slope.alpha, slope.logU, slope.rho = trigIotaLogForm(thetaS, variable, names, rads, reduced, r)
	return slope, true
}

// trigIotaParamElementOfProduct builds deriv*variable exactly over Q(names): beta = theta'*x.
func trigIotaParamElementOfProduct(deriv ast.Expr, variable string, names []string) (*RationalFunc, bool) {
	bb := NewFieldBuilderWithParams(variable, names)
	rf, err := bb.BuildNormalized(ast.NewMul(deriv, ast.NewVariable(variable)))
	if err != nil || rf == nil || bb.Field == nil || len(bb.Field.Extensions) > 0 {
		return nil, false
	}
	rf = rf.Simplify()
	if polyHasVariable(rf.Num, variable) || polyHasVariable(rf.Den, variable) {
		return nil, false
	}
	return rf, true
}

// trigIotaLogForm writes theta = alpha + gamma*log(u) when log(u) is the only x-dependent part of theta
// and theta is affine in it (d theta/d log(u) = gamma free of log(u) and of x), and returns alpha (radicals
// as written), u and rho = iota*gamma = r*gamma/beta when that reduces to an element of Q(params). Then
// exp(iota*theta) = exp(iota*alpha)*exp(rho*log(u)) = exp(iota*alpha)*u^rho by the definition of the
// principal power (NIST Handbook 4.2.26). All nil when the form does not apply (then K is printed as
// exp(iota*theta)*x^(-r), which is always valid).
func trigIotaLogForm(thetaS ast.Expr, variable string, names []string, rads []trigIotaRadical, beta, r *RationalFunc) (ast.Expr, ast.Expr, ast.Expr) {
	var logs []*ast.CallExpr
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "log") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				for _, l := range logs {
					if sameExprKey(l, n) {
						return
					}
				}
				logs = append(logs, n)
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(thetaS)
	if len(logs) != 1 {
		return nil, nil, nil
	}
	logCall := logs[0]
	tName := freshVariableName("T", thetaS)
	var replace func(ast.Expr, ast.Expr) ast.Expr
	replace = func(e, by ast.Expr) ast.Expr {
		if call, ok := e.(*ast.CallExpr); ok && sameExprKey(call, logCall) {
			return cloneExprAST(by)
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: replace(n.Left, by), Right: replace(n.Right, by)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: replace(n.Expr, by)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = replace(a, by)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return cloneExprAST(e)
	}
	thetaT := replace(thetaS, &ast.Symbol{Name: tName})
	if containsVariable(thetaT, variable) {
		return nil, nil, nil
	}
	gText, err := DifferentiateString(strings.TrimSpace(formatExpr(thetaT)), tName)
	if err != nil {
		return nil, nil, nil
	}
	gamma, err := parseStandaloneExpr(gText)
	if err != nil || gamma == nil || containsVariable(gamma, tName) {
		return nil, nil, nil
	}
	gammaRF, ok := trigIotaParamElement(gamma, variable, names)
	if !ok {
		return nil, nil, nil
	}
	rhoRF, ok := trigIotaReduce(r.Mul(gammaRF).Div(beta), rads)
	if !ok || !trigIotaFreeOf(rhoRF, rads) {
		return nil, nil, nil
	}
	rho, err := parseStandaloneExpr(rhoRF.String())
	if err != nil || rho == nil {
		return nil, nil, nil
	}
	alpha := simplifyOutputAST(replace(thetaS, ast.NewNumberLiteral(new(big.Rat))), variable)
	if alpha == nil || containsVariable(alpha, variable) {
		return nil, nil, nil
	}
	return trigIotaRestoreExpr(alpha, rads), trigIotaRestoreExpr(cloneExprAST(logCall.Args[0]), rads), rho
}

// trigIotaExpr is iota = r/beta, the square root of -1 on the integrand's own branch: iota^2 = r^2/beta^2
// = r^2/(-r^2) = -1 as VALUES, so iota is +i or -i at each point, and never undefined since beta != 0.
func (s *trigIotaSlope) iotaExpr() ast.Expr {
	return ast.NewDiv(cloneExprAST(s.r), cloneExprAST(s.beta))
}

// kExpr is the printed K = exp(iota*theta)*x^(-r) with iota the symbol j (restored later): with the log
// form, exp(iota*alpha)*u^rho*x^(-r) (trigIotaLogForm); always valid as VALUES, every factor kept as
// written (Corless-Jeffrey, The Unwinding Number, Thm 1-5, pp.30-31: u^rho*x^(-r) is only locally
// constant, never cancelled).
func (s *trigIotaSlope) kExpr(theta ast.Expr, j, variable string) ast.Expr {
	xPow := ast.NewPower(ast.NewVariable(variable), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(s.r)})
	if s.alpha != nil {
		return ast.NewMul(ast.NewMul(
			ast.NewCall("exp", ast.NewMul(&ast.Symbol{Name: j}, cloneExprAST(s.alpha))),
			ast.NewPower(cloneExprAST(s.logU), cloneExprAST(s.rho))), xPow)
	}
	return ast.NewMul(ast.NewCall("exp", ast.NewMul(&ast.Symbol{Name: j}, cloneExprAST(theta))), xPow)
}
