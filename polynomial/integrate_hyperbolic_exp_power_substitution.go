package polynomial

// Exponentials and hyperbolic calls of DIFFERENT affine arguments, through s = exp(u) with symbolic powers of s
// (RUBI 6.7 e^(a+b*x)*sech(c+d*x)^k, F^(c*(a+b*x))*sinh(d+e*x)^n, sinh(a+b*x)*tanh(c+d*x), batch 25).
// Post-failure route, outermost request only; the integer-multiple case without other exponentials is the
// existing hyperbolicExpSubstitution.
//
// MATHEMATICS. Let u = alpha*x + beta be the argument of the tanh, coth, sech or csch calls (or of the sinh, cosh
// calls in a denominator or under a symbolic power), and s = exp(u), so ds = alpha*s dx. Every hyperbolic call of
// an integer multiple m*u is a rational function of s (NIST Handbook 4.28.1-4.28.7). Any other exponential
// exp(gamma*x + delta) (a call of exp, sinh, cosh of another argument, or F^(c*(a+b*x)) = exp(log(F)*...)) is
//     exp(gamma*x + delta) = K * s^r,   r = gamma/alpha,   K = exp(delta - r*beta),
// an identity of values (exp(gamma x + delta) = exp(r u + (delta - r beta))), with s^r written exp(r*u) = K'
// again after back substitution, so no branch of the power occurs. The image K*s^(r-1) R(s)/alpha is integrated by
// the full pipeline as a nested request, with each symbolic r a fresh parameter mu_k (binomial power products in
// 2F1, F1: integrate_binomial_hypergeometric.go), and in its answer every power s^p is replaced by exp(p*u) and
// each mu_k by r_k. Chain rule: d/dx G(s) = G'(s) alpha s, so the answer is an antiderivative wherever the nested
// answer is one for the image, and the result is accepted only by verifyHypergeometricAnswerByComplexAD against the
// ORIGINAL integrand. A decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

type hepAtom struct {
	kind      string // exp, sinh, cosh, tanh, coth, sech, csch, pow
	arg       ast.Expr
	denom     bool
	powerBase ast.Expr
}

type hepSub struct {
	variable, sVar string
	base, alpha    ast.Expr
	beta           ast.Expr
	mus            []string
	muExpr         []ast.Expr
	units          []hepUnit // integrate_hyperbolic_exp_power_units.go
}

var hepHyp = map[string]bool{"sinh": true, "cosh": true, "tanh": true, "coth": true, "sech": true, "csch": true}

func hepScan(e ast.Expr, variable string, denom bool, out *[]hepAtom) bool {
	if !containsVariable(e, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return false
	case *ast.UnaryExpr:
		return hepScan(n.Expr, variable, denom, out)
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		name := strings.ToLower(n.Callee.Name)
		if name == "exp" || hepHyp[name] {
			if !containsVariable(n.Args[0], variable) {
				return true
			}
			*out = append(*out, hepAtom{kind: name, arg: n.Args[0], denom: denom})
			return true
		}
		return false
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return hepScan(n.Left, variable, denom, out) && hepScan(n.Right, variable, denom, out)
		case ast.BinaryDiv:
			return hepScan(n.Left, variable, denom, out) && hepScan(n.Right, variable, true, out)
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				if containsVariable(n.Left, variable) {
					return false
				}
				*out = append(*out, hepAtom{kind: "pow", arg: n.Right, powerBase: n.Left})
				return true
			}
			d := denom
			if r, ok := ratOfExpr(n.Right); !ok || r.Sign() < 0 || !r.IsInt() {
				d = true
			}
			return hepScan(n.Left, variable, d, out)
		}
	}
	return false
}

// hepRatio returns arg/base as an integer when arg is exactly that multiple of base.
func hepMultiple(arg, base ast.Expr, variable string) (int64, bool) {
	q := strings.TrimSpace(formatExpr(ast.NewDiv(cloneExprAST(arg), cloneExprAST(base))))
	d, err := DifferentiateString(q, variable)
	if err != nil || !radicalStringIsZero(d) {
		return 0, false
	}
	m, ok := itsConstantRational(substituteSymbolAST(mustParseOrNil(q), variable, ast.NewNumberLiteral(big.NewRat(7, 3))))
	if !ok || m == nil || !m.IsInt() || !m.Num().IsInt64() || m.Sign() == 0 {
		return 0, false
	}
	k := m.Num().Int64()
	if k > hyperbolicExpMaxMultiple || k < -hyperbolicExpMaxMultiple {
		return 0, false
	}
	return k, true
}

func (h *hepSub) sPow(r ast.Expr) ast.Expr {
	return ast.NewPower(ast.NewVar(h.sVar), r)
}

// ratio returns the symbolic exponent r = gamma/alpha as an expression: an integer literal when it is one, else a fresh mu.
func (h *hepSub) ratio(gamma ast.Expr) ast.Expr {
	q := ast.NewDiv(cloneExprAST(gamma), cloneExprAST(h.alpha))
	if r, ok := itsConstantRational(q); ok && r.IsInt() {
		return ast.NewNumberLiteral(r)
	}
	key := strings.TrimSpace(formatExpr(q))
	for i, m := range h.muExpr {
		if strings.TrimSpace(formatExpr(m)) == key {
			return ast.NewVar(h.mus[i])
		}
	}
	name := fmt.Sprintf("hepmu%d", len(h.mus)+1)
	h.mus = append(h.mus, name)
	h.muExpr = append(h.muExpr, q)
	return ast.NewVar(name)
}

// exponential rewrites exp(arg) as K*s^r; the second result is its reciprocal.
func (h *hepSub) exponential(arg ast.Expr) (ast.Expr, ast.Expr, bool) {
	gamma, delta, ok := hepAffine(arg, h.variable)
	if !ok {
		return nil, nil, false
	}
	if delta == nil {
		delta = itsNum(0)
	}
	if k, okM := hepMultiple(arg, h.base, h.variable); okM {
		return h.sPow(itsNum(k)), h.sPow(itsNum(-k)), true
	}
	r := h.ratio(gamma)
	shift := delta
	if h.beta != nil {
		shift = ast.NewSub(cloneExprAST(delta), ast.NewMul(cloneExprAST(r), cloneExprAST(h.beta)))
	}
	k := ast.NewCall("exp", shift)
	kinv := ast.NewCall("exp", ast.NewMul(itsNum(-1), cloneExprAST(shift)))
	return ast.NewMul(k, h.sPow(cloneExprAST(r))), ast.NewMul(kinv, h.sPow(ast.NewMul(itsNum(-1), cloneExprAST(r)))), true
}

func (h *hepSub) rewrite(e ast.Expr) (ast.Expr, bool) {
	if !containsVariable(e, h.variable) {
		return cloneExprAST(e), true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		in, ok := h.rewrite(n.Expr)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: in}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Right, h.variable) {
			// F^(expo) = exp(log(F)*expo).
			arg := ast.NewMul(ast.NewCall("log", cloneExprAST(n.Left)), cloneExprAST(n.Right))
			p, _, ok := h.exponential(arg)
			return p, ok
		}
		l, ok1 := h.rewrite(n.Left)
		r, ok2 := h.rewrite(n.Right)
		if !ok1 || !ok2 {
			return nil, false
		}
		if n.Op == ast.BinaryPow {
			return h.unitPower(n, l), true
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.CallExpr:
		name := strings.ToLower(n.Callee.Name)
		two := itsNum(2)
		if k, okM := hepMultiple(n.Args[0], h.base, h.variable); okM && name != "exp" {
			// Integer multiple of u: sinh = (s^2k - 1)/(2 s^k), ... with the numerator and denominator binomials in s^(2k),
			// the shape the binomial power product route reads.
			p2, pk := h.sPow(itsNum(2*k)), h.sPow(itsNum(k))
			one := itsNum(1)
			switch name {
			case "sinh":
				return ast.NewDiv(ast.NewSub(p2, one), ast.NewMul(two, pk)), true
			case "cosh":
				return ast.NewDiv(ast.NewAdd(p2, one), ast.NewMul(two, pk)), true
			case "tanh":
				return ast.NewDiv(ast.NewSub(p2, one), ast.NewAdd(cloneExprAST(p2), cloneExprAST(one))), true
			case "coth":
				return ast.NewDiv(ast.NewAdd(p2, one), ast.NewSub(cloneExprAST(p2), cloneExprAST(one))), true
			case "sech":
				return ast.NewDiv(ast.NewMul(two, pk), ast.NewAdd(p2, one)), true
			case "csch":
				return ast.NewDiv(ast.NewMul(two, pk), ast.NewSub(p2, one)), true
			}
		}
		p, q, ok := h.exponential(n.Args[0])
		if !ok {
			return nil, false
		}
		switch name {
		case "exp":
			return p, true
		case "sinh":
			return ast.NewDiv(ast.NewSub(p, q), two), true
		case "cosh":
			return ast.NewDiv(ast.NewAdd(p, q), two), true
		case "tanh":
			return ast.NewDiv(ast.NewSub(p, q), ast.NewAdd(cloneExprAST(p), cloneExprAST(q))), true
		case "coth":
			return ast.NewDiv(ast.NewAdd(p, q), ast.NewSub(cloneExprAST(p), cloneExprAST(q))), true
		case "sech":
			return ast.NewDiv(two, ast.NewAdd(p, q)), true
		case "csch":
			return ast.NewDiv(two, ast.NewSub(p, q)), true
		}
	}
	return nil, false
}

// hepBack replaces s^p by exp(p*u), s by exp(u) and log(s) by u in the nested answer.
func (h *hepSub) back(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == h.sVar {
			return ast.NewCall("exp", cloneExprAST(h.base))
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: h.back(n.Expr)}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if s, ok := n.Left.(*ast.Symbol); ok && s.Name == h.sVar {
				return ast.NewCall("exp", ast.NewMul(h.back(n.Right), cloneExprAST(h.base)))
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: h.back(n.Left), Right: h.back(n.Right)}
	case *ast.CallExpr:
		if len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "log") {
			if s, ok := n.Args[0].(*ast.Symbol); ok && s.Name == h.sVar {
				return cloneExprAST(h.base)
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = h.back(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

func hyperbolicExpPowerSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return hyperbolicExpPowerSubstitution(expr, variable, failed, opts, user, hepOtherExponentials)
}

// hyperbolicPowerSubstitutionFallbackOutcome is the same substitution for what the route above leaves alone: non-integer
// powers of hyperbolic expressions whose split has a unit, with no other exponential beside them. It runs next to the
// circular rotation, after every route that finds an elementary answer or a shorter form. With halfInteger false it takes
// the integrands without a half-integer power, before the rotation: one 2F1 for sech(u)^p or (b*sinh(u))^(1/3), where the
// rotation has Appell's F1. With halfInteger true it takes the others, after the rotation, which writes sqrt(b*sinh(u)) in
// Legendre's elliptic integrals. Until the units were carried (Ferratica-2j83o) most of these 2F1 answers were
// not certified.
func hyperbolicPowerSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, halfInteger bool) (*IntegrationOutcome, bool) {
	if halfInteger {
		return hyperbolicExpPowerSubstitution(expr, variable, failed, opts, user, hepHalfIntegerPowers)
	}
	return hyperbolicExpPowerSubstitution(expr, variable, failed, opts, user, hepOtherPowers)
}

func hyperbolicExpPowerSubstitution(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, want hepFamily) (*IntegrationOutcome, bool) {
	// Not inside a derivative-divides image: that pre-existing route then answered requests (tanh(a+b*log(x))^p, whose
	// image is exp(u/b)*tanh(u)^p) that its image used to decline, ahead of the routes that own them
	// (the Appell F1 hyperbolic-log route, tanh_log_power_appell_b16_test.go; route_reentry_guard.go).
	if routeFramesOnStack(derivativeDividesFallbackFuncName) > 0 {
		return nil, false
	}
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	if !strings.ContainsAny(expr, "hcst") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var atoms []hepAtom
	if !hepScan(parsed, variable, false, &atoms) || len(atoms) == 0 {
		return nil, false
	}
	// The base: the first tanh/coth/sech/csch argument, else a sinh/cosh argument in a denominator or power.
	var base ast.Expr
	for _, pass := range []int{0, 1} {
		for _, a := range atoms {
			if base != nil {
				break
			}
			if (pass == 0 && (a.kind == "tanh" || a.kind == "coth" || a.kind == "sech" || a.kind == "csch")) ||
				(pass == 1 && (a.kind == "sinh" || a.kind == "cosh") && a.denom) {
				base = a.arg
			}
		}
	}
	if base == nil {
		return nil, false
	}
	alpha, beta, ok := hepAffine(base, variable)
	if !ok {
		return nil, false
	}
	sVar := freshVariableName("s", parsed)
	h := &hepSub{variable: variable, sVar: sVar, base: cloneExprAST(base), alpha: alpha, beta: beta}
	for _, a := range atoms {
		if a.kind == "tanh" || a.kind == "coth" || a.kind == "sech" || a.kind == "csch" || ((a.kind == "sinh" || a.kind == "cosh") && a.denom) {
			if _, okM := hepMultiple(a.arg, base, variable); !okM {
				return nil, false
			}
		}
	}
	img, okR := h.rewrite(parsed)
	if !okR || containsVariable(img, variable) || h.family() != want {
		return nil, false
	}
	img = ast.NewDiv(img, ast.NewMul(cloneExprAST(alpha), ast.NewVar(sVar)))
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	params = append(params, h.mus...)
	for _, u := range h.units {
		params = append(params, u.name)
	}
	ans, okI := hepIntegrateImage(img, sVar, params)
	if !okI {
		return nil, false
	}
	back := h.writePowers(h.back(h.withUnits(ans)))
	for i, m := range h.mus {
		back = substituteSymbolAST(back, m, h.muExpr[i])
	}
	answer := strings.TrimSpace(formatExpr(back))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "hyp-exp-power not certified: %s (%s)\n", answer, ver.Details)
		}
		return nil, false
	}
	reason := "s = exp(u) with symbolic powers s^r for the other exponentials (NIST Handbook 4.28.1-4.28.7), the image integrated by the full pipeline with " +
		"each r a parameter and s^p written back as exp(p*u); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "hyperbolic-exp-power-substitution", "Exponential Power Substitution", reason), true
}

// hepAffine is u = alpha*x + beta with the neutral elements cleaned (beta nil when zero).
func hepAffine(u ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	alpha, beta, ok := symbolicAffine(u, variable)
	if !ok || alpha == nil || alpha.IsZero() {
		// c*(a + b*x): a product of a constant with an affine form.
		a2, b2, ok2 := invTrigAffine(u, variable)
		if !ok2 {
			return nil, nil, false
		}
		return a2, b2, true
	}
	if beta == nil || beta.IsZero() {
		beta = nil
	}
	return alpha, beta, true
}

// hepExpand distributes sums over products: the additive terms of e (a sum in a denominator or under a power stays whole).
func hepExpand(e ast.Expr) []ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return append(hepExpand(n.Left), hepExpand(n.Right)...)
		case ast.BinarySub:
			out := hepExpand(n.Left)
			for _, t := range hepExpand(n.Right) {
				out = append(out, ast.NewMul(itsNum(-1), t))
			}
			return out
		case ast.BinaryMul:
			var out []ast.Expr
			for _, l := range hepExpand(n.Left) {
				for _, r := range hepExpand(n.Right) {
					out = append(out, ast.NewMul(cloneExprAST(l), cloneExprAST(r)))
				}
			}
			return out
		case ast.BinaryDiv:
			var out []ast.Expr
			for _, l := range hepExpand(n.Left) {
				out = append(out, ast.NewDiv(l, cloneExprAST(n.Right)))
			}
			return out
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			var out []ast.Expr
			for _, t := range hepExpand(n.Expr) {
				out = append(out, ast.NewMul(itsNum(-1), t))
			}
			return out
		}
	}
	return []ast.Expr{e}
}

// hepIntegrateImage integrates the image term by term: the binomial power product engine first (the route's own
// engine, which the pipeline runs on the outermost request only), the full pipeline as a nested request otherwise.
func hepIntegrateImage(img ast.Expr, sVar string, params []string) (ast.Expr, bool) {
	var total ast.Expr
	for _, term := range hepExpand(img) {
		term = hepNormalize(term, sVar)
		text, ok := bppfRun(term, sVar)
		if !ok {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "hyp-exp-power: bppf declined term %s\n", formatExpr(term))
			}
			inner, err := integrateInnerOutcome(strings.TrimSpace(formatExpr(term)), sVar, params)
			if err != nil || inner == nil {
				return nil, false
			}
			text = strings.TrimSpace(inner.Formatted)
			if text == "" || isNonElementaryOutputString(text) || strings.Contains(strings.ToLower(text), "non-elementary") {
				return nil, false
			}
		}
		parsed := mustParseOrNil(text)
		if parsed == nil {
			return nil, false
		}
		if total == nil {
			total = parsed
		} else {
			total = ast.NewAdd(total, parsed)
		}
	}
	return total, total != nil
}

type hepFactor struct {
	base ast.Expr
	exp  *big.Rat
}

// hepNormalize writes a product as coefficient * s^E * prod(sum factor)^p, merging repeated factors and powers of
// powers: (((s^2+1)/(2 s))^2 * (2 s/(s^2-1))^2 becomes (s^2+1)^2 (s^2-1)^(-2)). Value-exact for integer exponents of
// the quotient factors (the exponents are rational only on x-free or s-power factors).
func hepNormalize(e ast.Expr, sVar string) ast.Expr {
	var coef, sExp []ast.Expr
	facs := map[string]*hepFactor{}
	var order []string
	var collect func(n ast.Expr, mult *big.Rat) bool
	one := big.NewRat(1, 1)
	pw := func(b ast.Expr, m *big.Rat) ast.Expr {
		if m.Cmp(one) == 0 {
			return cloneExprAST(b)
		}
		return ast.NewPower(cloneExprAST(b), ast.NewNumberLiteral(new(big.Rat).Set(m)))
	}
	collect = func(n ast.Expr, mult *big.Rat) bool {
		if !containsVariable(n, sVar) {
			coef = append(coef, pw(n, mult))
			return true
		}
		switch v := n.(type) {
		case *ast.Symbol:
			sExp = append(sExp, ast.NewNumberLiteral(new(big.Rat).Set(mult)))
			return true
		case *ast.UnaryExpr:
			if v.Op == ast.UnaryMinus && mult.IsInt() {
				if mult.Num().Bit(0) == 1 {
					coef = append(coef, itsNum(-1))
				}
				return collect(v.Expr, mult)
			}
		case *ast.BinaryExpr:
			switch v.Op {
			case ast.BinaryMul:
				return collect(v.Left, mult) && collect(v.Right, mult)
			case ast.BinaryDiv:
				return collect(v.Left, mult) && collect(v.Right, new(big.Rat).Neg(mult))
			case ast.BinaryPow:
				if r, ok := ratOfExpr(v.Right); ok {
					if !r.IsInt() && !mult.IsInt() {
						break
					}
					return collect(v.Left, new(big.Rat).Mul(mult, r))
				}
				if bb, ok := v.Left.(*ast.BinaryExpr); ok && (bb.Op == ast.BinaryMul || bb.Op == ast.BinaryDiv) && !containsVariable(v.Right, sVar) {
					// (a/b)^nu = a^nu/b^nu and (a b)^nu = a^nu b^nu: exact up to a locally constant unit, which the image of a power of
					// the integrand carries (hepSub.unitPower).
					l := ast.NewPower(cloneExprAST(bb.Left), cloneExprAST(v.Right))
					r := ast.NewPower(cloneExprAST(bb.Right), cloneExprAST(v.Right))
					if bb.Op == ast.BinaryMul {
						return collect(ast.NewMul(l, r), mult)
					}
					return collect(ast.NewDiv(l, r), mult)
				}
				if bp, ok := v.Left.(*ast.BinaryExpr); ok && bp.Op == ast.BinaryPow && !containsVariable(v.Right, sVar) {
					// (s^r)^nu = s^(r nu) for a rational r (up to a unit, as above).
					if sy, okS := bp.Left.(*ast.Symbol); okS && sy.Name == sVar {
						if r, okR := ratOfExpr(bp.Right); okR {
							sExp = append(sExp, ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Mul(mult, r)), cloneExprAST(v.Right)))
							return true
						}
					}
				}
				if s, ok := v.Left.(*ast.Symbol); ok && s.Name == sVar && !containsVariable(v.Right, sVar) {
					sExp = append(sExp, ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(mult)), cloneExprAST(v.Right)))
					return true
				}
			}
		}
		if sq, okSq := hepPerfectSquare(n, sVar); okSq {
			// Z = alpha s^k0 (s^m + delta)^2: the perfect square of a Laurent trinomial (f + f cosh(u) = f (s+1)^2/(2 s)).
			coef = append(coef, pw(sq.alpha, mult))
			sExp = append(sExp, ast.NewNumberLiteral(new(big.Rat).Mul(big.NewRat(int64(sq.k0), 1), mult)))
			dbl := new(big.Rat).Mul(mult, big.NewRat(2, 1))
			key := sfbpKey(sq.binomial)
			if f, ok := facs[key]; ok {
				f.exp.Add(f.exp, dbl)
			} else {
				facs[key] = &hepFactor{base: sq.binomial, exp: dbl}
				order = append(order, key)
			}
			return true
		}
		key := sfbpKey(n)
		if f, ok := facs[key]; ok {
			f.exp.Add(f.exp, mult)
		} else {
			facs[key] = &hepFactor{base: n, exp: new(big.Rat).Set(mult)}
			order = append(order, key)
		}
		return true
	}
	if !collect(e, one) {
		return e
	}
	var out ast.Expr = itsNum(1)
	for _, c := range coef {
		out = ast.NewMul(out, c)
	}
	if len(sExp) > 0 {
		var total ast.Expr
		for _, t := range sExp {
			if total == nil {
				total = t
			} else {
				total = ast.NewAdd(total, t)
			}
		}
		out = ast.NewMul(out, ast.NewPower(ast.NewVar(sVar), total))
	}
	for _, k := range order {
		f := facs[k]
		if f.exp.Sign() != 0 {
			if bp, ok := f.base.(*ast.BinaryExpr); ok && bp.Op == ast.BinaryPow && !containsVariable(bp.Right, sVar) {
				if _, rat := ratOfExpr(bp.Right); !rat {
					// (B^nu)^m = B^(m nu).
					out = ast.NewMul(out, ast.NewPower(cloneExprAST(bp.Left), ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(f.exp)), cloneExprAST(bp.Right))))
					continue
				}
			}
			out = ast.NewMul(out, pw(f.base, f.exp))
		}
	}
	return out
}

type hepSquare struct {
	alpha, binomial ast.Expr
	k0              int
}

// hepLaurent reads a sum of c*s^k terms (k an integer) into k -> coefficient.
func hepLaurent(z ast.Expr, sVar string) (map[int]ast.Expr, bool) {
	out := map[int]ast.Expr{}
	for _, t := range hepExpand(z) {
		var nums, dens []ast.Expr
		spsTopFactors(t, false, &nums, &dens)
		k := 0
		var coef ast.Expr = itsNum(1)
		for i, list := range [][]ast.Expr{nums, dens} {
			for _, f := range list {
				if !containsVariable(f, sVar) {
					if i == 0 {
						coef = ast.NewMul(coef, cloneExprAST(f))
					} else {
						coef = ast.NewDiv(coef, cloneExprAST(f))
					}
					continue
				}
				e := 1
				base := f
				if pw, ok := f.(*ast.BinaryExpr); ok && pw.Op == ast.BinaryPow {
					r, okR := ratOfExpr(pw.Right)
					if !okR || !r.IsInt() || !r.Num().IsInt64() {
						return nil, false
					}
					e, base = int(r.Num().Int64()), pw.Left
				}
				if sy, ok := base.(*ast.Symbol); !ok || sy.Name != sVar {
					return nil, false
				}
				if i == 1 {
					e = -e
				}
				k += e
			}
		}
		if prev, ok := out[k]; ok {
			out[k] = ast.NewAdd(prev, coef)
		} else {
			out[k] = coef
		}
	}
	return out, true
}

// hepPerfectSquare recognises z = alpha s^k0 (s^m + delta)^2 for a Laurent trinomial with vanishing discriminant.
func hepPerfectSquare(z ast.Expr, sVar string) (hepSquare, bool) {
	switch z.(type) {
	case *ast.BinaryExpr:
	default:
		return hepSquare{}, false
	}
	terms, ok := hepLaurent(z, sVar)
	if !ok || len(terms) < 2 || len(terms) > 3 {
		return hepSquare{}, false
	}
	lo, hi := 1<<30, -(1 << 30)
	for k := range terms {
		if k < lo {
			lo = k
		}
		if k > hi {
			hi = k
		}
	}
	span := hi - lo
	if span <= 0 || span%2 != 0 {
		return hepSquare{}, false
	}
	m := span / 2
	for k := range terms {
		if (k-lo)%m != 0 {
			return hepSquare{}, false
		}
	}
	zero := ast.Expr(itsNum(0))
	gamma, beta, alpha := terms[lo], terms[lo+m], terms[hi]
	if beta == nil {
		beta = zero
	}
	disc := ast.NewSub(ast.NewPower(cloneExprAST(beta), itsNum(2)), ast.NewMul(itsNum(4), ast.NewMul(cloneExprAST(alpha), cloneExprAST(gamma))))
	if !hepVanishesAtSamples(disc) {
		return hepSquare{}, false
	}
	delta := ast.NewDiv(cloneExprAST(beta), ast.NewMul(itsNum(2), cloneExprAST(alpha)))
	bin := ast.NewAdd(ast.NewPower(ast.NewVar(sVar), itsNum(int64(m))), delta)
	return hepSquare{alpha: cloneExprAST(alpha), binomial: bin, k0: lo}, true
}

// hepVanishesAtSamples reports whether the parameter expression is zero at three exact rational samples of its symbols (an
// identity test of the discriminant; the final answer is certified against the original integrand regardless).
func hepVanishesAtSamples(e ast.Expr) bool {
	// The imaginary unit is no parameter: normalize with i^2 = -1 first, which decides f^2 + (i*f)^2 = 0 exactly
	// (the discriminant of f + i*f*sinh(u) = f*(s + i)^2/(2*s); RUBI 6.7 lines 894-895, batch 25).
	if astMentionsImaginaryUnit(e) {
		reduced := sfbpCanonicalOrder(reduceImaginaryUnitPowers(sfbpCanonicalOrder(e)))
		if sfbpIsZero(reduced) {
			return true
		}
		if astMentionsImaginaryUnit(reduced) {
			return false
		}
		e = reduced
	}
	names := extractSymbolicParams(e, "")
	for _, base := range []int64{2, 7, 13} {
		sample := cloneExprAST(e)
		for i, n := range names {
			sample = substituteSymbolAST(sample, n, ast.NewNumberLiteral(big.NewRat(base+int64(i)*3, 1+int64(i)%2+base%3)))
		}
		r, ok := evalNumericRationalConstant(sample)
		if !ok || r.Sign() != 0 {
			return false
		}
	}
	return true
}
