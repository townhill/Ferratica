package polynomial

// Inverse-trig substitution (Ferratica-egnyy, RUBI batch 15: sections 5.1-5.6).
//
//	x^4*arcsin(a*x)^3,   x^2/(a+b*arcsin(c*x))^2,   x^3*sqrt(arcsin(a*x)),
//	(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))/x^2,   x^2*arctan(a*x)^2/(1+a^2*x^2),   x^3*(a+b*arcsec(c*x))
//
// were declined: the exact core builds arcsin(u) as a logarithm over an algebraic extension and its
// primitive case stops at the limited integration problem over that extension, and the routes keyed
// on one inverse-trig call (integrate_inverse_trig_times_rational.go, the reverse power rule) read
// first powers only.
//
// THEOREM (change of variables through the inverse function). Let theta = F(u) be one of the inverse
// circular functions arcsin, arccos, arctan, arccot, arcsec, arccsc on its principal branch, with
// u = alpha*x + beta affine in x (alpha != 0 and beta free of x). On the principal range u = U(theta)
// for U = sin, cos, tan, cot, sec, csc respectively, so x = X(theta) = (U(theta) - beta)/alpha, and the
// radical r = sqrt(rho(u)) of F' (NIST Handbook 4.24.7-4.24.12) has the value R(theta):
//
//	F        U        rho(u)        R(theta)        sin(theta)      cos(theta)
//	arcsin   sin      1 - u^2       cos(theta)      u               r
//	arccos   cos      1 - u^2       sin(theta)      r               u
//	arctan   tan      1 + u^2       1/cos(theta)    u/r             1/r
//	arccot   cot      1 + 1/u^2     1/cos(theta)    1/(u*r)         1/r
//	arcsec   sec      1 - 1/u^2     sin(theta)      r               1/u
//	arccsc   csc      1 - 1/u^2     cos(theta)      1/u             r
//
// (NIST Handbook Table 4.16.3, read off the page image: the interrelations with principal square
// roots on the first quadrant. On the whole principal range the sign of R(theta) is that of the
// table's first-quadrant entry: cos >= 0 on [-pi/2, pi/2] and sin >= 0 on [0, pi]; for arccot,
// arcsec and arccsc the forms with 1/u^2 are the ones that keep that sign for u < 0. Both sides
// are analytic on the cut plane and agree on the real interval, so they agree as functions.)
// If every occurrence of x in f is through F(u), through x itself, or through a radical B^(n/2) with
// B = k*rho(u) (or B = k*u^2*rho(u) for the reciprocal families), then with
// kappa = sqrt(B)/sqrt(rho(u)) (resp. sqrt(B)/(u*sqrt(rho(u)))), kappa^2 = k is constant, so kappa
// is LOCALLY CONSTANT (the unwinding factor of Corless-Jeffrey 1996, Thm 5 p.31), and
//
//	f(x) = h(theta(x)) * theta'(x),   h(theta) = f|_{F(u)=theta, x=X(theta), B^(n/2)=kappa^n R^n (U^n R^n)} * X'(theta).
//
// So int f dx = H(F(u)) for any antiderivative H of h (chain rule; Bronstein, Symbolic Integration I,
// Lemma 3.2.2), kappa treated as a constant. H is computed by the full pipeline after the trig part of
// h is linearized (integrate_trig_product_linearization.go), and sin(k*theta + phi), cos(k*theta + phi)
// for an integer k are written back in u and r by de Moivre (NIST Handbook 4.14.1-4.14.2, 4.21.2-4.21.3)
// from the sin(theta), cos(theta) columns above. The answer is accepted only when it passes the
// both-sign complex Match or the complex-AD certificate against the ORIGINAL integrand.
//
// A POST-FAILURE fallback of integrateExprPipeline: no answer that ships today changes route, and
// anything outside the shape is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// invTrigFamily describes theta = F(u) for one inverse circular function on its principal branch.
type invTrigFamily struct {
	canon      string
	hyperbolic bool                      // sinh and cosh in place of sin and cos in every field below
	forward    func(t ast.Expr) ast.Expr // u = U(theta)
	dforward   func(t ast.Expr) ast.Expr // dU/dtheta
	rho        func(u ast.Expr) ast.Expr // radicand of r: r^2 = rho(u)
	root       func(u ast.Expr) ast.Expr // r itself when it is not sqrt(rho(u))
	rTheta     func(t ast.Expr) ast.Expr // value of r at u = U(theta)
	recip      bool                      // radicands k*u^2*rho(u) also map, to u*r
	s0         func(u ast.Expr) ast.Expr // sin(theta) = s0(u) * r^sPow
	sPow       int
	c0         func(u ast.Expr) ast.Expr // cos(theta) = c0(u) * r^cPow
	cPow       int
}

// rootOf is r as a function of u.
func (f *invTrigFamily) rootOf(u ast.Expr) ast.Expr {
	if f.root != nil {
		return f.root(u)
	}
	return ast.NewCall("sqrt", f.rho(u))
}

// invTrigFamilyNamed is the circular or hyperbolic family with the given key, or nil.
func invTrigFamilyNamed(key string) *invTrigFamily {
	if f, ok := invTrigFamilies[key]; ok {
		return f
	}
	return invHyperbolicFamilies[key]
}

func itsNum(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
func itsSin(t ast.Expr) ast.Expr {
	return ast.NewCall("sin", cloneExprAST(t))
}
func itsCos(t ast.Expr) ast.Expr {
	return ast.NewCall("cos", cloneExprAST(t))
}
func itsSq(e ast.Expr) ast.Expr    { return ast.NewPower(cloneExprAST(e), itsNum(2)) }
func itsRecip(e ast.Expr) ast.Expr { return ast.NewDiv(itsNum(1), cloneExprAST(e)) }
func itsOne(ast.Expr) ast.Expr     { return itsNum(1) }
func itsID(u ast.Expr) ast.Expr    { return cloneExprAST(u) }

var invTrigFamilies = map[string]*invTrigFamily{
	"arcsin": {
		canon:    "arcsin",
		forward:  itsSin,
		dforward: itsCos,
		rho:      func(u ast.Expr) ast.Expr { return ast.NewSub(itsNum(1), itsSq(u)) },
		rTheta:   itsCos,
		s0:       itsID, sPow: 0,
		c0: itsOne, cPow: 1,
	},
	"arccos": {
		canon:    "arccos",
		forward:  itsCos,
		dforward: func(t ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: itsSin(t)} },
		rho:      func(u ast.Expr) ast.Expr { return ast.NewSub(itsNum(1), itsSq(u)) },
		rTheta:   itsSin,
		s0:       itsOne, sPow: 1,
		c0: itsID, cPow: 0,
	},
	"arctan": {
		canon:    "arctan",
		forward:  func(t ast.Expr) ast.Expr { return ast.NewDiv(itsSin(t), itsCos(t)) },
		dforward: func(t ast.Expr) ast.Expr { return itsRecip(ast.NewPower(itsCos(t), itsNum(2))) },
		rho:      func(u ast.Expr) ast.Expr { return ast.NewAdd(itsNum(1), itsSq(u)) },
		rTheta:   func(t ast.Expr) ast.Expr { return itsRecip(itsCos(t)) },
		s0:       itsID, sPow: -1,
		c0: itsOne, cPow: -1,
	},
	"arccot": {
		canon:   "arccot",
		forward: func(t ast.Expr) ast.Expr { return ast.NewDiv(itsCos(t), itsSin(t)) },
		dforward: func(t ast.Expr) ast.Expr {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: itsRecip(ast.NewPower(itsSin(t), itsNum(2)))}
		},
		rho:    func(u ast.Expr) ast.Expr { return ast.NewAdd(itsNum(1), itsRecip(itsSq(u))) },
		rTheta: func(t ast.Expr) ast.Expr { return itsRecip(itsCos(t)) },
		recip:  true,
		s0:     itsRecip, sPow: -1,
		c0: itsOne, cPow: -1,
	},
	"arcsec": {
		canon:    "arcsec",
		forward:  func(t ast.Expr) ast.Expr { return itsRecip(itsCos(t)) },
		dforward: func(t ast.Expr) ast.Expr { return ast.NewDiv(itsSin(t), ast.NewPower(itsCos(t), itsNum(2))) },
		rho:      func(u ast.Expr) ast.Expr { return ast.NewSub(itsNum(1), itsRecip(itsSq(u))) },
		rTheta:   itsSin,
		recip:    true,
		s0:       itsOne, sPow: 1,
		c0: itsRecip, cPow: 0,
	},
	"arccsc": {
		canon:   "arccsc",
		forward: func(t ast.Expr) ast.Expr { return itsRecip(itsSin(t)) },
		dforward: func(t ast.Expr) ast.Expr {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(itsCos(t), ast.NewPower(itsSin(t), itsNum(2)))}
		},
		rho:    func(u ast.Expr) ast.Expr { return ast.NewSub(itsNum(1), itsRecip(itsSq(u))) },
		rTheta: itsCos,
		recip:  true,
		s0:     itsRecip, sPow: 0,
		c0: itsOne, cPow: 1,
	},
}

// invTrigCanonicalName maps a callee spelling to its family key, circular or hyperbolic.
func invTrigCanonicalName(name string) string {
	if c := invCircularCanonicalName(name); c != "" {
		return c
	}
	return invHyperbolicCanonicalName(name)
}

// invCircularCanonicalName maps a callee spelling to its circular family key, or "".
func invCircularCanonicalName(name string) string {
	switch strings.ToLower(name) {
	case "arcsin", "asin":
		return "arcsin"
	case "arccos", "acos":
		return "arccos"
	case "arctan", "atan":
		return "arctan"
	case "arccot", "acot":
		return "arccot"
	case "arcsec", "asec":
		return "arcsec"
	case "arccsc", "acsc":
		return "arccsc"
	}
	return ""
}

// invTrigSubstitution is a recognized substitution theta = F(u), u = alpha*x + beta.
type invTrigSubstitution struct {
	// keepFactors skips the w-normalization of the image, which multiplies the factors of the integrand out:
	// the split -e*(R - x)*(R + x) of inverseTrigSubstitutionSplitQuadratic must reach the polylogarithm
	// engine as two factors, each a quadratic in exp(t).
	keepFactors bool
	family      *invTrigFamily
	callFam     string   // the family of the integrand's call (differs from family.canon for 1/u)
	callArg     string   // the text of the call's argument
	call        ast.Expr // the integrand's own spelling of F(u)
	u           ast.Expr
	alpha       ast.Expr
	beta        ast.Expr // nil when zero
	theta       string
	kappas      []string          // locally constant unit symbols, in order
	kappaFor    map[string]string // radicand text -> kappa symbol
	kappaVal    map[string]ast.Expr
	variable    string
	wVar        string   // formal stand-in for u in the radicand tests
	rawImg      ast.Expr // the image before normalizeW's expansion (integrate_inverse_trig_polylog_b24.go)
}

const invTrigSubstMaxRadicals = 4

// invTrigFindCall returns the single inverse circular call F(u) of the integrand (all occurrences the
// same function of the same argument), or ok=false.
func invTrigFindCall(e ast.Expr, variable string) (string, *ast.CallExpr, bool) {
	var fam string
	var first *ast.CallExpr
	var argKey string
	ok := true
	var walk func(x ast.Expr)
	walk = func(x ast.Expr) {
		if !ok || x == nil {
			return
		}
		switch n := x.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				if c := invTrigCanonicalName(n.Callee.Name); c != "" {
					key := strings.TrimSpace(formatExpr(n.Args[0]))
					if first == nil {
						fam, first, argKey = c, n, key
					} else if c != fam || key != argKey {
						ok = false
					}
					return
				}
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
	walk(e)
	if !ok || first == nil {
		return "", nil, false
	}
	return fam, first, true
}

// invTrigReciprocalFamily is the family G with F(u) = G(1/u) on the principal branches (the
// definitions arccsc z = arcsin(1/z), arcsec z = arccos(1/z), arccot z = arctan(1/z), NIST Handbook
// 4.23.7-4.23.9, and their inverses).
var invTrigReciprocalFamily = map[string]string{
	"arcsin": "arccsc", "arccos": "arcsec", "arctan": "arccot",
	"arccsc": "arcsin", "arcsec": "arccos", "arccot": "arctan",
	"arctanh": "arccoth", "arccoth": "arctanh",
	"arcsinh": "arccsch", "arccsch": "arcsinh",
	"arccosh": "arcsech", "arcsech": "arccosh",
}

// invTrigAffine returns alpha, beta (nil when zero) with u = alpha*x + beta, or ok=false.
func invTrigAffine(u ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(u)), variable)
	if err != nil {
		return nil, nil, false
	}
	alpha, err := parseStandaloneExpr(dText)
	if err != nil || alpha == nil || containsVariable(alpha, variable) || radicalStringIsZero(strings.TrimSpace(formatExpr(alpha))) {
		return nil, nil, false
	}
	beta := substituteSymbolAST(cloneExprAST(u), variable, itsNum(0))
	if radicalStringIsZero(strings.TrimSpace(formatExpr(beta))) {
		beta = nil
	}
	// u - alpha*x - beta must vanish: u is affine.
	check := ast.Expr(ast.NewSub(cloneExprAST(u), ast.NewMul(cloneExprAST(alpha), ast.NewVar(variable))))
	if beta != nil {
		check = ast.NewSub(check, cloneExprAST(beta))
	}
	if !radicalStringIsZero(strings.TrimSpace(formatExpr(check))) {
		return nil, nil, false
	}
	return alpha, beta, true
}

// newInvTrigSubstitution recognizes F(u) with u (or 1/u, through the reciprocal family) affine in x.
func newInvTrigSubstitution(parsed ast.Expr, variable string) (*invTrigSubstitution, bool) {
	fam, call, ok := invTrigFindCall(parsed, variable)
	if !ok {
		return nil, false
	}
	u := call.Args[0]
	callFam := fam
	alpha, beta, ok := invTrigAffine(u, variable)
	if !ok {
		// arcsin(c/(a+b*x)) = arccsc((a+b*x)/c): the reciprocal family of the affine 1/u.
		v := ast.Expr(ast.NewDiv(itsNum(1), cloneExprAST(u)))
		if num, isDiv := u.(*ast.BinaryExpr); isDiv && num.Op == ast.BinaryDiv {
			v = ast.NewDiv(cloneExprAST(num.Right), cloneExprAST(num.Left))
		}
		alpha, beta, ok = invTrigAffine(v, variable)
		if !ok {
			return nil, false
		}
		fam, u = invTrigReciprocalFamily[fam], v
	}
	family := invTrigFamilyNamed(fam)
	if family == nil {
		return nil, false
	}
	return &invTrigSubstitution{
		family:   family,
		callFam:  callFam,
		callArg:  strings.TrimSpace(formatExpr(call.Args[0])),
		call:     call,
		u:        cloneExprAST(u),
		alpha:    alpha,
		beta:     beta,
		theta:    freshVariableName("t", parsed),
		kappaFor: map[string]string{},
		kappaVal: map[string]ast.Expr{},
		variable: variable,
		wVar:     freshVariableName("w", parsed),
	}, true
}

// xOfTheta is X(theta) = (U(theta) - beta)/alpha.
func (s *invTrigSubstitution) xOfTheta() ast.Expr {
	t := ast.NewVar(s.theta)
	num := s.family.forward(t)
	if s.beta != nil {
		num = ast.NewSub(num, cloneExprAST(s.beta))
	}
	return ast.NewDiv(num, cloneExprAST(s.alpha))
}

// radicandClass tests B = k*rho(u) (class 1) or, for the reciprocal families, B = k*u^2*rho(u)
// (class 2), with k free of x, and returns k.
func (s *invTrigSubstitution) radicandClass(base ast.Expr) (int, ast.Expr, bool) {
	w := ast.NewVar(s.wVar)
	xw := ast.Expr(cloneExprAST(w))
	if s.beta != nil {
		xw = ast.NewSub(xw, cloneExprAST(s.beta))
	}
	xw = ast.NewDiv(xw, cloneExprAST(s.alpha))
	bw := substituteSymbolAST(cloneExprAST(base), s.variable, xw)
	try := func(den ast.Expr) (ast.Expr, bool) {
		q := ast.NewDiv(cloneExprAST(bw), den)
		qText := strings.TrimSpace(formatExpr(q))
		d, err := DifferentiateString(qText, s.wVar)
		if err != nil || !radicalStringIsZeroOverGaussian(d) {
			return nil, false
		}
		// k = q at w = 1/2 (rho(1/2) is 3/4, 5/4, 5 or -3: never zero).
		k := substituteSymbolAST(q, s.wVar, ast.NewNumberLiteral(big.NewRat(1, 2)))
		if radicalStringIsZeroOverGaussian(strings.TrimSpace(formatExpr(k))) {
			return nil, false
		}
		return k, true
	}
	if k, ok := try(s.family.rho(w)); ok {
		return 1, k, true
	}
	if s.family.recip {
		if k, ok := try(ast.NewMul(itsSq(w), s.family.rho(w))); ok {
			return 2, k, true
		}
	}
	return 0, nil, false
}

// kappaFactor returns kappa^n for the radicand base (k = kappa^2), creating the symbol on first use.
// A positive rational square k gives the number sqrt(k) instead of a symbol.
func (s *invTrigSubstitution) kappaFactor(base ast.Expr, class int, k ast.Expr, n int64) (ast.Expr, bool) {
	// The number is right only when r is sqrt(rho(u)) and the radicand is class 1: sqrt(k*z) = sqrt(k)*sqrt(z) for
	// k > 0. For arccosh r is sqrt(u-1)*sqrt(u+1) and sqrt(u^2-1)/r is -1 for Re(u) < 0, and for arccoth the class 2
	// radicand has sqrt(u^2-1)/(u*r) = -1 likewise: those keep the symbol, written back as the ratio.
	// The same holds for the CIRCULAR reciprocal families (Ferratica-b20d4): for arcsec, arccsc
	// and arccot the class 2 radicand B = k*u^2*rho(u) has sqrt(B)/(u*r) = -sqrt(k) for u < 0
	// (sqrt(x^2-1)/(x*sqrt(1-1/x^2)) = sign(x) on the real axis), so no class 2 radicand is branch free.
	branchFree := s.family.root == nil && class != 2
	if c, ok := extractNumericConstant(k); ok && branchFree {
		if rn, okN := exactRationalSqrt(c); okN {
			return ast.NewPower(ast.NewNumberLiteral(rn), itsNum(n)), true
		}
	}
	key := strings.TrimSpace(formatExpr(base))
	sym, ok := s.kappaFor[key]
	if !ok {
		if len(s.kappas) >= invTrigSubstMaxRadicals {
			return nil, false
		}
		sym = fmt.Sprintf("K%d", len(s.kappas)+1)
		for strings.Contains(key, sym) || sym == s.theta || sym == s.variable {
			sym += "q"
		}
		s.kappaFor[key] = sym
		s.kappas = append(s.kappas, sym)
		// kappa = sqrt(B)/r or sqrt(B)/(u*r).
		den := s.family.rootOf(s.u)
		if class == 2 {
			den = ast.NewMul(cloneExprAST(s.u), den)
		}
		s.kappaVal[sym] = ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(base)), den)
	}
	return ast.NewPower(ast.NewVar(sym), itsNum(n)), true
}

// exactRationalSqrt returns sqrt(c) for a positive rational perfect square.
func exactRationalSqrt(c *big.Rat) (*big.Rat, bool) {
	if c == nil || c.Sign() <= 0 {
		return nil, false
	}
	n, d := new(big.Int).Sqrt(c.Num()), new(big.Int).Sqrt(c.Denom())
	if new(big.Int).Mul(n, n).Cmp(c.Num()) != 0 || new(big.Int).Mul(d, d).Cmp(c.Denom()) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(n, d), true
}

// rewrite replaces F(u) by theta and the radicals B^(n/2) by kappa^n R^n (U^n R^n); ok=false when an
// occurrence of x is outside the theorem's shape.
func (s *invTrigSubstitution) rewrite(e ast.Expr) (ast.Expr, bool) {
	if !containsVariable(e, s.variable) {
		return cloneExprAST(e), true
	}
	t := ast.NewVar(s.theta)
	radical := func(base ast.Expr, n int64) (ast.Expr, bool) {
		class, k, ok := s.radicandClass(base)
		if !ok {
			return nil, false
		}
		kap, ok := s.kappaFactor(base, class, k, n)
		if !ok {
			return nil, false
		}
		out := ast.NewMul(kap, ast.NewPower(s.family.rTheta(t), itsNum(n)))
		if class == 2 {
			out = ast.NewMul(out, ast.NewPower(s.family.forward(t), itsNum(n)))
		}
		return out, true
	}
	// thetaOnly rewrites a subexpression that depends on x only through F(u).
	thetaOnly := func(x ast.Expr) (ast.Expr, bool) {
		// Only a base built from F(u) ((a+b*arcsin(c*x))^(3/2)); a radicand k*rho(u) under a
		// fractional power is the radical rule's (kappa carries its branch).
		if !s.containsCall(x) {
			return nil, false
		}
		r, ok := s.rewrite(x)
		if !ok || containsVariable(r, s.variable) || !containsVariable(r, s.theta) {
			return nil, false
		}
		return r, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return cloneExprAST(n), true
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && invTrigCanonicalName(n.Callee.Name) == s.callFam &&
			strings.TrimSpace(formatExpr(n.Args[0])) == s.callArg {
			return t, true
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			if r, ok := thetaOnly(n.Args[0]); ok {
				return ast.NewCall("sqrt", r), true
			}
			return radical(n.Args[0], 1)
		}
		// Any other function of x is outside the shape; a function of F(u) alone is kept.
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			ra, ok := s.rewrite(a)
			if !ok || containsVariable(ra, s.variable) {
				return nil, false
			}
			args[i] = ra
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		// A sum B = k*rho(u) (k*u^2*rho(u)) is k*R^2 (k*U^2*R^2): R^2 = rho(U(theta)) identically, so
		// every integer power of B maps without a unit ((c+a^2*c*x^2)^2 -> c^2/cos(theta)^4).
		if (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) && !s.containsCall(n) {
			if class, k, ok := s.radicandClass(n); ok {
				out := ast.Expr(ast.NewMul(cloneExprAST(k), ast.NewPower(s.family.rTheta(t), itsNum(2))))
				if class == 2 {
					out = ast.NewMul(out, ast.NewPower(s.family.forward(t), itsNum(2)))
				}
				return out, true
			}
		}
		if n.Op == ast.BinaryPow && containsVariable(n.Left, s.variable) {
			lit, ok := extractSimpleRationalLiteral(n.Right)
			if (!ok || lit == nil) && !containsVariable(n.Right, s.variable) {
				// A symbolic power of a function of F(u) alone ((a+b*arcsin(c*x))^n) is kept: theta is
				// written for F(u) inside the base and nothing else changes. Its image is integrated by
				// integrate_symbolic_power_sinusoid.go.
				if l, okL := thetaOnly(n.Left); okL {
					return ast.NewPower(l, cloneExprAST(n.Right)), true
				}
				return nil, false
			}
			if !ok || lit == nil || containsVariable(n.Right, s.variable) {
				return nil, false
			}
			if lit.IsInt() {
				l, okL := s.rewrite(n.Left)
				if !okL {
					return nil, false
				}
				return ast.NewPower(l, cloneExprAST(n.Right)), true
			}
			// A rational power of a function of F(u) alone ((a+b*arcsin(c*x))^(3/2)) is kept.
			if l, okL := thetaOnly(n.Left); okL {
				return ast.NewPower(l, cloneExprAST(n.Right)), true
			}
			if lit.Denom().Cmp(big.NewInt(2)) == 0 && lit.Num().IsInt64() {
				return radical(n.Left, lit.Num().Int64())
			}
			return nil, false
		}
		l, ok1 := s.rewrite(n.Left)
		r, ok2 := s.rewrite(n.Right)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.UnaryExpr:
		in, ok := s.rewrite(n.Expr)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: in}, true
	}
	return nil, false
}

func (s *invTrigSubstitution) containsTheta(e ast.Expr) bool { return containsVariable(e, s.theta) }

// containsCall reports an occurrence of the integrand's inverse circular call inside e.
func (s *invTrigSubstitution) containsCall(e ast.Expr) bool {
	found := false
	var walk func(x ast.Expr)
	walk = func(x ast.Expr) {
		if found || x == nil {
			return
		}
		switch n := x.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && invTrigCanonicalName(n.Callee.Name) == s.callFam &&
				strings.TrimSpace(formatExpr(n.Args[0])) == s.callArg {
				found = true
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
	walk(e)
	return found
}

// itsFactor is one multiplicative factor base^exp with a rational exponent.
type itsFactor struct {
	base ast.Expr
	exp  *big.Rat
}

// itsFactors splits a product into a rational coefficient and factors keyed by the text of their
// bases (sqrt(B) is B^(1/2)).
func itsFactors(e ast.Expr) (*big.Rat, map[string]*itsFactor, []string, bool) {
	coef := big.NewRat(1, 1)
	byKey := map[string]*itsFactor{}
	var order []string
	add := func(base ast.Expr, exp *big.Rat) {
		key := strings.TrimSpace(formatExpr(base))
		if f := byKey[key]; f != nil {
			f.exp.Add(f.exp, exp)
			return
		}
		byKey[key] = &itsFactor{base: cloneExprAST(base), exp: new(big.Rat).Set(exp)}
		order = append(order, key)
	}
	var walk func(x ast.Expr, sign *big.Rat) bool
	walk = func(x ast.Expr, sign *big.Rat) bool {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return walk(n.Left, sign) && walk(n.Right, sign)
			case ast.BinaryDiv:
				return walk(n.Left, sign) && walk(n.Right, new(big.Rat).Neg(sign))
			case ast.BinaryPow:
				if lit, ok := extractSimpleRationalLiteral(n.Right); ok && lit != nil {
					if _, isNum := extractNumericConstant(n.Left); !isNum {
						add(n.Left, new(big.Rat).Mul(lit, sign))
						return true
					}
				}
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				coef.Neg(coef)
				return walk(n.Expr, sign)
			}
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
				if _, isNum := extractNumericConstant(n.Args[0]); !isNum {
					add(n.Args[0], new(big.Rat).Mul(big.NewRat(1, 2), sign))
					return true
				}
			}
		}
		if c, ok := extractNumericConstant(x); ok && sign.IsInt() && sign.Num().IsInt64() {
			if c.Sign() == 0 {
				return false
			}
			coef.Mul(coef, ratPowIntSigned(c, int(sign.Num().Int64())))
			return true
		}
		add(x, sign)
		return true
	}
	if !walk(e, big.NewRat(1, 1)) {
		return nil, nil, nil, false
	}
	return coef, byKey, order, true
}

// mergeRadicals handles radical factors that only TOGETHER are proportional to rho(u):
// (d+c*d*x)^(m/2)*(f-c*f*x)^(n/2). Factors B_i^(e_i) of the top-level product with half-integer e_i
// whose product prod B_i is k*rho(u) (k*u^2*rho(u)) are written prod B_i^(e_i-1/2) * kappa * R
// (kappa*U*R) with kappa = prod sqrt(B_i)/sqrt(rho(u)) (resp. /(u*sqrt(rho(u)))): kappa^2 = k, so
// kappa is locally constant (Corless-Jeffrey 1996, Thm 5 p.31). Anything else is returned unchanged.
func (s *invTrigSubstitution) mergeRadicals(e ast.Expr) ast.Expr {
	coef, facs, order, ok := itsFactors(e)
	if !ok {
		return e
	}
	half := big.NewRat(1, 2)
	var cands []string
	for _, key := range order {
		f := facs[key]
		if f.exp.IsInt() || new(big.Rat).Sub(f.exp, half).IsInt() == false {
			continue
		}
		if !containsVariable(f.base, s.variable) || s.containsCall(f.base) {
			continue
		}
		if _, _, single := s.radicandClass(f.base); single {
			continue
		}
		cands = append(cands, key)
	}
	if len(cands) < 2 || len(s.kappas) >= invTrigSubstMaxRadicals {
		return e
	}
	var product, sqrtProduct ast.Expr
	for _, key := range cands {
		b := facs[key].base
		if product == nil {
			product, sqrtProduct = cloneExprAST(b), ast.NewCall("sqrt", cloneExprAST(b))
		} else {
			product = ast.NewMul(product, cloneExprAST(b))
			sqrtProduct = ast.NewMul(sqrtProduct, ast.NewCall("sqrt", cloneExprAST(b)))
		}
	}
	class, k, ok := s.radicandClass(product)
	if !ok {
		return e
	}
	sym := fmt.Sprintf("K%d", len(s.kappas)+1)
	for strings.Contains(strings.TrimSpace(formatExpr(e)), sym) || sym == s.theta || sym == s.variable {
		sym += "q"
	}
	s.kappas = append(s.kappas, sym)
	den := s.family.rootOf(s.u)
	if class == 2 {
		den = ast.NewMul(cloneExprAST(s.u), den)
	}
	s.kappaVal[sym] = ast.NewDiv(sqrtProduct, den)
	t := ast.NewVar(s.theta)
	out := ast.Expr(ast.NewNumberLiteral(coef))
	isCand := map[string]bool{}
	for _, key := range cands {
		isCand[key] = true
	}
	// Two conjugate factors: F*G = k*rho(u), so a negative integer power F^(-n) is G^n/(k*rho(u))^n and the
	// denominator is a power of R(theta). For the hyperbolic families F = d + i*c*d*x has no real
	// theta-image, and (a+b*t)*cosh(t)^2/(1+i*sinh(t))^2 reaches the pipeline as (a+b*t)*(1-i*sinh(t))/cosh(t)^2.
	mate := map[string]string{}
	remaining := map[string]*big.Rat{}
	for _, key := range cands {
		remaining[key] = new(big.Rat).Sub(facs[key].exp, half)
	}
	if s.family.hyperbolic && len(cands) == 2 && class == 1 {
		mate[cands[0]], mate[cands[1]] = cands[1], cands[0]
		// Powers of F and G with the same sign pair off into powers of k*rho(u): F^(-1)*G^(-1) is 1/(k*rho(u)),
		// where expanding each through its mate would leave (a+b*t)^2/cosh(t)^2 and (a+b*t)^2*tanh(t)^2 apart,
		// neither of them elementary, for a sum that is just (a+b*t)^2.
		p, q := remaining[cands[0]], remaining[cands[1]]
		if p.IsInt() && q.IsInt() && p.Sign()*q.Sign() > 0 {
			common := new(big.Rat).Abs(p)
			if new(big.Rat).Abs(q).Cmp(common) < 0 {
				common = new(big.Rat).Abs(q)
			}
			if p.Sign() < 0 {
				common.Neg(common)
			}
			p.Sub(p, common)
			q.Sub(q, common)
			out = ast.NewMul(out, ast.NewPower(ast.NewMul(cloneExprAST(k), s.family.rho(s.u)), ast.NewNumberLiteral(common)))
		}
	}
	for _, key := range order {
		f := facs[key]
		exp := new(big.Rat).Set(f.exp)
		if isCand[key] {
			exp = remaining[key]
		}
		if exp.Sign() == 0 {
			continue
		}
		if m, hasMate := mate[key]; hasMate && exp.Sign() < 0 && exp.IsInt() {
			pos := ast.NewNumberLiteral(new(big.Rat).Neg(exp))
			out = ast.NewMul(out, ast.NewPower(cloneExprAST(facs[m].base), pos))
			out = ast.NewDiv(out, ast.NewPower(ast.NewMul(cloneExprAST(k), s.family.rho(s.u)), ast.NewNumberLiteral(new(big.Rat).Neg(exp))))
			continue
		}
		out = ast.NewMul(out, ast.NewPower(cloneExprAST(f.base), ast.NewNumberLiteral(exp)))
	}
	out = ast.NewMul(out, ast.NewMul(ast.NewVar(sym), s.family.rTheta(t)))
	if class == 2 {
		out = ast.NewMul(out, s.family.forward(t))
	}
	return out
}

// normalizeW writes the remaining polynomial dependence on x exactly as a rational function of
// w = u: every maximal subexpression free of x that carries theta (or a function call) is an opaque
// indeterminate, x = (w - beta)/alpha, and the field builder normalizes; then w = U(theta). An
// identity of rational functions ((c*e+d*e*x)^4 -> e^4*w^4), so h is unchanged; ok=false keeps the
// unnormalized form.
func (s *invTrigSubstitution) normalizeW(e ast.Expr, params []string) (ast.Expr, bool) {
	xw := ast.Expr(ast.NewVar(s.wVar))
	if s.beta != nil {
		xw = ast.NewSub(xw, cloneExprAST(s.beta))
	}
	xw = ast.NewDiv(xw, cloneExprAST(s.alpha))
	inW := substituteSymbolAST(cloneExprAST(e), s.variable, xw)
	val, syms, abstracted, ok := itsAbstract(inW, s.wVar, func(x ast.Expr) bool {
		return containsVariable(x, s.theta)
	})
	if !ok {
		return nil, false
	}
	b := NewFieldBuilderWithParams(s.wVar, syms)
	rf, err := b.BuildNormalized(abstracted)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, false
	}
	parsed, perr := parseStandaloneExpr(rf.Simplify().String())
	if perr != nil || parsed == nil {
		return nil, false
	}
	for _, sy := range syms {
		parsed = substituteSymbolAST(parsed, sy, val[sy])
	}
	return substituteSymbolAST(parsed, s.wVar, s.family.forward(ast.NewVar(s.theta))), true
}

// itsAbstract makes e a rational expression in v over opaque indeterminates: every maximal
// subexpression free of v that is a function call, a non-integer power, a symbol, or satisfies
// opaque becomes a fresh symbol (so the builder never reinterprets a parameter: it reads e as
// Euler's number and prints pi as c1). ok=false when v occurs inside a call or a non-integer power.
func itsAbstract(e ast.Expr, v string, opaque func(ast.Expr) bool) (map[string]ast.Expr, []string, ast.Expr, bool) {
	symFor := map[string]string{}
	val := map[string]ast.Expr{}
	var syms []string
	failed := false
	atom := func(x ast.Expr) ast.Expr {
		key := strings.TrimSpace(formatExpr(x))
		if sy, ok := symFor[key]; ok {
			return ast.NewVar(sy)
		}
		if len(syms) >= 32 {
			failed = true
			return cloneExprAST(x)
		}
		sy := fmt.Sprintf("Zw%d", len(syms)+1)
		symFor[key] = sy
		val[sy] = cloneExprAST(x)
		syms = append(syms, sy)
		return ast.NewVar(sy)
	}
	var abs func(x ast.Expr) ast.Expr
	abs = func(x ast.Expr) ast.Expr {
		if failed {
			return x
		}
		free := !containsVariable(x, v)
		if free && (itsHasCall(x) || (opaque != nil && opaque(x))) {
			return atom(x)
		}
		switch n := x.(type) {
		case *ast.Symbol:
			if n.Name == v {
				return cloneExprAST(n)
			}
			return atom(n)
		case *ast.NumberLiteral:
			return cloneExprAST(n)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if lit, ok := extractSimpleRationalLiteral(n.Right); !ok || lit == nil || !lit.IsInt() {
					if free {
						return atom(n)
					}
					failed = true
					return x
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: abs(n.Left), Right: abs(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: abs(n.Expr)}
		}
		if free {
			return atom(x)
		}
		failed = true
		return x
	}
	out := abs(e)
	if failed {
		return nil, nil, nil, false
	}
	return val, syms, out, true
}

// itsHasCall reports a function call anywhere in e.
func itsHasCall(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		return true
	case *ast.BinaryExpr:
		return itsHasCall(n.Left) || itsHasCall(n.Right)
	case *ast.UnaryExpr:
		return itsHasCall(n.Expr)
	}
	return false
}

// image builds h(theta).
func (s *invTrigSubstitution) image(parsed ast.Expr, params []string) (ast.Expr, bool) {
	rw, ok := s.rewrite(s.mergeRadicals(parsed))
	if !ok {
		return nil, false
	}
	jac := ast.NewDiv(s.family.dforward(ast.NewVar(s.theta)), cloneExprAST(s.alpha))
	s.rawImg = itsDistributePowers(ast.NewMul(substituteSymbolAST(cloneExprAST(rw), s.variable, s.xOfTheta()), cloneExprAST(jac)))
	img, ok := rw, false
	if !s.keepFactors {
		img, ok = s.normalizeW(rw, params)
	}
	if !ok {
		img = substituteSymbolAST(rw, s.variable, s.xOfTheta())
	}
	img = ast.NewMul(img, jac)
	img = itsDistributePowers(img)
	if containsVariable(img, s.variable) {
		return nil, false
	}
	return img, true
}

// itsDistributePowers writes integer powers of products, quotients, powers and negations as
// products of powers, so that a trig factor stands alone: (sin(t)/a)^4 -> sin(t)^4/a^4. Exact for
// integer exponents.
func itsDistributePowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l := itsDistributePowers(n.Left)
		r := itsDistributePowers(n.Right)
		if n.Op != ast.BinaryPow {
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
		}
		lit, ok := extractSimpleRationalLiteral(r)
		if !ok || lit == nil || !lit.IsInt() {
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
		}
		switch b := l.(type) {
		case *ast.BinaryExpr:
			switch b.Op {
			case ast.BinaryMul, ast.BinaryDiv:
				return itsDistributePowers(&ast.BinaryExpr{Op: b.Op,
					Left:  ast.NewPower(b.Left, ast.NewNumberLiteral(new(big.Rat).Set(lit))),
					Right: ast.NewPower(b.Right, ast.NewNumberLiteral(new(big.Rat).Set(lit)))})
			case ast.BinaryPow:
				if inner, okI := extractSimpleRationalLiteral(b.Right); okI && inner != nil && inner.IsInt() {
					return itsDistributePowers(ast.NewPower(b.Left, ast.NewNumberLiteral(new(big.Rat).Mul(inner, lit))))
				}
			}
		case *ast.UnaryExpr:
			if b.Op == ast.UnaryMinus {
				p := itsDistributePowers(ast.NewPower(b.Expr, ast.NewNumberLiteral(new(big.Rat).Set(lit))))
				if new(big.Int).Rem(lit.Num(), big.NewInt(2)).Sign() != 0 {
					return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: p}
				}
				return p
			}
		}
		if lit.Sign() == 0 {
			return itsNum(1)
		}
		if lit.Cmp(big.NewRat(1, 1)) == 0 {
			return l
		}
		return ast.NewPower(l, r)
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: itsDistributePowers(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = itsDistributePowers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// integrateImage integrates h(theta): trig products are linearized first, every product term goes
// through the full pipeline.
func (s *invTrigSubstitution) integrateImage(img ast.Expr, params []string) (string, bool) {
	if s.family.hyperbolic {
		return s.integrateHyperbolicImage(img, params)
	}
	all := append(append([]string(nil), params...), s.kappas...)
	img = itsPythagorean(img)
	products, ok := trigLinExpandProduct(img, s.theta)
	if !ok || len(products) == 0 {
		products = []ast.Expr{img}
	}
	var answers []string
	one := func(prod ast.Expr) bool {
		if plan, planOK := trigLinearizationPlan(prod, s.theta, all); planOK {
			ans, err := integrateTrigProductLinearization(plan, s.theta, all)
			if err != nil || strings.TrimSpace(ans) == "" {
				return false
			}
			answers = append(answers, "("+ans+")")
			return true
		}
		ans, err := trigLinInner(prod, s.theta, all)
		if err != nil {
			return false
		}
		answers = append(answers, "("+ans+")")
		return true
	}
	// Scope: theta in a denominator or under a fractional power (Si/Ci, Fresnel) is integrated only
	// against a POLYNOMIAL in sin(theta), cos(theta). sqrt(theta)/cos(theta)^2, 1/(theta^2*(d+e*sin^2))
	// are not elementary in that sense (RUBI: Unintegrable), and the pipeline spent minutes on them where
	// the original integrand used to decline in seconds; deciding the shape first keeps the route a
	// fallback that costs nothing on them (Ferratica-egnyy).
	for _, prod := range products {
		if s.specialPartInScope(prod) {
			continue
		}
		// Terms out of scope one by one can still combine into an exact derivative (the whole-image
		// case below: 1/(t^2*cos(t)) - sin(t)/(t*cos(t)^2) = D(-1/(t*cos(t))), and
		// t^(3/2)*sin(t)/cos(t)^3 - 3/8*sin(t)/(t^(1/2)*cos(t)) from RUBI 5.1.5). When every term is a
		// power of theta times a trig MONOMIAL (no trig sum such as d + e*sin^2 in a denominator, the
		// shape that cost minutes) the whole image is tried once; otherwise the route declines.
		if len(products) > 1 && s.allTrigMonomialProducts(products, all) {
			if ans, err := trigLinInner(img, s.theta, all); err == nil {
				return ans, true
			}
		}
		return "", false
	}
	termwise := true
	for _, prod := range products {
		if _, planOK := trigLinearizationPlan(prod, s.theta, all); !planOK {
			if pieces, okSplit := s.splitTrigMonomial(prod); okSplit {
				for _, piece := range pieces {
					if !one(piece) {
						termwise = false
						break
					}
				}
				if !termwise {
					break
				}
				continue
			}
		}
		if !one(prod) {
			termwise = false
			break
		}
	}
	if termwise && len(answers) > 0 {
		return strings.Join(answers, " + "), true
	}
	// Terms that are not elementary one by one can be together (1/(t^2*cos(t)) - sin(t)/(t*cos(t)^2)
	// is D(-1/(t*cos(t)))): the whole image as one integrand.
	if len(products) > 1 {
		if ans, err := trigLinInner(img, s.theta, all); err == nil {
			return ans, true
		}
	}
	return "", false
}

// itsHasNonSqrtCall reports a call other than sqrt (sqrt(t) is a power of theta).
func itsHasNonSqrtCall(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || !strings.EqualFold(n.Callee.Name, "sqrt") {
			return true
		}
		for _, a := range n.Args {
			if itsHasNonSqrtCall(a) {
				return true
			}
		}
		return false
	case *ast.BinaryExpr:
		return itsHasNonSqrtCall(n.Left) || itsHasNonSqrtCall(n.Right)
	case *ast.UnaryExpr:
		return itsHasNonSqrtCall(n.Expr)
	}
	return false
}

// itsPythagorean rewrites a sum a + b*sin(u)^2 with a + b = 0 as a*cos(u)^2, and a + b*cos(u)^2 with
// a + b = 0 as a*sin(u)^2 (sin^2 + cos^2 = 1, DLMF 4.21.12): the image of 1 - x^2 under
// x = sin(t) is the monomial cos(t)^2, which the scope test reads as such. Linearity in the square and
// a + b = 0 are exact zero tests; anything else is left as it is.
func itsPythagorean(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		out := &ast.BinaryExpr{Op: n.Op, Left: itsPythagorean(n.Left), Right: itsPythagorean(n.Right)}
		if n.Op != ast.BinaryAdd && n.Op != ast.BinarySub {
			return out
		}
		for _, sq := range itsTrigSquares(out) {
			key := strings.TrimSpace(formatExpr(sq.square))
			at := func(v int64) ast.Expr { return ddReplace(out, key, ast.NewNumberLiteral(big.NewRat(v, 1))) }
			a0, a1, a2 := strings.TrimSpace(formatExpr(at(0))), strings.TrimSpace(formatExpr(at(1))), strings.TrimSpace(formatExpr(at(2)))
			if strings.Contains(a0, key) || !radicalStringIsZero(a1) || !radicalStringIsZero("("+a2+")-2*("+a1+")+("+a0+")") {
				continue
			}
			co := "cos"
			if sq.name == "cos" {
				co = "sin"
			}
			return ast.NewMul(at(0), ast.NewPower(ast.NewCall(co, cloneExprAST(sq.arg)), ast.NewNumberLiteral(big.NewRat(2, 1))))
		}
		return out
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: itsPythagorean(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = itsPythagorean(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

type itsTrigSquare struct {
	name   string
	arg    ast.Expr
	square ast.Expr
}

// itsTrigSquares returns the distinct sin(u)^2 and cos(u)^2 subexpressions of e.
func itsTrigSquares(e ast.Expr) []itsTrigSquare {
	return itsSquaresOfCalls(e, "sin", "cos")
}

// itsSquaresOfCalls returns the distinct f(u)^2 subexpressions of e, f one of the given names.
func itsSquaresOfCalls(e ast.Expr, first, second string) []itsTrigSquare {
	seen := map[string]bool{}
	var out []itsTrigSquare
	var walk func(x ast.Expr)
	walk = func(x ast.Expr) {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if c, ok := n.Left.(*ast.CallExpr); ok && c.Callee != nil && len(c.Args) == 1 {
					name := strings.ToLower(c.Callee.Name)
					if lit, okL := extractSimpleRationalLiteral(n.Right); okL && lit != nil && lit.Cmp(big.NewRat(2, 1)) == 0 && (name == first || name == second) {
						key := strings.TrimSpace(formatExpr(n))
						if !seen[key] {
							seen[key] = true
							out = append(out, itsTrigSquare{name, c.Args[0], n})
						}
					}
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// allTrigMonomialProducts reports that every product is a power of theta (any rational exponent), a
// constant, and powers of sin, cos, tan, cot, sec, csc of affine arguments: no cofactor carries a trig
// call (a trig sum) and no other function of theta occurs.
func (s *invTrigSubstitution) allTrigMonomialProducts(products []ast.Expr, params []string) bool {
	for _, prod := range products {
		plan := &trigLinPlan{coef: big.NewRat(1, 1)}
		var trig []trigLinFactor
		if !trigLinCollect(prod, 1, s.theta, plan, &trig) {
			return false
		}
		for _, c := range plan.cofactor {
			if trigLinHasTrigOfVariable(c, s.theta) || itsHasNonSqrtCall(c) {
				return false
			}
		}
		for _, f := range trig {
			switch f.name {
			case "sin", "cos", "tan", "cot", "sec", "csc":
			default:
				return false
			}
		}
	}
	return true
}

// specialPartInScope reports that a product term whose theta-dependence outside trig calls is not a
// polynomial (theta in a denominator or a fractional power) has a trig part that is a polynomial in
// sin(theta) and cos(theta).
func (s *invTrigSubstitution) specialPartInScope(prod ast.Expr) bool {
	plan := &trigLinPlan{coef: big.NewRat(1, 1)}
	var trig []trigLinFactor
	if !trigLinCollect(prod, 1, s.theta, plan, &trig) {
		return !s.thetaNonPolynomial(prod)
	}
	nonPoly := false
	for _, c := range plan.cofactor {
		if trigLinHasTrigOfVariable(c, s.theta) {
			return !s.thetaNonPolynomial(prod)
		}
		if s.thetaNonPolynomial(c) {
			nonPoly = true
		}
	}
	if !nonPoly {
		return true
	}
	// Net exponents of sin and cos per argument (tan = sin/cos, sec = 1/cos, ...): sin(t)*cos(t)^4/cos(t)^3
	// is a polynomial even though one factor carries a negative exponent.
	type key struct{ arg string }
	sinN, cosN := map[key]int{}, map[key]int{}
	for _, f := range trig {
		k := key{strings.TrimSpace(formatExpr(f.arg))}
		switch f.name {
		case "sin":
			sinN[k] += f.n
		case "cos":
			cosN[k] += f.n
		case "tan":
			sinN[k] += f.n
			cosN[k] -= f.n
		case "cot":
			cosN[k] += f.n
			sinN[k] -= f.n
		case "sec":
			cosN[k] -= f.n
		case "csc":
			sinN[k] -= f.n
		default:
			return false
		}
	}
	for _, n := range sinN {
		if n < 0 {
			return false
		}
	}
	for _, n := range cosN {
		if n < 0 {
			return false
		}
	}
	return true
}

// thetaNonPolynomial reports theta in a denominator or under a non-natural power.
func (s *invTrigSubstitution) thetaNonPolynomial(e ast.Expr) bool {
	var walk func(x ast.Expr, denom bool) bool
	walk = func(x ast.Expr, denom bool) bool {
		if !containsVariable(x, s.theta) {
			return false
		}
		switch n := x.(type) {
		case *ast.Symbol:
			return denom
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryDiv:
				return walk(n.Left, denom) || walk(n.Right, true)
			case ast.BinaryPow:
				lit, ok := extractSimpleRationalLiteral(n.Right)
				if !ok || lit == nil || !lit.IsInt() || lit.Sign() < 0 {
					return true
				}
				return walk(n.Left, denom)
			}
			return walk(n.Left, denom) || walk(n.Right, denom)
		case *ast.UnaryExpr:
			return walk(n.Expr, denom)
		case *ast.CallExpr:
			// exp(theta) and trig of theta are entire in theta; other calls (log, sqrt) are not polynomial.
			if name := strings.ToLower(n.Callee.Name); isCircularTrigName(name) || isHyperbolicName(name) || name == "exp" {
				return false
			}
			return true
		}
		return false
	}
	return walk(e, false)
}

// splitTrigMonomial writes R(theta)*sin(theta)^p*cos(theta)^q with a negative exponent on one side
// and an even nonnegative exponent 2m on the other through cos^2 = 1 - sin^2 (sin^2 = 1 - cos^2):
// cos^4/sin^2 = 1/sin^2 - 2 + sin^2. An identity, so each piece is integrated on its own instead of
// the quotient going to a Weierstrass substitution.
func (s *invTrigSubstitution) splitTrigMonomial(prod ast.Expr) ([]ast.Expr, bool) {
	plan := &trigLinPlan{coef: big.NewRat(1, 1)}
	var trig []trigLinFactor
	if !trigLinCollect(prod, 1, s.theta, plan, &trig) || len(trig) == 0 {
		return nil, false
	}
	for _, c := range plan.cofactor {
		if trigLinHasTrigOfVariable(c, s.theta) {
			return nil, false
		}
	}
	p, q := 0, 0
	for _, f := range trig {
		if strings.TrimSpace(formatExpr(f.arg)) != s.theta {
			return nil, false
		}
		switch f.name {
		case "sin":
			p += f.n
		case "cos":
			q += f.n
		case "tan":
			p, q = p+f.n, q-f.n
		case "cot":
			p, q = p-f.n, q+f.n
		case "sec":
			q -= f.n
		case "csc":
			p -= f.n
		default:
			return nil, false
		}
	}
	var keep, expand string
	var keepPow, half int
	switch {
	case p < 0 && q >= 2 && q%2 == 0:
		keep, expand, keepPow, half = "sin", "cos", p, q/2
	case q < 0 && p >= 2 && p%2 == 0:
		keep, expand, keepPow, half = "cos", "sin", q, p/2
	default:
		return nil, false
	}
	_ = expand
	t := ast.NewVar(s.theta)
	cof := trigLinCofactorAST(plan)
	var pieces []ast.Expr
	binom := big.NewInt(1)
	for j := 0; j <= half; j++ {
		if j > 0 {
			binom = new(big.Int).Div(new(big.Int).Mul(binom, big.NewInt(int64(half-j+1))), big.NewInt(int64(j)))
		}
		c := new(big.Rat).Mul(plan.coef, new(big.Rat).SetInt(binom))
		if j%2 == 1 {
			c.Neg(c)
		}
		piece := ast.Expr(ast.NewNumberLiteral(c))
		if cof != nil {
			piece = ast.NewMul(piece, cloneExprAST(cof))
		}
		k := keepPow + 2*j
		trigCall := ast.NewCall(keep, cloneExprAST(t))
		switch {
		case k > 0:
			piece = ast.NewMul(piece, ast.NewPower(trigCall, itsNum(int64(k))))
		case k < 0:
			piece = ast.NewDiv(piece, ast.NewPower(trigCall, itsNum(int64(-k))))
		}
		pieces = append(pieces, piece)
	}
	return pieces, true
}

// multipleAngle returns cos(k*theta) and sin(k*theta) written in u and r (k >= 1).
func (s *invTrigSubstitution) multipleAngle(k int64) (cosK, sinK ast.Expr, ok bool) {
	if k < 1 || k > 40 {
		return nil, nil, false
	}
	w := ast.NewVar(s.wVar)
	f := s.family
	// (C + i S)^k with C = c0*r^cPow, S = s0*r^sPow: collect each part as P0(w) + r*P1(w).
	parts := func(sine bool) (ast.Expr, ast.Expr) {
		var p0, p1 ast.Expr
		add := func(dst *ast.Expr, term ast.Expr) {
			if *dst == nil {
				*dst = term
			} else {
				*dst = ast.NewAdd(*dst, term)
			}
		}
		binom := big.NewInt(1)
		for j := int64(0); j <= k; j++ {
			if j > 0 {
				binom = new(big.Int).Div(new(big.Int).Mul(binom, big.NewInt(k-j+1)), big.NewInt(j))
			}
			if (j%2 == 1) != sine {
				continue
			}
			// i^j: real part (-1)^(j/2) for even j, imaginary part (-1)^((j-1)/2) for odd j. The
			// hyperbolic expansion of (C + S)^k has no signs.
			negative := (j/2)%2 == 1 && !f.hyperbolic
			m := k - j
			coef := new(big.Rat).SetInt(binom)
			if negative {
				coef.Neg(coef)
			}
			term := ast.Expr(ast.NewNumberLiteral(coef))
			term = ast.NewMul(term, ast.NewPower(f.c0(w), itsNum(m)))
			term = ast.NewMul(term, ast.NewPower(f.s0(w), itsNum(j)))
			rp := int64(f.cPow)*m + int64(f.sPow)*j
			half := rp / 2
			if rp%2 != 0 && rp < 0 {
				half = (rp - 1) / 2
			}
			if half != 0 {
				term = ast.NewMul(term, ast.NewPower(f.rho(w), itsNum(half)))
			}
			if rp-2*half == 1 {
				add(&p1, term)
			} else {
				add(&p0, term)
			}
		}
		return p0, p1
	}
	norm := func(p ast.Expr) (ast.Expr, bool) {
		if p == nil {
			return nil, true
		}
		b := NewFieldBuilderWithParams(s.wVar, nil)
		rf, err := b.BuildNormalized(p)
		if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
			return nil, false
		}
		rf = rf.Simplify()
		if rf.IsZero() {
			return nil, true
		}
		parsed, perr := parseStandaloneExpr(rf.String())
		if perr != nil || parsed == nil {
			return nil, false
		}
		return substituteSymbolAST(parsed, s.wVar, cloneExprAST(s.u)), true
	}
	assemble := func(p0, p1 ast.Expr) (ast.Expr, bool) {
		q0, ok0 := norm(p0)
		q1, ok1 := norm(p1)
		if !ok0 || !ok1 {
			return nil, false
		}
		r := f.rootOf(s.u)
		switch {
		case q0 == nil && q1 == nil:
			return itsNum(0), true
		case q1 == nil:
			return q0, true
		case q0 == nil:
			return ast.NewMul(q1, r), true
		}
		return ast.NewAdd(q0, ast.NewMul(q1, r)), true
	}
	c0, c1 := parts(false)
	s0, s1 := parts(true)
	cosK, okC := assemble(c0, c1)
	sinK, okS := assemble(s0, s1)
	if !okC || !okS {
		return nil, nil, false
	}
	return cosK, sinK, true
}

// backSubstitute writes H(theta) in x: trig of k*theta + phi (k an integer) by de Moivre and the
// angle-addition formulas, every other theta by F(u), every kappa by its value.
func (s *invTrigSubstitution) backSubstitute(e ast.Expr) (ast.Expr, bool) {
	cache := map[int64][2]ast.Expr{}
	var walk func(x ast.Expr) ast.Expr
	walk = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.Symbol:
			if n.Name == s.theta {
				return cloneExprAST(s.call)
			}
			if v, isK := s.kappaVal[n.Name]; isK {
				return cloneExprAST(v)
			}
			return cloneExprAST(n)
		case *ast.CallExpr:
			if s.family.hyperbolic && n.Callee != nil && len(n.Args) == 1 && s.containsTheta(n.Args[0]) &&
				(isHyperbolicName(n.Callee.Name) || strings.EqualFold(n.Callee.Name, "exp")) {
				if out, ok := s.backSubstituteHyperbolic(n, cache); ok {
					return out
				}
			}
			if n.Callee != nil && len(n.Args) == 1 && isCircularTrigName(strings.ToLower(n.Callee.Name)) && s.containsTheta(n.Args[0]) {
				// tan(m*theta/2) = sin(m*theta)/(1 + cos(m*theta)) for odd m (the half-angle tangent of
				// a Weierstrass answer; an identity wherever cos(m*theta/2) != 0).
				if name := strings.ToLower(n.Callee.Name); name == "tan" || name == "cot" {
					doubled := ast.NewMul(itsNum(2), cloneExprAST(n.Args[0]))
					if _, isInt := s.thetaMultiple(n.Args[0]); !isInt {
						if cs, sn, okA := s.angle(doubled, cache); okA {
							onePlus := ast.NewAdd(itsNum(1), cs)
							if name == "tan" {
								return ast.NewDiv(sn, onePlus)
							}
							return ast.NewDiv(onePlus, sn)
						}
					}
				}
				if cs, sn, okA := s.angle(n.Args[0], cache); okA {
					switch strings.ToLower(n.Callee.Name) {
					case "sin":
						return sn
					case "cos":
						return cs
					case "tan":
						return ast.NewDiv(sn, cs)
					case "cot":
						return ast.NewDiv(cs, sn)
					case "sec":
						return itsRecip(cs)
					case "csc":
						return itsRecip(sn)
					}
				}
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		}
		return cloneExprAST(x)
	}
	out := walk(e)
	if containsVariable(out, s.theta) {
		return nil, false
	}
	return out, true
}

// thetaMultiple returns the rational k = d(arg)/d(theta) when it is a nonzero numeric constant, and
// whether it is an integer.
func (s *invTrigSubstitution) thetaMultiple(arg ast.Expr) (*big.Rat, bool) {
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(arg)), s.theta)
	if err != nil {
		return nil, false
	}
	dExpr, err := parseStandaloneExpr(dText)
	if err != nil || dExpr == nil {
		return nil, false
	}
	kRat, ok := extractNumericConstant(dExpr)
	if !ok || kRat == nil || kRat.Sign() == 0 {
		return nil, false
	}
	return kRat, kRat.IsInt() && kRat.Num().IsInt64()
}

// angle writes cos and sin of arg = k*theta + phi (k a nonzero integer, phi free of theta) in x.
func (s *invTrigSubstitution) angle(arg ast.Expr, cache map[int64][2]ast.Expr) (ast.Expr, ast.Expr, bool) {
	kRat, isInt := s.thetaMultiple(arg)
	if !isInt {
		return nil, nil, false
	}
	k := kRat.Num().Int64()
	neg := k < 0
	if neg {
		k = -k
	}
	pair, have := cache[k]
	if !have {
		cs, sn, okM := s.multipleAngle(k)
		if !okM {
			return nil, nil, false
		}
		pair = [2]ast.Expr{cs, sn}
		cache[k] = pair
	}
	cs, sn := cloneExprAST(pair[0]), cloneExprAST(pair[1])
	if neg {
		sn = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: sn}
	}
	phi := substituteSymbolAST(cloneExprAST(arg), s.theta, itsNum(0))
	if radicalStringIsZero(strings.TrimSpace(formatExpr(phi))) {
		return cs, sn, true
	}
	if s.family.hyperbolic {
		// cosh(A+phi) = cosh A cosh phi + sinh A sinh phi, sinh(A+phi) = sinh A cosh phi + cosh A sinh phi.
		coshOut := ast.NewAdd(ast.NewMul(cs, itsCosh(phi)), ast.NewMul(sn, itsSinh(phi)))
		sinhOut := ast.NewAdd(ast.NewMul(cloneExprAST(sn), itsCosh(phi)), ast.NewMul(cloneExprAST(cs), itsSinh(phi)))
		return coshOut, sinhOut, true
	}
	// cos(A+phi) = cos A cos phi - sin A sin phi, sin(A+phi) = sin A cos phi + cos A sin phi.
	cosOut := ast.NewSub(ast.NewMul(cs, itsCos(phi)), ast.NewMul(sn, itsSin(phi)))
	sinOut := ast.NewAdd(ast.NewMul(cloneExprAST(sn), itsCos(phi)), ast.NewMul(cloneExprAST(cs), itsSin(phi)))
	return cosOut, sinOut, true
}

// HALF-ANGLE MODE (arcsin/arccos of +-1 + alpha*x^2, x only through F(u)). With c = cos(theta/2),
// s = sin(theta/2) (NIST Handbook 4.21.2-4.21.3, 4.21.20):
//
//	arcsin, u = 1+alpha*x^2:   sin(theta) - 1 = -(c - s)^2,   T = c - s
//	arcsin, u = -1+alpha*x^2:  sin(theta) + 1 = (c + s)^2,    T = c + s
//	arccos, u = 1+alpha*x^2:   cos(theta) - 1 = -2*s^2,       T = s
//	arccos, u = -1+alpha*x^2:  cos(theta) + 1 = 2*c^2,        T = c
//
// so x^2 is a constant times T^2 and lambda = x/T(theta(x)) is LOCALLY CONSTANT (lambda^2 constant;
// Corless-Jeffrey 1996, Thm 5). Then x = lambda*T(theta), dx = lambda*T'(theta) d theta and
// int g(F(u)) dx = lambda * int g(theta)*T'(theta) d theta (chain rule), lambda written back as x/T.
type invTrigHalfAngle struct {
	t      func(half ast.Expr) ast.Expr // T in terms of theta/2
	tPrime func(half ast.Expr) ast.Expr // dT/dtheta
}

func inverseTrigHalfAngleCase(fam string, beta *big.Rat) (*invTrigHalfAngle, bool) {
	c := func(h ast.Expr) ast.Expr { return itsCos(h) }
	s := func(h ast.Expr) ast.Expr { return itsSin(h) }
	half := func(e ast.Expr) ast.Expr { return ast.NewDiv(e, itsNum(2)) }
	one, minusOne := big.NewRat(1, 1), big.NewRat(-1, 1)
	switch {
	case fam == "arcsin" && beta.Cmp(one) == 0:
		return &invTrigHalfAngle{
			t: func(h ast.Expr) ast.Expr { return ast.NewSub(c(h), s(h)) },
			tPrime: func(h ast.Expr) ast.Expr {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: half(ast.NewAdd(s(h), c(h)))}
			},
		}, true
	case fam == "arcsin" && beta.Cmp(minusOne) == 0:
		return &invTrigHalfAngle{
			t:      func(h ast.Expr) ast.Expr { return ast.NewAdd(c(h), s(h)) },
			tPrime: func(h ast.Expr) ast.Expr { return half(ast.NewSub(c(h), s(h))) },
		}, true
	case fam == "arccos" && beta.Cmp(one) == 0:
		return &invTrigHalfAngle{t: s, tPrime: func(h ast.Expr) ast.Expr { return half(c(h)) }}, true
	case fam == "arccos" && beta.Cmp(minusOne) == 0:
		return &invTrigHalfAngle{
			t:      c,
			tPrime: func(h ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: half(s(h))} },
		}, true
	}
	return nil, false
}

// inverseTrigHalfAngleCaseOf reads the constant term beta of the argument and returns the case with beta as
// an expression: a rational for the circular families and arccosh, +-i for arcsinh.
func inverseTrigHalfAngleCaseOf(fam string, betaAST ast.Expr) (*invTrigHalfAngle, ast.Expr, bool) {
	if fam == "arcsinh" {
		return inverseHyperbolicHalfAngleImaginaryCase(betaAST)
	}
	beta, ok := extractNumericConstant(betaAST)
	if !ok {
		if rf, okB := itsConstantRational(betaAST); okB {
			beta, ok = rf, true
		}
	}
	if !ok || beta == nil {
		return nil, nil, false
	}
	var hc *invTrigHalfAngle
	if fam == "arccosh" {
		hc, ok = inverseHyperbolicHalfAngleRealCase(beta)
	} else {
		hc, ok = inverseTrigHalfAngleCase(fam, beta)
	}
	if !ok {
		return nil, nil, false
	}
	return hc, ast.NewNumberLiteral(beta), true
}

// inverseTrigHalfAngleAnswer is the half-angle mode; the answer is unchecked (the caller checks it).
func inverseTrigHalfAngleAnswer(parsed ast.Expr, variable string, params []string) (ast.Expr, string, bool) {
	fam, call, ok := invTrigFindCall(parsed, variable)
	if !ok || (fam != "arcsin" && fam != "arccos" && fam != "arcsinh" && fam != "arccosh") {
		return nil, "", false
	}
	u := call.Args[0]
	betaAST := substituteSymbolAST(cloneExprAST(u), variable, itsNum(0))
	hc, betaExpr, ok := inverseTrigHalfAngleCaseOf(fam, betaAST)
	if !ok {
		return nil, "", false
	}
	// u - beta = alpha*x^2 with alpha free of x.
	q := ast.NewDiv(ast.NewSub(cloneExprAST(u), betaExpr), ast.NewPower(ast.NewVar(variable), itsNum(2)))
	d, err := DifferentiateString(strings.TrimSpace(formatExpr(q)), variable)
	if err != nil || !radicalStringIsZero(d) {
		return nil, "", false
	}
	s := &invTrigSubstitution{
		family:   invTrigFamilyNamed(fam),
		callFam:  fam,
		callArg:  strings.TrimSpace(formatExpr(u)),
		call:     call,
		u:        cloneExprAST(u),
		theta:    freshVariableName("t", parsed),
		kappaFor: map[string]string{},
		kappaVal: map[string]ast.Expr{},
		variable: variable,
		wVar:     freshVariableName("w", parsed),
	}
	g, ok := s.rewrite(parsed)
	if !ok || containsVariable(g, variable) || len(s.kappas) > 0 {
		return nil, "", false
	}
	h := ast.NewDiv(ast.NewVar(s.theta), itsNum(2))
	img := itsDistributePowers(ast.NewMul(g, hc.tPrime(h)))
	hAns, ok := s.integrateImage(img, params)
	if !ok {
		return nil, "", false
	}
	hParsed, perrs := parser.Parse(hAns)
	if len(perrs) > 0 || hParsed == nil {
		return nil, "", false
	}
	back, ok := s.backSubstitute(hParsed)
	if !ok {
		return nil, "", false
	}
	callHalf := ast.NewDiv(cloneExprAST(call), itsNum(2))
	lambda := ast.NewDiv(ast.NewVar(variable), hc.t(callHalf))
	return ast.NewMul(lambda, back), strings.TrimSpace(formatExpr(img)), true
}

// itsConstantRational evaluates an x-free numeric expression such as 1-2 or -1.
func itsConstantRational(e ast.Expr) (*big.Rat, bool) {
	b := NewFieldBuilder("x")
	rf, err := b.BuildNormalized(cloneExprAST(e))
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, false
	}
	return trigLinRationalConstant(rf.Simplify())
}

// inverseTrigSubstitutionAnswer runs the route on one integrand and returns the checked answer, its
// verification (nil for a both-sign complex Match) and the image integrand.
func inverseTrigSubstitutionAnswer(expr, variable string, params []string) (string, *VerificationResult, string, bool) {
	if answer, ver, img, ok := inverseTrigSubstitutionAnswerOnce(expr, variable, params); ok {
		return answer, ver, img, true
	}
	return inverseTrigSubstitutionSplitQuadratic(expr, variable, params)
}

// inverseTrigSubstitutionSplitQuadratic retries with a denominator d + e*x^2 written -e*(r - x)*(r + x), r a
// fresh constant (bppfSplitEvenQuadratics, the device of the asech/acsch theta route). After x = cosh(t)/c the
// quadratic is a biquadratic in exp(t) whose roots need two nested square roots, which the polylogarithm
// engine's field does not hold; each linear factor gives a quadratic in exp(t), the two with ONE
// discriminant. The image is integrated with r a parameter; the antiderivative holds for every constant r,
// so r = sqrt(-d/e) is substituted, and the answer is checked against the ORIGINAL integrand (RUBI 7.2,
// (a+b*acosh(c*x))/(d+e*x^2), batch 25).
func inverseTrigSubstitutionSplitQuadratic(expr, variable string, params []string) (string, *VerificationResult, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", nil, "", false
	}
	r := freshVariableName("R", parsed)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	split, root, ok := bppfSplitEvenQuadratics(parsed, r, eng)
	if !ok || root == nil || sfbpKey(split) == sfbpKey(parsed) {
		return "", nil, "", false
	}
	inner, _, img, ok := inverseTrigSubstitutionAnswerOnceWith(strings.TrimSpace(formatExpr(split)), variable, append(append([]string(nil), params...), r), true)
	if !ok {
		return "", nil, "", false
	}
	innerParsed, perrs := parser.Parse(inner)
	if len(perrs) > 0 || innerParsed == nil {
		return "", nil, "", false
	}
	answer := strings.TrimSpace(formatExpr(substituteSymbolAST(innerParsed, r, root)))
	ver, okV := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !okV {
		return "", nil, "", false
	}
	return answer, ver, img, true
}

func inverseTrigSubstitutionAnswerOnce(expr, variable string, params []string) (string, *VerificationResult, string, bool) {
	return inverseTrigSubstitutionAnswerOnceWith(expr, variable, params, false)
}

func inverseTrigSubstitutionAnswerOnceWith(expr, variable string, params []string, keepFactors bool) (string, *VerificationResult, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", nil, "", false
	}
	// R(theta)*log(G(x)): by parts inside the image (integrate_inverse_trig_log_b24.go).
	if back, imgText, okL := inverseTrigLogByPartsAnswer(parsed, variable, params); okL {
		raw := strings.TrimSpace(formatExpr(back))
		candidates := []string{raw}
		if tidy, okT := itsTidy(back, variable, params); okT && tidy != raw && len(tidy) < len(raw) {
			candidates = []string{tidy, raw}
		}
		for _, answer := range candidates {
			if ver, okV := inverseTrigSubstitutionCheck(expr, answer, variable); okV {
				return answer, ver, imgText, true
			}
		}
	}
	s, ok := newInvTrigSubstitution(parsed, variable)
	if ok {
		s.keepFactors = keepFactors
	}
	if !ok {
		back, imgText, okH := inverseTrigHalfAngleAnswer(parsed, variable, params)
		if !okH {
			// u = k*exp(a+b*x): integrate_inverse_trig_exp_b24.go.
			back, imgText, okH = inverseTrigExpChartAnswer(parsed, variable, params)
		}
		if !okH {
			return "", nil, "", false
		}
		raw := strings.TrimSpace(formatExpr(back))
		if ver, okV := inverseTrigSubstitutionCheck(expr, raw, variable); okV {
			return raw, ver, imgText, true
		}
		return "", nil, "", false
	}
	img, ok := s.image(parsed, params)
	if !ok {
		return "", nil, "", false
	}
	hAns, ok := s.integrateImage(img, params)
	if !ok {
		// The image needs the polylogarithm ladder (integrate_inverse_trig_polylog_b24.go).
		hAns, ok = s.integrateImagePolylog(img, params)
	}
	if !ok {
		// exp(quadratic in theta) times a polynomial in theta, sin, cos: error functions
		// (integrate_gaussian_trig_image.go).
		hAns, ok = s.integrateImageGaussian(img)
	}
	if !ok {
		// exp(theta) times trigonometric functions of theta: the pipeline's exponential-trigonometric charts.
		hAns, ok = s.integrateImagePipeline(img, params)
	}
	if !ok {
		return "", nil, "", false
	}
	hParsed, perrs := parser.Parse(hAns)
	if len(perrs) > 0 || hParsed == nil {
		return "", nil, "", false
	}
	back, ok := s.backSubstitute(hParsed)
	if !ok {
		return "", nil, "", false
	}
	raw := strings.TrimSpace(formatExpr(back))
	candidates := []string{raw}
	if tidy, okT := itsTidy(back, variable, params); okT && tidy != raw && len(tidy) <= len(raw) {
		// A second pass reduces the sqrt(B)^n products the first normalization formed.
		if again, perr := parseStandaloneExpr(tidy); perr == nil && again != nil {
			if tidy2, ok2 := itsTidy(again, variable, params); ok2 && len(tidy2) < len(tidy) {
				tidy = tidy2
			}
		}
		// The normalization read i as an indeterminate: reduce its powers and normalize once more.
		if again, perr := parseStandaloneExpr(tidy); perr == nil && again != nil && astMentionsImaginaryUnit(again) {
			if tidy3, ok3 := itsTidy(reduceImaginaryUnitPowers(again), variable, params); ok3 {
				tidy = tidy3
			}
		}
		candidates = []string{tidy, raw}
	}
	for _, answer := range candidates {
		if ver, okV := inverseTrigSubstitutionCheck(expr, answer, variable); okV {
			return answer, ver, strings.TrimSpace(formatExpr(img)), true
		}
	}
	return "", nil, "", false
}

// itsLinearSplitApplies reports the class of the linear split: an inverse circular call in the integrand, and a
// first additive factor (the one integrateByLinearTerms splits) with at least two symbolic coefficients and no
// inverse circular call, i.e. a polynomial cofactor such as f+g*x+h*x^2+i*x^3. A factor a+b*arctan(c*x) is not
// split here (the by-parts routes own x^m*(d+e*x^2)^p*(a+b*arctan(c*x)), RUBI batch 15), and an integrand without
// an inverse call is not this route's.
func itsLinearSplitApplies(parsed ast.Expr, variable string) bool {
	if _, _, has := invTrigFindCall(parsed, variable); !has || !linearTermsHaveSymbolicCoefficients(parsed, variable) {
		return false
	}
	nums, _, _ := collectMulFactors(parsed)
	for _, f := range nums {
		b, ok := f.(*ast.BinaryExpr)
		if !ok || (b.Op != ast.BinaryAdd && b.Op != ast.BinarySub) || !containsVariable(f, variable) {
			continue
		}
		_, _, inverse := invTrigFindCall(f, variable)
		return !inverse
	}
	return false
}

// inverseTrigSubstitutionPiece integrates one linear piece of the integrand: by the substitution, else by an
// ordinary request (a piece can be elementary where the whole is not: (a+b*arcsin(c*x))/(d+e*x)^4 is answered
// by the exact core, the polylogarithm terms of row 111 come from its x^3 piece).
func inverseTrigSubstitutionPiece(term, variable string, params []string) (string, bool) {
	parsed, errs := parser.Parse(term)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	if _, _, has := invTrigFindCall(parsed, variable); has {
		if answer, _, _, ok := inverseTrigSubstitutionAnswer(term, variable, params); ok {
			return answer, true
		}
	}
	inner, err := integrateInnerOutcome(term, variable, params)
	if err != nil || inner == nil || outcomeHasNoAntiderivative(inner) || strings.Contains(inner.Formatted, UndecidedIntegralText) {
		return "", false
	}
	return strings.TrimSpace(inner.Formatted), true
}

// inverseTrigSubstitutionCheck accepts an answer by the complex-AD certificate (special functions) or
// the both-sign complex Match against the original integrand; ver is nil for a Match.
func inverseTrigSubstitutionCheck(expr, answer, variable string) (*VerificationResult, bool) {
	if answerFailsBetweenRadicandZeros(expr, answer, variable) {
		return nil, false // the final veto would withhold it, and no later route would see the integrand
	}
	if containsNamedSpecialFunction(answer) {
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		return ver, ver.Certifies()
	}
	switch verifyRenderedAnswerNumeric(expr, answer, variable) {
	case renderedMatch:
		return nil, true
	case renderedMismatch:
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	return ver, ver.Certifies()
}

// itsTidy combines like terms of an answer exactly: every call and every power with a non-integer
// exponent becomes an opaque indeterminate, the rest is a rational function of x, the parameters
// and those indeterminates, normalized by the field builder and written back. An identity of
// rational functions, so the value is unchanged; ok=false keeps the raw form.
func itsTidy(answer ast.Expr, variable string, params []string) (string, bool) {
	symFor := map[string]string{}
	val := map[string]ast.Expr{}
	var syms []string
	const maxAtoms = 24
	failed := false
	atom := func(e ast.Expr) ast.Expr {
		key := strings.TrimSpace(formatExpr(e))
		if s, ok := symFor[key]; ok {
			return ast.NewVar(s)
		}
		if len(syms) >= maxAtoms {
			failed = true
			return cloneExprAST(e)
		}
		s := fmt.Sprintf("Zq%d", len(syms)+1)
		symFor[key] = s
		val[s] = cloneExprAST(e)
		syms = append(syms, s)
		return ast.NewVar(s)
	}
	var abs func(e ast.Expr) ast.Expr
	abs = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
				// sqrt of a positive rational square is that rational.
				if c, ok := extractNumericConstant(n.Args[0]); ok {
					if r, okR := exactRationalSqrt(c); okR {
						return ast.NewNumberLiteral(r)
					}
				}
			}
			return atom(n)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				lit, ok := extractSimpleRationalLiteral(n.Right)
				if !ok || lit == nil || !lit.IsInt() {
					return atom(n)
				}
				// sqrt(B)^n = B^(n div 2) * sqrt(B)^(n mod 2) for an integer n.
				if call, isCall := n.Left.(*ast.CallExpr); isCall && call.Callee != nil &&
					strings.EqualFold(call.Callee.Name, "sqrt") && len(call.Args) == 1 && lit.Num().IsInt64() {
					k := lit.Num().Int64()
					q, r := k/2, k%2
					if r < 0 {
						q, r = q-1, r+2
					}
					if q != 0 {
						out := ast.Expr(ast.NewPower(abs(call.Args[0]), itsNum(q)))
						if r == 1 {
							out = ast.NewMul(out, abs(call))
						}
						return out
					}
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: abs(n.Left), Right: abs(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: abs(n.Expr)}
		case *ast.Symbol:
			if n.Name != variable {
				// Every parameter is opaque: the builder reads e as Euler's number and prints pi as c1.
				return atom(n)
			}
		}
		return cloneExprAST(e)
	}
	abstracted := abs(answer)
	if failed {
		return "", false
	}
	b := NewFieldBuilderWithParams(variable, syms)
	rf, err := b.BuildNormalized(abstracted)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return "", false
	}
	parsed, perr := parseStandaloneExpr(rf.Simplify().String())
	if perr != nil || parsed == nil {
		return "", false
	}
	for _, s := range syms {
		parsed = substituteSymbolAST(parsed, s, val[s])
	}
	return strings.TrimSpace(formatExpr(parsed)), true
}

func itsIsParam(name string, params []string) bool {
	for _, p := range params {
		if p == name {
			return true
		}
	}
	return false
}

// inverseTrigSubstitutionFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseTrigSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	var answer, imgText string
	var ver *VerificationResult
	ok := false
	// Polylogarithm answers carry branch cuts the complex-AD samples do not see on the real axis: the whole
	// candidate is checked there before it is taken, the term-by-term one piece by piece (below).
	realAxisOK := func(candidate string) bool {
		return !strings.Contains(candidate, "polylog") ||
			!bppfRefutedOnRealAxis("inverse-trig-substitution", expr, candidate, variable, opts, parsed)
	}
	if itsLinearSplitApplies(parsed, variable) {
		// (f+g*x+h*x^2+i*x^3)*(a+b*arcsin(c*x))/(d+e*x)^3 (RUBI batch 24, 5.1.2 rows 110-111): the integral is
		// linear in the polynomial's coefficients, and one piece per term keeps four parameters out of the
		// theta-image's field (integrateByLinearTerms). A piece without the inverse call goes to an ordinary
		// request. The sum is certified against the ORIGINAL integrand; a piece that declines falls back to
		// the whole integrand.
		// The real-axis check runs on each polylogarithm piece against its own term (a sum of real-axis
		// antiderivatives of the terms is one of the sum, by linearity); the sum itself may carry a root-sum
		// piece from an ordinary request, which that check cannot read.
		total, okL := integrateByLinearTerms(parsed, variable, func(term string) (string, bool) {
			piece, okP := inverseTrigSubstitutionPiece(term, variable, params)
			if !okP {
				return "", false
			}
			if strings.Contains(piece, "polylog") {
				pt, errs := parser.Parse(term)
				if len(errs) > 0 || pt == nil || bppfRefutedOnRealAxis("inverse-trig-substitution", term, piece, variable, opts, pt) {
					return "", false
				}
			}
			return piece, true
		})
		if okL {
			if v, okV := inverseTrigSubstitutionCheck(expr, total, variable); okV {
				answer, ver, imgText, ok = total, v, "term by term", true
			}
		}
	}
	if !ok {
		if whole, v, img, okW := inverseTrigSubstitutionAnswer(expr, variable, params); okW && realAxisOK(whole) {
			answer, ver, imgText, ok = whole, v, img, true
		}
	}
	if !ok {
		return nil, false
	}
	reason := "Inverse-trig substitution: theta = F(u) with u affine in x, x = (U(theta)-beta)/alpha and the " +
		"radicals of F' written through theta on the principal range (NIST Handbook Table 4.16.3, 4.24.7-4.24.12), " +
		"a locally constant unit carrying any other radicand proportional to rho(u) (Corless-Jeffrey 1996, Thm 5); " +
		"int f dx = H(theta) (chain rule, Bronstein, Symbolic Integration I, Lemma 3.2.2), trig of integer multiples " +
		"of theta written back by de Moivre (NIST Handbook 4.14.1-4.14.2); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Inverse-Trig Substitution")
	traceAddStepBoth(structured, user, "Method", "Substituted theta for the inverse circular call.", imgText)
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	if ver != nil {
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
	}
	tracePopBoth(structured, user)
	if ver == nil || !ver.Certifies() {
		// Reached only after a both-sign complex Match against the original integrand.
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "inverse-trig-substitution",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	result.Certificate.TraceEntries = len(result.Trace)
	return result, true
}
