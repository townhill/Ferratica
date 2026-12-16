package polynomial

// Nested monomial radicals and shifted binomials (RUBI 1.1.3 special parametric rows whose RUBI answer is
// elliptic), reduced to the symbolic-binomial Gauss 2F1 of integrate_binomial_hypergeometric.go.
// Post-failure route, outermost request only.
//
// CLASS A (affine shift). The integrand is built from ONE affine base L = c + d*x (d != 0, c != 0) and bare
// powers of x: f(x) = g(L, x). With s = L and x = (s - c)/d, int f dx = (1/d) int g(s, (s-c)/d) ds. The image
// terms are C s^m (A + B s^n)^p, e.g. 1/sqrt(a + b (c+d x)^4) and x/sqrt(a + b (c+d x)^4) (RUBI 1.1.3).
// Declined when x stays inside a logarithm or an inverse function (quadradShiftLeavesInverseArgument).
//
// CLASS B (monomial radicals). A power (c x^m)^r, r not an integer, or sqrt(c x^m) is K x^(m r) with
//     K = (c x^m)^r / x^(m r)   (principal powers),
// and D K/D x = 0: K is LOCALLY CONSTANT (the unwinding number, Corless-Jeffrey Thm 5: (c x^m)^r =
// c^r x^(m r) exp(2 pi i r K(...))). It is therefore carried as a fresh PARAMETER symbol through the
// reduction and replaced by its defining ratio in the answer, never rewritten as c^r times a unit.
// Fractional powers x^(p/D) are removed by x = w^D (w = x^(1/D) principal, w^D = x exactly, so
// d/dx H(x^(1/D)) = H'(w) (1/D) x^(1/D - 1) = g(w^D) as w^(D-1) x^(1/D-1) = 1 for the principal powers).
// The image terms are again C w^m (A + B K w^n)^p, e.g. sqrt(a + b (c x^2)^(3/2)) -> sqrt(a + b K x^3),
// x sqrt(a + b sqrt(c x^3)) -> 2 w^3 sqrt(a + b K w^3), x = w^2.
//
// MATHEMATICS. The image is integrated by the existing one-base binomial builder
// (symbolicBinomial2F1Candidate: Hypergeometric2F1(s, -p, s+1, -B w^n/A) with s = (m+1)/n, certified by the
// complex-AD verifier, Chebyshev's criterion: it declines the elementary members) and, for an elementary
// piece, by a nested request of the full pipeline. The answer is the 2F1 form (NIST Handbook 15.2.1, 15.5.1),
// an elliptic integral in disguise for (n, p) = (4, -1/2), (3, 1/2): the antiderivative class is the same
// as RUBI's Legendre form (NIST 19.2, 19.29), obtained here without a second elliptic engine.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides, then the
// real-axis check. A decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const quadradMaxK = 2

// quadradImage is an integral reduced to a variable w: int f dx = scale * H(back(x)).
type quadradImage struct {
	g      ast.Expr // the integrand in w
	w      string
	scale  ast.Expr // factor outside H
	back   func(ast.Expr) ast.Expr
	params []string
}

func quadradBinomialFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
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
	var images []*quadradImage
	if img, ok := quadradAffineImage(parsed, variable, params); ok {
		images = append(images, img)
	}
	if img, ok := quadradMonomialImage(parsed, variable, params); ok {
		images = append(images, img)
	}
	for _, img := range images {
		answer, ok := quadradSolveImage(img, opts)
		if !ok {
			continue
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			quadradTrace("binomial image not certified on %q: %s (%s)", expr, answer, ver.Details)
			continue
		}
		if w, bad := radicalRelationDefect(answer, variable, params); bad {
			quadradTrace("binomial image radical relation defect on %q: %s", expr, w)
			continue
		}
		okReal, why := lpRealAxisAccept(expr, answer, variable)
		if !okReal && why != lpNoRealSample {
			quadradTrace("binomial image real axis refused on %q: %s", expr, why)
			continue
		}
		reason := "Locally constant unit K = (c x^m)^r/x^(m r) (Corless-Jeffrey) or the affine shift s = c + d x, then x = w^D, the image " +
			"C w^m (A + B w^n)^p integrated by the one-base binomial 2F1 (NIST Handbook 15.2.1, 15.5.1; elliptic for (n, p) = (4, -1/2), (3, 1/2)). " +
			"The answer was checked against the original integrand."
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		return sfbpOutcome(expr, variable, opts, user, answer, ver, "quadratic-radicals-binomial", "Monomial Radicals and Shifted Binomials, 2F1", reason), true
	}
	return nil, false
}

// quadradSolveImage integrates the image term by term and writes the answer back in x.
func quadradSolveImage(img *quadradImage, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	solve := func(text string) (string, bool) { return quadradSolvePiece(text, img, opts) }
	whole := sfbpKey(img.g)
	text, okW := solve(whole)
	if !okW {
		if text, okW = integrateByLinearTerms(img.g, img.w, solve); !okW {
			return "", false
		}
	}
	h, okP := sfbpParse(text)
	if !okP {
		return "", false
	}
	total := ast.Expr(ast.NewMul(cloneExprAST(img.scale), img.back(h)))
	eng := &sfbpEngine{variable: img.w, params: img.params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return eng.display(total), true
}

// quadradSolvePiece: the binomial 2F1 first (it declines the elementary members), then a nested request.
func quadradSolvePiece(text string, img *quadradImage, opts *IntegrateOptions) (string, bool) {
	piece, ok := sfbpParse(text)
	if !ok {
		return "", false
	}
	if ans, _, okB := symbolicBinomial2F1Candidate(piece, img.w); okB && ans != "" {
		return ans, true
	}
	return postFailureFormula(integrateInnerOutcomeWith(text, img.w, img.params, func(inner *IntegrateOptions) {
		if opts != nil {
			if inherit := inheritRequestLimits(opts); inherit != nil {
				inherit(inner)
			}
		}
		inner.nestedWork = true
	}))
}

// ---- class A: the affine shift ----

// quadradAffineBase finds the single affine base c + d x (c, d free of x, neither literally zero) of a power.
func quadradAffineBase(e ast.Expr, x string) (base ast.Expr, ok bool) {
	var found []ast.Expr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, x) {
				if _, isSym := v.Left.(*ast.Symbol); !isSym {
					if c0, c1, okL := quadradLinear(v.Left, x); okL && !quadradIsZero(c0) && !quadradIsZero(c1) {
						found = append(found, v.Left)
					}
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && v.Callee.Name == "sqrt" && len(v.Args) == 1 && containsVariable(v.Args[0], x) {
				if c0, c1, okL := quadradLinear(v.Args[0], x); okL && !quadradIsZero(c0) && !quadradIsZero(c1) {
					found = append(found, v.Args[0])
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	// The shift base is the one contained in the others' arguments: take the innermost affine base.
	var pick ast.Expr
	for _, f := range found {
		if pick == nil || len(sfbpKey(f)) < len(sfbpKey(pick)) {
			pick = f
		}
	}
	return pick, pick != nil
}

func quadradIsZero(e ast.Expr) bool {
	r, ok := ratOfExpr(e)
	return ok && r.Sign() == 0
}

// quadradReplaceKey replaces every subtree whose printed form is key by repl.
func quadradReplaceKey(e ast.Expr, key string, repl ast.Expr) ast.Expr {
	if sfbpKey(e) == key {
		return cloneExprAST(repl)
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: quadradReplaceKey(n.Left, key, repl), Right: quadradReplaceKey(n.Right, key, repl)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: quadradReplaceKey(n.Expr, key, repl)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = quadradReplaceKey(a, key, repl)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// quadradShiftLeavesInverseArgument reports whether x is left inside the argument of a logarithm or of an
// inverse trigonometric or hyperbolic function once the affine base is written s. Such an image is not of
// CLASS A: no piece with the function is C s^m (A + B s^n)^p, so only the nested request could answer it, and
// that request gets the integrand back one translation away. log and the inverse functions have no addition
// formula that would take the shift out of the argument; exp and the trigonometric functions have one, so they
// stay. Over the RUBI rows that reach the route this declined no answered image (Ferratica-8rv3v).
func quadradShiftLeavesInverseArgument(g ast.Expr, x string) bool {
	switch n := g.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && containsVariable(n, x) {
			name := strings.ToLower(n.Callee.Name)
			if name == "log" || name == "ln" || lbptInverseCallNames[name] || branchAuditInverseCalls[name] {
				return true
			}
		}
		return slices.ContainsFunc(n.Args, func(arg ast.Expr) bool { return quadradShiftLeavesInverseArgument(arg, x) })
	case *ast.BinaryExpr:
		return quadradShiftLeavesInverseArgument(n.Left, x) || quadradShiftLeavesInverseArgument(n.Right, x)
	case *ast.UnaryExpr:
		return quadradShiftLeavesInverseArgument(n.Expr, x)
	}
	return false
}

func quadradAffineImage(parsed ast.Expr, x string, params []string) (*quadradImage, bool) {
	base, ok := quadradAffineBase(parsed, x)
	if !ok {
		return nil, false
	}
	c0, c1, _ := quadradLinear(base, x)
	s := freshVariableName("qds", parsed)
	sv := ast.NewVar(s)
	g := quadradReplaceKey(parsed, sfbpKey(base), sv)
	if quadradShiftLeavesInverseArgument(g, x) {
		return nil, false
	}
	if containsVariable(g, x) {
		xs := ast.NewDiv(ast.NewSub(cloneExprAST(sv), cloneExprAST(c0)), cloneExprAST(c1))
		g = substituteSymbolAST(g, x, xs)
	}
	if !quadradImageRadicalsAreBinomial(g, s) {
		return nil, false
	}
	baseCopy := cloneExprAST(base)
	return &quadradImage{
		g:      g,
		w:      s,
		scale:  ast.NewDiv(sfbpOne(), cloneExprAST(c1)),
		back:   func(h ast.Expr) ast.Expr { return substituteSymbolAST(h, s, baseCopy) },
		params: params,
	}, true
}

// ---- class B: monomial radicals ----

// quadradMonomial reads c * x^m (c free of x, m a nonzero integer).
func quadradMonomial(e ast.Expr, x string) (c ast.Expr, m int, ok bool) {
	nums, dens, sign := collectMulFactors(e)
	var coef []ast.Expr
	if sign < 0 {
		coef = append(coef, quadradInt(-1))
	}
	apply := func(f ast.Expr, sgn int) bool {
		if !containsVariable(f, x) {
			if sgn > 0 {
				coef = append(coef, f)
			} else {
				coef = append(coef, ast.NewDiv(sfbpOne(), f))
			}
			return true
		}
		if s, isSym := f.(*ast.Symbol); isSym && s.Name == x {
			m += sgn
			return true
		}
		if b, isB := f.(*ast.BinaryExpr); isB && b.Op == ast.BinaryPow {
			if s, isSym := b.Left.(*ast.Symbol); isSym && s.Name == x {
				if k, okK := sfbpSmallInteger(b.Right); okK {
					m += sgn * int(k)
					return true
				}
			}
		}
		return false
	}
	for _, f := range nums {
		if !apply(f, 1) {
			return nil, 0, false
		}
	}
	for _, f := range dens {
		if !apply(f, -1) {
			return nil, 0, false
		}
	}
	if m == 0 {
		return nil, 0, false
	}
	if len(coef) == 0 {
		return sfbpOne(), m, true
	}
	return multiplyExprs(coef), m, true
}

// quadradMonoRewrite replaces each (c x^m)^r (r not an integer, c != 1 or m not 1) by K_i x^(m r).
func quadradMonoRewrite(e ast.Expr, x string, ks *[]quadradUnit, prefix string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ok := quadradMonoRewrite(n.Expr, x, ks, prefix)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, ok
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 {
			if r, done := quadradMonoNode(n.Args[0], big.NewRat(1, 2), e, x, ks, prefix); done {
				return r, true
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			v, ok := quadradMonoRewrite(a, x, ks, prefix)
			if !ok {
				return nil, false
			}
			args[i] = v
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, okR := ratOfExpr(n.Right); okR && !r.IsInt() {
				if repl, done := quadradMonoNode(n.Left, r, e, x, ks, prefix); done {
					return repl, true
				}
			}
		}
		l, okL := quadradMonoRewrite(n.Left, x, ks, prefix)
		r, okR := quadradMonoRewrite(n.Right, x, ks, prefix)
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, okL && okR
	}
	return e, true
}

// quadradUnit is a locally constant unit K = (c x^m)^r / x^(m r) carried as a parameter symbol.
type quadradUnit struct {
	name string
	node ast.Expr // the power as written
	xpow *big.Rat // m r
}

// quadradMonoNode handles base^r when base is a monomial; done=false when base is not (recurse instead).
func quadradMonoNode(base ast.Expr, r *big.Rat, node ast.Expr, x string, ks *[]quadradUnit, prefix string) (ast.Expr, bool) {
	if !containsVariable(base, x) {
		return nil, false
	}
	_, m, ok := quadradMonomial(base, x)
	if !ok {
		return nil, false
	}
	xp := new(big.Rat).Mul(big.NewRat(int64(m), 1), r)
	key := sfbpKey(node)
	name := ""
	for _, k := range *ks {
		if sfbpKey(k.node) == key {
			name = k.name
		}
	}
	if name == "" {
		if len(*ks) >= quadradMaxK {
			return nil, false
		}
		name = fmt.Sprintf("%s%d", prefix, len(*ks)+1)
		*ks = append(*ks, quadradUnit{name: name, node: cloneExprAST(node), xpow: xp})
	}
	return ast.NewMul(ast.NewVar(name), quadradXPower(x, xp)), true
}

func quadradXPower(x string, e *big.Rat) ast.Expr {
	if e.IsInt() {
		if e.Cmp(big.NewRat(1, 1)) == 0 {
			return ast.NewVar(x)
		}
		return ast.NewPower(ast.NewVar(x), ast.NewInteger(new(big.Int).Set(e.Num())))
	}
	return ast.NewPower(ast.NewVar(x), ast.NewDiv(ast.NewInteger(new(big.Int).Set(e.Num())), ast.NewInteger(new(big.Int).Set(e.Denom()))))
}

// quadradRootExponents rewrites x^(q) as w^(D q) and x as w^D; returns D.
func quadradDenominator(e ast.Expr, x string) (int64, bool) {
	d := int64(1)
	ok := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if s, isSym := v.Left.(*ast.Symbol); isSym && s.Name == x {
					r, okR := ratOfExpr(v.Right)
					if !okR || !r.Denom().IsInt64() {
						ok = false
						return
					}
					q := r.Denom().Int64()
					d = d / quadradGCD(d, q) * q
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
	return d, ok && d <= 12
}

func quadradGCD(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// quadradToW rewrites x^q as w^(D q) and the bare x as w^D.
func quadradToW(e ast.Expr, x, w string, d int64) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == x {
			return ast.NewPower(ast.NewVar(w), ast.NewInteger(big.NewInt(d)))
		}
		return e
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: quadradToW(n.Expr, x, w, d)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = quadradToW(a, x, w, d)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if s, isSym := n.Left.(*ast.Symbol); isSym && s.Name == x {
				if r, ok := ratOfExpr(n.Right); ok {
					return quadradXPowerVar(w, new(big.Rat).Mul(r, big.NewRat(d, 1)))
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: quadradToW(n.Left, x, w, d), Right: quadradToW(n.Right, x, w, d)}
	}
	return e
}

func quadradXPowerVar(w string, e *big.Rat) ast.Expr { return quadradXPower(w, e) }

func quadradMonomialImage(parsed ast.Expr, x string, params []string) (*quadradImage, bool) {
	prefix := freshVariableName("qdK", parsed)
	var units []quadradUnit
	g, ok := quadradMonoRewrite(parsed, x, &units, prefix)
	if !ok || len(units) == 0 {
		return nil, false
	}
	d, okD := quadradDenominator(g, x)
	if !okD {
		return nil, false
	}
	w := x
	scale := sfbpOne()
	var back func(ast.Expr) ast.Expr
	if d > 1 {
		w = freshVariableName("qdw", parsed)
		g = quadradToW(g, x, w, d)
		g = ast.NewMul(ast.NewMul(quadradInt(d), ast.NewPower(ast.NewVar(w), quadradInt(d-1))), g)
		root := ast.NewPower(ast.NewVar(x), ast.NewDiv(sfbpOne(), quadradInt(d)))
		back = func(h ast.Expr) ast.Expr { return substituteSymbolAST(h, w, root) }
	} else {
		back = func(h ast.Expr) ast.Expr { return h }
	}
	eparams := append([]string(nil), params...)
	unitsCopy := append([]quadradUnit(nil), units...)
	for _, u := range units {
		eparams = append(eparams, u.name)
	}
	outer := back
	back = func(h ast.Expr) ast.Expr {
		h = outer(h)
		for _, u := range unitsCopy {
			val := ast.NewDiv(cloneExprAST(u.node), quadradXPower(x, u.xpow))
			h = substituteSymbolAST(h, u.name, val)
		}
		return h
	}
	return &quadradImage{g: g, w: w, scale: scale, back: back, params: eparams}, true
}

// quadradImageRadicalsAreBinomial reports that every base of the image under a non-integer or symbolic
// power (or a sqrt) is the variable w itself or a binomial A + B*w^n. That is CLASS A as stated at the top
// of this file: image terms C s^m (A + B s^n)^p. Every integrand with an affine base is formally g(L, x),
// so without this test the route claimed (d+e*x)^m*(f+g*x)*sqrt(a+b*x+c*x^2) too, whose shifted radicand
// is a trinomial in s, and sent the image to the nested pipeline: RUBI 1.2.1.4 rows 944-953 went from a
// decline within seconds to a run past ten minutes in the exact core (Ferratica-hu96l).
func quadradImageRadicalsAreBinomial(g ast.Expr, w string) bool {
	ok := true
	check := func(base ast.Expr) {
		if s, isSym := base.(*ast.Symbol); isSym && s.Name == w {
			return
		}
		if _, _, _, _, _, okB := parseBinomialBase(base, w); !okB {
			ok = false
		}
	}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if !ok || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, w) {
				if r, isRat := ratOfExpr(v.Right); !isRat || !r.IsInt() {
					check(v.Left)
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && v.Callee.Name == "sqrt" && len(v.Args) == 1 && containsVariable(v.Args[0], w) {
				check(v.Args[0])
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(g)
	return ok
}
