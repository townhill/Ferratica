package polynomial

// Products of half-integer powers of quadratics in x^2 (RUBI 1.1.2.3 special parametric rows), reduced to
// Legendre F, E, Pi. Post-failure route, outermost request only.
//
// CLASS. f(x) = R(x^2) * prod_{i=1..n} (p_i + q_i x^2)^(k_i/2), k_i odd, n = 2 or 3, R rational in x^2 with
// parameters in its coefficients (poles (a + b x^2)^(-m), a pole base may or may not be one of the radical
// bases). With u = x^2 the radicand of f dx = F(u) du/(2 sqrt(u)) is u*B_1(u)*...*B_n(u): a cubic (n = 2) or a
// quartic (n = 3) in u, genus 1.
//
// MATHEMATICS (NIST Handbook chapter 19: 19.2.4, 19.2.5, 19.2.7 Legendre forms; 19.29 reduction of an integral
// on a cubic/quartic; the chart below is derived here and checked by the tests against numerical quadrature).
//  1. Pair the branch points u = 0 and u = r_1 = -p_1/q_1 and send them to t = +1, t = -1 by the AFFINE map
//        t = 1 + 2 q_1 u/p_1,   u = s (t - 1),   s = p_1/(2 q_1),   B_1 = (p_1/2)(1 + t),
//     then u B_1 = -(s p_1/2) cos(theta)^2 for t = sin(theta): the pair is x sqrt(B_1) = eps C cos(theta) with
//     C^2 = -s p_1/2 and eps = +-1 LOCALLY CONSTANT (its square is constant). No root of unity enters.
//  2. Let theta = arcsin(t(x^2)); theta' = t'(x)/sqrt(1 - t^2) = (2x/s)/sqrt(1 - t^2), and cos(theta) is the
//     principal sqrt(1 - t^2). The integrand is f = R1(u) sqrt(B_1) prod_{i>1} sqrt(B_i) with R1 the rational
//     factor (integer parts of the exponents). Then
//        f / theta' = eps C (s/2) R1 prod_{i>1} sqrt(B_i) cos^2(theta)/u = eps C g(theta),
//        g(theta) = -(1/2) (1 + sin theta) R1(u) prod_{i>1} sqrt(B_i(u)),   u = s (sin theta - 1),
//     a rational function of sin(theta) times ONE (n = 2) or TWO (n = 3) square roots of linear forms in
//     sin(theta): exactly the class of the trigonometric elliptic engines (integrate_trig_elliptic.go mode
//     "sin", resp. integrate_trig_elliptic_tworad.go, quartic y^2 = (1-t^2) x1 x2).
//  3. With G' = g the answer is  x sqrt(B_1) / sqrt(1 - t^2) * G(arcsin t)  = eps C G(theta(x)): the prefactor
//     is eps C, locally constant, so F' = eps C g(theta) theta' = f POINTWISE. The VALUE can jump where
//     |t| = 1 or the amplitude folds, as RUBI's answers do (Corless-Jeffrey: the unit is kept as written).
//  Parameters of either sign need no case split: every identity is analytic in the parameters.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides, then the
// real-axis check. A decline is "not handled", never a verdict. The first radical is paired; if the engines
// decline, the next one is tried (at most n pairings).

import (
	"fmt"
	"math/big"
	"os"

	"ferratica/ast"
	"ferratica/parser"
)

// quadradAtom is one radical base p + q*u (u = x^2) with the exponent k/2, k odd.
type quadradAtom struct {
	p, q ast.Expr
	key  string
}

// quadradData is the integrand split into its rational part f1(u) and the odd radical atoms.
type quadradData struct {
	f1     ast.Expr // the integrand with every odd radical B^(k/2) replaced by B^((k-1)/2), in the symbol uName
	atoms  []quadradAtom
	uName  string
	consts map[string]ast.Expr // stand-in symbol -> the x-free radical it stands for
}

func quadradInt(n int64) ast.Expr { return ast.NewInteger(big.NewInt(n)) }

// quadradToU rewrites x^(2m) as u^m; a bare x or an odd power of x declines.
func quadradToU(e ast.Expr, x, u string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == x {
			return nil, false
		}
		return e, true
	case *ast.NumberLiteral:
		return e, true
	case *ast.UnaryExpr:
		inner, ok := quadradToU(n.Expr, x, u)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			v, ok := quadradToU(a, x, u)
			if !ok {
				return nil, false
			}
			args[i] = v
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if s, isSym := n.Left.(*ast.Symbol); isSym && s.Name == x {
				k, ok := sfbpSmallInteger(n.Right)
				if !ok || k%2 != 0 {
					return nil, false
				}
				if k/2 == 1 {
					return ast.NewVar(u), true
				}
				return ast.NewPower(ast.NewVar(u), quadradInt(k/2)), true
			}
		}
		l, okL := quadradToU(n.Left, x, u)
		r, okR := quadradToU(n.Right, x, u)
		if !okL || !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	}
	return nil, false
}

// quadradLinear reads e as c0 + c1*u with u-free c0, c1 (AST coefficients).
func quadradLinear(e ast.Expr, u string) (c0, c1 ast.Expr, ok bool) {
	zero := quadradInt(0)
	if !containsVariable(e, u) {
		return e, zero, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return zero, quadradInt(1), true
	case *ast.UnaryExpr:
		a, b, ok := quadradLinear(n.Expr, u)
		if !ok {
			return nil, nil, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return ast.NewMul(quadradInt(-1), a), ast.NewMul(quadradInt(-1), b), true
		case ast.UnaryPlus:
			return a, b, true
		}
	case *ast.BinaryExpr:
		return quadradLinearBinary(n, u)
	}
	return nil, nil, false
}

func quadradLinearBinary(n *ast.BinaryExpr, u string) (c0, c1 ast.Expr, ok bool) {
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		a0, a1, okA := quadradLinear(n.Left, u)
		b0, b1, okB := quadradLinear(n.Right, u)
		if !okA || !okB {
			return nil, nil, false
		}
		if n.Op == ast.BinaryAdd {
			return ast.NewAdd(a0, b0), ast.NewAdd(a1, b1), true
		}
		return ast.NewSub(a0, b0), ast.NewSub(a1, b1), true
	case ast.BinaryMul:
		if !containsVariable(n.Left, u) {
			b0, b1, ok := quadradLinear(n.Right, u)
			return ast.NewMul(n.Left, b0), ast.NewMul(cloneExprAST(n.Left), b1), ok
		}
		if !containsVariable(n.Right, u) {
			a0, a1, ok := quadradLinear(n.Left, u)
			return ast.NewMul(a0, n.Right), ast.NewMul(a1, cloneExprAST(n.Right)), ok
		}
	case ast.BinaryDiv:
		if !containsVariable(n.Right, u) {
			a0, a1, ok := quadradLinear(n.Left, u)
			return ast.NewDiv(a0, n.Right), ast.NewDiv(a1, cloneExprAST(n.Right)), ok
		}
	}
	return nil, nil, false
}

// quadradSplitRadicals replaces each odd radical by its integer part and collects the atoms. sign is -1 inside
// a denominator: a node B^r there contributes B^(-r), so its effective exponent is e = sign*r, and with
// e = j + 1/2 (j an integer) the node is replaced by B^(sign*j) (the factor sqrt(B) goes to the image).
func quadradSplitRadicals(e ast.Expr, u string, sign int, atoms *[]quadradAtom) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ok := quadradSplitRadicals(n.Expr, u, sign, atoms)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 && containsVariable(n.Args[0], u) {
			return quadradAtomNode(n.Args[0], 1, sign, u, atoms)
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			if containsVariable(a, u) {
				return nil, false // a radical (or the variable) inside another call
			}
			args[i] = a
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		return quadradSplitBinary(n, u, sign, atoms)
	}
	return e, true
}

func quadradSplitBinary(n *ast.BinaryExpr, u string, sign int, atoms *[]quadradAtom) (ast.Expr, bool) {
	switch n.Op {
	case ast.BinaryPow:
		if containsVariable(n.Left, u) {
			if r, ok := ratOfExpr(n.Right); ok && !r.IsInt() {
				if r.Denom().Cmp(big.NewInt(2)) != 0 || !r.Num().IsInt64() {
					return nil, false
				}
				return quadradAtomNode(n.Left, r.Num().Int64(), sign, u, atoms)
			}
			// an integer power of a base that holds a radical would flip the sign of its atoms: not read
			if _, ok := sfbpSmallInteger(n.Right); !ok || quadradHasRadical(n.Left, u) {
				return nil, false
			}
		}
	case ast.BinaryDiv:
		l, okL := quadradSplitRadicals(n.Left, u, sign, atoms)
		r, okR := quadradSplitRadicals(n.Right, u, -sign, atoms)
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, okL && okR
	}
	l, okL := quadradSplitRadicals(n.Left, u, sign, atoms)
	r, okR := quadradSplitRadicals(n.Right, u, sign, atoms)
	return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, okL && okR
}

func quadradHasRadical(e ast.Expr, u string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); (!ok || !r.IsInt()) && containsVariable(v.Left, u) {
					found = true
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && v.Callee.Name == "sqrt" && len(v.Args) == 1 && containsVariable(v.Args[0], u) {
				found = true
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// quadradAtomNode handles base^(k/2), k odd, at sign: base must be linear in u.
func quadradAtomNode(base ast.Expr, k int64, sign int, u string, atoms *[]quadradAtom) (ast.Expr, bool) {
	if k%2 == 0 || quadradHasRadical(base, u) {
		return nil, false
	}
	p, q, ok := quadradLinear(base, u)
	if !ok || quadradIsZero(q) {
		return nil, false
	}
	key := sfbpKey(base)
	for _, a := range *atoms {
		if a.key == key {
			return nil, false // two nodes on one base: not read
		}
	}
	*atoms = append(*atoms, quadradAtom{p: quadradFold(p), q: quadradFold(q), key: key})
	// effective exponent e = sign*k/2 = j + 1/2, so j = (sign*k - 1)/2; the node becomes B^(sign*j)
	j := (int64(sign)*k - 1) / 2
	m := int64(sign) * j
	if m == 0 {
		return sfbpOne(), true
	}
	return ast.NewPower(cloneExprAST(base), quadradInt(m)), true
}

// quadradRead decomposes the parsed integrand; ok only for the class of the file comment.
func quadradRead(parsed ast.Expr, x string, params []string) (*quadradData, bool) {
	u := freshVariableName("qdu", parsed)
	for _, p := range params {
		if p == u {
			return nil, false
		}
	}
	// x-free radicals of the parameters (sqrt(b^2 - 4 a c) in RUBI's 1.1.2.3 rows) are independent generators
	// of the coefficient field for the exact reduction: stand-in symbols, put back in the answer. The
	// reduction proves identities for generic values, hence for the values with their defining relation; the
	// route's certificate is the complex-AD check on the original integrand.
	consts := map[string]ast.Expr{}
	parsed = quadradStandIns(parsed, x, u, consts)
	inU, ok := quadradToU(parsed, x, u)
	if !ok {
		return nil, false
	}
	var atoms []quadradAtom
	f1, ok := quadradSplitRadicals(inU, u, 1, &atoms)
	if !ok || len(atoms) < 2 || len(atoms) > 3 {
		return nil, false
	}
	return &quadradData{f1: f1, atoms: atoms, uName: u, consts: consts}, true
}

// quadradShape is the cheap necessary test: x^even only and at least two radicals of x.
func quadradShape(e ast.Expr, x string) bool {
	radicals := 0
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() && containsVariable(v.Left, x) {
					radicals++
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && v.Callee.Name == "sqrt" && len(v.Args) == 1 && containsVariable(v.Args[0], x) {
				radicals++
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return radicals >= 2
}

func quadradFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "quadrad-elliptic: nested/frames on %q\n", expr)
		}
		return nil, false
	}
	return quadradAnswerOutcome(expr, variable, failed, opts, user)
}

// quadradAnswerOutcome is the route proper, without the outermost-request gate: the callers that already ran the gate
// themselves (integrate_quartic_elliptic_b21d_*.go, whose own frame check admits the parameter-radical image) call it.
func quadradAnswerOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !quadradShape(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	data, ok := quadradRead(parsed, variable, params)
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "quadrad-elliptic: read %v on %q\n", ok, expr)
	}
	if !ok {
		return nil, false
	}
	charts := len(data.atoms)
	if charts == 3 {
		charts = 6 // three odd charts, then three pair charts
	}
	// Pass 1: candidates that also evaluate on the real axis at a fixed positive parameter set; the others are
	// deferred (their amplitude leaves the evaluator's range there) and tried only if pass 1 finds nothing.
	type candidate struct {
		chart  int
		answer string
	}
	var deferred []candidate
	try := func(c candidate) *IntegrationOutcome {
		if at, jumps := quadradJumps(expr, c.answer, variable, data); jumps {
			quadradTrace("answer jumps at x = %v on %q (chart %d): rejected", at, expr, c.chart)
			return nil
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, c.answer, variable)
		if !ver.Certifies() {
			quadradTrace("not certified on %q (chart %d): %s (%s)", expr, c.chart, c.answer, ver.Details)
			return nil
		}
		if w, bad := radicalRelationDefect(c.answer, variable, params); bad {
			quadradTrace("radical relation defect on %q: %s", expr, w)
			return nil
		}
		// The complex-point certificate decides the derivative. The real-axis check can only refute, or be
		// undecidable where the evaluator cannot continue the answer past a real pole of the integrand (Pi
		// beyond its singularity) or at one of the verifier's parameter sets.
		okReal, why := lpRealAxisAccept(expr, c.answer, variable)
		if okReal || why == lpNoRealSample {
			return quadradOutcome(expr, variable, opts, user, c.answer, ver, failed)
		}
		quadradTrace("real axis refused on %q: %s", expr, why)
		return nil
	}
	for chart := 0; chart < charts; chart++ {
		for _, answer := range quadradAnswers(data, chart, variable, params, opts) {
			c := candidate{chart, answer}
			if !quadradRealEvaluable(answer, variable, params) {
				deferred = append(deferred, c)
				continue
			}
			if out := try(c); out != nil {
				return out, true
			}
		}
	}
	for _, c := range deferred {
		if out := try(c); out != nil {
			return out, true
		}
	}
	return nil, false
}

func quadradTrace(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "quadrad-elliptic: "+format+"\n", args...)
	}
}

func quadradOutcome(expr, variable string, opts *IntegrateOptions, user Tracer, answer string, ver *VerificationResult, failed *IntegrationOutcome) *IntegrationOutcome {
	reason := "u = x^2, affine chart t = sin(theta) of the cubic/quartic u*prod(p_i + q_i u) to Legendre form (NIST Handbook 19.2.4, " +
		"19.2.5, 19.2.7, 19.29), reduced to F, E, Pi by the exact trigonometric elliptic engines; the locally constant pair " +
		"x*sqrt(B)/cos(theta) is kept as written. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "quadratic-radicals-elliptic", "Quadratic Radicals in x^2, Elliptic Reduction", reason)
}

// quadradFold removes the 0 and 1 that quadradLinear leaves in its coefficients (x + 0, x*1, x/1, 0*x).
func quadradFold(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: quadradFold(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = quadradFold(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		l, r := quadradFold(n.Left), quadradFold(n.Right)
		lz, rz := quadradIsZero(l), quadradIsZero(r)
		lo, ro := quadradIsOne(l), quadradIsOne(r)
		switch n.Op {
		case ast.BinaryAdd:
			if lz {
				return r
			}
			if rz {
				return l
			}
		case ast.BinarySub:
			if rz {
				return l
			}
		case ast.BinaryMul:
			if lz || rz {
				return quadradInt(0)
			}
			if lo {
				return r
			}
			if ro {
				return l
			}
		case ast.BinaryPow:
			if ro {
				return l
			}
		case ast.BinaryDiv:
			if lz {
				return quadradInt(0)
			}
			if ro {
				return l
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	}
	return e
}

func quadradIsOne(e ast.Expr) bool {
	r, ok := ratOfExpr(e)
	return ok && r.Cmp(big.NewRat(1, 1)) == 0
}

// quadradStandIns replaces each x-free sqrt(P) (P with symbols) by a fresh symbol recorded in consts.
func quadradStandIns(e ast.Expr, x, u string, consts map[string]ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: quadradStandIns(n.Expr, x, u, consts)}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 && !containsVariable(n.Args[0], x) {
			if _, numeric := ratOfExpr(n.Args[0]); !numeric {
				key := sfbpKey(n)
				for name, v := range consts {
					if sfbpKey(v) == key {
						return ast.NewVar(name)
					}
				}
				name := fmt.Sprintf("qdD%d", len(consts)+1)
				consts[name] = cloneExprAST(n)
				return ast.NewVar(name)
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = quadradStandIns(a, x, u, consts)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: quadradStandIns(n.Left, x, u, consts), Right: quadradStandIns(n.Right, x, u, consts)}
	}
	return e
}
