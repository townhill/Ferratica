package algebraic_test

// Independent verification of RENDERED RootSum primitives (Ferratica-gaqc).
//
// WHY THIS EXISTS. The in-pipeline gate proves an exact identity on the INTERNAL
// representation (Σ dlog(terms) = h over K). It says nothing about whether the STRING the user
// is shown denotes those terms. This repo has shipped a wrong answer whose internal verifier
// passed (∫sqrt(quadratic)/x² drops an arcsin term), so the rendered form needs its own,
// independent check.
//
// WHAT IT CHECKS. It re-parses the printed answer from scratch and differentiates it, with no
// access to any internal object:
//
//	Σ_{z: P(z) = 0} c(z)·log(v(x,z))   ↦   Σ_{z_k}  c(z_k) · v'(x,z_k) / v(x,z_k)
//
// where z_1..z_d are the complex roots of the PRINTED P, found here by Durand–Kerner rather
// than by anything in the production path.
//
// WHY FORWARD-MODE AD, NOT FINITE DIFFERENCES. Differentiating a sum of complex logarithms by
// differencing samples the log itself, so a branch crossing between x−h and x+h shows up as a
// spurious 2πi/(2h) spike; the existing cubic-root regression has to discard such samples with a
// smoothness filter and settles for ~1e-4 agreement. Differentiating by the chain rule never
// evaluates a log at all — d log(v) = v'/v is single-valued — so branch cuts are irrelevant,
// there is no step-size error, and the residual is at machine precision (~1e-9 or better). That
// makes a MISSING TERM impossible to miss, which is exactly the failure mode being guarded.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
	"ferratica/polynomial"
)

// ---------------------------------------------------------------------------
// Complex forward-mode dual numbers: (value, d/dx).
// ---------------------------------------------------------------------------

type cdual struct{ v, d complex128 }

func cdConst(c complex128) cdual { return cdual{c, 0} }

func cdAdd(a, b cdual) cdual { return cdual{a.v + b.v, a.d + b.d} }
func cdSub(a, b cdual) cdual { return cdual{a.v - b.v, a.d - b.d} }
func cdMul(a, b cdual) cdual { return cdual{a.v * b.v, a.d*b.v + a.v*b.d} }
func cdNeg(a cdual) cdual    { return cdual{-a.v, -a.d} }

func cdDiv(a, b cdual) cdual {
	return cdual{a.v / b.v, (a.d*b.v - a.v*b.d) / (b.v * b.v)}
}

func cdLog(a cdual) cdual  { return cdual{cmplx.Log(a.v), a.d / a.v} }
func cdSqrt(a cdual) cdual { s := cmplx.Sqrt(a.v); return cdual{s, a.d / (2 * s)} }

// cdCbrt is the principal cube root, with d/dx r^(1/3) = r'/(3*r^(2/3)). The cube-root
// families (y^3 = M(x)) print their radicals as cbrt(...), so the rendered-answer verifier
// needs it to re-parse them; exp(log/3) matches the principal branch the integrator prints.
func cdCbrt(a cdual) cdual {
	c := cmplx.Exp(cmplx.Log(a.v) / 3)
	return cdual{c, a.d / (3 * c * c)}
}
func cdExp(a cdual) cdual { e := cmplx.Exp(a.v); return cdual{e, e * a.d} }

func cdAtan(a cdual) cdual { return cdual{cmplx.Atan(a.v), a.d / (1 + a.v*a.v)} }

// Hyperbolic functions, so rendered answers over an exp monomial can be verified directly.
func cdSinh(a cdual) cdual { return cdual{cmplx.Sinh(a.v), cmplx.Cosh(a.v) * a.d} }
func cdCosh(a cdual) cdual { return cdual{cmplx.Cosh(a.v), cmplx.Sinh(a.v) * a.d} }
func cdSin(a cdual) cdual  { return cdual{cmplx.Sin(a.v), cmplx.Cos(a.v) * a.d} }
func cdCos(a cdual) cdual  { return cdual{cmplx.Cos(a.v), -cmplx.Sin(a.v) * a.d} }
func cdTanh(a cdual) cdual {
	c := cmplx.Cosh(a.v)
	return cdual{cmplx.Tanh(a.v), a.d / (c * c)}
}
func cdAtanh(a cdual) cdual { return cdual{cmplx.Atanh(a.v), a.d / (1 - a.v*a.v)} }
func cdAsin(a cdual) cdual {
	return cdual{cmplx.Asin(a.v), a.d / cmplx.Sqrt(1-a.v*a.v)}
}

func cdPow(a, b cdual) cdual {
	if b.d == 0 { // constant exponent: avoids log(a) and so avoids a spurious branch cut at a=0
		p := cmplx.Pow(a.v, b.v)
		return cdual{p, b.v * cmplx.Pow(a.v, b.v-1) * a.d}
	}
	p := cmplx.Pow(a.v, b.v)
	return cdual{p, p * (b.d*cmplx.Log(a.v) + b.v*a.d/a.v)}
}

// ---------------------------------------------------------------------------
// Durand–Kerner root finding, deliberately independent of production code.
// ---------------------------------------------------------------------------

// polyRootsComplex returns the deg(p) roots of coeffs[0] + coeffs[1]*t + ... (ascending).
// Durand–Kerner from a spiral start, then Newton polish. It returns an error rather than a
// low-quality answer so a verification never silently rests on garbage roots.
func polyRootsComplex(coeffs []complex128) ([]complex128, error) {
	scale := 0.0
	for _, c := range coeffs {
		if a := cmplx.Abs(c); a > scale {
			scale = a
		}
	}
	if scale == 0 {
		return nil, fmt.Errorf("the zero polynomial has no roots to find")
	}
	// Relative, not absolute: an orbit polynomial with large coefficients would keep a spurious
	// leading term under a fixed 1e-14 cut and be solved at the wrong degree.
	for len(coeffs) > 0 && cmplx.Abs(coeffs[len(coeffs)-1]) < 1e-12*scale {
		coeffs = coeffs[:len(coeffs)-1]
	}
	n := len(coeffs) - 1
	if n < 1 {
		return nil, fmt.Errorf("degree %d polynomial has no roots to find", n)
	}
	lead := coeffs[n]
	monic := make([]complex128, n+1)
	for i, c := range coeffs {
		monic[i] = c / lead
	}
	eval := func(t complex128) complex128 {
		acc := complex(0, 0)
		for i := n; i >= 0; i-- {
			acc = acc*t + monic[i]
		}
		return acc
	}
	evalD := func(t complex128) complex128 {
		acc := complex(0, 0)
		for i := n; i >= 1; i-- {
			acc = acc*t + complex(float64(i), 0)*monic[i]
		}
		return acc
	}

	roots := make([]complex128, n)
	seed := complex(0.4, 0.9)
	for i := range roots {
		roots[i] = cmplx.Pow(seed, complex(float64(i+1), 0))
	}
	for iter := 0; iter < 2000; iter++ {
		maxStep := 0.0
		for i := range roots {
			denom := complex(1, 0)
			for j := range roots {
				if i != j {
					denom *= roots[i] - roots[j]
				}
			}
			if cmplx.Abs(denom) < 1e-300 {
				denom = complex(1e-300, 0)
			}
			step := eval(roots[i]) / denom
			roots[i] -= step
			if s := cmplx.Abs(step); s > maxStep {
				maxStep = s
			}
		}
		if maxStep < 1e-15 {
			break
		}
	}
	for i := range roots { // Newton polish
		for k := 0; k < 60; k++ {
			d := evalD(roots[i])
			if cmplx.Abs(d) < 1e-300 {
				break
			}
			step := eval(roots[i]) / d
			roots[i] -= step
			if cmplx.Abs(step) < 1e-16 {
				break
			}
		}
	}
	monicScale := 1.0
	for _, c := range monic {
		if a := cmplx.Abs(c); a > monicScale {
			monicScale = a
		}
	}
	for i, r := range roots {
		if res := cmplx.Abs(eval(r)); res > 1e-8*monicScale {
			return nil, fmt.Errorf("root %d did not converge: |P(r)| = %g", i, res)
		}
	}
	return roots, nil
}

// ---------------------------------------------------------------------------
// Extracting Σ_{z: P = 0} c*log(v) blocks out of a rendered answer.
// ---------------------------------------------------------------------------

type renderedRootSum struct {
	zVar     string
	rootPoly ast.Expr // P(z), whose complex roots are summed over
	coeff    ast.Expr // c(z)
	arg      ast.Expr // v(x, z)
}

const rootSumPlaceholder = "rsq"

// extractRenderedRootSums rewrites every Σ block in s to `rsq(k)` and returns the blocks, so
// the surrounding expression can be handed to the ordinary parser. It is deliberately strict:
// a Σ block whose shape it does not recognize is an error, never a silently skipped term.
func extractRenderedRootSums(s string) (string, []renderedRootSum, error) {
	var out strings.Builder
	var blocks []renderedRootSum
	runes := []rune(s)
	open := []rune("Σ_{")
	for i := 0; i < len(runes); {
		if !hasRunePrefix(runes[i:], open) {
			out.WriteRune(runes[i])
			i++
			continue
		}
		j := i + len(open)
		depth := 1
		for ; j < len(runes) && depth > 0; j++ {
			switch runes[j] {
			case '{':
				depth++
			case '}':
				depth--
			}
		}
		if depth != 0 {
			return "", nil, fmt.Errorf("unbalanced Σ_{ at offset %d", i)
		}
		spec := string(runes[i+len(open) : j-1]) // "z: P = 0"
		colon := strings.Index(spec, ":")
		if colon < 0 {
			return "", nil, fmt.Errorf("Σ spec %q has no ':'", spec)
		}
		zVar := strings.TrimSpace(spec[:colon])
		cond := strings.TrimSpace(spec[colon+1:])
		if !strings.HasSuffix(cond, "= 0") {
			return "", nil, fmt.Errorf("Σ condition %q does not end in '= 0'", cond)
		}
		polySrc := strings.TrimSpace(strings.TrimSuffix(cond, "= 0"))

		// Everything below indexes RUNES, never bytes: the Σ itself is multi-byte, so mixing
		// the two silently misaligns every offset after the first block.
		body := runes[j:]
		lead := 0
		for lead < len(body) && body[lead] == ' ' {
			lead++
		}
		body = body[lead:]
		mul := indexRunesAtTopLevel(body, []rune("*log("))
		if mul < 0 {
			return "", nil, fmt.Errorf("Σ body %q is not of the form c*log(v)", string(body))
		}
		coeffSrc := strings.TrimSpace(string(body[:mul]))
		// formatSigmaLogNotation emits the coefficient either bare (the lone root variable) or
		// wholly parenthesized, so nothing at top level can separate it from its *log(. A
		// top-level +, - or Σ here means the scan ran past this term into the next one; that
		// would silently verify a DIFFERENT expression than the one printed.
		if r := indexRunesAtTopLevel([]rune(coeffSrc), []rune("+")); r >= 0 {
			return "", nil, fmt.Errorf("Σ coefficient %q spans a term boundary (top-level '+')", coeffSrc)
		}
		if r := indexRunesAtTopLevel([]rune(coeffSrc), []rune("Σ")); r >= 0 {
			return "", nil, fmt.Errorf("Σ coefficient %q swallowed another Σ block", coeffSrc)
		}
		if r := indexRunesAtTopLevel([]rune(coeffSrc), []rune("-")); r > 0 {
			return "", nil, fmt.Errorf("Σ coefficient %q spans a term boundary (top-level '-')", coeffSrc)
		}
		argStart := mul + len([]rune("*log("))
		depth = 1
		k := argStart
		for ; k < len(body) && depth > 0; k++ {
			switch body[k] {
			case '(':
				depth++
			case ')':
				depth--
			}
		}
		if depth != 0 {
			return "", nil, fmt.Errorf("unbalanced log( in Σ body %q", string(body))
		}
		argSrc := string(body[argStart : k-1])

		polyAST, err := parseOrError(polySrc)
		if err != nil {
			return "", nil, fmt.Errorf("Σ root polynomial %q: %w", polySrc, err)
		}
		coeffAST, err := parseOrError(coeffSrc)
		if err != nil {
			return "", nil, fmt.Errorf("Σ coefficient %q: %w", coeffSrc, err)
		}
		argAST, err := parseOrError(argSrc)
		if err != nil {
			return "", nil, fmt.Errorf("Σ log argument %q: %w", argSrc, err)
		}
		out.WriteString(fmt.Sprintf("%s(%d)", rootSumPlaceholder, len(blocks)))
		blocks = append(blocks, renderedRootSum{zVar: zVar, rootPoly: polyAST, coeff: coeffAST, arg: argAST})
		i = j + lead + k
	}
	return out.String(), blocks, nil
}

func hasRunePrefix(s, prefix []rune) bool {
	if len(s) < len(prefix) {
		return false
	}
	for i, r := range prefix {
		if s[i] != r {
			return false
		}
	}
	return true
}

// indexRunesAtTopLevel finds needle in s outside any parentheses, in rune offsets.
func indexRunesAtTopLevel(s, needle []rune) int {
	depth := 0
	for i := 0; i < len(s); i++ {
		if depth == 0 && hasRunePrefix(s[i:], needle) {
			return i
		}
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
		}
	}
	return -1
}

func parseOrError(src string) (ast.Expr, error) {
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		return nil, fmt.Errorf("parse failed: %v", errs)
	}
	return e, nil
}

// ---------------------------------------------------------------------------
// Evaluation.
// ---------------------------------------------------------------------------

// dualEnv binds symbol names to (value, d/dx). `algebraic` binds the curve's y once, with the
// derivative implied by its defining equation, so a rendered answer may mention y directly.
type dualEnv struct {
	syms   map[string]cdual
	blocks []renderedRootSum
}

func (env *dualEnv) eval(e ast.Expr) (cdual, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		v, _ := new(big.Float).SetRat(n.Value).Float64()
		return cdConst(complex(v, 0)), nil
	case *ast.ComplexLiteral:
		// The parser reads the imaginary unit `i` of a printed answer as this node.
		re, _ := n.Real.Float64()
		im, _ := n.Imag.Float64()
		return cdConst(complex(re, im)), nil
	case *ast.Symbol:
		name := n.Name
		if c, ok := env.syms[name]; ok {
			return c, nil
		}
		if c, ok := env.syms[strings.ToLower(name)]; ok {
			return c, nil
		}
		switch strings.ToLower(name) {
		case "pi":
			return cdConst(complex(math.Pi, 0)), nil
		case "e":
			return cdConst(complex(math.E, 0)), nil
		}
		return cdual{}, fmt.Errorf("unbound symbol %q", name)
	case *ast.UnaryExpr:
		v, err := env.eval(n.Expr)
		if err != nil {
			return cdual{}, err
		}
		if n.Op == ast.UnaryMinus {
			return cdNeg(v), nil
		}
		return v, nil
	case *ast.BinaryExpr:
		l, err := env.eval(n.Left)
		if err != nil {
			return cdual{}, err
		}
		r, err := env.eval(n.Right)
		if err != nil {
			return cdual{}, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return cdAdd(l, r), nil
		case ast.BinarySub:
			return cdSub(l, r), nil
		case ast.BinaryMul:
			return cdMul(l, r), nil
		case ast.BinaryDiv:
			return cdDiv(l, r), nil
		case ast.BinaryPow:
			return cdPow(l, r), nil
		}
		return cdual{}, fmt.Errorf("unsupported binary op %v", n.Op)
	case *ast.CallExpr:
		if n.Callee == nil {
			return cdual{}, fmt.Errorf("call with no callee")
		}
		if strings.EqualFold(n.Callee.Name, rootSumPlaceholder) {
			return env.evalRootSum(n)
		}
		// omega(n, k) is the renderer's name for exp(2*pi*i*k/n): the k-th n-th root of unity
		// that multiplies the principal root (-c)^(1/n) in buildBinomialRoots
		// (polynomial/root_expressions.go). It is a CONSTANT in x, so its dual part is zero.
		//
		// Without this, every answer whose residues need a root of unity of order 5 or more was
		// unverifiable here -- the harness rejected the expression before evaluating anything --
		// and such answers could only ever be pinned by a golden string, which says a result did
		// not change but never that it was right.
		if strings.EqualFold(n.Callee.Name, "omega") && len(n.Args) == 2 {
			order, okN := constIntArg(n.Args[0])
			index, okK := constIntArg(n.Args[1])
			if !okN || !okK || order <= 0 {
				return cdual{}, fmt.Errorf("omega(n,k) needs integer arguments with n > 0")
			}
			theta := 2 * math.Pi * float64(index) / float64(order)
			return cdConst(cmplx.Exp(complex(0, theta))), nil
		}
		if len(n.Args) != 1 {
			return cdual{}, fmt.Errorf("unsupported %d-argument call %q", len(n.Args), n.Callee.Name)
		}
		a, err := env.eval(n.Args[0])
		if err != nil {
			return cdual{}, err
		}
		switch strings.ToLower(n.Callee.Name) {
		case "log", "ln":
			return cdLog(a), nil
		case "sqrt":
			return cdSqrt(a), nil
		case "cbrt":
			return cdCbrt(a), nil
		case "exp":
			return cdExp(a), nil
		case "atan", "arctan":
			return cdAtan(a), nil
		case "atanh", "arctanh":
			return cdAtanh(a), nil
		case "sinh":
			return cdSinh(a), nil
		case "cosh":
			return cdCosh(a), nil
		case "tanh":
			return cdTanh(a), nil
		case "sech":
			return cdDiv(cdConst(1), cdCosh(a)), nil
		case "csch":
			return cdDiv(cdConst(1), cdSinh(a)), nil
		case "coth":
			return cdDiv(cdCosh(a), cdSinh(a)), nil
		case "sin":
			return cdSin(a), nil
		case "cos":
			return cdCos(a), nil
		case "tan":
			return cdDiv(cdSin(a), cdCos(a)), nil
		case "asin", "arcsin":
			return cdAsin(a), nil
		}
		return cdual{}, fmt.Errorf("unsupported function %q", n.Callee.Name)
	}
	return cdual{}, fmt.Errorf("unsupported node %T", e)
}

// evalRootSum expands one Σ block: solve the printed P(z) over C, then sum c(z_k)·log(v(x,z_k)),
// carrying derivatives. The z_k are constants in x, so their dual part is zero.
func (env *dualEnv) evalRootSum(call *ast.CallExpr) (cdual, error) {
	if len(call.Args) != 1 {
		return cdual{}, fmt.Errorf("rootsum placeholder takes one index")
	}
	lit, ok := call.Args[0].(*ast.NumberLiteral)
	if !ok {
		return cdual{}, fmt.Errorf("rootsum index is not a literal")
	}
	idx64, _ := new(big.Float).SetRat(lit.Value).Float64()
	idx := int(idx64)
	if idx < 0 || idx >= len(env.blocks) {
		return cdual{}, fmt.Errorf("rootsum index %d out of range", idx)
	}
	blk := env.blocks[idx]

	coeffs, err := env.rootPolyCoefficients(blk)
	if err != nil {
		return cdual{}, err
	}
	roots, err := polyRootsComplex(coeffs)
	if err != nil {
		return cdual{}, fmt.Errorf("Σ over %s: %w", blk.zVar, err)
	}

	saved, had := env.syms[blk.zVar]
	defer func() {
		if had {
			env.syms[blk.zVar] = saved
		} else {
			delete(env.syms, blk.zVar)
		}
	}()

	total := cdConst(0)
	for _, z := range roots {
		env.syms[blk.zVar] = cdConst(z) // a root of P is constant in x
		c, err := env.eval(blk.coeff)
		if err != nil {
			return cdual{}, err
		}
		v, err := env.eval(blk.arg)
		if err != nil {
			return cdual{}, err
		}
		if cmplx.Abs(v.v) < 1e-9 {
			return cdual{}, fmt.Errorf("log argument vanishes (|v| = %g); sample too close to a zero of v", cmplx.Abs(v.v))
		}
		total = cdAdd(total, cdMul(c, cdLog(v)))
	}
	return total, nil
}

// rootPolyCoefficients samples P(z) at deg+1 points and interpolates, which needs no
// coefficient extraction from the AST and so cannot be fooled by how the poly was printed.
func (env *dualEnv) rootPolyCoefficients(blk renderedRootSum) ([]complex128, error) {
	deg := astDegreeIn(blk.rootPoly, blk.zVar)
	if deg < 1 {
		return nil, fmt.Errorf("Σ root polynomial has degree %d in %s", deg, blk.zVar)
	}
	saved, had := env.syms[blk.zVar]
	defer func() {
		if had {
			env.syms[blk.zVar] = saved
		} else {
			delete(env.syms, blk.zVar)
		}
	}()

	// Nodes on a circle: well conditioned for interpolation, and never a root of P.
	n := deg + 1
	nodes := make([]complex128, n)
	vals := make([]complex128, n)
	for i := 0; i < n; i++ {
		theta := 2 * math.Pi * float64(i) / float64(n)
		nodes[i] = complex(1.7*math.Cos(theta), 1.7*math.Sin(theta))
		env.syms[blk.zVar] = cdConst(nodes[i])
		v, err := env.eval(blk.rootPoly)
		if err != nil {
			return nil, err
		}
		vals[i] = v.v
	}
	coeffs, err := interpolateCoefficients(nodes, vals)
	if err != nil {
		return nil, err
	}

	// astDegreeIn is a STRUCTURAL bound. If the printed "polynomial" is not in fact a polynomial
	// in z (say z appears under a radical), interpolation would still return something, and every
	// root and hence the whole verification would be quietly wrong. Confirm the interpolant on
	// fresh points that took no part in the fit, so that failure mode is loud instead.
	for _, probe := range []complex128{complex(0.37, -1.21), complex(-2.9, 0.44), complex(1.03, 2.6)} {
		env.syms[blk.zVar] = cdConst(probe)
		want, err := env.eval(blk.rootPoly)
		if err != nil {
			return nil, err
		}
		got := complex(0, 0)
		for i := len(coeffs) - 1; i >= 0; i-- {
			got = got*probe + coeffs[i]
		}
		if d := cmplx.Abs(got - want.v); d > 1e-7*(1+cmplx.Abs(want.v)) {
			return nil, fmt.Errorf("Σ condition %s is not a degree-%d polynomial in %s "+
				"(interpolant differs by %g at z=%v)", blk.zVar, deg, blk.zVar, d, probe)
		}
	}
	return coeffs, nil
}

// interpolateCoefficients solves the Vandermonde system for the (unique) degree < n polynomial
// through (nodes, vals), returned in ascending order.
func interpolateCoefficients(nodes, vals []complex128) ([]complex128, error) {
	n := len(nodes)
	m := make([][]complex128, n)
	for i := 0; i < n; i++ {
		m[i] = make([]complex128, n+1)
		p := complex(1, 0)
		for j := 0; j < n; j++ {
			m[i][j] = p
			p *= nodes[i]
		}
		m[i][n] = vals[i]
	}
	for col := 0; col < n; col++ {
		piv := col
		for r := col + 1; r < n; r++ {
			if cmplx.Abs(m[r][col]) > cmplx.Abs(m[piv][col]) {
				piv = r
			}
		}
		if cmplx.Abs(m[piv][col]) < 1e-12 {
			return nil, fmt.Errorf("singular Vandermonde system at column %d", col)
		}
		m[col], m[piv] = m[piv], m[col]
		for r := 0; r < n; r++ {
			if r == col {
				continue
			}
			f := m[r][col] / m[col][col]
			for c := col; c <= n; c++ {
				m[r][c] -= f * m[col][c]
			}
		}
	}
	out := make([]complex128, n)
	for i := 0; i < n; i++ {
		out[i] = m[i][n] / m[i][i]
	}
	return out, nil
}

// astDegreeIn reports the highest power of v appearing in e (a structural upper bound; exact
// for the printed polynomial forms, which are sums of monomials).
func astDegreeIn(e ast.Expr, v string) int {
	switch n := e.(type) {
	case *ast.Symbol:
		if strings.EqualFold(n.Name, v) {
			return 1
		}
		return 0
	case *ast.UnaryExpr:
		return astDegreeIn(n.Expr, v)
	case *ast.BinaryExpr:
		l, r := astDegreeIn(n.Left, v), astDegreeIn(n.Right, v)
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return maxInt(l, r)
		case ast.BinaryMul:
			return l + r
		case ast.BinaryDiv:
			return l
		case ast.BinaryPow:
			if lit, ok := n.Right.(*ast.NumberLiteral); ok && l > 0 {
				f, _ := new(big.Float).SetRat(lit.Value).Float64()
				return l * int(math.Round(f))
			}
			return l
		}
		return maxInt(l, r)
	case *ast.CallExpr:
		d := 0
		for _, a := range n.Args {
			d = maxInt(d, astDegreeIn(a, v))
		}
		return d
	}
	return 0
}

func maxInt(a, b int) int {
	if a > b {
		return a
	}
	return b
}

// ---------------------------------------------------------------------------
// The check itself.
// ---------------------------------------------------------------------------

// curveBinding supplies the algebraic quantities a rendered answer may name (e.g. y with
// y² = 1+x³), as functions of x returning (value, d/dx).
type curveBinding struct {
	name string
	f    func(x complex128) cdual
}

// sqrtBinding binds name to sqrt(r(x)) using d/dx sqrt(r) = r'/(2·sqrt(r)).
func sqrtBinding(name string, r func(cdual) cdual) curveBinding {
	return curveBinding{name: name, f: func(x complex128) cdual {
		return cdSqrt(r(cdual{x, 1}))
	}}
}

// derivativeOfRendered parses the rendered answer independently and returns its exact
// derivative at x by the chain rule.
func derivativeOfRendered(rendered string, x complex128, bindings ...curveBinding) (complex128, error) {
	rewritten, blocks, err := extractRenderedRootSums(rendered)
	if err != nil {
		return 0, err
	}
	expr, err := parseOrError(rewritten)
	if err != nil {
		return 0, fmt.Errorf("re-parsing rendered answer %q: %w", rewritten, err)
	}
	env := &dualEnv{syms: map[string]cdual{"x": {x, 1}}, blocks: blocks}
	for _, b := range bindings {
		env.syms[b.name] = b.f(x)
	}
	res, err := env.eval(expr)
	if err != nil {
		return 0, err
	}
	return res.d, nil
}

// evalIntegrandComplex evaluates a plain (RootSum-free) expression at x.
func evalIntegrandComplex(src string, x complex128, bindings ...curveBinding) (complex128, error) {
	expr, err := parseOrError(src)
	if err != nil {
		return 0, err
	}
	env := &dualEnv{syms: map[string]cdual{"x": {x, 1}}}
	for _, b := range bindings {
		env.syms[b.name] = b.f(x)
	}
	v, err := env.eval(expr)
	if err != nil {
		return 0, err
	}
	return v.v, nil
}

// assertRenderedPrimitive is the gaqc acceptance check: the PRINTED answer, re-parsed from
// scratch, differentiates back to the integrand at every sample point.
func assertRenderedPrimitive(t *testing.T, integrand, rendered string, samples []complex128, tol float64, bindings ...curveBinding) {
	t.Helper()
	if strings.TrimSpace(rendered) == "" || polynomial.IsNoElementaryAnswerOutput(rendered) {
		t.Fatalf("%s: expected an elementary primitive, got %q", integrand, rendered)
	}
	checked := 0
	for _, xv := range samples {
		x := xv
		got, err := derivativeOfRendered(rendered, x, bindings...)
		if err != nil {
			t.Fatalf("%s: differentiating the rendered answer at x=%v: %v\nrendered: %s", integrand, xv, err, rendered)
		}
		want, err := evalIntegrandComplex(integrand, x, bindings...)
		if err != nil {
			t.Fatalf("%s: evaluating the integrand at x=%v: %v", integrand, xv, err)
		}
		if diff := cmplx.Abs(got - want); diff > tol*(1+cmplx.Abs(want)) {
			t.Fatalf("%s: RENDERED answer does not differentiate to the integrand at x=%v\n"+
				"  d/dx(printed) = %v\n  integrand     = %v\n  |difference|  = %g\n  rendered: %s",
				integrand, xv, got, want, diff, rendered)
		}
		checked++
	}
	if checked < 6 {
		t.Fatalf("%s: only %d sample points checked; gaqc requires at least 6", integrand, checked)
	}
}

// constIntArg reads a literal integer argument (possibly negated) from a rendered call.
func constIntArg(e ast.Expr) (int, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil || !n.Value.IsInt() || !n.Value.Num().IsInt64() {
			return 0, false
		}
		return int(n.Value.Num().Int64()), true
	case *ast.UnaryExpr:
		v, ok := constIntArg(n.Expr)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	}
	return 0, false
}
