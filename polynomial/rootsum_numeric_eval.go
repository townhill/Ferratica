package polynomial

// RootSum-aware numeric evaluation for the antiderivative verifier.
//
// WHY THIS EXISTS. verifyAntiderivativeNumericVerdict parses the answer with parser.Parse, which
// has no syntax for the root-sum form the residue machinery emits:
//
//	Sigma_{z: P(z) = 0} c(z)*log(v(x,z))
//
// The parse fails, the verdict is Abstain, and the bool wrapper collapses Abstain to false -- so a
// CORRECT answer is reported as "failed numeric derivative check". That cost a wrongful revert of
// Ferratica-gpe6: 1/((x-3)*sqrt(2*x^2-2*x-1)) returns
// Sigma_{z: z^2-1/11=0} (z/2)*log(sqrt(2x^2-2x-1) - 5zx + 4z), which differentiates to the
// integrand to 3.8e-13 but could not be read by the checker.
//
// Rather than lower the bar by treating Abstain as acceptance, this evaluates the form: each Sigma
// block is expanded at the sample point by solving its printed P over C and summing c(z)*log(v)
// over the roots. The block's (real) value is then substituted into the answer as a literal, so
// the existing float64 path handles everything else unchanged.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const rootSumMarker = "Σ_{"

// answerHasRootSum reports whether an answer carries root-sum syntax the parser cannot read.
func answerHasRootSum(answer string) bool { return strings.Contains(answer, rootSumMarker) }

type numericRootSumBlock struct {
	zVar     string
	rootPoly ast.Expr
	coeff    ast.Expr
	arg      ast.Expr

	// The source text each AST was parsed from, kept so that a caller which rewrites only SOME of a
	// block's parts (the root-sum radical transport, Ferratica-mx1l) can re-emit the others
	// byte for byte instead of re-printing them. condSrc is the trimmed defining condition including
	// its trailing "= 0"; coeffSrc and argSrc are the trimmed coefficient and the logarithm's
	// argument exactly as they stood in the text; src is the whole block from "Σ_{" through the
	// closing parenthesis of "log(...)". Empty for a block built by hand.
	condSrc  string
	coeffSrc string
	argSrc   string
	src      string
}

// extractNumericRootSums replaces each Sigma block with "%s" and returns the blocks in order.
// Strict: an unrecognised shape is an error, never a silently dropped term.
func extractNumericRootSums(s string) (string, []numericRootSumBlock, error) {
	var out strings.Builder
	var blocks []numericRootSumBlock
	r := []rune(s)
	open := []rune(rootSumMarker)
	hasPrefix := func(a, p []rune) bool {
		if len(a) < len(p) {
			return false
		}
		for i := range p {
			if a[i] != p[i] {
				return false
			}
		}
		return true
	}
	for i := 0; i < len(r); {
		if !hasPrefix(r[i:], open) {
			out.WriteRune(r[i])
			i++
			continue
		}
		j, depth := i+len(open), 1
		for ; j < len(r) && depth > 0; j++ {
			if r[j] == '{' {
				depth++
			} else if r[j] == '}' {
				depth--
			}
		}
		if depth != 0 {
			return "", nil, fmt.Errorf("unbalanced %s", rootSumMarker)
		}
		spec := string(r[i+len(open) : j-1])
		colon := strings.Index(spec, ":")
		if colon < 0 {
			return "", nil, fmt.Errorf("root-sum spec %q has no ':'", spec)
		}
		zVar := strings.TrimSpace(spec[:colon])
		cond := strings.TrimSpace(spec[colon+1:])
		// The spaced spelling "P = 0" and the compact "P=0" that the theorem-only emitters print
		// (Σ_{z:z^11+1=0}) are the same condition. The compact one used to be refused here, so every
		// independent check of such an answer declined and a wrong compact root sum was never
		// examined (Ferratica-7ijn, found by Ferratica-23vv).
		condPoly := ""
		switch {
		case strings.HasSuffix(cond, "= 0"):
			condPoly = strings.TrimSuffix(cond, "= 0")
		case strings.HasSuffix(cond, "=0"):
			condPoly = strings.TrimSuffix(cond, "=0")
		default:
			return "", nil, fmt.Errorf("root-sum condition %q does not end in '= 0' or '=0'", cond)
		}
		body := r[j:]
		lead := 0
		for lead < len(body) && body[lead] == ' ' {
			lead++
		}
		body = body[lead:]
		mul := -1
		d := 0
		needle := []rune("*log(")
		for k := 0; k < len(body); k++ {
			if d == 0 && hasPrefix(body[k:], needle) {
				mul = k
				break
			}
			if body[k] == '(' {
				d++
			} else if body[k] == ')' {
				d--
			}
		}
		if mul < 0 {
			return "", nil, fmt.Errorf("root-sum body is not of the form c*log(v)")
		}
		argStart := mul + len(needle)
		d, k := 1, argStart
		for ; k < len(body) && d > 0; k++ {
			if body[k] == '(' {
				d++
			} else if body[k] == ')' {
				d--
			}
		}
		if d != 0 {
			return "", nil, fmt.Errorf("unbalanced log( in root-sum body")
		}
		parse := func(src string) (ast.Expr, error) {
			e, errs := parser.Parse(src)
			if len(errs) > 0 || e == nil {
				return nil, fmt.Errorf("parse %q: %v", src, errs)
			}
			return e, nil
		}
		pp, err := parse(strings.TrimSpace(condPoly))
		if err != nil {
			return "", nil, err
		}
		cp, err := parse(strings.TrimSpace(string(body[:mul])))
		if err != nil {
			return "", nil, err
		}
		ap, err := parse(string(body[argStart : k-1]))
		if err != nil {
			return "", nil, err
		}
		out.WriteString("%s")
		blocks = append(blocks, numericRootSumBlock{
			zVar: zVar, rootPoly: pp, coeff: cp, arg: ap,
			condSrc:  cond,
			coeffSrc: strings.TrimSpace(string(body[:mul])),
			argSrc:   string(body[argStart : k-1]),
			src:      string(r[i : j+lead+k]),
		})
		i = j + lead + k
	}
	return out.String(), blocks, nil
}

// evalRootSumAnswerReal returns the real value of an answer containing root-sum blocks at the
// given bindings, or ok=false when it cannot be evaluated there. variable is the integration
// variable: the logs of the answer outside the root-sum blocks are read as log|g| only where they are
// additive terms with a variable-free coefficient (wrapAdditiveLogTermsInAbs, Ferratica-vxfvl).
func evalRootSumAnswerReal(answer, variable string, binds map[string]float64) (float64, bool) {
	tmpl, blocks, err := extractNumericRootSums(answer)
	if err != nil || len(blocks) == 0 {
		return 0, false
	}
	vals := make([]interface{}, 0, len(blocks))
	for _, b := range blocks {
		v, ok := evalOneRootSumBlock(b, binds)
		if !ok || math.IsNaN(v) || math.IsInf(v, 0) {
			return 0, false
		}
		// Plain decimal digits, not exponent notation (Ferratica-ewku2): "%.17g" prints a value
		// below 1e-4 as 4.97e-05, which the parser then read as 4.97*e - 05 with Euler's e, so the block's
		// value was replaced by about 8.5 at every sample where the sum was small. For
		// (c*x)^(-1-5/4*n)/(a+b*x^n) that happened at x = 0.032 only, the difference quotient was off by
		// 1.3% there, and a correct answer was reported as a converged disagreement.
		// expandRootSumsNumerically spells its roots the same way for the same reason. The 'f' format with
		// precision -1 is the shortest decimal that reads back as exactly v.
		vals = append(vals, "("+strconv.FormatFloat(v, 'f', -1, 64)+")")
	}
	expr, errs := parser.Parse(fmt.Sprintf(tmpl, vals...))
	if len(errs) > 0 || expr == nil {
		return 0, false
	}
	out, evErr := evalNumericExprFloat64(wrapAdditiveLogTermsInAbs(expr, variable, nil), binds)
	if evErr != nil || math.IsNaN(out) || math.IsInf(out, 0) {
		return 0, false
	}
	return out, true
}

func evalOneRootSumBlock(b numericRootSumBlock, binds map[string]float64) (float64, bool) {
	deg := rootSumDegreeIn(b.rootPoly, b.zVar)
	if deg < 1 || deg > 12 {
		return 0, false
	}
	env := map[string]complex128{}
	for k, v := range binds {
		env[strings.ToLower(k)] = complex(v, 0)
	}
	// Interpolate P's coefficients on a circle, then solve.
	n := deg + 1
	nodes := make([]complex128, n)
	vals := make([]complex128, n)
	for i := 0; i < n; i++ {
		th := 2 * math.Pi * float64(i) / float64(n)
		nodes[i] = complex(1.7*math.Cos(th), 1.7*math.Sin(th))
		env[strings.ToLower(b.zVar)] = nodes[i]
		v, ok := evalComplexAST(b.rootPoly, env)
		if !ok {
			return 0, false
		}
		vals[i] = v
	}
	coeffs, ok := interpolateComplexCoeffs(nodes, vals)
	if !ok {
		return 0, false
	}
	roots, ok := rootSumRootsComplex(coeffs)
	if !ok {
		return 0, false
	}
	cs := make([]complex128, len(roots))
	vs := make([]complex128, len(roots))
	symmetric := make([]bool, len(roots))
	for i, z := range roots {
		env[strings.ToLower(b.zVar)] = z
		c, ok1 := evalComplexAST(b.coeff, env)
		v, ok2 := evalComplexAST(b.arg, env)
		if !ok1 || !ok2 || cmplx.Abs(v) < 1e-12 {
			return 0, false
		}
		cs[i], vs[i] = c, v
		// The same c and v at the EXACT conjugate of this root, not at the numerically found partner root.
		env[strings.ToLower(b.zVar)] = cmplx.Conj(z)
		cc, ok3 := evalComplexAST(b.coeff, env)
		vc, ok4 := evalComplexAST(b.arg, env)
		symmetric[i] = ok3 && ok4 && rootSumConjugateSymmetric(cc, c) && rootSumConjugateSymmetric(vc, v)
	}
	return rootSumRealBranchValue(cs, vs, symmetric)
}

// rootSumConjugateSymmetric reports whether f(conj z) = conj(f(z)) holds for one evaluated pair, to the
// rounding of a single evaluation. It needs no root accuracy: both sides are evaluated at exactly conjugate
// points, so an expression with real coefficients passes for every z, while one with a non-real coefficient
// fails by the size of that coefficient (M*z + i/2 by |i| = 1, however large M is next to it).
func rootSumConjugateSymmetric(atConj, atZ complex128) bool {
	const evalTol = 1e-11
	want := cmplx.Conj(atZ)
	return cmplx.Abs(atConj-want) <= evalTol*(1+math.Max(cmplx.Abs(atConj), cmplx.Abs(want)))
}

// rootSumRealBranchValue returns a real branch of Sigma_i c_i*log(v_i), the terms of one root-sum
// block at a real sample, or ok=false when the terms do not form a real function there.
//
// THE PHASE IS PART OF THE VALUE (Ferratica-sfz4 follow-up). The terms are summed over the
// roots of P, and for a real integrand those roots, with their c and v, are closed under complex
// conjugation. Accumulating c*log|v| per root, as this used to, is the real part of c*log(v) only
// when c is real. For a conjugate pair it gives 2*Re(c)*log|v| and drops -2*Im(c)*arg(v), which is
// exactly the arctangent half of the primitive: for 1/(x*(x+1)*sqrt(x^2+(1-a)*x-a)) the pipeline
// returns Sigma_{z: z^2 + 1/(4*a) = 0} z*log(...), whose roots z = +-i/(2*sqrt(a)) are imaginary for
// every positive sample of a, so Re(c) = 0, the whole block evaluated to 0, and the gate reported a
// converged disagreement -- a numericDerivativeFail, a REFUTATION, of a correct answer.
//
// WHAT IS RETURNED. The terms are matched into conjugate pairs: a term is self-conjugate when c and v
// are both real (to a relative 1e-8), and is otherwise paired with an unused term whose c and v are
// its conjugates. A self-conjugate term contributes c*log|v|, the real-domain convention of
// wrapAdditiveLogTermsInAbs (log f and log|f| differ by the locally constant i*pi). A pair contributes
//
//	c*log(v) + conj(c)*log(conj(v)) = 2*Re(c*Log(v)) = 2*(Re(c)*log|v| - Im(c)*Arg(v)),
//
// a real branch of the pair's sum: if L is a branch of log(v(x)) analytic near the sample, conj(L) is
// one of log(conj(v(x))) for real x. Every such branch has the derivative of the true sum, so the
// caller's difference quotient is the derivative of the answer. Where Arg(v) crosses the principal
// cut, the value jumps by 4*pi*Im(c) between neighbouring samples; that jump is caught by the
// caller's second-difference and Richardson filters, as the jumps of the rest of the answer are.
//
// WHY A PAIR NEEDS EXACT SYMMETRY (Codex review of PR #230). The pairing tolerance absorbs root error
// (Durand-Kerner roots are accepted at |P(r)| <= 1e-7), so it is relative to the size of the terms, and the
// pair's value 2*Re(c*Log(v)) never reads the partner's own c and v. A non-real coefficient that is small
// next to the rest would then vanish: Sigma_{z: z^2 + 1 = 0} (M*z + i/2)*log(exp(x*(1 + z/M))) with M = 1e9
// differentiates to -2 + i, its coefficients miss conjugacy by 1 against an allowance of about 10, and
// the pair evaluated as a real function with derivative -2. symmetric[i] says that c and v, evaluated
// again at the exact conjugate of the root, came back as the conjugates of c_i and v_i
// (rootSumConjugateSymmetric). When that holds, the partner's true terms are conj(c_i) and conj(v_i)
// and 2*Re(c_i*Log(v_i)) is their exact sum. When it fails, the block is not a real function there, and
// the sample abstains.
//
// WHY UNPAIRED TERMS ABSTAIN. A term with no conjugate (P printed with complex coefficients, or a
// radical in v that is imaginary at the sample, sqrt(Q) with Q < 0 having no conjugate partner) has
// no real branch of its own, and taking the real part of the sum would differentiate only the real
// part of the answer, which can agree with a real integrand when the answer does not. Returning
// ok=false skips the sample instead.
func rootSumRealBranchValue(cs, vs []complex128, symmetric []bool) (float64, bool) {
	if len(cs) != len(vs) || len(cs) != len(symmetric) || len(cs) == 0 {
		return 0, false
	}
	const relTol = 1e-8
	near := func(p, q complex128) bool {
		return cmplx.Abs(p-q) <= relTol*(1+math.Max(cmplx.Abs(p), cmplx.Abs(q)))
	}
	used := make([]bool, len(cs))
	total := 0.0
	for i := range cs {
		if used[i] {
			continue
		}
		used[i] = true
		c, v := cs[i], vs[i]
		if near(c, cmplx.Conj(c)) && near(v, cmplx.Conj(v)) {
			total += real(c) * math.Log(cmplx.Abs(v))
			continue
		}
		if !symmetric[i] {
			return 0, false
		}
		partner := -1
		for j := i + 1; j < len(cs); j++ {
			if !used[j] && near(cs[j], cmplx.Conj(c)) && near(vs[j], cmplx.Conj(v)) {
				partner = j
				break
			}
		}
		if partner < 0 {
			return 0, false
		}
		used[partner] = true
		total += 2 * real(c*cmplx.Log(v))
	}
	if math.IsNaN(total) || math.IsInf(total, 0) {
		return 0, false
	}
	return total, true
}

func rootSumDegreeIn(e ast.Expr, v string) int {
	switch n := e.(type) {
	case *ast.Symbol:
		if strings.EqualFold(n.Name, v) {
			return 1
		}
		return 0
	case *ast.UnaryExpr:
		return rootSumDegreeIn(n.Expr, v)
	case *ast.BinaryExpr:
		l, r := rootSumDegreeIn(n.Left, v), rootSumDegreeIn(n.Right, v)
		switch n.Op {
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
		if l > r {
			return l
		}
		return r
	case *ast.CallExpr:
		d := 0
		for _, a := range n.Args {
			if x := rootSumDegreeIn(a, v); x > d {
				d = x
			}
		}
		return d
	}
	return 0
}

// evalComplexAST is evalComplexASTNode with an exactly-zero imaginary part read as +0 at every node
// (Ferratica-6vntl), as cdEval and the rendered verifier (rsCanon) read it: float64 negation of
// the constant 1 is (-1, -0), and math/cmplx takes Sqrt(-1-0i) = -i and Log(-1-0i) = -i*pi, the
// conjugate of the principal values (Corless-Jeffrey 1996, p.28: the cut is closed on the top).
func evalComplexAST(e ast.Expr, env map[string]complex128) (complex128, bool) {
	v, ok := evalComplexASTNode(e, env)
	return rsCanon(v), ok
}

func evalComplexASTNode(e ast.Expr, env map[string]complex128) (complex128, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := new(big.Float).SetRat(n.Value).Float64()
		return complex(f, 0), true
	case *ast.ComplexLiteral:
		// The parser renders the imaginary unit as a ComplexLiteral, not a Symbol, so without this
		// case evalComplexAST fails on EVERY expression containing i -- and a caller that reads a
		// failure as "cannot evaluate" then abstains on exactly the complex integrands this
		// evaluator exists to handle.
		re, _ := n.Real.Float64()
		im, _ := n.Imag.Float64()
		return complex(re, im), true
	case *ast.Symbol:
		if v, ok := env[strings.ToLower(n.Name)]; ok {
			return v, true
		}
		switch strings.ToLower(n.Name) {
		case "pi":
			return complex(math.Pi, 0), true
		case "e":
			return complex(math.E, 0), true
		}
		return 0, false
	case *ast.UnaryExpr:
		v, ok := evalComplexAST(n.Expr, env)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	case *ast.BinaryExpr:
		l, ok1 := evalComplexAST(n.Left, env)
		r, ok2 := evalComplexAST(n.Right, env)
		if !ok1 || !ok2 {
			return 0, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l + r, true
		case ast.BinarySub:
			return l - r, true
		case ast.BinaryMul:
			return l * r, true
		case ast.BinaryDiv:
			if cmplx.Abs(r) == 0 {
				return 0, false
			}
			return l / r, true
		case ast.BinaryPow:
			return cmplxPowExactPhase(l, r), true
		}
		return 0, false
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return 0, false
		}
		a, ok := evalComplexAST(n.Args[0], env)
		if !ok {
			return 0, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			return cmplx.Sqrt(a), true
		case "log", "ln":
			return cmplx.Log(a), true
		case "exp":
			return cmplx.Exp(a), true
		case "sin":
			return cmplx.Sin(a), true
		case "cos":
			return cmplx.Cos(a), true
		// The inverse functions take a value that lies exactly on a cut by counter-clockwise
		// continuity (cmplxInverseValue, Ferratica-bmhw9). Off the cuts this is math/cmplx.
		case "atan", "arctan":
			return cmplxInverseValue("atan", a), true
		case "atanh", "arctanh":
			return cmplxInverseValue("atanh", a), true
		case "acoth", "arccoth":
			return cmplxInverseValue("acoth", a), true
		case "asech", "arcsech":
			return cmplxInverseValue("asech", a), true
		case "acsch", "arccsch":
			return cmplxInverseValue("acsch", a), true
		}
		return 0, false
	}
	return 0, false
}

func interpolateComplexCoeffs(nodes, vals []complex128) ([]complex128, bool) {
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
			return nil, false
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
	return out, true
}

// rootSumRootsComplex solves coeffs[0] + coeffs[1]*t + ... by Durand-Kerner with Newton polish.
func rootSumRootsComplex(coeffs []complex128) ([]complex128, bool) {
	scale := 0.0
	for _, c := range coeffs {
		if a := cmplx.Abs(c); a > scale {
			scale = a
		}
	}
	if scale == 0 {
		return nil, false
	}
	for len(coeffs) > 0 && cmplx.Abs(coeffs[len(coeffs)-1]) < 1e-12*scale {
		coeffs = coeffs[:len(coeffs)-1]
	}
	n := len(coeffs) - 1
	if n < 1 {
		return nil, false
	}
	lead := coeffs[n]
	mon := make([]complex128, n+1)
	for i, c := range coeffs {
		mon[i] = c / lead
	}
	ev := func(t complex128) complex128 {
		acc := complex(0, 0)
		for i := n; i >= 0; i-- {
			acc = acc*t + mon[i]
		}
		return acc
	}
	roots := make([]complex128, n)
	seed := complex(0.4, 0.9)
	for i := range roots {
		roots[i] = cmplx.Pow(seed, complex(float64(i+1), 0))
	}
	for it := 0; it < 2000; it++ {
		maxStep := 0.0
		for i := range roots {
			den := complex(1, 0)
			for j := range roots {
				if i != j {
					den *= roots[i] - roots[j]
				}
			}
			if cmplx.Abs(den) < 1e-300 {
				den = complex(1e-300, 0)
			}
			st := ev(roots[i]) / den
			roots[i] -= st
			if a := cmplx.Abs(st); a > maxStep {
				maxStep = a
			}
		}
		if maxStep < 1e-15 {
			break
		}
	}
	for _, r := range roots {
		if cmplx.Abs(ev(r)) > 1e-7 {
			return nil, false
		}
	}
	return roots, true
}
