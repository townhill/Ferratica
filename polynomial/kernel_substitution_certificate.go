package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// The kernel-substitution certificate (Ferratica-l006o).
//
// An answer with a radical of a transcendental function, sqrt(atan(x-3)+3) for
// 1/(2*(1+(x-3)^2)*sqrt(atan(x-3)+3)), used to ship pending review: the exact field certificates of
// preexact_acceptance.go do not admit an arctangent in the integrand, and the symbolic verifier
// builds the radical-over-transcendental tower, which can blow up (preExactCandidateVerify), so only a
// numeric sample was taken. This certificate needs no tower and no derivation on generators.
//
//  1. D(answer) is taken by the chain rule on principal branches (kernelCertDerivative), with the
//     rules of the NIST Handbook of Mathematical Functions (2010): D arcsin u = u'/(1-u^2)^(1/2)
//     (4.24.7), D arccos u = -u'/(1-u^2)^(1/2) (4.24.8), D arctan u = u'/(1+u^2) (4.24.9),
//     D arcsinh u = u'/(1+u^2)^(1/2) (4.38.9), D arctanh u = u'/(1-u^2) (4.38.11), and for a
//     principal power D B^r = r*B^(r-1)*B', since B^(r-1) = exp((r-1)*Log B) = B^r/B. arccosh is
//     not admitted: 4.38.10 has a sign that depends on Re z.
//  2. In integrand - D(answer), every function call becomes an opaque symbol (two calls share one
//     symbol only when their names and canonical arguments agree), every other symbol but the
//     variable becomes an opaque symbol, and every radical B^(p/q) becomes Y^(p*N/q) with
//     Y = B^(1/N) and N the lcm of the indices of B. That is exact for principal powers, because
//     (B^(1/N))^m = exp(m/N * Log B) for an integer m. tan, cot, sec, csc and their hyperbolic
//     counterparts are first written through sin and cos (sinh and cosh), an identity of functions.
//  3. The result is a rational function of x and the symbols. Its numerator is reduced, by
//     pseudo-division, modulo Y^N = B for every radical and modulo cos(u)^2 = 1 - sin(u)^2
//     (cosh(u)^2 = 1 + sinh(u)^2) for every argument with both calls, outer relations first.
//
// A zero remainder is a proof. The numerator is then a combination of the relations, each of which
// vanishes when Y is the principal root and the symbols are the functions they stand for, so
// integrand = D(answer) on a dense open set of every region where both are analytic, hence on all of
// it: off the branch cuts of the answer. Like the other exact certificates, it says nothing about a
// point where the answer jumps across a cut (sqrt(-1+x*log(-1)) at x = 0, from the soundness review);
// whether such a jump matters is the refuter's and the branch guards' question, not this identity's.
// An identity in free symbols holds for every value of them, which is why opaque
// symbols, and declared parameters treated as symbols, can only make the test fail, never pass
// wrongly. A nonzero remainder proves nothing (Y^N - B may be reducible, and calls may be related in
// ways the symbols forget): the certificate declines and the caller keeps its own verdict.
//
// Scope: only a pair with a radical and a call other than sqrt is tried (the radical-free pairs and the
// purely algebraic ones have the tower certificates of preexact_acceptance.go).
//
// CLAUDE.md section 7 work caps: at most kernelCertMaxNodes nodes per side, kernelCertMaxDiffNodes
// for the difference, kernelCertMaxSymbols opaque symbols, kernelCertMaxIndex for N and
// kernelCertRemainderWork for each pseudo-division. Past a cap the certificate declines; that is
// never a verdict. The complete version would bound the builder's gcds by their work.

const (
	kernelCertMaxNodes      = 400
	kernelCertMaxDiffNodes  = 1600
	kernelCertMaxSymbols    = 10
	kernelCertMaxIndex      = 12
	kernelCertMaxIntPower   = 64
	kernelCertRemainderWork = 200000
)

// kernelSubstitutionCertDetails must not start with "refuted:" (the legacy refutation prefix).
const kernelSubstitutionCertDetails = "✓ verified exactly: D(answer) by the chain rule on principal branches (NIST Handbook 4.24.7-4.24.9, 4.38.9, 4.38.11); with each function call an opaque symbol and each radical B^(p/q) written Y^(p*N/q), Y = B^(1/N), the numerator of integrand - D(answer) reduces to 0 modulo Y^N = B and cos^2 = 1 - sin^2, so the identity holds wherever both sides are analytic, i.e. off the branch cuts of the answer (kernel-substitution certificate, Ferratica-l006o)"

// kernelCertCallNames maps every admitted spelling to its canonical name.
var kernelCertCallNames = map[string]string{
	"exp": "exp", "log": "log", "ln": "log", "sqrt": "sqrt",
	"sin": "sin", "cos": "cos", "tan": "tan", "cot": "cot", "sec": "sec", "csc": "csc",
	"sinh": "sinh", "cosh": "cosh", "tanh": "tanh", "coth": "coth", "sech": "sech", "csch": "csch",
	"asin": "asin", "arcsin": "asin", "acos": "acos", "arccos": "acos", "atan": "atan", "arctan": "atan",
	"asinh": "asinh", "arcsinh": "asinh", "arsinh": "asinh", "atanh": "atanh", "arctanh": "atanh", "artanh": "atanh",
}

// kernelSubstitutionCertificate certifies exactly that formatted differentiates to expr, as described
// at the top of this file, or declines.
func kernelSubstitutionCertificate(expr, formatted, variable string) (cert *VerificationResult, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			cert, ok = nil, false
		}
	}()
	formatted = strings.TrimSpace(formatted)
	if formatted == "" || answerHasRootSum(formatted) || containsNonParserDisplayNotation(formatted) {
		return nil, false
	}
	integrand, errs := parseStandaloneExprNoErr(expr)
	if errs || integrand == nil {
		return nil, false
	}
	answer, errs := parseStandaloneExprNoErr(formatted)
	if errs || answer == nil {
		return nil, false
	}
	integrand, answer = rewriteCbrtCallsToPowers(integrand), rewriteCbrtCallsToPowers(answer)
	if astNodeCount(integrand) > kernelCertMaxNodes || astNodeCount(answer) > kernelCertMaxNodes {
		return nil, false
	}
	// Only a pair with a radical AND a transcendental call is the case this certificate is for: the
	// radical-free ones have preExactTranscendentalFieldCertificate, the purely algebraic ones the
	// radical tower certificate, and every candidate reaching step (3a) pays for a try.
	if !kernelCertHasRadical(integrand) && !kernelCertHasRadical(answer) {
		return nil, false
	}
	if !kernelCertHasTranscendentalCall(integrand) && !kernelCertHasTranscendentalCall(answer) {
		return nil, false
	}
	if !kernelCertAdmitted(integrand) || !kernelCertAdmitted(answer) {
		return nil, false
	}
	deriv, err := kernelCertDerivative(answer, variable)
	if err != nil {
		return nil, false
	}
	diff := ast.NewSub(integrand, deriv)
	if astNodeCount(diff) > kernelCertMaxDiffNodes {
		return nil, false
	}
	ks := newKernelSubstitution(variable)
	g := ks.rewrite(diff)
	if ks.failed || len(ks.symbolNames()) > kernelCertMaxSymbols {
		return nil, false
	}
	g = ks.finalize(g)
	rels, ok := ks.relations()
	if !ok {
		return nil, false
	}
	if !kernelCertIsZero(g, rels, variable, ks.symbolNames()) {
		return nil, false
	}
	return newVerified(kernelSubstitutionCertDetails), true
}

func parseStandaloneExprNoErr(s string) (ast.Expr, bool) {
	e, err := parseStandaloneExpr(s)
	return e, err != nil
}

// kernelCertHasRadical reports a sqrt call or a power with a numeric exponent that is not an integer.
func kernelCertHasRadical(e ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if r, ok := evalNumericRat(n.Right); ok && !r.IsInt() {
					found = true
					return
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") {
				found = true
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// kernelCertHasTranscendentalCall reports a call other than sqrt.
func kernelCertHasTranscendentalCall(e ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && !strings.EqualFold(n.Callee.Name, "sqrt") {
				found = true
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// kernelCertAdmitted reports an expression built from numbers, symbols, + - * /, powers with a
// numeric rational exponent and one-argument calls of kernelCertCallNames.
func kernelCertAdmitted(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n != nil && n.Value != nil
	case *ast.Symbol:
		return n != nil
	case *ast.UnaryExpr:
		return n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) && kernelCertAdmitted(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return kernelCertAdmitted(n.Left) && kernelCertAdmitted(n.Right)
		case ast.BinaryPow:
			r, ok := evalNumericRat(n.Right)
			if !ok || r == nil {
				return false
			}
			if r.IsInt() && new(big.Int).Abs(r.Num()).Cmp(big.NewInt(kernelCertMaxIntPower)) > 0 {
				return false
			}
			return kernelCertAdmitted(n.Left)
		}
		return false
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		if _, ok := kernelCertCallNames[strings.ToLower(n.Callee.Name)]; !ok {
			return false
		}
		return kernelCertAdmitted(n.Args[0])
	}
	return false
}

func kcNum(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }

func kcSq(u ast.Expr) ast.Expr { return ast.NewPower(cloneExprAST(u), kcNum(2)) }

func kcCall(name string, u ast.Expr) ast.Expr { return ast.NewCall(name, cloneExprAST(u)) }

// kernelCertDerivative is d/d(variable) of an expression that kernelCertAdmitted accepts, by the
// rules listed at the top of this file.
func kernelCertDerivative(e ast.Expr, variable string) (ast.Expr, error) {
	if !containsVariable(e, variable) {
		return kcNum(0), nil
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return kcNum(1), nil
		}
		return kcNum(0), nil
	case *ast.UnaryExpr:
		d, err := kernelCertDerivative(n.Expr, variable)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: d}, nil
		}
		return d, nil
	case *ast.BinaryExpr:
		return kernelCertBinaryDerivative(n, variable)
	case *ast.CallExpr:
		return kernelCertCallDerivative(n, variable)
	}
	return nil, fmt.Errorf("kernel certificate: no derivative rule for %T", e)
}

func kernelCertBinaryDerivative(n *ast.BinaryExpr, variable string) (ast.Expr, error) {
	dl, err := kernelCertDerivative(n.Left, variable)
	if err != nil {
		return nil, err
	}
	if n.Op == ast.BinaryPow {
		r, ok := evalNumericRat(n.Right)
		if !ok || r == nil {
			return nil, fmt.Errorf("kernel certificate: non-numeric exponent")
		}
		lower := ast.NewPower(cloneExprAST(n.Left), ast.NewNumberLiteral(new(big.Rat).Sub(r, big.NewRat(1, 1))))
		return ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(r)), ast.NewMul(lower, dl)), nil
	}
	dr, err := kernelCertDerivative(n.Right, variable)
	if err != nil {
		return nil, err
	}
	l, r := cloneExprAST(n.Left), cloneExprAST(n.Right)
	switch n.Op {
	case ast.BinaryAdd:
		return ast.NewAdd(dl, dr), nil
	case ast.BinarySub:
		return ast.NewSub(dl, dr), nil
	case ast.BinaryMul:
		return ast.NewAdd(ast.NewMul(dl, r), ast.NewMul(l, dr)), nil
	case ast.BinaryDiv:
		return ast.NewDiv(ast.NewSub(ast.NewMul(dl, r), ast.NewMul(l, dr)), kcSq(n.Right)), nil
	}
	return nil, fmt.Errorf("kernel certificate: no derivative rule for operator %v", n.Op)
}

func kernelCertCallDerivative(n *ast.CallExpr, variable string) (ast.Expr, error) {
	if n.Callee == nil || len(n.Args) != 1 {
		return nil, fmt.Errorf("kernel certificate: call shape")
	}
	u := n.Args[0]
	du, err := kernelCertDerivative(u, variable)
	if err != nil {
		return nil, err
	}
	one := kcNum(1)
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	var outer ast.Expr
	switch kernelCertCallNames[strings.ToLower(n.Callee.Name)] {
	case "exp":
		outer = kcCall("exp", u)
	case "log":
		outer = ast.NewDiv(one, cloneExprAST(u))
	case "sqrt":
		outer = ast.NewDiv(one, ast.NewMul(kcNum(2), kcCall("sqrt", u)))
	case "sin":
		outer = kcCall("cos", u)
	case "cos":
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: kcCall("sin", u)}
	case "tan":
		outer = ast.NewDiv(one, kcSq(kcCall("cos", u)))
	case "cot":
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(one, kcSq(kcCall("sin", u)))}
	case "sec":
		outer = ast.NewDiv(kcCall("sin", u), kcSq(kcCall("cos", u)))
	case "csc":
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(kcCall("cos", u), kcSq(kcCall("sin", u)))}
	case "sinh":
		outer = kcCall("cosh", u)
	case "cosh":
		outer = kcCall("sinh", u)
	case "tanh":
		outer = ast.NewDiv(one, kcSq(kcCall("cosh", u)))
	case "coth":
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(one, kcSq(kcCall("sinh", u)))}
	case "sech":
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(kcCall("sinh", u), kcSq(kcCall("cosh", u)))}
	case "csch":
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(kcCall("cosh", u), kcSq(kcCall("sinh", u)))}
	case "asin": // NIST 4.24.7
		outer = ast.NewPower(ast.NewSub(one, kcSq(u)), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: half})
	case "acos": // NIST 4.24.8
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewPower(ast.NewSub(one, kcSq(u)), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: half})}
	case "atan": // NIST 4.24.9
		outer = ast.NewDiv(one, ast.NewAdd(kcNum(1), kcSq(u)))
	case "asinh": // NIST 4.38.9
		outer = ast.NewPower(ast.NewAdd(kcNum(1), kcSq(u)), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: half})
	case "atanh": // NIST 4.38.11
		outer = ast.NewDiv(one, ast.NewSub(kcNum(1), kcSq(u)))
	default:
		return nil, fmt.Errorf("kernel certificate: no derivative rule for %s", n.Callee.Name)
	}
	return ast.NewMul(outer, du), nil
}

// kernelRadical is one radicand B: the symbol Y = B^(1/index) and the placeholder that stands for it
// until index, the lcm of the denominators of its exponents, is known.
type kernelRadical struct {
	placeholder string
	name        string
	base        ast.Expr
	index       int64
}

// kernelSubstitution rewrites an admitted expression into a rational expression of the variable and
// opaque symbols (step 2 at the top of this file).
type kernelSubstitution struct {
	variable     string
	failed       bool
	calls        map[string]string // canonical call key -> symbol
	callOf       map[string][2]string
	freeSymbols  map[string]string // original name -> symbol
	radicals     []*kernelRadical
	radicalByKey map[string]*kernelRadical
	counter      int
}

func newKernelSubstitution(variable string) *kernelSubstitution {
	return &kernelSubstitution{
		variable:     variable,
		calls:        map[string]string{},
		callOf:       map[string][2]string{},
		freeSymbols:  map[string]string{},
		radicalByKey: map[string]*kernelRadical{},
	}
}

func (ks *kernelSubstitution) fresh(prefix string) string {
	for {
		ks.counter++
		name := fmt.Sprintf("%s%d", prefix, ks.counter)
		if name != ks.variable {
			return name
		}
	}
}

func (ks *kernelSubstitution) rewrite(e ast.Expr) ast.Expr {
	if ks.failed || e == nil {
		ks.failed = true
		return e
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return ast.NewNumberLiteral(new(big.Rat).Set(n.Value))
	case *ast.Symbol:
		if n.Name == ks.variable {
			return ast.NewVariable(n.Name)
		}
		name, ok := ks.freeSymbols[n.Name]
		if !ok {
			name = ks.fresh("qks")
			ks.freeSymbols[n.Name] = name
		}
		return ast.NewVariable(name)
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: ks.rewrite(n.Expr)}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			r, ok := evalNumericRat(n.Right)
			if !ok || r == nil {
				ks.failed = true
				return e
			}
			if r.IsInt() {
				return ast.NewPower(ks.rewrite(n.Left), ast.NewNumberLiteral(r))
			}
			return ks.radical(n.Left, r)
		}
		return &ast.BinaryExpr{Op: n.Op, Left: ks.rewrite(n.Left), Right: ks.rewrite(n.Right)}
	case *ast.CallExpr:
		return ks.call(n)
	}
	ks.failed = true
	return e
}

func (ks *kernelSubstitution) call(n *ast.CallExpr) ast.Expr {
	if n.Callee == nil || len(n.Args) != 1 {
		ks.failed = true
		return n
	}
	name := kernelCertCallNames[strings.ToLower(n.Callee.Name)]
	if name == "sqrt" {
		return ks.radical(n.Args[0], big.NewRat(1, 2))
	}
	u := ks.rewrite(n.Args[0])
	one := kcNum(1)
	switch name {
	case "tan":
		return ast.NewDiv(ks.kernel("sin", u), ks.kernel("cos", u))
	case "cot":
		return ast.NewDiv(ks.kernel("cos", u), ks.kernel("sin", u))
	case "sec":
		return ast.NewDiv(one, ks.kernel("cos", u))
	case "csc":
		return ast.NewDiv(one, ks.kernel("sin", u))
	case "tanh":
		return ast.NewDiv(ks.kernel("sinh", u), ks.kernel("cosh", u))
	case "coth":
		return ast.NewDiv(ks.kernel("cosh", u), ks.kernel("sinh", u))
	case "sech":
		return ast.NewDiv(one, ks.kernel("cosh", u))
	case "csch":
		return ast.NewDiv(one, ks.kernel("sinh", u))
	case "":
		ks.failed = true
		return n
	}
	return ks.kernel(name, u)
}

// kernel is the opaque symbol of name(u), u already rewritten.
func (ks *kernelSubstitution) kernel(name string, u ast.Expr) ast.Expr {
	arg := ks.canonicalKey(u)
	key := name + "(" + arg + ")"
	sym, ok := ks.calls[key]
	if !ok {
		sym = ks.fresh("qkc")
		ks.calls[key] = sym
		ks.callOf[sym] = [2]string{name, arg}
	}
	return ast.NewVariable(sym)
}

// radical rewrites base^r, r not an integer, as placeholder^r.
func (ks *kernelSubstitution) radical(base ast.Expr, r *big.Rat) ast.Expr {
	b := ks.rewrite(base)
	key := ks.canonicalKey(b)
	rad, ok := ks.radicalByKey[key]
	if !ok {
		rad = &kernelRadical{placeholder: ks.fresh("qkt"), name: ks.fresh("qky"), base: b, index: 1}
		ks.radicalByKey[key] = rad
		ks.radicals = append(ks.radicals, rad)
	}
	den := r.Denom().Int64()
	rad.index = rad.index / gcdInt64(rad.index, den) * den
	if rad.index > kernelCertMaxIndex {
		ks.failed = true
	}
	return ast.NewPower(ast.NewVariable(rad.placeholder), ast.NewNumberLiteral(new(big.Rat).Set(r)))
}

// canonicalKey is a key under which equal rational expressions of the variable and the symbols
// agree: the builder's canonical form when the expression has no radical placeholder, its text
// otherwise. Two keys that differ only cost a decline.
func (ks *kernelSubstitution) canonicalKey(e ast.Expr) string {
	text := formatExpr(e)
	// The builder reads a power with a symbolic exponent as a new constant, so (a^b)^c and a^(b^c)
	// would share a key. rewrite never produces one, but the text is the only safe key for it.
	if strings.Contains(text, "qkt") || kernelCertHasSymbolicExponent(e) {
		return text
	}
	syms := map[string]bool{}
	collectSymbolNames(e, syms)
	params := make([]string, 0, len(syms))
	for s := range syms {
		if s != ks.variable {
			params = append(params, s)
		}
	}
	sort.Strings(params)
	builder := NewFieldBuilderWithParams(ks.variable, params)
	rf, err := builder.BuildNormalized(cloneExprAST(e))
	if err != nil || rf == nil || (builder.Field != nil && len(builder.Field.Extensions) > 0) {
		return text
	}
	return "rf:" + rf.String()
}

// kernelCertHasSymbolicExponent reports a power whose exponent is not a number.
func kernelCertHasSymbolicExponent(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if _, ok := evalNumericRat(n.Right); !ok {
				return true
			}
		}
		return kernelCertHasSymbolicExponent(n.Left) || kernelCertHasSymbolicExponent(n.Right)
	case *ast.UnaryExpr:
		return kernelCertHasSymbolicExponent(n.Expr)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if kernelCertHasSymbolicExponent(a) {
				return true
			}
		}
	}
	return false
}

// finalize replaces each placeholder^r by Y^(r*index), an integer power.
func (ks *kernelSubstitution) finalize(e ast.Expr) ast.Expr {
	byPlaceholder := map[string]*kernelRadical{}
	for _, rad := range ks.radicals {
		byPlaceholder[rad.placeholder] = rad
	}
	var walk func(ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if s, ok := n.Left.(*ast.Symbol); ok {
					if rad := byPlaceholder[s.Name]; rad != nil {
						r, _ := evalNumericRat(n.Right)
						m := new(big.Rat).Mul(r, big.NewRat(rad.index, 1))
						if !m.IsInt() {
							ks.failed = true
							return e
						}
						return ast.NewPower(ast.NewVariable(rad.name), ast.NewNumberLiteral(m))
					}
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.Symbol:
			if byPlaceholder[n.Name] != nil {
				ks.failed = true
			}
			return ast.NewVariable(n.Name)
		}
		return cloneExprAST(e)
	}
	out := walk(e)
	for _, rad := range ks.radicals {
		rad.base = walk(rad.base)
	}
	return out
}

func (ks *kernelSubstitution) symbolNames() []string {
	var out []string
	for _, s := range ks.freeSymbols {
		out = append(out, s)
	}
	for _, s := range ks.calls {
		out = append(out, s)
	}
	for _, rad := range ks.radicals {
		out = append(out, rad.name)
	}
	sort.Strings(out)
	return out
}

// kernelRelation is name^power = rhs.
type kernelRelation struct {
	name  string
	power int64
	rhs   ast.Expr
}

// relations lists the relations of step 3 in an order where a relation comes before every relation
// whose symbol occurs in its right-hand side.
func (ks *kernelSubstitution) relations() ([]kernelRelation, bool) {
	if ks.failed {
		return nil, false
	}
	var rels []kernelRelation
	for _, rad := range ks.radicals {
		rels = append(rels, kernelRelation{name: rad.name, power: rad.index, rhs: rad.base})
	}
	// cos(u)^2 = 1 - sin(u)^2 and cosh(u)^2 = 1 + sinh(u)^2 for each argument with both calls.
	for sym, call := range ks.callOf {
		var partner string
		var sign int64
		switch call[0] {
		case "cos":
			partner, sign = "sin", -1
		case "cosh":
			partner, sign = "sinh", 1
		default:
			continue
		}
		other, ok := ks.calls[partner+"("+call[1]+")"]
		if !ok {
			continue
		}
		rhs := ast.NewAdd(kcNum(1), ast.NewMul(kcNum(sign), kcSq(ast.NewVariable(other))))
		rels = append(rels, kernelRelation{name: sym, power: 2, rhs: rhs})
	}
	sort.Slice(rels, func(i, j int) bool { return rels[i].name < rels[j].name })
	return kernelOrderRelations(rels)
}

// kernelOrderRelations orders rels so that a relation precedes the relations of the symbols in its
// right-hand side; a cycle is a decline.
func kernelOrderRelations(rels []kernelRelation) ([]kernelRelation, bool) {
	index := map[string]int{}
	for i, r := range rels {
		index[r.name] = i
	}
	deps := make([][]int, len(rels))
	for i, r := range rels {
		syms := map[string]bool{}
		collectSymbolNames(r.rhs, syms)
		for s := range syms {
			if j, ok := index[s]; ok {
				if j == i {
					return nil, false
				}
				deps[i] = append(deps[i], j)
			}
		}
		sort.Ints(deps[i])
	}
	// Reverse postorder of a depth-first walk: every relation before those it depends on.
	state := make([]int, len(rels))
	var post []int
	var visit func(int) bool
	visit = func(i int) bool {
		switch state[i] {
		case 1:
			return false
		case 2:
			return true
		}
		state[i] = 1
		for _, j := range deps[i] {
			if !visit(j) {
				return false
			}
		}
		state[i] = 2
		post = append(post, i)
		return true
	}
	for i := range rels {
		if !visit(i) {
			return nil, false
		}
	}
	out := make([]kernelRelation, 0, len(rels))
	for k := len(post) - 1; k >= 0; k-- {
		out = append(out, rels[post[k]])
	}
	return out, true
}

// kernelCertIsZero builds g as a rational function of the variable over the symbols and reports
// whether its numerator reduces to zero modulo the relations (step 3).
func kernelCertIsZero(g ast.Expr, rels []kernelRelation, variable string, symbols []string) bool {
	rf, ok := kernelCertBuild(g, variable, symbols)
	if !ok {
		return false
	}
	if rf.IsZero() {
		return true
	}
	divisors := make([]*PolyMV, len(rels))
	for i, rel := range rels {
		r, ok := kernelCertBuild(ast.NewSub(ast.NewPower(ast.NewVariable(rel.name), kcNum(rel.power)), rel.rhs), variable, symbols)
		if !ok || r.Num == nil || r.Num.IsZero() {
			return false
		}
		divisors[i] = r.Num
	}
	return kernelCertReducesToZero(rf.Num, rels, divisors)
}

func kernelCertBuild(e ast.Expr, variable string, symbols []string) (*RationalFunc, bool) {
	builder := NewFieldBuilderWithParams(variable, append([]string(nil), symbols...))
	rf, err := builder.BuildNormalized(e)
	if err != nil || rf == nil || rf.Num == nil {
		return nil, false
	}
	// Only arithmetic and integer powers are left, so the builder must not adjoin anything.
	if builder.Field != nil && len(builder.Field.Extensions) > 0 {
		return nil, false
	}
	return rf, true
}

// kernelCertReducesToZero reports whether p reduces to zero modulo rels[0], and every coefficient
// of the remainder, in the symbol of rels[0], reduces to zero modulo the relations after it.
func kernelCertReducesToZero(p *PolyMV, rels []kernelRelation, divisors []*PolyMV) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if len(rels) == 0 {
		return false
	}
	name := rels[0].name
	pp, err := PolyMVToPolyOverFieldByVar(p, name)
	if err != nil || pp == nil {
		return false
	}
	divisor, err := PolyMVToPolyOverFieldByVar(divisors[0], name)
	if err != nil || divisor == nil || divisor.Degree() != int(rels[0].power) {
		return false
	}
	rem, err := polyPseudoRemainderWithCoefficientWorkLimit(pp, divisor, kernelCertRemainderWork)
	if err != nil || rem == nil {
		return false
	}
	coefficients := []*RationalFunc{rem.Const}
	for t := rem.Head; t != nil; t = t.Next {
		coefficients = append(coefficients, t.Coeff)
	}
	for _, c := range coefficients {
		if c == nil || c.IsZero() {
			continue
		}
		if !kernelCertReducesToZero(c.Num, rels[1:], divisors[1:]) {
			return false
		}
	}
	return true
}
