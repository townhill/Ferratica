package polynomial

// Trigonometric integrands with ONE radical of a Mobius function of cos u or sin u, for example
// sqrt(a + b sec u) * R(tan^2 u) or (a + b csc u)^(-3/2) (RUBI 6.5.2 through the circular rotation
// sech z = sec(i z)). Post-failure route, outermost request only.
//
// CLASS. f = R(t) * (alpha + beta*csc U)^(k/2), k odd, with the integrand a function of ONE argument
// A = p*x + q, R rational in sin U (even powers of cos, sec, tan, cot, csc are rewritten into sin
// first), and either
//   - U = A (the radical is in sin A, csc A), or
//   - U = A + pi/2 (the radical is in cos A, sec A: cos A = sin U, sec A = csc U).
//
// MATHEMATICS.
//  1. Quarter-period shift (NIST Handbook 4.16.1-4.16.2 and their quotients): with U = A + pi/2,
//        cos A = sin U, sin A = -cos U, tan A = -cot U, cot A = -tan U, sec A = csc U, csc A = -sec U.
//     These are identities of functions, so the shifted integrand is the SAME function of x.
//  2. With t = sin U the radicand alpha + beta csc U = N(t)/t, N(t) = alpha t + beta. The radicals are
//     split, (N/t)^r = eps * N^r * t^(-r) for r in 1/2 + Z, where
//        eps = sqrt(N/t) / (sqrt(N)/sqrt(t))
//     is locally constant: the principal roots of a quotient and of the quotient of the principal roots differ
//     by a unit (Corless-Jeffrey, "The Unwinding Number", 1996, Thm 5; the powers z^(k+1/2) = z^k sqrt z make
//     eps the same for every r in 1/2 + Z). Hence an antiderivative of the split integrand times eps is an
//     antiderivative of the original one, and eps is kept as written in the answer.
//  3. The split integrand is R(t) sqrt(N(t)) sqrt(t) times an integer power of N and of t, du = dt/cos U with
//     cos^2 U = 1 - t^2, so the curve is y^2 = (1-t^2) N(t) t: the two-radical quartic of
//     integrate_trig_elliptic_tworad.go. Its Mobius map to Legendre's form and the reduction to F, E, Pi
//     (NIST Handbook 19.2.4, 19.2.5, 19.2.7, 19.29; Byrd-Friedman 17.xx for the same reduction) are derived
//     and documented there; this route only supplies the shifted, split integrand to that engine.
//     In the hyperbolic case sech u = 1/cosh u = t gives dt = -t tanh u du, tanh^2 = 1 - t^2, so
//     the integral is  int R(1-t^2) (a+b t)^(k/2) dt/(t sqrt(1-t^2)): the cubic (a + b t)(1 - t^2).
//  4. The answer is written back in the trigonometric functions of A (sin U = cos A, cos U = -sin A, ...).
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides, then the
// real-axis check (undecidable real samples keep the candidate as the tworad route does). A decline is
// "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// mobiusQuarterShift maps name(A) to its image in terms of U = A + pi/2: the function name and a sign.
var mobiusQuarterShift = map[string]struct {
	fn   string
	sign int
}{
	"cos": {"sin", 1},
	"sin": {"cos", -1},
	"tan": {"cot", -1},
	"cot": {"tan", -1},
	"sec": {"csc", 1},
	"csc": {"sec", -1},
}

// mobiusCircularArgument returns the common argument of every circular call that depends on the variable.
func mobiusCircularArgument(e ast.Expr, variable string) (ast.Expr, bool) {
	var arg ast.Expr
	ok := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && isTrigName(strings.ToLower(v.Callee.Name)) && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				if arg == nil {
					arg = v.Args[0]
				} else if sfbpKey(arg) != sfbpKey(v.Args[0]) {
					ok = false
				}
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return arg, ok && arg != nil
}

// mobiusRadicalBase reads the base of a non-integer rational power or square root.
func mobiusRadicalBase(e ast.Expr, variable string) (base ast.Expr, exp *big.Rat, ok bool) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
			if r, okR := ratOfExpr(n.Right); okR && !r.IsInt() {
				return n.Left, r, true
			}
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			return n.Args[0], big.NewRat(1, 2), true
		}
	}
	return nil, nil, false
}

// mobiusTrigNames collects the lower-case names of the circular calls inside e.
func mobiusTrigNames(e ast.Expr) map[string]bool {
	out := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil {
				if name := strings.ToLower(v.Callee.Name); isTrigName(name) {
					out[name] = true
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// mobiusRadicalBases lists the bases of all radicals of e.
func mobiusRadicalBases(e ast.Expr, variable string) []ast.Expr {
	var out []ast.Expr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if b, _, ok := mobiusRadicalBase(n, variable); ok {
			out = append(out, b)
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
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
	return out
}

// mobiusMapCalls replaces every circular call whose argument has key fromKey by fn(toArg), with the sign of
// the table (when forward) or by the inverse table (when !forward: sin U = cos A, cos U = -sin A, tan U = -cot A,
// cot U = -tan A, sec U = -csc A, csc U = sec A).
func mobiusMapCalls(e ast.Expr, fromKey string, toArg ast.Expr, forward bool) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: mobiusMapCalls(n.Left, fromKey, toArg, forward), Right: mobiusMapCalls(n.Right, fromKey, toArg, forward)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: mobiusMapCalls(n.Expr, fromKey, toArg, forward)}
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && sfbpKey(n.Args[0]) == fromKey {
			name := strings.ToLower(n.Callee.Name)
			if isTrigName(name) {
				fn, sign := "", 1
				if forward {
					m := mobiusQuarterShift[name]
					fn, sign = m.fn, m.sign
				} else {
					// The inverse of the shift: U = A + pi/2, A = U - pi/2: sin U = cos A, cos U = -sin A,
					// tan U = -cot A, cot U = -tan A, sec U = -csc A, csc U = sec A.
					switch name {
					case "sin":
						fn, sign = "cos", 1
					case "cos":
						fn, sign = "sin", -1
					case "tan":
						fn, sign = "cot", -1
					case "cot":
						fn, sign = "tan", -1
					case "sec":
						fn, sign = "csc", -1
					case "csc":
						fn, sign = "sec", 1
					}
				}
				img := ast.Expr(ast.NewCall(fn, cloneExprAST(toArg)))
				if sign < 0 {
					img = ast.NewMul(ast.NewInteger(big.NewInt(-1)), img)
				}
				return img
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = mobiusMapCalls(a, fromKey, toArg, forward)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// mobiusSplitBase writes base = alpha + beta*csc(U) (alpha, beta free of the variable, both present) and
// returns alpha, beta. A term is recognised as beta*csc(U), beta*sin(U)^(-1) or beta/sin(U).
func mobiusSplitBase(base, U ast.Expr, variable string) (alpha, beta ast.Expr, ok bool) {
	uKey := sfbpKey(U)
	isAtom := func(f ast.Expr, inDen bool) bool {
		switch c := f.(type) {
		case *ast.CallExpr:
			if c.Callee == nil || len(c.Args) != 1 || sfbpKey(c.Args[0]) != uKey {
				return false
			}
			name := strings.ToLower(c.Callee.Name)
			return (!inDen && name == "csc") || (inDen && name == "sin")
		case *ast.BinaryExpr:
			if c.Op == ast.BinaryPow && !inDen {
				if r, okR := ratOfExpr(c.Right); okR && r.Cmp(big.NewRat(-1, 1)) == 0 {
					if in, okC := c.Left.(*ast.CallExpr); okC && in.Callee != nil && len(in.Args) == 1 &&
						strings.EqualFold(in.Callee.Name, "sin") && sfbpKey(in.Args[0]) == uKey {
						return true
					}
				}
			}
		}
		return false
	}
	var terms []ast.Expr
	flattenAddTerms(base, &terms)
	product := func(fs []ast.Expr) ast.Expr {
		var out ast.Expr
		for _, f := range fs {
			if out == nil {
				out = cloneExprAST(f)
			} else {
				out = ast.NewMul(out, cloneExprAST(f))
			}
		}
		if out == nil {
			out = sfbpOne()
		}
		return out
	}
	add := func(acc, t ast.Expr, neg bool) ast.Expr {
		if neg {
			t = negateExprAST(t)
		}
		if acc == nil {
			return t
		}
		return ast.NewAdd(acc, t)
	}
	for _, t := range terms {
		neg := false
		for {
			u, isU := t.(*ast.UnaryExpr)
			if !isU || u.Op != ast.UnaryMinus {
				break
			}
			neg = !neg
			t = u.Expr
		}
		if !containsVariable(t, variable) {
			alpha = add(alpha, t, neg)
			continue
		}
		var num, den []ast.Expr
		epFlattenMul(t, &num, &den)
		atoms := 0
		var restNum, restDen []ast.Expr
		for _, f := range num {
			if isAtom(f, false) {
				atoms++
				continue
			}
			if containsVariable(f, variable) {
				return nil, nil, false
			}
			restNum = append(restNum, f)
		}
		for _, f := range den {
			if isAtom(f, true) {
				atoms++
				continue
			}
			if containsVariable(f, variable) {
				return nil, nil, false
			}
			restDen = append(restDen, f)
		}
		if atoms != 1 {
			return nil, nil, false
		}
		coef := product(restNum)
		if len(restDen) > 0 {
			coef = ast.NewDiv(coef, product(restDen))
		}
		beta = add(beta, coef, neg)
	}
	return alpha, beta, alpha != nil && beta != nil
}

// mobiusSplitRadicals replaces each radical (alpha + beta csc U)^r, r in 1/2 + Z, by N^r sin(U)^(-r) with
// N = alpha sin U + beta; it records the first split base. A second, different split base or a radical
// that is neither split nor free of csc U is reported through ok = false.
type mobiusSplitState struct {
	U        ast.Expr
	variable string
	base     ast.Expr // the radicand that was split (the same for every occurrence)
	baseKey  string
	N, D     ast.Expr
	ok       bool
}

func (s *mobiusSplitState) split(e ast.Expr) ast.Expr {
	if base, r, isRad := mobiusRadicalBase(e, s.variable); isRad && strings.Contains(sfbpKey(base), "csc") {
		if r.Denom().Cmp(big.NewInt(2)) != 0 {
			s.ok = false
			return e
		}
		alpha, beta, okS := mobiusSplitBase(base, s.U, s.variable)
		if !okS {
			s.ok = false
			return e
		}
		key := sfbpKey(base)
		if s.base == nil {
			sinU := ast.NewCall("sin", cloneExprAST(s.U))
			s.base, s.baseKey = cloneExprAST(base), key
			s.D = sinU
			s.N = ast.NewAdd(ast.NewMul(alpha, cloneExprAST(sinU)), beta)
		} else if key != s.baseKey {
			s.ok = false
			return e
		}
		negR := new(big.Rat).Neg(r)
		return ast.NewMul(ast.NewPower(cloneExprAST(s.N), ast.NewNumberLiteral(r)), ast.NewPower(cloneExprAST(s.D), ast.NewNumberLiteral(negR)))
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: s.split(n.Left), Right: s.split(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: s.split(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = s.split(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// mobiusDistributePowers rewrites (f*g)^k and (f/g)^k, k an integer, as f^k*g^k and f^k/g^k, so that an even power
// of a unit times a circular call (the rotation image (cim*tan(u))^2) reaches tworadRewriteEven as a power of
// the bare call. (fg)^k = f^k g^k holds for every integer k (no branch is involved).
func mobiusDistributePowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, ok := ratOfExpr(n.Right); ok && r.IsInt() {
				if in, okIn := n.Left.(*ast.BinaryExpr); okIn && (in.Op == ast.BinaryMul || in.Op == ast.BinaryDiv) {
					l := mobiusDistributePowers(ast.NewPower(in.Left, cloneExprAST(n.Right)))
					rr := mobiusDistributePowers(ast.NewPower(in.Right, cloneExprAST(n.Right)))
					return &ast.BinaryExpr{Op: in.Op, Left: l, Right: rr}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: mobiusDistributePowers(n.Left), Right: mobiusDistributePowers(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: mobiusDistributePowers(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = mobiusDistributePowers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// trigEllipticMobiusFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigEllipticMobiusFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	A, ok := mobiusCircularArgument(parsed, variable)
	if !ok {
		return nil, false
	}
	// Which function is the radical in: cos, sec (shift by a quarter period) or sin, csc.
	bases := mobiusRadicalBases(parsed, variable)
	if len(bases) == 0 {
		return nil, false
	}
	shift, plain := false, false
	for _, b := range bases {
		names := mobiusTrigNames(b)
		if len(names) == 0 {
			return nil, false
		}
		inCos, inSin := false, false
		for name := range names {
			switch name {
			case "cos", "sec":
				inCos = true
			case "sin", "csc":
				inSin = true
			default:
				return nil, false
			}
		}
		if inCos == inSin {
			return nil, false
		}
		shift = shift || inCos
		plain = plain || inSin
	}
	if shift && plain {
		return nil, false
	}
	U := A
	work := parsed
	if shift {
		U = ast.NewAdd(cloneExprAST(A), mustParseOrNil("pi/2"))
		work = mobiusMapCalls(parsed, sfbpKey(A), U, true)
	}
	st := &mobiusSplitState{U: U, variable: variable, ok: true}
	work = st.split(work)
	if !st.ok || (!shift && st.base == nil) {
		return nil, false
	}
	work = tworadRewriteEven(mobiusDistributePowers(work))
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "trig-elliptic-mobius: shifted and split integrand %s\n", formatExpr(work))
	}
	if !tworadShape(work, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	var fallback *tworadCandidate
	for assignment := 0; assignment < tworadAssignments; assignment++ {
		raw, okA, exhausted := tworadAnswerMetered(work, variable, params, opts, assignment, "sin")
		if exhausted {
			break
		}
		if !okA {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-elliptic-mobius: two-radical engine declined assignment %d\n", assignment)
			}
			continue
		}
		ans := mustParseOrNil(raw)
		if ans == nil {
			continue
		}
		if st.base != nil {
			eps := ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(st.base)),
				ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(st.N)), ast.NewCall("sqrt", cloneExprAST(st.D))))
			ans = ast.NewMul(eps, ans)
		}
		if shift {
			ans = mobiusMapCalls(ans, sfbpKey(U), A, false)
		}
		answer := strings.TrimSpace(formatExpr(ans))
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-elliptic-mobius not certified on %q (assignment %d): %s (%s)\n", expr, assignment, answer, ver.Details)
			}
			continue
		}
		okReal, why := lpRealAxisAccept(expr, answer, variable)
		if okReal {
			return mobiusOutcome(expr, variable, opts, user, answer, ver, failed), true
		}
		if why == lpNoRealSample && fallback == nil {
			fallback = &tworadCandidate{answer, ver}
		}
	}
	if fallback != nil {
		return mobiusOutcome(expr, variable, opts, user, fallback.answer, fallback.ver, failed), true
	}
	return nil, false
}

func mobiusOutcome(expr, variable string, opts *IntegrateOptions, user Tracer, answer string, ver *VerificationResult, failed *IntegrationOutcome) *IntegrationOutcome {
	reason := "Quarter-period shift and split of the Mobius radical (alpha + beta csc U)^(k/2) = eps N^(k/2) t^(-k/2), t = sin U, " +
		"then the quartic y^2 = (1-t^2) N(t) t to Legendre F, E, Pi (NIST Handbook 4.16, 19.2.4, 19.2.5, 19.2.7, 19.29); the locally " +
		"constant unit eps of the split (Corless-Jeffrey 1996) is kept as written. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-elliptic-mobius", "Trigonometric Elliptic Reduction, Mobius Radical", reason)
}
