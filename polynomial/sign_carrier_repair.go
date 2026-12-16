package polynomial

// Sign-carrier repair (Ferratica-23vv).
//
// THE LEMMA. Let f be the integrand and G a candidate antiderivative that the independent refuter has
// REFUTED, and put s := D(G). If f^2 = s^2 holds EXACTLY, then eps := f/s satisfies eps^2 = 1, so
// 2*eps*D(eps) = D(eps^2) = 0 and, eps being invertible, D(eps) = 0 off the singular set (the same
// one-line argument CLAUDE.md gives for idempotents: e^2 = e => De*(1 - 2e) = 0 and (1 - 2e)^2 = 1).
// Then F := eps*G satisfies D(F) = eps*s = f on every region where eps is analytic: two square roots
// of the same element differ by a locally constant sign (Corless-Jeffrey 1996, Thm 5). The refuted G
// was therefore the right antiderivative up to a sign that is constant on each region and changes
// across a cut -- the typical wrong answer of a merge such as sqrt(1-sin(x)^2) = cos(x).
//
// Examples: f = sqrt(1-sin(x)^2)/sin(x), G = log(sin(x)): f^2 = cos(x)^2/sin(x)^2 = D(G)^2, so
// F = (sqrt(1-sin(x)^2)/cos(x))*log(sin(x)). f = sqrt(sin(2x))/sqrt(cos(x)^3*sin(x)): f^2 = 2/cos(x)^2.
//
// WHAT IS CHECKED EXACTLY. s is computed by symbolic differentiation (signCarrierDerivative: the chain
// rule on the principal functions). f^2 and s^2 are formed WITHOUT radicals (signCarrierSquare removes
// every sqrt/half-integer power that is a factor, since (sqrt(u))^2 = u for the principal root, and
// declines when a radical sits inside a sum or a function argument), so the identity f^2 = s^2 is an
// identity of single-valued functions and the branch question never arises. It is decided by
// CertifyZeroInField in the radical-free differential field built from the two squares. An
// inconclusive test means NO repair. Hyperbolic calls are excluded (Ferratica-cllv: the field
// build treats them as opaque constants), and so is every call outside the list below. At most two
// parameters; the zero test is over Q(params)(x, generators).
//
// F is then given to the independent refuter, and its record is exactly what the gate would give a
// fresh candidate: a genuine exact certificate if one decides it, otherwise "independent verification
// inconclusive" -- shipped under the default of CLAUDE.md section 7 (Ferratica-4wco). The
// repair runs where a candidate is refuted: the candidates recorded by the gates are repaired before
// the exact core runs (trySignCarrierRepairStage), and the final answer is repaired before the
// refutation veto withholds it (vetoRefutedFinalOutcome).

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// signCarrierMaxNodes bounds f and G, and signCarrierMaxDerivativeNodes the unsimplified derivative
// (a work cap, not a clock: CLAUDE.md section 7).
const (
	signCarrierMaxNodes           = 500
	signCarrierMaxDerivativeNodes = 1400
)

// signCarrierCalls are the only calls f and G may contain. Hyperbolic calls are NOT among them
// (Ferratica-cllv); sec/csc/cot are accepted in f and G and never produced by the derivative.
var signCarrierCalls = []string{"sin", "cos", "tan", "cot", "sec", "csc", "exp", "log", "ln", "sqrt", "cbrt",
	"arcsin", "asin", "arccos", "acos", "arctan", "atan"}

// signCarrierRepairLemma is the theorem text of the record (n = 2); signCarrierLemma(n) its n-th power form.
const signCarrierRepairLemma = "sign-carrier repaired: eps = f/D(G), eps^2 = 1 exactly (f^2 = D(G)^2)"

func signCarrierLemma(n int) string {
	if n == 2 {
		return signCarrierRepairLemma
	}
	return fmt.Sprintf("sign-carrier repaired: eps = f/D(G), eps^%d = 1 exactly (f^%d = D(G)^%d)", n, n, n)
}

// signCarrierRepair repairs a refuted candidate G of the integrand expr. ok is false whenever any step
// is inconclusive. repaired is the string F; record is a Valid, non-skipped Verification.
func signCarrierRepair(expr, formatted, variable string, params []string) (repaired string, record *VerificationResult, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			repaired, record, ok = "", nil, false
		}
	}()
	formatted = strings.TrimSpace(formatted)
	if formatted == "" || variable == "" || isNonElementaryOutputString(formatted) ||
		answerHasRootSum(formatted) || containsNonParserDisplayNotation(formatted) {
		return "", nil, false
	}
	fAST, errs := parser.Parse(expr)
	if len(errs) > 0 || fAST == nil {
		return "", nil, false
	}
	gAST, errs := parser.Parse(formatted)
	if len(errs) > 0 || gAST == nil {
		return "", nil, false
	}
	if astNodeCount(fAST) > signCarrierMaxNodes || astNodeCount(gAST) > signCarrierMaxNodes {
		return "", nil, false
	}
	// Hyperbolic calls and every call outside the list decline.
	if !astCallsWithin(fAST, signCarrierCalls...) || !astCallsWithin(gAST, signCarrierCalls...) {
		return "", nil, false
	}
	if exprHasRealVariableSemantics(fAST) || exprHasRealVariableSemantics(gAST) {
		return "", nil, false
	}
	allParams := radicalTransportParams(variable, fAST, gAST)
	if len(allParams) > 2 {
		return "", nil, false
	}
	// s := D(G), exactly.
	// sqrt(k*Q) = sqrt(k)*sqrt(Q) for a positive rational k (the argument does not change), so a radicand
	// like 2*tan(x)^2+2 is read as sqrt(2)*sqrt(tan(x)^2+1): the constant joins the other constant
	// radicals instead of forming a second generator of the same square class.
	sAST, derivOK := signCarrierDerivative(signCarrierPullOutRadicandConstants(gAST), variable)
	if !derivOK || sAST == nil {
		return "", nil, false
	}
	sAST = rewriteNeutralElements(sAST) // drop the 0*u and 1*u pieces so a product stays a product
	sAST = signCarrierCollapseRootPowers(sAST)
	if astNodeCount(sAST) > signCarrierMaxDerivativeNodes {
		return "", nil, false
	}

	// The order of the radicals involved: 2 for square roots, 3 for cube roots, and so on. The lemma is
	// stated for squares but holds verbatim for n-th powers: if f^n = D(G)^n then eps = f/D(G) has
	// eps^n = 1, so n*eps^(n-1)*D(eps) = 0 and D(eps) = 0 off the singular set (eps is invertible), and
	// (f/D(G))*G is an antiderivative on every region. n = 2 is tried first, then n = L, the lcm of the
	// radical orders (cube roots of unity are the sign carriers of a cube root).
	L := signCarrierRadicalOrder(fAST)
	if lg := signCarrierRadicalOrder(gAST); lg > 0 {
		L = signCarrierLcm(L, lg)
	}
	if L <= 0 || L > 12 {
		return "", nil, false
	}
	ns := []int{2}
	if L > 2 {
		ns = []int{L}
		if L%2 == 0 {
			ns = []int{2, L}
		}
	}
	// Integer multiple angles sin(n*x), cos(n*x) are exact polynomials in sin(x), cos(x); expanding them
	// keeps the pair in one tangent-half-angle tower (rewriteIntegerHarmonicTrigCalls). tan, cot, sec,
	// csc are exact quotients of sin and cos: one generator pair keeps tan(x)^2 and sin(x)^2/cos(x)^2
	// recognizably equal (the builder keeps tan and sin/cos in separate towers).
	prep := func(e ast.Expr) ast.Expr {
		if h, changed := rewriteIntegerHarmonicTrigCalls(e, variable); changed {
			e = h
		}
		return rewriteTrigToSinCos(e)
	}
	nUsed := 0
	for _, n := range ns {
		// f^n without radicals (possible for the integrands the repair targets: products and quotients
		// of radicals of order dividing n and radical-free factors).
		fPow, okF := signCarrierPower(fAST, n)
		if !okF || !signCarrierRadicalFree(fPow) {
			continue
		}
		fPow = prep(fPow)
		// f must not vanish identically (then every G with D(G)^n = 0 would "repair" to 0/0).
		if signCarrierSquaresEqual(fPow, ast.NewNumberLiteral(big.NewRat(0, 1)), variable, allParams) {
			return "", nil, false
		}
		// s^n = f^n, exactly. First by raising s syntactically (radical factors are removed with
		// (u^(p/q))^n = u^(pn/q)); if s carries a radical inside a sum -- the usual shape of a derivative
		// of a log/arctan of radicals -- then in the field of G's radicals: for n = 2 with Kummer-
		// independent square roots and a formal sign for every collapsed perfect square
		// (signCarrierSSquaredEqualsF), for n > 2 with a single radical generator
		// (signCarrierSinglePowerEqualsF).
		equal := false
		if sPow, okS := signCarrierPower(sAST, n); okS && signCarrierRadicalFree(sPow) {
			equal = signCarrierSquaresEqual(fPow, prep(sPow), variable, allParams)
		} else if n == 2 {
			equal = signCarrierSSquaredEqualsF(prep(sAST), fPow, variable, allParams)
		} else {
			equal = signCarrierSinglePowerEqualsF(prep(sAST), fPow, n, variable, allParams)
		}
		if equal {
			nUsed = n
			break
		}
	}
	if nUsed == 0 {
		return "", nil, false
	}
	lemma := signCarrierLemma(nUsed)
	// F = (f/s)*G with the common atoms of f and s cancelled (exact: a/b divided by c/b is a/c). The
	// unsimplified chain-rule derivative can be huge; the CAS's simplified derivative replaces it when it is
	// provably the SAME function (signs included: the radical ring identity s' = s, power 1), because eps =
	// f/s' is +-1 only if s' = +-s and (f/s')*G has derivative f only if s' = s exactly.
	sForEps := ast.Expr(sAST)
	if compact, ok := signCarrierCompactDerivative(formatted, variable); ok && astNodeCount(compact) < astNodeCount(sAST) &&
		signCarrierRingIdentity(prep(sAST), 1, prep(compact), variable, allParams) {
		sForEps = compact
	}
	eps := signCarrierQuotient(fAST, sForEps)
	repaired = "(" + formatExpr(eps) + ")*(" + formatted + ")"
	repaired = normalizeRedundantSymbolParens(repaired)
	if refuted, _ := preExactIndependentRefutation(expr, repaired, variable, params); refuted {
		return "", nil, false
	}
	// F's own verdict, computed afresh: an exact certificate if one decides it, else inconclusive.
	if cert, certOK := preExactExactFieldCertificate(expr, repaired, variable); certOK {
		return repaired, newVerified(lemma + "; " + sanitizePreExactText(cert.Details)), true
	}
	if cert, certOK := preExactTranscendentalFieldCertificate(expr, repaired, variable); certOK {
		return repaired, newVerified(lemma + "; " + sanitizePreExactText(cert.Details)), true
	}
	// Verified on the strength of the lemma itself (f^2 = D(G)^2 was proved exactly above, so eps = f/D(G)
	// is a locally constant sign, Corless-Jeffrey Thm 5); only the INDEPENDENT field certificate is
	// absent, which the Details say.
	return repaired, newVerified(lemma + "; independent verification inconclusive: no exact certificate decided the repaired " +
		"answer; the independent refuter found no counterexample"), true
}

// signCarrierRepairOutcome wraps a repaired string as a service-level outcome.
func signCarrierRepairOutcome(expr, variable, repaired string, record *VerificationResult, source string) *IntegrationOutcome {
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: repaired,
		Certificate: &IntegrationCertificate{
			Engine:       "service-preexact-candidate",
			Method:       "sign-carrier-repair",
			Verified:     record.Certifies(),
			Verification: record,
			Reason:       "the candidate from " + source + " was refuted, but f^2 = D(G)^2 holds exactly, so eps = f/D(G) is a locally constant sign and (f/D(G))*G is an antiderivative on every region (Corless-Jeffrey 1996 Thm 5)",
		},
		Status:    IntegrationStatusSuccess,
		Semantics: IntegrationSemanticProvedElementary,
	}
}

// trySignCarrierRepairStage repairs, before the exact core runs, the first candidate that some
// acceptance gate refuted for this very integrand on this request.
func trySignCarrierRepairStage(expr, variable string, opts *IntegrateOptions) (*IntegrationOutcome, bool) {
	if opts == nil || opts.routeWork == nil {
		return nil, false
	}
	var params []string
	params = opts.Params
	want := canonicalDisplayForm(expr)
	for _, p := range opts.routeWork.refutedCandidates() {
		if canonicalDisplayForm(p.integrand) != want {
			continue
		}
		repaired, record, ok := signCarrierRepair(expr, p.answer, variable, params)
		if !ok {
			continue
		}
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "sign-carrier-repair stage integrand=%q refuted=%q repaired=%q\n", expr, p.answer, repaired)
		}
		return signCarrierRepairOutcome(expr, variable, repaired, record, "a pre-exact route"), true
	}
	return nil, false
}

// ---------------------------------------------------------------------------------------------------
// Exact helpers
// ---------------------------------------------------------------------------------------------------

func signCarrierNum(r int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(r, 1)) }

// signCarrierDerivative differentiates e with respect to v by the chain rule on the principal
// functions. ok is false for anything outside signCarrierCalls, a non-numeric exponent, or a
// variable exponent.
func signCarrierDerivative(e ast.Expr, v string) (ast.Expr, bool) {
	if e == nil {
		return nil, false
	}
	if isConstantWrtVar(e, v) {
		return signCarrierNum(0), true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == v {
			return signCarrierNum(1), true
		}
		return signCarrierNum(0), true
	case *ast.UnaryExpr:
		d, ok := signCarrierDerivative(n.Expr, v)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: d}, true
		case ast.UnaryPlus:
			return d, true
		}
		return nil, false
	case *ast.BinaryExpr:
		dl, ok := signCarrierDerivative(n.Left, v)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			dr, ok := signCarrierDerivative(n.Right, v)
			if !ok {
				return nil, false
			}
			return ast.NewAdd(dl, dr), true
		case ast.BinarySub:
			dr, ok := signCarrierDerivative(n.Right, v)
			if !ok {
				return nil, false
			}
			return ast.NewSub(dl, dr), true
		case ast.BinaryMul:
			dr, ok := signCarrierDerivative(n.Right, v)
			if !ok {
				return nil, false
			}
			return ast.NewAdd(ast.NewMul(dl, cloneExprAST(n.Right)), ast.NewMul(cloneExprAST(n.Left), dr)), true
		case ast.BinaryDiv:
			dr, ok := signCarrierDerivative(n.Right, v)
			if !ok {
				return nil, false
			}
			num := ast.NewSub(ast.NewMul(dl, cloneExprAST(n.Right)), ast.NewMul(cloneExprAST(n.Left), dr))
			return ast.NewDiv(num, ast.NewPower(cloneExprAST(n.Right), signCarrierNum(2))), true
		case ast.BinaryPow:
			r, isNum := evalNumericRationalConstant(n.Right)
			if !isNum || r == nil {
				// c^u with c free of the variable: D(c^u) = c^u*log(c)*u' (the principal power).
				if isConstantWrtVar(n.Left, v) {
					du, ok := signCarrierDerivative(n.Right, v)
					if !ok {
						return nil, false
					}
					return ast.NewMul(du, ast.NewMul(cloneExprAST(n), ast.NewCall("log", cloneExprAST(n.Left)))), true
				}
				return nil, false
			}
			if r.Sign() == 0 {
				return signCarrierNum(0), true
			}
			pow := ast.NewPower(cloneExprAST(n.Left), ast.NewNumberLiteral(new(big.Rat).Sub(r, big.NewRat(1, 1))))
			return ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(r)), ast.NewMul(pow, dl)), true
		}
		return nil, false
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		u := n.Args[0]
		du, ok := signCarrierDerivative(u, v)
		if !ok {
			return nil, false
		}
		one := signCarrierNum(1)
		cu := func() ast.Expr { return cloneExprAST(u) }
		sq := func(x ast.Expr) ast.Expr { return ast.NewPower(x, signCarrierNum(2)) }
		var outer ast.Expr
		switch strings.ToLower(n.Callee.Name) {
		case "exp":
			outer = ast.NewCall("exp", cu())
		case "sin":
			outer = ast.NewCall("cos", cu())
		case "cos":
			outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("sin", cu())}
		case "tan":
			outer = ast.NewDiv(one, sq(ast.NewCall("cos", cu())))
		case "cot":
			outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(signCarrierNum(1), sq(ast.NewCall("sin", cu())))}
		case "sec":
			outer = ast.NewDiv(ast.NewCall("sin", cu()), sq(ast.NewCall("cos", cu())))
		case "csc":
			outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(ast.NewCall("cos", cu()), sq(ast.NewCall("sin", cu())))}
		case "log", "ln":
			outer = ast.NewDiv(one, cu())
		case "sqrt":
			outer = ast.NewDiv(one, ast.NewMul(signCarrierNum(2), ast.NewCall("sqrt", cu())))
		case "cbrt":
			outer = ast.NewDiv(one, ast.NewMul(signCarrierNum(3), sq(ast.NewCall("cbrt", cu()))))
		case "arcsin", "asin":
			outer = ast.NewDiv(one, ast.NewCall("sqrt", ast.NewSub(signCarrierNum(1), sq(cu()))))
		case "arccos", "acos":
			outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(signCarrierNum(1), ast.NewCall("sqrt", ast.NewSub(signCarrierNum(1), sq(cu()))))}
		case "arctan", "atan":
			outer = ast.NewDiv(one, ast.NewAdd(signCarrierNum(1), sq(cu())))
		default:
			return nil, false
		}
		return ast.NewMul(du, outer), true
	}
	return nil, false
}

// signCarrierRadicalFree reports whether e has no sqrt/cbrt/root call and no power with a non-integer
// exponent anywhere (including inside function arguments); a power with a non-numeric exponent is
// admitted only over a positive numeric base (the exponential 3^(3*x)).
func signCarrierRadicalFree(e ast.Expr) bool {
	ok := true
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || !ok {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				r, isNum := evalNumericRationalConstant(n.Right)
				if isNum && r != nil {
					if !r.IsInt() {
						ok = false
						return
					}
				} else if b, isBase := evalNumericRationalConstant(n.Left); !isBase || b == nil || b.Sign() <= 0 {
					// a non-numeric exponent is an exponential only over a positive numeric base (3^(3*x))
					ok = false
					return
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt", "cbrt", "root", "surd", "nthroot":
					ok = false
					return
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return ok
}

// signCarrierSquare is signCarrierPower for n = 2.
func signCarrierSquare(e ast.Expr) (ast.Expr, bool) { return signCarrierPower(e, 2) }

// signCarrierPower returns an expression equal to e^n in which every radical that is a FACTOR has been
// removed, using (u^(p/q))^n = u^(p*n/q) for q | n (the principal root: an integer power of the principal
// q-th root is the principal power, Corless-Jeffrey 1996 Thm 1). ok is false when a radical sits inside a
// sum or a function argument, or its order does not divide n (then e^n still carries it).
func signCarrierPower(e ast.Expr, n int) (ast.Expr, bool) {
	if e == nil || n < 1 {
		return nil, false
	}
	nLit := ast.NewNumberLiteral(big.NewRat(int64(n), 1))
	if signCarrierRadicalFree(e) {
		return ast.NewPower(cloneExprAST(e), nLit), true
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		inner, ok := signCarrierPower(x.Expr, n)
		if !ok {
			return nil, false
		}
		if x.Op == ast.UnaryMinus && n%2 == 1 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: inner}, true
		}
		return inner, true // (-u)^n = u^n for even n; (+u)^n = u^n
	case *ast.BinaryExpr:
		switch x.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			l, ok := signCarrierPower(x.Left, n)
			if !ok {
				return nil, false
			}
			r, ok := signCarrierPower(x.Right, n)
			if !ok {
				return nil, false
			}
			if x.Op == ast.BinaryMul {
				return ast.NewMul(l, r), true
			}
			return ast.NewDiv(l, r), true
		case ast.BinaryPow:
			r, isNum := evalNumericRationalConstant(x.Right)
			if !isNum || r == nil {
				return nil, false
			}
			if r.IsInt() {
				b, ok := signCarrierPower(x.Left, n)
				if !ok {
					return nil, false
				}
				return ast.NewPower(b, ast.NewNumberLiteral(new(big.Rat).Set(r))), true
			}
			scaled := new(big.Rat).Mul(r, big.NewRat(int64(n), 1))
			if !scaled.IsInt() {
				return nil, false
			}
			return ast.NewPower(cloneExprAST(x.Left), ast.NewNumberLiteral(scaled)), true
		}
	case *ast.CallExpr:
		if x.Callee != nil && len(x.Args) == 1 {
			switch strings.ToLower(x.Callee.Name) {
			case "sqrt":
				if n%2 == 0 {
					return ast.NewPower(cloneExprAST(x.Args[0]), ast.NewNumberLiteral(big.NewRat(int64(n/2), 1))), true
				}
			case "cbrt":
				if n%3 == 0 {
					return ast.NewPower(cloneExprAST(x.Args[0]), ast.NewNumberLiteral(big.NewRat(int64(n/3), 1))), true
				}
			}
		}
	}
	return nil, false
}

// signCarrierRadicalOrder is the lcm of the orders of the radicals of e: 2 for sqrt and a half-integer
// power, 3 for cbrt and a third-integer power, ... 1 when e has no radical. 0 flags a power whose
// exponent has a denominator above 12.
func signCarrierRadicalOrder(e ast.Expr) int {
	order := 1
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || order == 0 {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if r, ok := evalNumericRationalConstant(n.Right); ok && r != nil && !r.IsInt() {
					q := r.Denom()
					if !q.IsInt64() || q.Int64() > 12 {
						order = 0
						return
					}
					order = signCarrierLcm(order, int(q.Int64()))
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt":
					order = signCarrierLcm(order, 2)
				case "cbrt":
					order = signCarrierLcm(order, 3)
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return order
}

func signCarrierLcm(a, b int) int {
	if a <= 0 || b <= 0 {
		return 0
	}
	x, y := a, b
	for y != 0 {
		x, y = y, x%y
	}
	return a / x * b
}

// signCarrierSquaresEqual decides a == b exactly in the radical-free differential field built from the
// two expressions (Q(params)(x, generators)); any difficulty is "not equal / unknown".
func signCarrierSquaresEqual(a, b ast.Expr, variable string, params []string) bool {
	op := newSignCarrierOpaque()
	a, b = op.abstract(a), op.abstract(b)
	params = append(append([]string(nil), params...), op.params()...)
	// The builder adjoins an exponential generator the first time it meets one and can only express a
	// LATER exponential as an integer power of it, so exp(3x*L) built before exp(-3/4*x*L) is refused;
	// the opposite order works. Both orders are tried.
	if eq, built := signCarrierSquaresEqualOrdered(a, b, variable, params); built {
		return eq
	}
	eq, _ := signCarrierSquaresEqualOrdered(b, a, variable, params)
	return eq
}

// signCarrierSquaresEqualOrdered builds first then second; built is false when the field build failed.
func signCarrierSquaresEqualOrdered(a, b ast.Expr, variable string, params []string) (equal, built bool) {
	defer func() {
		if r := recover(); r != nil {
			equal, built = false, true
		}
	}()
	builder := NewFieldBuilderWithParams(variable, params)
	builder.NormalizePiToPiHalf = true
	builder.CanonicalizeExpConstants = true
	ra, err := builder.Build(a)
	if err != nil || ra == nil {
		return false, false
	}
	rb, err := builder.Build(b)
	if err != nil || rb == nil {
		return false, false
	}
	builder.Field.SyncDerivationFromExtensions()
	// An algebraic generator that neither side mentions is only a derivation artifact (arcsin(x/a)
	// adjoins sqrt(1-(x/a)^2) for ITS derivative); the difference lives in the radical-free subfield.
	if fieldHasAlgebraicExtensionInRF(ra, builder.Field) || fieldHasAlgebraicExtensionInRF(rb, builder.Field) ||
		shouldSkipVerificationForField(builder.Field) {
		return false, true
	}
	diff := ra.Sub(rb)
	return CertifyZeroInField(diff, builder.Field).Status == ZeroInFieldZero, true
}

// signCarrierFactors flattens a product/quotient into a sign, numerator atoms and denominator atoms.
func signCarrierFactors(e ast.Expr, sign *int, num, den *[]ast.Expr, inDen bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			*sign = -*sign
			signCarrierFactors(n.Expr, sign, num, den, inDen)
			return
		}
		if n.Op == ast.UnaryPlus {
			signCarrierFactors(n.Expr, sign, num, den, inDen)
			return
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			signCarrierFactors(n.Left, sign, num, den, inDen)
			signCarrierFactors(n.Right, sign, num, den, inDen)
			return
		case ast.BinaryDiv:
			signCarrierFactors(n.Left, sign, num, den, inDen)
			signCarrierFactors(n.Right, sign, num, den, !inDen)
			return
		}
	case *ast.NumberLiteral:
		if n.Value != nil && n.Value.Cmp(big.NewRat(1, 1)) == 0 {
			return
		}
	}
	if inDen {
		*den = append(*den, e)
	} else {
		*num = append(*num, e)
	}
}

// signCarrierQuotient returns f/s with the atoms common to numerator-with-numerator and
// denominator-with-denominator cancelled: (Nf/Df)/(Ns/Ds) = (Nf*Ds)/(Df*Ns), and a factor that occurs
// in Nf and Ns (or Df and Ds) divides out. Only textually identical atoms cancel.
func signCarrierQuotient(f, s ast.Expr) ast.Expr {
	sf, ss := 1, 1
	var nf, df, ns, ds []ast.Expr
	signCarrierFactors(f, &sf, &nf, &df, false)
	signCarrierFactors(s, &ss, &ns, &ds, false)
	cancel := func(a, b []ast.Expr) ([]ast.Expr, []ast.Expr) {
		used := make([]bool, len(b))
		var ra []ast.Expr
		for _, x := range a {
			fx := formatExpr(x)
			hit := false
			for j, y := range b {
				if !used[j] && formatExpr(y) == fx {
					used[j], hit = true, true
					break
				}
			}
			if !hit {
				ra = append(ra, x)
			}
		}
		var rb []ast.Expr
		for j, y := range b {
			if !used[j] {
				rb = append(rb, y)
			}
		}
		return ra, rb
	}
	nf, ns = cancel(nf, ns)
	df, ds = cancel(df, ds)
	num := append(append([]ast.Expr{}, nf...), ds...)
	den := append(append([]ast.Expr{}, df...), ns...)
	prod := func(xs []ast.Expr) ast.Expr {
		if len(xs) == 0 {
			return signCarrierNum(1)
		}
		out := cloneExprAST(xs[0])
		for _, x := range xs[1:] {
			out = ast.NewMul(out, cloneExprAST(x))
		}
		return out
	}
	var out ast.Expr = prod(num)
	if len(den) > 0 {
		out = ast.NewDiv(out, prod(den))
	}
	if sf*ss < 0 {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out
}

// signCarrierSSquaredEqualsF decides s^2 = f^2 when s has a radical inside a sum. s (an AST produced by
// signCarrierDerivative, so a pure chain-rule expression whose radicals are syntactic sqrt atoms) is
// built in the differential field together with f^2 (radical-free); the radicals become generators
// y_i with y_i^2 = P_i. The identity s^2 - f^2 = 0 is then an identity in the ring
// K[y_1..y_k]/(y_i^2 - P_i), and evaluating y_i at the principal root of P_i is a ring homomorphism
// into the meromorphic functions, so a zero in the ring is an identity of functions. Zero-divisor
// pitfalls (blind merges of dependent radicals) are excluded by requiring the built tower to be
// Kummer-independent after the positive-square proportionality is removed, with exp / log / tan
// generators allowed in the radicands (Lang VI Thm 8.1/8.2 over Q(params)(x, generators)).
func signCarrierSSquaredEqualsF(sAST, fSq ast.Expr, variable string, params []string) bool {
	return signCarrierRingIdentity(sAST, 2, fSq, variable, params)
}

// signCarrierRingIdentity decides lhs^power = rhs in the ring of the radicals of both sides, by the
// method described at signCarrierSSquaredEqualsF. power 1 is used to check that a compact rewriting of
// D(G) is the same function (signs included), power 2 for s^2 = f^2.
func signCarrierRingIdentity(lhs ast.Expr, power int, rhs ast.Expr, variable string, params []string) (equal bool) {
	defer func() {
		if r := recover(); r != nil {
			equal = false
		}
	}()
	op := newSignCarrierOpaque()
	lhs, rhs = op.abstract(lhs), op.abstract(rhs)
	params = append(append([]string(nil), params...), op.params()...)
	// Sort the sqrt atoms: perfect squares collapse (the builder extracts the root and loses the sign), the
	// rest must each be a generator. A collapsed atom is carried with a formal sign Z = +-1 and the
	// identity must hold for EVERY sign pattern (the real sign is locally constant on C minus the cuts).
	collapsed, atomsOK := signCarrierAnalyzeAtoms(ast.NewAdd(cloneExprAST(lhs), cloneExprAST(rhs)), variable, params)
	if !atomsOK || len(collapsed) > 3 {
		return false
	}
	names := map[string]string{}
	var signNames []string
	for key := range collapsed {
		z := fmt.Sprintf("Zsgn%d", len(signNames))
		names[key] = z
		signNames = append(signNames, z)
	}
	lSigned, rSigned := lhs, rhs
	if len(collapsed) > 0 {
		lSigned = signCarrierWithSigns(lhs, collapsed, names)
		rSigned = signCarrierWithSigns(rhs, collapsed, names)
	}
	builder := NewFieldBuilderWithParams(variable, append(append([]string(nil), params...), signNames...))
	builder.NormalizePiToPiHalf = true
	builder.CanonicalizeExpConstants = true
	sRF, err := builder.Build(lSigned)
	if err != nil || sRF == nil {
		return false
	}
	fRF, err := builder.Build(rSigned)
	if err != nil || fRF == nil {
		return false
	}
	builder.Field.SyncDerivationFromExtensions()
	if shouldSkipVerificationForField(builder.Field) {
		return false
	}
	sRF, fRF, eliminated := eliminatePositivelyProportionalSquareRoots(builder.Field, sRF, fRF)
	if !signCarrierKummerIndependent(builder.Field, variable, params, eliminated) {
		return false
	}
	spow := sRF
	for i := 1; i < power; i++ {
		spow = spow.Mul(sRF)
	}
	// Every sign pattern: substitute Z_j = +-1 and compare.
	for pattern := 0; pattern < 1<<len(signNames); pattern++ {
		sq := spow
		fr := fRF
		for j, z := range signNames {
			val := int64(1)
			if pattern&(1<<j) != 0 {
				val = -1
			}
			sq = substituteVarInRationalFunc(sq, z, NewRationalConst(big.NewRat(val, 1)))
			fr = substituteVarInRationalFunc(fr, z, NewRationalConst(big.NewRat(val, 1)))
		}
		if fieldHasAlgebraicExtension(builder.Field) {
			if r, err := ReduceRationalFuncModuloField(sq, builder.Field); err == nil && r != nil {
				sq = r
			}
			if r, err := ReduceRationalFuncModuloField(fr, builder.Field); err == nil && r != nil {
				fr = r
			}
		}
		if CertifyZeroInField(sq.Sub(fr), builder.Field).Status != ZeroInFieldZero {
			return false
		}
	}
	return true
}

// signCarrierKummerIndependent is builderSquareRootsKummerIndependentWith with the transcendental
// generators of the tower (exp, log, tan) allowed in the radicands.
func signCarrierKummerIndependent(field *DifferentialField, variable string, params []string, eliminated map[string]bool) bool {
	if field == nil || field.HasAlgebraicConstants() {
		return false
	}
	allowed := map[string]bool{variable: true}
	for _, p := range params {
		allowed[p] = true
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" {
			continue
		}
		switch ext.Type {
		case ExtensionExp, ExtensionLog, ExtensionTan:
			allowed[ext.Var] = true
		}
	}
	var radicands []*RationalFunc
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || eliminated[ext.Var] {
			continue
		}
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.degree != 2 || rad.radicand == nil || rad.radicand.IsZero() {
			return false
		}
		for _, poly := range []*PolyMV{rad.radicand.Num, rad.radicand.Den} {
			for _, v := range collectPolyVariables(poly) {
				if !allowed[v] {
					return false
				}
			}
		}
		radicands = append(radicands, rad.radicand)
	}
	indep, ok := (&squareClassSolver{gens: radicands}).independent()
	return ok && indep
}

// signCarrierRadicandAtoms lists the radicands of the sqrt calls and half-integer powers of e.
func signCarrierRadicandAtoms(e ast.Expr) []ast.Expr {
	bases, orders := signCarrierRadicalBases(e)
	var out []ast.Expr
	for i, b := range bases {
		if orders[i] == 2 {
			out = append(out, b)
		}
	}
	return out
}

// signCarrierAnalyzeAtoms examines the sqrt atoms of e in a scratch differential field and sorts them:
//
//   - a radical whose radicand is a perfect square of the tower (sqrt(1+tan(x)^2) in the half-angle
//     tower, sqrt(sin(x)^2)): the builder EXTRACTS the root c (c^2 = P, verified here by an exact zero
//     test) and loses the sign, so it is returned in collapsed (keyed by the canonical radicand text) and
//     must be carried as eps*c with a formal sign eps = +-1, locally constant on C minus the zeros and cuts;
//   - every other distinct radicand must have received its own algebraic generator (a positive numeric
//     perfect square, sqrt(4) = 2, is exact and exempt). Any shortfall means the builder merged a radical
//     sign-blindly through its factors, and ok is false.
func signCarrierAnalyzeAtoms(e ast.Expr, variable string, params []string) (collapsed map[string]bool, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			collapsed, ok = nil, false
		}
	}()
	collapsed = map[string]bool{}
	atoms := signCarrierRadicandAtoms(e)
	if len(atoms) == 0 {
		return collapsed, true
	}
	b := NewFieldBuilderWithParams(variable, params)
	b.NormalizePiToPiHalf = true
	b.CanonicalizeExpConstants = true
	countGens := func() int {
		n := 0
		for _, ext := range b.Field.Extensions {
			if ext != nil && ext.Type == ExtensionAlgebraic {
				n++
			}
		}
		return n
	}
	seen := map[string]bool{}
	genAtoms := 0
	for _, a := range atoms {
		if r, isNum := evalNumericRationalConstant(a); isNum && r != nil && r.Sign() > 0 {
			rn, rd := new(big.Int).Sqrt(r.Num()), new(big.Int).Sqrt(r.Denom())
			if new(big.Int).Mul(rn, rn).Cmp(r.Num()) == 0 && new(big.Int).Mul(rd, rd).Cmp(r.Denom()) == 0 {
				continue
			}
		}
		prf, err := b.Build(cloneExprAST(a))
		if err != nil || prf == nil {
			return nil, false
		}
		key := prf.Simplify().String()
		if seen[key] {
			continue
		}
		seen[key] = true
		before := countGens()
		crf, err := b.Build(ast.NewCall("sqrt", cloneExprAST(a)))
		if err != nil || crf == nil {
			return nil, false
		}
		if countGens() > before {
			genAtoms++
			continue
		}
		// No new generator: either a perfect square extracted as c (c^2 = P exactly), or a sign-blind
		// merge through earlier radicals. Only the first is admitted.
		b.Field.SyncDerivationFromExtensions()
		if CertifyZeroInField(crf.Mul(crf).Sub(prf), b.Field).Status != ZeroInFieldZero || fieldHasAlgebraicExtensionInRF(crf, b.Field) {
			return nil, false
		}
		collapsed[canonicalDisplayForm(formatExpr(a))] = true
	}
	if countGens() != genAtoms {
		return nil, false
	}
	return collapsed, true
}

// fieldHasAlgebraicExtensionInRF reports whether rf involves an algebraic generator of field.
func fieldHasAlgebraicExtensionInRF(rf *RationalFunc, field *DifferentialField) bool {
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic && ext.Var != "" &&
			(polyMVDependsOnVar(rf.Num, ext.Var) || polyMVDependsOnVar(rf.Den, ext.Var)) {
			return true
		}
	}
	return false
}

// signCarrierWithSigns rewrites every collapsed radical atom sqrt(a) to Z_a*sqrt(a) and a^(m/2) to
// (Z_a*sqrt(a))^m, Z_a a fresh symbol (a formal locally constant sign). names maps the canonical radicand
// text to its symbol.
func signCarrierWithSigns(e ast.Expr, collapsed map[string]bool, names map[string]string) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: signCarrierWithSigns(n.Expr, collapsed, names)}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, ok := evalNumericRationalConstant(n.Right); ok && r != nil && !r.IsInt() && r.Denom().Cmp(big.NewInt(2)) == 0 {
				key := canonicalDisplayForm(formatExpr(n.Left))
				if collapsed[key] {
					z := names[key]
					base := ast.NewMul(ast.NewVariable(z), ast.NewCall("sqrt", signCarrierWithSigns(n.Left, collapsed, names)))
					return ast.NewPower(base, ast.NewNumberLiteral(new(big.Rat).SetInt(r.Num())))
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: signCarrierWithSigns(n.Left, collapsed, names), Right: signCarrierWithSigns(n.Right, collapsed, names)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = signCarrierWithSigns(a, collapsed, names)
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(args) == 1 {
			key := canonicalDisplayForm(formatExpr(n.Args[0]))
			if collapsed[key] {
				return ast.NewMul(ast.NewVariable(names[key]), &ast.CallExpr{Callee: n.Callee, Args: args})
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// signCarrierTermCoefficient splits a sum term into a rational coefficient and the rest (nil = 1).
func signCarrierTermCoefficient(e ast.Expr) (*big.Rat, ast.Expr) {
	if r, ok := evalNumericRationalConstant(e); ok && r != nil {
		return r, nil
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		c, rest := signCarrierTermCoefficient(u.Expr)
		return new(big.Rat).Neg(c), rest
	}
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul {
		if r, ok := evalNumericRationalConstant(b.Left); ok && r != nil {
			c, rest := signCarrierTermCoefficient(b.Right)
			if rest == nil {
				return new(big.Rat).Mul(r, c), nil
			}
			return new(big.Rat).Mul(r, c), rest
		}
	}
	return big.NewRat(1, 1), e
}

func signCarrierSumTerms(e ast.Expr, sign int64, out *[]*[2]interface{}) {
	if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
		signCarrierSumTerms(b.Left, sign, out)
		rs := sign
		if b.Op == ast.BinarySub {
			rs = -sign
		}
		signCarrierSumTerms(b.Right, rs, out)
		return
	}
	c, rest := signCarrierTermCoefficient(e)
	c = new(big.Rat).Mul(c, big.NewRat(sign, 1))
	*out = append(*out, &[2]interface{}{c, rest})
}

// signCarrierPullOutRadicandConstants rewrites sqrt(S) for a SUM S whose terms share a positive rational
// content k != 1 (the gcd of the numeric term coefficients) to sqrt(k)*sqrt(S/k). The input is not mutated.
func signCarrierPullOutRadicandConstants(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: signCarrierPullOutRadicandConstants(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: signCarrierPullOutRadicandConstants(n.Left), Right: signCarrierPullOutRadicandConstants(n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = signCarrierPullOutRadicandConstants(a)
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(args) == 1 {
			if b, ok := args[0].(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
				var terms []*[2]interface{}
				signCarrierSumTerms(args[0], 1, &terms)
				var content *big.Rat
				for _, t := range terms {
					c := t[0].(*big.Rat)
					if c.Sign() == 0 {
						continue
					}
					abs := new(big.Rat).Abs(c)
					if content == nil {
						content = abs
					} else {
						// gcd of two positive rationals a/b, c/d = gcd(ad, cb)/(bd)
						num := new(big.Int).GCD(nil, nil, new(big.Int).Mul(content.Num(), abs.Denom()), new(big.Int).Mul(abs.Num(), content.Denom()))
						content = new(big.Rat).SetFrac(num, new(big.Int).Mul(content.Denom(), abs.Denom()))
					}
				}
				if content != nil && content.Cmp(big.NewRat(1, 1)) != 0 {
					var sum ast.Expr
					for _, t := range terms {
						c := new(big.Rat).Quo(t[0].(*big.Rat), content)
						var term ast.Expr
						switch rest := t[1].(type) {
						case nil:
							term = ast.NewNumberLiteral(c)
						case ast.Expr:
							if c.Cmp(big.NewRat(1, 1)) == 0 {
								term = cloneExprAST(rest)
							} else {
								term = ast.NewMul(ast.NewNumberLiteral(c), cloneExprAST(rest))
							}
						}
						if sum == nil {
							sum = term
						} else {
							sum = ast.NewAdd(sum, term)
						}
					}
					return ast.NewMul(ast.NewCall("sqrt", ast.NewNumberLiteral(content)), ast.NewCall("sqrt", sum))
				}
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// signCarrierRadicalBases lists (base, order) for every sqrt / cbrt / non-integer power atom of e.
func signCarrierRadicalBases(e ast.Expr) (bases []ast.Expr, orders []int) {
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if r, ok := evalNumericRationalConstant(n.Right); ok && r != nil && !r.IsInt() && r.Denom().IsInt64() {
					bases = append(bases, n.Left)
					orders = append(orders, int(r.Denom().Int64()))
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt":
					bases, orders = append(bases, n.Args[0]), append(orders, 2)
				case "cbrt":
					bases, orders = append(bases, n.Args[0]), append(orders, 3)
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return bases, orders
}

// signCarrierSinglePowerEqualsF decides s^n = f^n for n > 2 when s carries a radical inside a sum
// (cube roots, fourth roots, ...). Every radical atom is first written as an integer power of the
// principal root P^(1/q) (exact: Corless-Jeffrey Thm 1), then built in the differential field, where
// each distinct (P, q) must receive its own simple radical generator y with y^q = P: a shortfall means the
// builder extracted a perfect power or merged radicals through their factors, which is blind to a q-th
// root of unity, and the test declines. The identity is then an identity in the ring
// K[y_1..y_k]/(y_i^q_i - P_i); evaluating y_i at the principal root is a ring homomorphism into the
// meromorphic functions, so a zero in the ring is an identity of functions.
func signCarrierSinglePowerEqualsF(sAST, fPow ast.Expr, n int, variable string, params []string) (equal bool) {
	defer func() {
		if r := recover(); r != nil {
			equal = false
		}
	}()
	op := newSignCarrierOpaque()
	sAST, fPow = op.abstract(sAST), op.abstract(fPow)
	params = append(append([]string(nil), params...), op.params()...)
	sAST = signCarrierNormalizeRootPowers(sAST)
	bases, orders := signCarrierRadicalBases(sAST)
	if len(bases) == 0 {
		return false
	}
	// Scratch analysis: one generator per distinct (radicand, order).
	scratch := NewFieldBuilderWithParams(variable, params)
	scratch.NormalizePiToPiHalf = true
	scratch.CanonicalizeExpConstants = true
	countGens := func(b *FieldBuilder) int {
		c := 0
		for _, ext := range b.Field.Extensions {
			if ext != nil && ext.Type == ExtensionAlgebraic {
				c++
			}
		}
		return c
	}
	distinct := map[string]bool{}
	for i, base := range bases {
		q := orders[i]
		if q < 2 || q > 12 {
			return false
		}
		prf, err := scratch.Build(cloneExprAST(base))
		if err != nil || prf == nil {
			return false
		}
		key := fmt.Sprintf("%s|%d", prf.Simplify().String(), q)
		if distinct[key] {
			continue
		}
		distinct[key] = true
		before := countGens(scratch)
		if _, err := scratch.Build(ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(big.NewRat(1, int64(q))))); err != nil {
			return false
		}
		if countGens(scratch) == before {
			return false // extracted or merged: the q-th root of unity is lost
		}
	}
	if countGens(scratch) != len(distinct) {
		return false
	}
	builder := NewFieldBuilderWithParams(variable, params)
	builder.NormalizePiToPiHalf = true
	builder.CanonicalizeExpConstants = true
	sRF, err := builder.Build(sAST)
	if err != nil || sRF == nil {
		return false
	}
	fRF, err := builder.Build(fPow)
	if err != nil || fRF == nil {
		return false
	}
	builder.Field.SyncDerivationFromExtensions()
	if shouldSkipVerificationForField(builder.Field) || countGens(builder) != len(distinct) {
		return false
	}
	for _, ext := range builder.Field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic {
			if _, ok := simpleRadicalInfo(ext); !ok {
				return false
			}
		}
	}
	spow := sRF
	for i := 1; i < n; i++ {
		spow = spow.Mul(sRF)
	}
	if r, err := ReduceRationalFuncModuloField(spow, builder.Field); err == nil && r != nil {
		spow = r
	}
	if r, err := ReduceRationalFuncModuloField(fRF, builder.Field); err == nil && r != nil {
		fRF = r
	}
	return CertifyZeroInField(spow.Sub(fRF), builder.Field).Status == ZeroInFieldZero
}

// signCarrierNormalizeRootPowers rewrites every power P^(p/q), q > 1, to (P^(1/q))^p. The input tree is
// not mutated.
func signCarrierNormalizeRootPowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: signCarrierNormalizeRootPowers(n.Expr)}
	case *ast.BinaryExpr:
		left := signCarrierNormalizeRootPowers(n.Left)
		right := signCarrierNormalizeRootPowers(n.Right)
		if n.Op == ast.BinaryPow {
			if r, ok := evalNumericRationalConstant(n.Right); ok && r != nil && !r.IsInt() {
				root := ast.NewPower(left, ast.NewNumberLiteral(big.NewRat(1, r.Denom().Int64())))
				return ast.NewPower(root, ast.NewNumberLiteral(new(big.Rat).SetInt(r.Num())))
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = signCarrierNormalizeRootPowers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// signCarrierCompactDerivative is SimplifyString(DifferentiateString(g)) parsed, restricted to the calls
// of the repair. It is only a CANDIDATE for D(G): the caller proves it equal to the chain-rule
// derivative before using it.
func signCarrierCompactDerivative(g, variable string) (ast.Expr, bool) {
	d, err := DifferentiateString(g, variable)
	if err != nil || strings.TrimSpace(d) == "" || len(d) > 4000 {
		return nil, false
	}
	if sd, err := SimplifyString(d, variable); err == nil && strings.TrimSpace(sd) != "" && len(sd) < len(d) {
		d = sd
	}
	parsed, errs := parser.Parse(d)
	if len(errs) > 0 || parsed == nil || !astCallsWithin(parsed, signCarrierCalls...) {
		return nil, false
	}
	return rewriteNeutralElements(signCarrierPullOutRadicandConstants(parsed)), true
}

// repairRefutedCandidate is the sign-carrier repair at the point where an acceptance gate refutes a
// candidate (Ferratica-23vv): dec is the gate's decision for (expr, formatted). When the candidate
// was REFUTED (the route's own classification or the independent refuter) and the lemma applies, the
// repaired answer is returned as the candidate's outcome. The request's refutation list feeds
// trySignCarrierRepairStage for the routes that do not call this (the service handlers).
func repairRefutedCandidate(dec preExactDecision, expr, formatted, variable string, opts *IntegrateOptions) (*IntegrationOutcome, bool) {
	if dec.Accepted || (!dec.Refuted && dec.Verdict != preExactRefuted) {
		return nil, false
	}
	var params []string
	if opts != nil {
		params = opts.Params
	}
	repaired, record, ok := signCarrierRepair(expr, formatted, variable, params)
	if !ok {
		return nil, false
	}
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "sign-carrier-repair candidate integrand=%q refuted=%q repaired=%q\n", expr, formatted, repaired)
	}
	return signCarrierRepairOutcome(expr, variable, repaired, record, "a pre-exact route"), true
}

// signCarrierCollapseRootPowers rewrites (P^(1/q))^k with q | k to P^(k/q) and sqrt(P)^k (k even) to
// P^(k/2): an integer multiple-of-q power of the principal q-th root is exact (the q-th power of the
// principal root is P). The builder otherwise keeps P^(k/q) as a polynomial in the radical generator,
// and a radicand that mentions another generator (1 + (tan^(1/2))^4) is outside the Kummer analysis.
func signCarrierCollapseRootPowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: signCarrierCollapseRootPowers(n.Expr)}
	case *ast.BinaryExpr:
		left := signCarrierCollapseRootPowers(n.Left)
		right := signCarrierCollapseRootPowers(n.Right)
		if n.Op == ast.BinaryPow {
			if k, ok := evalNumericRationalConstant(right); ok && k != nil && k.IsInt() {
				if inner, isPow := left.(*ast.BinaryExpr); isPow && inner.Op == ast.BinaryPow {
					if r, okR := evalNumericRationalConstant(inner.Right); okR && r != nil && !r.IsInt() {
						prod := new(big.Rat).Mul(r, k)
						if prod.IsInt() {
							return ast.NewPower(inner.Left, ast.NewNumberLiteral(prod))
						}
					}
				}
				if call, isCall := left.(*ast.CallExpr); isCall && call.Callee != nil && strings.EqualFold(call.Callee.Name, "sqrt") &&
					len(call.Args) == 1 && k.Num().IsInt64() && k.Num().Int64()%2 == 0 {
					return ast.NewPower(call.Args[0], ast.NewNumberLiteral(big.NewRat(k.Num().Int64()/2, 1)))
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = signCarrierCollapseRootPowers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// ---------------------------------------------------------------------------------------------------
// Opaque transcendental calls
// ---------------------------------------------------------------------------------------------------
//
// The differential-field builder is BRANCH-BLIND for log and the inverse circular functions: it reads
// log(exp(a*x)) as a*x (the jump 2*pi*i*K is lost), may split log(u*v) or log(u^k), and collapse
// arcsin(sin(x)). An identity proved "in the field" about such terms is therefore not about the functions
// (f^2 = log(exp(2x))^2 "equals" s^2 = 4x^2, yet eps = log(exp(2x))/(2x) is not constant). So every log,
// ln, arcsin, asin, arccos, acos, arctan and atan call is replaced by an OPAQUE SYMBOL keyed by its
// canonical text before anything is built: an identity in independent indeterminates holds under every
// substitution, in particular for the functions, so it is sound (and weaker: two calls with different
// text are different indeterminates). exp(log(u)) = u is exact and is simplified first; exp and the
// circular and hyperbolic-free trig functions are exact in the builder and stay. The symbols are extra
// parameters of the builder and do not count toward the two-parameter cap.

var signCarrierOpaqueCalls = map[string]bool{
	"log": true, "ln": true, "arcsin": true, "asin": true, "arccos": true, "acos": true, "arctan": true, "atan": true,
}

type signCarrierOpaque struct {
	names map[string]string
	order []string
}

func newSignCarrierOpaque() *signCarrierOpaque {
	return &signCarrierOpaque{names: map[string]string{}}
}

// params lists the symbols introduced so far.
func (o *signCarrierOpaque) params() []string { return append([]string(nil), o.order...) }

// abstract returns a copy of e with exp(log(u)) simplified to u and each outermost opaque call replaced by
// its symbol. The input tree is not mutated.
func (o *signCarrierOpaque) abstract(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: o.abstract(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: o.abstract(n.Left), Right: o.abstract(n.Right)}
	case *ast.CallExpr:
		if n.Callee == nil {
			return e
		}
		name := strings.ToLower(n.Callee.Name)
		if name == "exp" && len(n.Args) == 1 {
			if inner, ok := n.Args[0].(*ast.CallExpr); ok && inner.Callee != nil && len(inner.Args) == 1 &&
				(strings.EqualFold(inner.Callee.Name, "log") || strings.EqualFold(inner.Callee.Name, "ln")) {
				return o.abstract(inner.Args[0]) // exp(Log u) = u exactly
			}
		}
		if (name == "log" || name == "ln") && len(n.Args) == 1 {
			// log of a positive numeric constant is a real constant with no branch; the builder pairs it
			// with c^u = exp(u*log c), which an opaque symbol would sever.
			if c, isNum := evalNumericRationalConstant(n.Args[0]); isNum && c != nil && c.Sign() > 0 {
				return e
			}
		}
		if signCarrierOpaqueCalls[name] {
			key := canonicalDisplayForm(formatExpr(e))
			sym, have := o.names[key]
			if !have {
				sym = fmt.Sprintf("Zopq%d", len(o.order))
				o.names[key] = sym
				o.order = append(o.order, sym)
			}
			return ast.NewVariable(sym)
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = o.abstract(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}
