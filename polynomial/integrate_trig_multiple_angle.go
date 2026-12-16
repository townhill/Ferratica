package polynomial

// Multiple-angle reduction for the odd-parity chain route (Ferratica-3pgle, RUBI 4.7.1/4.7.7).
//
// The charts of integrate_trig_odd_parity_chain.go need ONE trig argument theta. Integrands such as
//
//	sin(a+b*x)*sin(2*a+2*b*x)^(3/2),   cos(2*(a+b*x))*sqrt(c*tan(a+b*x)*tan(2*(a+b*x)))
//
// mix theta and 2*theta. When every argument is an integer multiple of one base phi (theta_j = m_j*phi,
// m_j an integer: beta_j = m_j*beta and alpha_j = m_j*alpha for theta_j = alpha_j + beta_j*x, decided
// exactly over Q(params)), de Moivre's formula (cos phi + i sin phi)^m = cos(m phi) + i sin(m phi)
// (NIST Handbook 4.14.1-4.14.2, 4.21.27-4.21.28 for m = 2) gives the identities of VALUES
//
//	cos(m phi) = Sum_{k even} (-1)^(k/2) C(m,k) cos(phi)^(m-k) sin(phi)^k,
//	sin(m phi) = Sum_{k odd}  (-1)^((k-1)/2) C(m,k) cos(phi)^(m-k) sin(phi)^k,
//
// with sin(-m phi) = -sin(m phi) and cos(-m phi) = cos(m phi). Replacing a subexpression by one with
// the same value leaves every principal radical of it unchanged, so the rewritten integrand is the same
// function and the charts apply to it as written.

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

const trigMultipleAngleMax = 12

// trigReduceMultipleAngles rewrites sin/cos (and tan, cot, sec, csc) of integer multiples of one base
// argument in terms of sin and cos of the base. ok=false when the arguments are not all integer
// multiples of one base, a multiple exceeds trigMultipleAngleMax, or nothing would change.
func trigReduceMultipleAngles(e ast.Expr, variable string) (ast.Expr, bool) {
	var args []ast.Expr
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 && isCircularTrigName(strings.ToLower(v.Callee.Name)) &&
				containsVariable(v.Args[0], variable) {
				key := strings.TrimSpace(formatExpr(v.Args[0]))
				if !seen[key] {
					seen[key] = true
					args = append(args, v.Args[0])
				}
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		}
	}
	walk(e)
	if len(args) < 2 {
		return nil, false
	}
	params := collectFreeParams(e, variable)
	base, multiples, phases, ok := trigCommonMultipleBasePhased(args, variable, params)
	if !ok {
		return nil, false
	}
	byKey := map[string]int{}
	phaseOf := map[string]*big.Rat{}
	allOne := true
	for i, a := range args {
		key := strings.TrimSpace(formatExpr(a))
		byKey[key] = multiples[i]
		phaseOf[key] = phases[i]
		if multiples[i] != 1 || phases[i].Sign() != 0 {
			allOne = false
		}
	}
	if allOne {
		return nil, false
	}
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 {
				if m, isArg := byKey[strings.TrimSpace(formatExpr(v.Args[0]))]; isArg {
					sinM := trigDeMoivre(base, m, true)
					cosM := trigDeMoivre(base, m, false)
					if ph := phaseOf[strings.TrimSpace(formatExpr(v.Args[0]))]; ph != nil && ph.Sign() != 0 {
						// sin(m*phi + d) = sin(m*phi) cos d + cos(m*phi) sin d, cos(m*phi + d) = cos(m*phi) cos d -
						// sin(m*phi) sin d (NIST Handbook 4.21.2-4.21.3), with exact cos d, sin d for d = r*pi.
						cd, sd := trigExactCosSinPi(ph)
						sinM, cosM = ast.NewAdd(ast.NewMul(sinM, cd), ast.NewMul(cosM, sd)),
							ast.NewSub(ast.NewMul(cloneExprAST(cosM), cloneExprAST(cd)), ast.NewMul(cloneExprAST(sinM), cloneExprAST(sd)))
					}
					one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
					switch strings.ToLower(v.Callee.Name) {
					case "sin":
						return sinM
					case "cos":
						return cosM
					case "tan":
						return ast.NewDiv(sinM, cosM)
					case "cot":
						return ast.NewDiv(cosM, sinM)
					case "sec":
						return ast.NewDiv(one(), cosM)
					case "csc":
						return ast.NewDiv(one(), sinM)
					}
				}
			}
			out := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				out[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: out}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: rewrite(v.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: v.Op, Left: rewrite(v.Left), Right: rewrite(v.Right)}
		}
		return cloneExprAST(n)
	}
	return rewrite(e), true
}

// trigCommonMultipleBase finds phi with args[j] = m_j*phi, m_j integers, phi = args[0]/D (D the lcm
// of the denominators of the ratios args[j]/args[0]). The ratio test is exact: beta_j/beta_0 must be
// a rational constant q_j over Q(params) and alpha_j - q_j*alpha_0 must vanish.
func trigCommonMultipleBase(args []ast.Expr, variable string, params []string) (ast.Expr, []int, bool) {
	base, multiples, phases, ok := trigCommonMultipleBasePhased(args, variable, params)
	if !ok {
		return nil, nil, false
	}
	for _, ph := range phases {
		if ph.Sign() != 0 {
			return nil, nil, false
		}
	}
	return base, multiples, true
}

// trigCommonMultipleBasePhased is trigCommonMultipleBase that also admits a constant PHASE: args[j] =
// m_j*phi + r_j*pi with r_j rational of denominator 1, 2, 3, 4 or 6, whose sine and cosine are exact
// (NIST Handbook 4.3); the phase is returned as r_j. The ratio test stays exact over Q(params); the
// phase is read numerically and confirmed to be such an r_j*pi at 1e-13, and every route using it
// checks its final answer against the original integrand.
func trigCommonMultipleBasePhased(args []ast.Expr, variable string, params []string) (ast.Expr, []int, []*big.Rat, bool) {
	xFree := func(e ast.Expr) (*RationalFunc, bool) {
		if e == nil || containsVariable(e, variable) {
			return nil, false
		}
		b := NewFieldBuilderWithParams(variable, params)
		rf, err := b.BuildNormalized(cloneExprAST(e))
		if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
			return nil, false
		}
		return rf.Simplify(), true
	}
	alphas := make([]*RationalFunc, len(args))
	betas := make([]*RationalFunc, len(args))
	for i, a := range args {
		dText, err := DifferentiateString(strings.TrimSpace(formatExpr(a)), variable)
		if err != nil {
			return nil, nil, nil, false
		}
		betaAST, err := parseStandaloneExpr(dText)
		if err != nil || betaAST == nil {
			return nil, nil, nil, false
		}
		beta, ok := xFree(betaAST)
		if !ok || beta.IsZero() {
			return nil, nil, nil, false
		}
		alpha, ok := xFree(substituteSymbolAST(cloneExprAST(a), variable, ast.NewNumberLiteral(new(big.Rat))))
		if !ok {
			return nil, nil, nil, false
		}
		alphas[i], betas[i] = alpha, beta
	}
	qs := make([]*big.Rat, len(args))
	phases := make([]*big.Rat, len(args))
	den := big.NewInt(1)
	for i := range args {
		q, ok := trigLinRationalConstant(betas[i].Div(betas[0]).Simplify())
		if !ok {
			return nil, nil, nil, false
		}
		phases[i] = new(big.Rat)
		if !alphas[i].Sub(alphas[0].Mul(NewRationalFunc(NewPolyConst(q), polyOne))).Simplify().IsZero() {
			// delta = alpha_i - q*alpha_0 at x = 0, a rational multiple of pi with a small denominator.
			at0 := func(e ast.Expr) ast.Expr {
				return substituteSymbolAST(cloneExprAST(e), variable, ast.NewNumberLiteral(new(big.Rat)))
			}
			delta := ast.NewSub(at0(args[i]), ast.NewMul(ast.NewNumberLiteral(q), at0(args[0])))
			r, okR := trigRationalPiMultiple(delta, params)
			if !okR {
				return nil, nil, nil, false
			}
			phases[i] = r
		}
		qs[i] = q
		d := q.Denom()
		den = new(big.Int).Div(new(big.Int).Mul(den, d), new(big.Int).GCD(nil, nil, den, d))
	}
	if !den.IsInt64() || den.Int64() > trigMultipleAngleMax {
		return nil, nil, nil, false
	}
	multiples := make([]int, len(args))
	for i, q := range qs {
		m := new(big.Rat).Mul(q, new(big.Rat).SetInt(den))
		if !m.IsInt() || !m.Num().IsInt64() {
			return nil, nil, nil, false
		}
		mi := m.Num().Int64()
		if mi > trigMultipleAngleMax || mi < -trigMultipleAngleMax || mi == 0 {
			return nil, nil, nil, false
		}
		multiples[i] = int(mi)
	}
	// An argument that IS the base (multiple 1, no phase) is used as written: sin(a+b*x) rather than
	// sin((2*(a+b*x))/2). With phases, args[0] has phase 0 by construction.
	for i, m := range multiples {
		if m == 1 && phases[i].Sign() == 0 {
			return cloneExprAST(args[i]), multiples, phases, true
		}
	}
	base := cloneExprAST(args[0])
	if den.Int64() != 1 {
		base = ast.NewDiv(base, ast.NewNumberLiteral(new(big.Rat).SetInt(den)))
	}
	return base, multiples, phases, true
}

// trigDeMoivre is sin(m*phi) (sine=true) or cos(m*phi) as a polynomial in sin(phi), cos(phi).
func trigDeMoivre(phi ast.Expr, m int, sine bool) ast.Expr {
	neg := false
	if m < 0 {
		m = -m
		neg = sine // sin(-m phi) = -sin(m phi); cos is even
	}
	s := func(k int) ast.Expr {
		if k == 0 {
			return nil
		}
		call := ast.NewCall("sin", cloneExprAST(phi))
		if k == 1 {
			return call
		}
		return ast.NewPower(call, ast.NewNumberLiteral(big.NewRat(int64(k), 1)))
	}
	c := func(k int) ast.Expr {
		if k == 0 {
			return nil
		}
		call := ast.NewCall("cos", cloneExprAST(phi))
		if k == 1 {
			return call
		}
		return ast.NewPower(call, ast.NewNumberLiteral(big.NewRat(int64(k), 1)))
	}
	var sum ast.Expr
	for k := 0; k <= m; k++ {
		if (k%2 == 1) != sine {
			continue
		}
		coef := new(big.Int).Binomial(int64(m), int64(k))
		sign := 1
		if sine {
			if ((k-1)/2)%2 == 1 {
				sign = -1
			}
		} else if (k/2)%2 == 1 {
			sign = -1
		}
		var term ast.Expr = ast.NewNumberLiteral(new(big.Rat).SetInt(coef))
		for _, f := range []ast.Expr{c(m - k), s(k)} {
			if f != nil {
				term = tcMul(term, f)
			}
		}
		if sum == nil {
			if sign < 0 {
				sum = tcNeg(term)
			} else {
				sum = term
			}
			continue
		}
		if sign < 0 {
			sum = ast.NewSub(sum, term)
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	if sum == nil {
		sum = ast.NewNumberLiteral(new(big.Rat))
	}
	if neg {
		return tcNeg(sum)
	}
	return sum
}

// tryIntegrateMultipleAngleTrigQuotient integrates a RATIONAL function of circular trig calls whose
// arguments are integer multiples of one base (cot(5*x)*sin(x), cos(x)*sec(4*x), RUBI 4.7.7) with a trig
// denominator: the exact core builds tan(5x/2) over tan(x/2) and does not return within minutes, while
// the de Moivre rewrite (trigReduceMultipleAngles) is a rational function of sin(phi), cos(phi) of one
// argument that the pipeline integrates in under a second. Radicals are left to the odd-parity chain
// (which applies the same reduction) and trig numerators alone to the linearization fallback. The
// rewrite is an identity of values, and the answer is accepted only after a both-sign complex Match or
// the complex-AD certificate against the ORIGINAL integrand (Ferratica-3pgle).
func tryIntegrateMultipleAngleTrigQuotient(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !containsTrigCall(expr) || exprContainsSqrtCall(expr) ||
		exprContainsFractionalPower(expr) || !trigHasDenominator(expr, variable) {
		return "", false
	}
	// Every x-dependence must be through the trig calls.
	if !trigOnlyDependence(expr, variable) {
		return "", false
	}
	// Doubled and halved angles (tan(x)/(1+tan(x/2))) are the exact core's dependent tangents, which it
	// integrates with its own certificate; the route takes a largest multiple >= 3 (where the core times
	// out) or a pi-phase only.
	if maxM, phased, okP := trigMultipleAngleProfile(expr, variable); !okP || (maxM < 3 && !phased) {
		return "", false
	}
	reduced, ok := trigReduceMultipleAngles(rewriteTrigToSinCos(cloneExprAST(expr)), variable)
	if !ok {
		return "", false
	}
	params := extractSymbolicParams(expr, variable)
	outcome, err := integrateInnerOutcome(strings.TrimSpace(formatExpr(reduced)), variable, params)
	if err != nil || outcome == nil {
		return "", false
	}
	answer := strings.TrimSpace(outcome.Formatted)
	if answer == "" || isNonElementaryOutputString(answer) || strings.Contains(strings.ToLower(answer), "non-elementary") {
		return "", false
	}
	integrand := strings.TrimSpace(formatExpr(expr))
	switch verifyRenderedAnswerNumeric(integrand, answer, variable) {
	case renderedMatch:
		return answer, true
	case renderedMismatch:
		return "", false
	}
	if verifyHypergeometricAnswerByComplexAD(integrand, answer, variable).Certifies() {
		return answer, true
	}
	return "", false
}

// trigHasDenominator reports a tan, cot, sec or csc call of the variable, or a sin/cos call of the
// variable in a denominator or under a negative power.
func trigHasDenominator(e ast.Expr, variable string) bool {
	found := false
	var walk func(n ast.Expr, inDen bool)
	walk = func(n ast.Expr, inDen bool) {
		if found || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				switch strings.ToLower(v.Callee.Name) {
				case "tan", "cot", "sec", "csc":
					found = true
					return
				case "sin", "cos":
					if inDen {
						found = true
						return
					}
				}
			}
			for _, a := range v.Args {
				walk(a, false)
			}
		case *ast.UnaryExpr:
			walk(v.Expr, inDen)
		case *ast.BinaryExpr:
			switch v.Op {
			case ast.BinaryDiv:
				walk(v.Left, inDen)
				walk(v.Right, !inDen)
			case ast.BinaryPow:
				neg := false
				if lit, ok := extractSimpleRationalLiteral(v.Right); ok && lit != nil && lit.Sign() < 0 {
					neg = true
				}
				walk(v.Left, inDen != neg)
			default:
				walk(v.Left, inDen)
				walk(v.Right, inDen)
			}
		}
	}
	walk(e, false)
	return found
}

// trigOnlyDependence reports that every occurrence of the variable sits inside the argument of a
// circular trig call (the integrand is a rational function of those calls).
func trigOnlyDependence(e ast.Expr, variable string) bool {
	switch v := e.(type) {
	case *ast.Symbol:
		return v.Name != variable
	case *ast.CallExpr:
		if v.Callee != nil && len(v.Args) == 1 && isCircularTrigName(strings.ToLower(v.Callee.Name)) {
			return true
		}
		for _, a := range v.Args {
			if containsVariable(a, variable) {
				return false
			}
		}
		return true
	case *ast.UnaryExpr:
		return trigOnlyDependence(v.Expr, variable)
	case *ast.BinaryExpr:
		if v.Op == ast.BinaryPow {
			if _, ok := extractSimpleRationalLiteral(v.Right); !ok || containsVariable(v.Right, variable) {
				return false
			}
			return trigOnlyDependence(v.Left, variable)
		}
		return trigOnlyDependence(v.Left, variable) && trigOnlyDependence(v.Right, variable)
	}
	return true
}

// trigRationalPiMultiple reads an x-free expression as r*pi with r rational of denominator 1, 2, 3, 4 or 6
// (numerically, at 1e-13; the phases this admits have exact sines and cosines).
func trigRationalPiMultiple(delta ast.Expr, params []string) (*big.Rat, bool) {
	env := map[string]complex128{}
	for i, p := range params {
		env[p] = complex(0.37+0.19*float64(i), 0.11)
	}
	v, err := cdEval(delta, "\x00", env)
	if err != nil || math.Abs(imag(v.v)) > 1e-13 {
		return nil, false
	}
	// the value must not depend on the parameters
	env2 := map[string]complex128{}
	for i, p := range params {
		env2[p] = complex(-0.61+0.23*float64(i), -0.07)
	}
	if v2, err2 := cdEval(delta, "\x00", env2); err2 != nil || cmplx.Abs(v2.v-v.v) > 1e-13 {
		return nil, false
	}
	t := real(v.v) / math.Pi
	for _, d := range []int64{1, 2, 3, 4, 6} {
		n := math.Round(t * float64(d))
		if math.Abs(n/float64(d)-t) < 1e-13 && n != 0 {
			return big.NewRat(int64(n), d), true
		}
	}
	return nil, false
}

// trigExactCosSinPi returns exact cos(r*pi), sin(r*pi) for r with denominator 1, 2, 3, 4 or 6.
func trigExactCosSinPi(r *big.Rat) (ast.Expr, ast.Expr) {
	// reduce r mod 2 into [0, 2)
	two := big.NewRat(2, 1)
	rr := new(big.Rat).Set(r)
	for rr.Sign() < 0 {
		rr.Add(rr, two)
	}
	for rr.Cmp(two) >= 0 {
		rr.Sub(rr, two)
	}
	lit := func(a, b int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(a, b)) }
	sq := func(n int64, c *big.Rat) ast.Expr { // c * sqrt(n)
		return ast.NewMul(ast.NewNumberLiteral(c), ast.NewCall("sqrt", ast.NewNumberLiteral(big.NewRat(n, 1))))
	}
	// angle in degrees for the table
	deg := new(big.Rat).Mul(rr, big.NewRat(180, 1))
	if !deg.IsInt() {
		return ast.NewCall("cos", ast.NewMul(ast.NewNumberLiteral(r), &ast.Symbol{Name: "pi"})),
			ast.NewCall("sin", ast.NewMul(ast.NewNumberLiteral(r), &ast.Symbol{Name: "pi"}))
	}
	table := map[int64][2]ast.Expr{
		0: {lit(1, 1), lit(0, 1)}, 30: {sq(3, big.NewRat(1, 2)), lit(1, 2)}, 45: {sq(2, big.NewRat(1, 2)), sq(2, big.NewRat(1, 2))},
		60: {lit(1, 2), sq(3, big.NewRat(1, 2))}, 90: {lit(0, 1), lit(1, 1)}, 120: {lit(-1, 2), sq(3, big.NewRat(1, 2))},
		135: {sq(2, big.NewRat(-1, 2)), sq(2, big.NewRat(1, 2))}, 150: {sq(3, big.NewRat(-1, 2)), lit(1, 2)},
		180: {lit(-1, 1), lit(0, 1)}, 210: {sq(3, big.NewRat(-1, 2)), lit(-1, 2)}, 225: {sq(2, big.NewRat(-1, 2)), sq(2, big.NewRat(-1, 2))},
		240: {lit(-1, 2), sq(3, big.NewRat(-1, 2))}, 270: {lit(0, 1), lit(-1, 1)}, 300: {lit(1, 2), sq(3, big.NewRat(-1, 2))},
		315: {sq(2, big.NewRat(1, 2)), sq(2, big.NewRat(-1, 2))}, 330: {sq(3, big.NewRat(1, 2)), lit(-1, 2)},
	}
	if v, ok := table[deg.Num().Int64()]; ok {
		return v[0], v[1]
	}
	return ast.NewCall("cos", ast.NewMul(ast.NewNumberLiteral(r), &ast.Symbol{Name: "pi"})),
		ast.NewCall("sin", ast.NewMul(ast.NewNumberLiteral(r), &ast.Symbol{Name: "pi"}))
}

// trigMultipleAngleProfile reports the largest |multiple| and whether a nonzero pi-phase occurs among the
// trig arguments of e relative to their common base (trigCommonMultipleBasePhased).
func trigMultipleAngleProfile(e ast.Expr, variable string) (int, bool, bool) {
	var args []ast.Expr
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 && isCircularTrigName(strings.ToLower(v.Callee.Name)) &&
				containsVariable(v.Args[0], variable) {
				if key := strings.TrimSpace(formatExpr(v.Args[0])); !seen[key] {
					seen[key] = true
					args = append(args, v.Args[0])
				}
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		}
	}
	walk(e)
	if len(args) < 2 {
		return 0, false, false
	}
	_, multiples, phases, ok := trigCommonMultipleBasePhased(args, variable, collectFreeParams(e, variable))
	if !ok {
		return 0, false, false
	}
	maxM, phased := 0, false
	for i, m := range multiples {
		if m < 0 {
			m = -m
		}
		if m > maxM {
			maxM = m
		}
		if phases[i].Sign() != 0 {
			phased = true
		}
	}
	return maxM, phased, true
}
