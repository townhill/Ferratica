package polynomial

// Half-angle chart t = tan(theta/2) with merged radicals for real trig/radical integrands (RUBI batch 13,
// sections 4.5.1.2, 4.5.1.4, 4.5.2.1, 4.5.2.3, 4.5.3.1).
//
// The families
//
//	1/sqrt(a + a*sec(theta)),   sqrt(cos(theta))/sqrt(a + a*sec(theta)),   cot(theta)^2*sqrt(a + a*sec(theta)),
//	(A + B*sec(theta))*cos(theta)^3/(a + a*sec(theta))^(3/2),   sqrt(c + d*sec(theta))/sqrt(a + a*sec(theta)),
//	sec(theta)*(a + b*sec(theta))^(1/3),   (a + a*sec(theta))^(2/3), ...
//
// carry radicals of rational functions of cos(theta) (a + a*sec = a*(1 + cos)/cos) that no odd chart can
// absorb (even parity, or a cofactor odd in both functions). The field builder's half-angle tower makes
// each radical a separate extension, so a product such as sqrt(cos)/sqrt(a + a sec) is a compositum of
// positive genus for the exact core, although the product of the radicands collapses: with t = tan(theta/2)
//
//	cos(theta) = (1-t^2)/(1+t^2),   a + a*sec(theta) = 2a/(1-t^2),   cos/(a + a sec) = (1-t^2)^2/(2a (1+t^2)),
//
// and every radical of the families above becomes, after merging, ONE radical of a quadratic in t (a conic,
// genus 0) or a binomial-product radical (AppellF1).
//
// THEOREM (half-angle formulas and the chain rule). Let theta have slope beta = dtheta/dx, nonzero and free
// of x, and put t = tan(theta/2). As identities of VALUES wherever cos(theta/2) != 0,
//
//	sin theta = 2t/(1+t^2),      cos theta = (1-t^2)/(1+t^2),
//
// so every trig function of theta is rational in t with rational coefficients, and every radicand keeps its
// VALUE (hence its principal radical) when rewritten this way. D(t) = (beta/2)(1+t^2), so the chain rule
// (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2) gives int F dx = H(tan(theta/2)) for any
// antiderivative H of h(t) = G(t) * 2/(beta (1+t^2)), on every interval where tan(theta/2) is finite.
//
// MERGED RADICALS. Exactly as for the Euler chart (integrate_trig_euler_chart_merge.go, whose construction
// this file reuses through trigChartMergedImage): for the top-level radical factors R_j = B_j^(p_j) with
// common denominator q, M = prod B_j(t)^(q p_j) = c P^q T with c free of t, and kappa = prod R_j/(P T^(1/q))
// at t = tan(theta/2) satisfies kappa^q = c, an x-free constant; so kappa is algebraic over the constants,
// a constant of the derivation (Bronstein, Symbolic Integration I, section 3.3, Lemma 3.3.2), and locally
// constant on the domain (Corless-Jeffrey, The Unwinding Number, pp.28-31: the principal values fix which
// branch each radical denotes; the algebra is unchanged). Then F = kappa rest(t) P(t) T(t)^(1/q) and
//
//	int F dx = kappa * (2/beta) * H(tan(theta/2)),   H an antiderivative of rest(t) P(t) T(t)^(1/q)/(1+t^2).
//
// kappa is printed with the integrand's own radicals and multiplies the back-substituted answer. Unlike the
// Euler chart a single radical is merged too: the extraction of the constant c (and of the denominator of
// the radicand) is what turns sqrt(2a/(1-t^2)) into the routine sqrt(1-t^2).
//
// HYPOTHESES AND WHERE CHECKED. The integrand does not mention i (the Euler chart takes those); it has a
// radical or a fractional / symbolic power of an x-dependent base (oddParityHasRadicalOrSymbolicPower); ONE
// trig argument with an x-free nonzero slope (oddParityPrepare); every x-dependence is through sin/cos of
// that argument, with only sqrt/cbrt, powers and field operations around them (trigChartSubstitute). The
// route runs after the odd-parity, tangent and Euler charts, so it only sees integrands they declined.
//
// BRANCH-SENSITIVE STEPS. None beyond the Euler merge: the half-angle formulas are value identities and
// t -> tan(theta/2) puts the same value back; kappa is a locally constant q-th root of c printed
// explicitly. The answer is H as the inner integration chose it.
//
// ACCEPTANCE. trigChartAcceptImage: a certified inner answer ships unless an independent check of the FINAL
// answer against the original integrand REFUTES it (rendered Mismatch, or a Refuted complex-AD record for
// AppellF1 / 2F1); an uncertified one ships only on a confirming final check. A decline is "not handled",
// never a verdict about the integral.

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// oddParityChartHalfAngle is the half-angle chart t = tan(theta/2) (back-substitution t -> tan(theta/2)).
var oddParityChartHalfAngle = oddParityChart{halfAngle: true}

// trigHalfAngleMergeChart is the half-angle chart for trigChartMergedImage: D(t) = (beta/2)(1+t^2).
var trigHalfAngleMergeChart = trigMergeChart{
	substitute: func(e ast.Expr, thetaStr, tVar, variable string) (ast.Expr, bool) {
		return trigChartSubstitute(e, thetaStr, tVar, variable,
			"((2*"+tVar+")/(1+"+tVar+"^2))", "((1-"+tVar+"^2)/(1+"+tVar+"^2))")
	},
	finish:      trigHalfAngleFinishImage,
	replacement: trigHalfAngleReplacement,
	jacobian: func(beta ast.Expr) ast.Expr {
		return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(beta))
	},
	requireGenuine: false,
	splitRoot:      true,
	rationalDen: func(tVar string) ast.Expr {
		return ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)),
			ast.NewPower(&ast.Symbol{Name: tVar}, ast.NewNumberLiteral(big.NewRat(2, 1))))
	},
}

// trigHalfAngleReplacement is tan(theta/2).
func trigHalfAngleReplacement(theta ast.Expr) ast.Expr {
	return ast.NewCall("tan", ast.NewDiv(cloneExprAST(theta), ast.NewNumberLiteral(big.NewRat(2, 1))))
}

// trigHalfAngleFinishImage divides G(t) by 1 + t^2 (the constant 2/beta of the Jacobian multiplies the
// answer) and checks that the result is a function of t alone.
func trigHalfAngleFinishImage(g ast.Expr, tVar, variable string) (ast.Expr, bool) {
	onePlusT2 := ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)),
		ast.NewPower(&ast.Symbol{Name: tVar}, ast.NewNumberLiteral(big.NewRat(2, 1))))
	image := ast.Expr(ast.NewDiv(g, onePlusT2))
	if text := strings.TrimSpace(formatExpr(image)); text == "" {
		return nil, false
	} else if parsed, perrs := parser.Parse(text); len(perrs) > 0 || parsed == nil || containsVariable(parsed, variable) {
		return nil, false
	}
	return image, true
}

// trigHalfAngleFreshVar is a chart-variable name that equals no symbol of the integrand even up to case.
func trigHalfAngleFreshVar(expr ast.Expr) string {
	used := map[string]bool{}
	collectFreeSymbols(expr, used)
	lower := map[string]bool{}
	for name := range used {
		lower[strings.ToLower(name)] = true
	}
	name := "t"
	for k := 1; lower[name]; k++ {
		name = "t" + strconv.Itoa(k)
	}
	return name
}

// tryIntegrateTrigHalfAngleChart integrates F(sin theta, cos theta) with radicals, for a real integrand, by
// the half-angle chart t = tan(theta/2) with the radicals merged into one (see the file comment).
// (_, false) means "not handled".
func tryIntegrateTrigHalfAngleChart(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || variable == "" ||
		astMentionsImaginaryUnit(expr) ||
		!containsTrigCall(expr) ||
		!oddParityHasRadicalOrSymbolicPower(expr, variable) {
		return "", false
	}
	working, theta, thetaStr, beta, ok := oddParityPrepare(expr, variable)
	if !ok {
		return "", false
	}
	// A product of polynomial trig radicals can have a much smaller merged
	// curve too: cos(theta)^(3/2)*sqrt(1+sin(theta)) has only a quadratic
	// radical in the half-angle coordinate. Keep single polynomial radicals
	// with their established owners, but test every radical product by the
	// same exact merge and conic/binomial scope check as reciprocal radicals.
	var radicals []trigEulerRadical
	trigEulerCollectRadicals(working, false, variable, &radicals)
	if len(radicals) < 2 && !trigHalfAngleHasReciprocalRadicand(working, variable) {
		return "", false
	}
	tVar := trigHalfAngleFreshVar(expr)
	spec := trigHalfAngleMergeChart
	// A square-root image belongs to one quadratic extension. Splitting
	// sqrt((1-t)*(1+t)) into two roots rebuilds a compositum and lets the
	// quotient-split and radical-merge routes undo one another. Keep that
	// conic generator intact; higher roots still use binomial factors.
	squareRoots := true
	for _, radical := range radicals {
		if radical.p.Denom().Cmp(big.NewInt(2)) != 0 {
			squareRoots = false
		}
	}
	if squareRoots {
		spec.splitRoot = false
	}
	plan, merged := trigChartMergedImage(working, theta, thetaStr, tVar, variable, beta, spec)
	if !merged || !trigHalfAngleTractableRadicand(plan, tVar) {
		return "", false
	}
	images := []ast.Expr{plan.image}
	if reduced := trigReduceBinomialImage(plan.image, tVar); len(reduced) > 0 {
		images = reduced
	}
	return trigChartAcceptImages(expr, theta, images, plan.extras, tVar, variable, exactProof,
		oddParityChartHalfAngle, "trig-half-angle-merged-chart", parent)
}

// BINOMIAL REDUCTION (sec^m * (a + b*sec)^p, RUBI 4.5.1.2). The merged half-angle image of
// sec(theta)^2 * (a + b*sec(theta))^(2/3) is -(1+t^2) (t^2-1)^(-8/3) (a+b+(b-a)t^2)^(2/3): THREE binomials in
// s = t^2, while the AppellF1 route reads x^m (A+B x^2)^p (C+D x^2)^q, two. A binomial with a POSITIVE
// integer exponent that is linear in s is a linear combination of the two radical binomials L1, L2 (linear in
// s and linearly independent): B = alpha*L1 + beta*L2 with alpha, beta the solution of the 2x2 system on the
// coefficients of s^0 and s^1 (a polynomial identity over Q(params), checked on values). Expanding B^n by the
// binomial theorem writes the image as a SUM of two-binomial images L1^(p1+i) L2^(p2+n-i), each integrated
// separately (linearity of the integral). This is RUBI's own reduction of sec^m (a + b sec)^p to sums of
// sec (a + b sec)^(p+j), done on the image.

// halfAngleBinomialFactor is one factor base^exp of an image (exp rational).
type halfAngleBinomialFactor struct {
	base ast.Expr
	exp  *big.Rat
	key  string
}

// trigReduceBinomialImage returns the image as a sum of two-binomial images (nil when no reduction applies
// or it does not reproduce the image's values).
func trigReduceBinomialImage(image ast.Expr, tVar string) []ast.Expr {
	nums, dens, sign := collectMulFactors(cloneExprAST(image))
	var consts []ast.Expr
	var factors []*halfAngleBinomialFactor
	byKey := map[string]*halfAngleBinomialFactor{}
	add := func(f ast.Expr, inDen bool) bool {
		if !containsVariable(f, tVar) {
			if inDen {
				consts = append(consts, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(f)))
			} else {
				consts = append(consts, cloneExprAST(f))
			}
			return true
		}
		base, exp := f, big.NewRat(1, 1)
		switch n := f.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				r, ok := extractSimpleRationalLiteral(n.Right)
				if !ok {
					return false
				}
				base, exp = n.Left, r
			}
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt":
					base, exp = n.Args[0], big.NewRat(1, 2)
				case "cbrt":
					base, exp = n.Args[0], big.NewRat(1, 3)
				}
			}
		}
		if inDen {
			exp = new(big.Rat).Neg(exp)
		}
		key := formatExpr(base)
		if g, ok := byKey[key]; ok {
			g.exp = new(big.Rat).Add(g.exp, exp)
			return true
		}
		g := &halfAngleBinomialFactor{base: base, exp: exp, key: key}
		byKey[key] = g
		factors = append(factors, g)
		return true
	}
	for _, f := range nums {
		if !add(f, false) {
			return nil
		}
	}
	for _, f := range dens {
		if !add(f, true) {
			return nil
		}
	}
	// Classify: the monomial t, radical binomials (non-integer exponent) and integer binomials, all linear
	// in s = t^2.
	type lin struct{ c0, c1 oddParityPoly }
	linear := func(base ast.Expr) (lin, bool) {
		if !oddParityIsPolynomialTree(base) {
			return lin{}, false
		}
		p, ok := oddParityToPoly(base)
		if !ok {
			return lin{}, false
		}
		out := lin{c0: oddParityPoly{}, c1: oddParityPoly{}}
		for key, c := range p {
			m := oddParityMonoFromKey(key)
			d := m[tVar]
			delete(m, tVar)
			switch d {
			case 0:
				out.c0.addTerm(oddParityMonoKey(m), c)
			case 2:
				out.c1.addTerm(oddParityMonoKey(m), c)
			default:
				return lin{}, false
			}
		}
		return out, len(out.c1) > 0 && len(out.c0) > 0
	}
	var radical, integer []*halfAngleBinomialFactor
	var monomial []*halfAngleBinomialFactor
	lins := map[string]lin{}
	for _, f := range factors {
		if f.exp.Sign() == 0 {
			continue
		}
		if sym, ok := f.base.(*ast.Symbol); ok && sym.Name == tVar {
			monomial = append(monomial, f)
			continue
		}
		l, ok := linear(f.base)
		if !ok {
			return nil
		}
		lins[f.key] = l
		if f.exp.IsInt() {
			integer = append(integer, f)
		} else {
			radical = append(radical, f)
		}
	}
	if len(radical) != 2 || len(integer) == 0 {
		return nil
	}
	for _, f := range integer {
		if f.exp.Sign() < 0 || !f.exp.Num().IsInt64() || f.exp.Num().Int64() > 8 {
			return nil
		}
	}
	l1, l2 := lins[radical[0].key], lins[radical[1].key]
	toAST := func(p oddParityPoly) ast.Expr { return oddParityPolyToAST(p, tVar) }
	// alpha = (b0 l21 - l20 b1)/D, beta = (l10 b1 - b0 l11)/D, D = l10 l21 - l20 l11.
	det := oddParityPolyAdd(oddParityPolyMul(l1.c0, l2.c1), oddParityPolyMul(l2.c0, l1.c1), true)
	if len(det) == 0 {
		return nil
	}
	detAST := toAST(det)
	// term lists: each term is (coefficient AST, exponent shifts for radical[0], radical[1])
	type term struct {
		coef   ast.Expr
		e1, e2 int64
	}
	terms := []term{{coef: ast.NewNumberLiteral(big.NewRat(1, 1))}}
	for _, f := range integer {
		b := lins[f.key]
		alpha := ast.NewDiv(toAST(oddParityPolyAdd(oddParityPolyMul(b.c0, l2.c1), oddParityPolyMul(l2.c0, b.c1), true)), cloneExprAST(detAST))
		beta := ast.NewDiv(toAST(oddParityPolyAdd(oddParityPolyMul(l1.c0, b.c1), oddParityPolyMul(b.c0, l1.c1), true)), cloneExprAST(detAST))
		n := f.exp.Num().Int64()
		var next []term
		for _, tm := range terms {
			for i := int64(0); i <= n; i++ {
				c := new(big.Int).Binomial(n, i)
				parts := []ast.Expr{cloneExprAST(tm.coef)}
				if c.Cmp(big.NewInt(1)) != 0 {
					parts = append(parts, ast.NewNumberLiteral(new(big.Rat).SetInt(c)))
				}
				if i > 0 {
					parts = append(parts, crsrIntPower(alpha, i))
				}
				if n-i > 0 {
					parts = append(parts, crsrIntPower(beta, n-i))
				}
				next = append(next, term{coef: multiplyExprs(parts), e1: tm.e1 + i, e2: tm.e2 + n - i})
			}
		}
		terms = next
	}
	if len(terms) > 16 {
		return nil
	}
	power := func(base ast.Expr, e *big.Rat) ast.Expr {
		if e.IsInt() {
			if e.Sign() == 0 {
				return ast.NewNumberLiteral(big.NewRat(1, 1))
			}
			return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(new(big.Rat).Set(e)))
		}
		return ast.NewPower(cloneExprAST(base), ast.NewDiv(
			ast.NewNumberLiteral(new(big.Rat).SetInt(e.Num())), ast.NewNumberLiteral(new(big.Rat).SetInt(e.Denom()))))
	}
	var images []ast.Expr
	var total ast.Expr
	for _, tm := range terms {
		parts := append([]ast.Expr{}, consts...)
		parts = append(parts, tm.coef)
		for _, m := range monomial {
			parts = append(parts, power(m.base, m.exp))
		}
		parts = append(parts, power(radical[0].base, new(big.Rat).Add(radical[0].exp, big.NewRat(tm.e1, 1))))
		parts = append(parts, power(radical[1].base, new(big.Rat).Add(radical[1].exp, big.NewRat(tm.e2, 1))))
		img := multiplyExprs(parts)
		if sign < 0 {
			img = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: img}
		}
		images = append(images, img)
		if total == nil {
			total = img
		} else {
			total = ast.NewAdd(total, img)
		}
	}
	if total == nil || !oddParitySameValues(image, total, tVar) {
		return nil
	}
	return images
}

// trigImageHasHighIndexRadical reports whether the image text has a fractional power whose denominator is
// 3 or more (a cube root or higher), the shapes the exact core cannot integrate and the AppellF1 builder
// can (oddParityIntegratePart sends those straight to it).
func trigImageHasHighIndexRadical(text string) bool {
	parsed, err := parseStandaloneExpr(text)
	if err != nil || parsed == nil {
		return false
	}
	found := false
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "cbrt") {
				found = true
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if r, ok := extractSimpleRationalLiteral(n.Right); ok && !r.IsInt() && r.Denom().Cmp(big.NewInt(3)) >= 0 {
					found = true
				}
			}
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(parsed)
	return found
}

// trigHalfAngleTractableRadicand is the scope test of the half-angle chart: the merged image must be one the
// inner pipeline integrates. For a square root the radicand T must be a conic (degree <= 2 in t); for a
// cube or higher root every factor of T must be a
// monomial or a polynomial of degree <= 1 in t^2 (the AppellF1 binomial products, possibly after the binomial
// reduction). Anything else (sqrt(b cos + c sin + sqrt(b^2+c^2)) merges to a square root of positive genus) is
// declined at once instead of being sent to the core, where it only costs time.
func trigHalfAngleTractableRadicand(plan *trigEulerMergePlan, tVar string) bool {
	if plan == nil || plan.radicand == nil {
		return true // no radical left: a rational image
	}
	nums, dens, _ := collectMulFactors(cloneExprAST(plan.radicand))
	if len(dens) > 0 {
		return false
	}
	total := 0
	even := true
	for _, f := range nums {
		base, k := f, 1
		if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
			if kk, isInt := oddParityIntLiteral(b.Right); isInt && kk > 0 {
				base, k = b.Left, kk
			}
		}
		if !containsVariable(base, tVar) {
			continue
		}
		if !oddParityIsPolynomialTree(base) {
			return false
		}
		p, ok := oddParityToPoly(base)
		if !ok {
			return false
		}
		d := oddParityMaxDegree(p, tVar)
		total += d * k
		for key := range p {
			if oddParityMonoFromKey(key)[tVar]%2 != 0 {
				even = false
			}
		}
		if plan.index >= 3 {
			// a monomial c*t^j, or a binomial in t^2
			if _, isSym := base.(*ast.Symbol); isSym {
				continue
			}
			if d > 2 || !even {
				return false
			}
		}
	}
	if plan.index == 2 {
		// A conic only: an even quartic (1/(a + b*csc^2)^(7/2) merges to sqrt(4a t^2 + b (1+t^2)^2)) costs the
		// inner pipeline tens of seconds before the exact core answers the original integrand anyway; the
		// even quartics of radicals of tan^2 and cot^2 are the reciprocal charts' (integrate_trig_reciprocal_chart.go).
		return total <= 2
	}
	return true
}

// trigHalfAngleHasReciprocalRadicand is the second scope test: some radical of the (sin/cos-normalized)
// integrand has a radicand with a NEGATIVE power of sin or cos (a radical of sec, csc, tan or cot, such as
// a + a*sec = a + a*cos^(-1)). Radicals of polynomials in sin and cos are the exact core's own half-angle
// model, which integrates them (sqrt(a - a*sin)/(c + c*sin)^(3/2), in a form the by-parts route can integrate
// again), so the chart leaves them alone.
func trigHalfAngleHasReciprocalRadicand(working ast.Expr, variable string) bool {
	var radicals []trigEulerRadical
	trigEulerCollectRadicals(working, false, variable, &radicals)
	var hasReciprocal func(e ast.Expr) bool
	hasReciprocal = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return hasReciprocal(n.Expr)
		case *ast.CallExpr:
			for _, a := range n.Args {
				if hasReciprocal(a) {
					return true
				}
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if call, isCall := n.Left.(*ast.CallExpr); isCall {
					if name, _, isTrig := oddParityTrigCall(call); isTrig && (name == "sin" || name == "cos") {
						if k, isInt := oddParityIntLiteral(n.Right); isInt && k < 0 {
							return true
						}
					}
				}
			}
			// sec, csc, tan and cot arrive as negative integer powers of a bare sin/cos (oddParityPrepare);
			// a quotient by a SUM such as sin/(1 + cos) (the core's own half-angle presentation) does not count.
			if n.Op == ast.BinaryDiv && oddParityIsTrigAtom(n.Right) {
				return true
			}
			return hasReciprocal(n.Left) || hasReciprocal(n.Right)
		}
		return false
	}
	for _, r := range radicals {
		if hasReciprocal(r.base) {
			return true
		}
	}
	return false
}
