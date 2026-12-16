package polynomial

// Two changes of variable whose image is a product of powers of polynomials, decided and answered BEFORE the
// exact core (Ferratica-fywtx):
//
//	SINE CHART   t = sin(e+f*x):   (g*cos(e+f*x))^p*(c+d*sin(e+f*x))^n/(a+a*sin(e+f*x))^4,
//	                               cos(e+f*x)^2*(a+b*sin(e+f*x))^m*(c+d*sin(e+f*x))^n      (RUBI 4.1.2.2, 4.1.4.2)
//	ROOT CHART   u = sqrt(d/x):    x^m*sqrt(a+c/x+b*sqrt(d/x)),  x^m/sqrt(a+c/x+b*sqrt(d/x))  (RUBI 1.1.3.x)
//
// WHY BEFORE THE CORE. On these rows the core builds exp-of-log towers over the trigonometric (or radical)
// generators and its Risch differential equation did not return within ten minutes (three rows) or declined
// after two (one row). The image is decided in milliseconds by the power-image certificates.
//
// THE IMAGE. Let u = U(x) be the chart and h(u) a product of powers of polynomials in u such that
//
//	f(x) = kappa(x) * h(U(x)) * U'(x),   kappa LOCALLY CONSTANT                                    (*)
//
// (zero logarithmic derivative wherever it is analytic: the unwinding unit of Corless & Jeffrey, The Unwinding
// Number, SIGSAM Bulletin 30(2) (1996), Thm 1 p.30). Factor by factor:
//
//	sine chart, theta = e+f*x, U' = f*cos(theta):
//	  (c*cos(theta))^E -> (1-t)^(E/2)*(1+t)^(E/2):  D log of both sides is -E*f*tan(theta), since
//	      (E/2)*(-cos/(1-sin) + cos/(1+sin))*f = (E/2)*(-2*sin*cos/cos^2)*f;
//	  B(sin(theta))^E  -> B(t)^E, the same value;
//	  1/U'             -> (1-t)^(-1/2)*(1+t)^(-1/2)/f, by the first rule with E = -1.
//	root chart, u^2 = d/x exactly (a principal square root squared), so x = d/u^2 and U' = -u/(2*x):
//	  x^E              -> u^(-2*E):  D log x^E = E/x and D log u^(-2E) = -2E*U'/u = E/x;
//	  B(x, u)^E with B = sum_k c_k(u)*x^k, K = max(k, 0) -> N(u)^E * u^(-2*K*E),
//	      N(u) = sum_k c_k(u)*d^k*u^(2*K-2*k) = u^(2K)*B: the ratio B^E/(N^E*u^(-2KE)) has zero log derivative;
//	  1/U'             -> u^(-3) (constant factors are immaterial below).
//
// NON-ELEMENTARITY. If F is an elementary antiderivative of f, then on a branch where x = X(u) inverts the chart
// (X(t) = (arcsin(t)-e)/f, X(u) = d/u^2, both elementary) F(X(u))/kappa is elementary with derivative h(u). So a
// PROOF that h has no elementary antiderivative in u (powerImageCertifiedNonElementary: Bronstein, Symbolic
// Integration I, Theorem 5.9.1 with a simple pole of the cofactor, or with a polynomial cofactor) proves that f
// has none, for generic parameters. The route runs only on such a proof, so it never preempts an elementary
// answer; without one nothing is decided and the core runs as before.
//
// THE ANSWER. With G a special-function antiderivative of h in u (the Appell F1 fallback,
// appellF1FallbackOutcome: NIST Handbook of Mathematical Functions 2010, eq 16.13.1, p.413), put
//
//	A(x) = f(x) * G(U(x)) / (h(U(x)) * U'(x)).
//
// By (*) f/(h(U)*U') = kappa, so A' = kappa*G'(U)*U' = kappa*h(U)*U' = f. The integrand's own factors stay in the
// answer and carry the branch; nothing is assumed about kappa beyond (*). The answer ships only when the
// branch-aware complex-AD certificate holds against the integrand as written; otherwise the proved verdict is
// returned. Four or more non-integer bases (Lauricella F_D, RUBI's "Unintegrable" rows) end as that verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

const powerImageSubstitutionReason = "Change of variable to a product of powers of polynomials: f(x) = kappa*h(U(x))*U'(x) with kappa locally constant " +
	"(Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), for U = sin(e+f*x) (cos^E -> (1-t)^(E/2)*(1+t)^(E/2)) or U = sqrt(d/x) (x = d/U^2). " +
	"No elementary antiderivative exists for generic parameters: an elementary antiderivative of f would give one of the image h through the elementary inverse of the chart, " +
	"and h has none by Bronstein, Symbolic Integration I, Theorem 5.9.1 (pp.160-161) for the hyperexponential monomial t = prod B_j^(m_j) over C(u) " +
	"(simple-pole or polynomial-cofactor certificate, proved by exact evaluation at a rational parameter point). "

const powerImageSubstitutionAnswerReason = "Special-function antiderivative: with G an Appell F1 / Gauss 2F1 antiderivative of h " +
	"(NIST Handbook of Mathematical Functions (2010) eq 16.13.1, p.413), A = f*G(U)/(h(U)*U') has A' = f; certified by branch-aware complex-AD differentiation."

// powerImageChart is one reading: the image h in the fresh variable u, and U and U' as expressions in x.
type powerImageChart struct {
	name   string
	uVar   string
	image  ast.Expr
	u, du  ast.Expr
	params []string
}

// pisPower builds base^exp, omitting a zero exponent (nil) and a unit one.
func pisPower(base ast.Expr, exp expForm) ast.Expr {
	if c, ok := exp.constant(); ok {
		if c.Sign() == 0 {
			return nil
		}
		return rationalPowerExpr(base, c)
	}
	return ast.NewPower(base, exp.expr())
}

// pisSineChart reads expr as a product of powers of c*cos(theta) and of polynomials in sin(theta), theta affine
// in the variable, and builds the image in t = sin(theta) (file comment). ok=false is "not this shape".
func pisSineChart(expr ast.Expr, variable string) (*powerImageChart, bool) {
	return pisSineChartReading(expr, variable, false)
}

// pisSineChartWithBareCalls is pisSineChart reading also a bare sin(theta) or cos(theta) factor (the first power
// of itself). Used for nested requests only (Ferratica-2d86r): there the reading yields a proved verdict
// in place of a core run, while the outermost request keeps the readings, and so the answers, it had.
func pisSineChartWithBareCalls(expr ast.Expr, variable string) (*powerImageChart, bool) {
	return pisSineChartReading(expr, variable, true)
}

func pisSineChartReading(expr ast.Expr, variable string, bareCalls bool) (*powerImageChart, bool) {
	var theta ast.Expr
	okShape := true
	var scan func(e ast.Expr)
	scan = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			scan(n.Left)
			scan(n.Right)
		case *ast.UnaryExpr:
			scan(n.Expr)
		case *ast.CallExpr:
			if !exprDependsOnVariable(n, variable) {
				return
			}
			name := ""
			if n.Callee != nil {
				name = strings.ToLower(n.Callee.Name)
			}
			switch {
			case name == "sqrt" || name == "cbrt":
				for _, a := range n.Args {
					scan(a)
				}
			case (name == "sin" || name == "cos") && len(n.Args) == 1:
				if theta == nil {
					theta = n.Args[0]
				} else if formatExpr(theta) != formatExpr(n.Args[0]) {
					okShape = false
				}
			default:
				okShape = false
			}
		}
	}
	scan(expr)
	if !okShape || theta == nil {
		return nil, false
	}
	_, slope, ok := linearCoefficients(theta, variable)
	if !ok || exprDependsOnVariable(slope, variable) {
		return nil, false
	}
	t := freshVariableName("t", expr)
	sinKey := formatExpr(ast.NewCall("sin", cloneExprAST(theta)))
	cosKey := formatExpr(ast.NewCall("cos", cloneExprAST(theta)))
	cosExp := newExpForm(big.NewRat(-1, 1))               // the 1/U' of the file comment
	plusExp, minusExp := newExpForm(nil), newExpForm(nil) // integer powers merged into 1+t and 1-t
	var factors []ast.Expr
	for _, f := range flattenMulFactors(cloneExprAST(expr)) {
		if !exprDependsOnVariable(f, variable) {
			factors = append(factors, f)
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if call, isCall := f.(*ast.CallExpr); !ok && bareCalls && isCall && (formatExpr(call) == sinKey || formatExpr(call) == cosKey) {
			// A bare sin(theta) or cos(theta) factor is the first power of itself (peelRadicalFactor reads only
			// sqrt and cbrt among the calls): sin(e+f*x)*(a+b*sin(e+f*x))^m*(c+d*sin(e+f*x))^n, the second piece
			// of RUBI 4.1.4.2 row 33, ran the core for 150 s (Ferratica-2d86r).
			base, exp, expSym, ok = f, big.NewRat(1, 1), nil, true
		}
		if !ok {
			return nil, false
		}
		ef, ok := peeledExpForm(exp, expSym)
		if !ok {
			return nil, false
		}
		if pisIsScaledCall(base, cosKey, variable) {
			cosExp = cosExp.plus(ef)
			continue
		}
		image := trinomialReplaceSubexpr(cloneExprAST(base), sinKey, ast.NewVariable(t))
		if exprDependsOnVariable(image, variable) {
			return nil, false
		}
		// (c + c*t)^k = c^k*(1+t)^k and (c - c*t)^k = c^k*(1-t)^k for an integer k: the base joins the
		// chart's own 1 +- t (an exact identity, read off syntactically equal coefficients).
		if k, isInt := ef.constant(); isInt && k.IsInt() {
			if c, sign, okP := pisUnitMultiple(image, t); okP {
				factors = append(factors, rationalPowerExpr(c, k))
				if sign > 0 {
					plusExp = plusExp.plus(ef)
				} else {
					minusExp = minusExp.plus(ef)
				}
				continue
			}
		}
		if p := pisPower(image, ef); p != nil {
			factors = append(factors, p)
		}
	}
	half := cosExp.scaled(big.NewRat(1, 2))
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	if p := pisPower(ast.NewSub(one, ast.NewVariable(t)), half.plus(minusExp)); p != nil {
		factors = append(factors, p)
	}
	if p := pisPower(ast.NewAdd(cloneExprAST(one), ast.NewVariable(t)), half.plus(plusExp)); p != nil {
		factors = append(factors, p)
	}
	if len(factors) == 0 {
		return nil, false
	}
	image := ast.NewDiv(buildMulFromFactors(factors), cloneExprAST(slope))
	return &powerImageChart{name: "sine", uVar: t, image: image,
		u:  ast.NewCall("sin", cloneExprAST(theta)),
		du: tcMul(cloneExprAST(slope), ast.NewCall("cos", cloneExprAST(theta)))}, true
}

// pisUnitMultiple reads image as c + c*t (sign +1) or c - c*t (sign -1), the two coefficients printed alike.
func pisUnitMultiple(image ast.Expr, t string) (ast.Expr, int, bool) {
	coef, degs, ok := ifrPolynomial(image, t)
	if !ok || len(degs) != 2 || degs[0] != 0 || degs[1] != 1 {
		return nil, 0, false
	}
	c0, c1 := formatExpr(coef[0]), formatExpr(coef[1])
	if c0 == c1 {
		return coef[0], 1, true
	}
	if neg, isNeg := splitLeadingMinus(cloneExprAST(coef[1])); isNeg && formatExpr(neg) == c0 {
		return coef[0], -1, true
	}
	return nil, 0, false
}

// pisIsScaledCall reports base = c * call with c free of the variable and call printed as key.
func pisIsScaledCall(base ast.Expr, key, variable string) bool {
	seen := false
	for _, f := range flattenMulFactors(base) {
		if !exprDependsOnVariable(f, variable) {
			continue
		}
		if seen || formatExpr(f) != key {
			return false
		}
		seen = true
	}
	return seen
}

// pisRootAtom finds the radical sqrt(d/x) (or (d/x)^(1/2)), d free of the variable, inside expr.
func pisRootAtom(expr ast.Expr, variable string) (atom, d ast.Expr) {
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		if atom != nil || e == nil {
			return
		}
		if base, exp, _, ok := peelRadicalFactor(e, variable); ok && exp != nil && exp.Cmp(big.NewRat(1, 2)) == 0 {
			groups := map[int64]*binomialGroup{}
			if collectBinomialTerms(base, 1, variable, groups) && len(groups) == 1 && groups[-1] != nil {
				if c, _ := binomialGroupExpr(groups[-1]); c != nil {
					atom, d = e, c
					return
				}
			}
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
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
	walk(expr)
	return atom, d
}

// pisRootChart reads expr as a product of powers of x and of polynomials in 1/x, x and u = sqrt(d/x), and builds
// the image in u (file comment). ok=false is "not this shape".
func pisRootChart(expr ast.Expr, variable string) (*powerImageChart, bool) {
	atom, d := pisRootAtom(expr, variable)
	if atom == nil {
		return nil, false
	}
	u := freshVariableName("u", expr)
	uv := func() ast.Expr { return ast.NewVariable(u) }
	atomKey := formatExpr(atom)
	uExp := newExpForm(big.NewRat(-3, 1)) // the 1/U' of the file comment
	var factors []ast.Expr
	for _, f := range flattenMulFactors(cloneExprAST(expr)) {
		if !exprDependsOnVariable(f, variable) {
			factors = append(factors, f)
			continue
		}
		if formatExpr(f) == atomKey {
			uExp = uExp.plusConst(big.NewRat(1, 1))
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok {
			return nil, false
		}
		ef, ok := peeledExpForm(exp, expSym)
		if !ok {
			return nil, false
		}
		if isSymbolNamed(base, variable) {
			uExp = uExp.plus(ef.scaled(big.NewRat(-2, 1)))
			continue
		}
		groups := map[int64]*binomialGroup{}
		if !collectBinomialTerms(trinomialReplaceSubexpr(cloneExprAST(base), atomKey, uv()), 1, variable, groups) {
			return nil, false
		}
		top := int64(0)
		for k := range groups {
			if k > top {
				top = k
			}
		}
		var n ast.Expr
		for k, g := range groups {
			c, _ := binomialGroupExpr(g)
			if c == nil {
				continue
			}
			// c_k * d^k * u^(2*top - 2*k)
			term := c
			if k > 0 {
				term = tcMul(term, threeLinearPower(d, k))
			} else if k < 0 {
				term = ast.NewDiv(term, threeLinearPower(d, -k))
			}
			if e := 2*top - 2*k; e > 0 {
				term = tcMul(term, threeLinearPower(uv(), e))
			}
			if n == nil {
				n = term
			} else {
				n = ast.NewAdd(n, term)
			}
		}
		if n == nil {
			return nil, false
		}
		if p := pisPower(n, ef); p != nil {
			factors = append(factors, p)
		}
		uExp = uExp.plus(ef.scaled(big.NewRat(-2*top, 1)))
	}
	if p := pisPower(uv(), uExp); p != nil {
		factors = append(factors, p)
	}
	if len(factors) == 0 {
		return nil, false
	}
	// U' = -U/(2*x)
	du := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(cloneExprAST(atom), ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewVariable(variable)))}
	return &powerImageChart{name: "root", uVar: u, image: buildMulFromFactors(factors), u: cloneExprAST(atom), du: du}, true
}

// powerImageSubstitutionPreCoreOutcome is the route of the file comment. ok=false is "not decided".
func powerImageSubstitutionPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics {
		return nil, false
	}
	// A nested request gets the proved VERDICT only, never the special-function answer (an F1 answer to a piece of
	// a decomposing route displaces the elementary answer another split would have found). The proof holds wherever
	// the integrand is met, and without it the exact core ran its Risch differential equation on the piece for a
	// minute before declining: (a+b*sin(e+f*x))^m*(c+d*sin(e+f*x))^n, a piece of the term-by-term trig chart
	// (trigChartSumSplitAnswer) on RUBI 4.1.4.2 row 33 (Ferratica-2d86r).
	nested := opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1
	if !strings.Contains(expr, "sin") && !strings.Contains(expr, "cos") && !strings.Contains(expr, "sqrt") && !strings.Contains(expr, "^(1/2)") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	params := opts.Params
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	start := time.Now()
	readers := []func(ast.Expr, string) (*powerImageChart, bool){pisSineChart, pisRootChart}
	if nested {
		readers[0] = pisSineChartWithBareCalls
	}
	chart, certified := func() (c *powerImageChart, proved bool) {
		defer func() {
			if recover() != nil {
				c, proved = nil, false
			}
		}()
		for _, read := range readers {
			if cand, ok := read(parsed, variable); ok && ttpImageShape(cand.image, cand.uVar) &&
				powerImageCertifiedNonElementary(cand.image, cand.uVar, params) {
				return cand, true
			}
		}
		return nil, false
	}()
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	if !certified {
		if debug {
			fmt.Fprintf(os.Stderr, "power-image substitution pre-core: not certified in %.2fs for %q\n", time.Since(start).Seconds(), expr)
		}
		return nil, false
	}
	verdict := &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: "Non-elementary integral",
		Certificate: &IntegrationCertificate{
			Engine:   "service-preexact-candidate",
			Method:   "power-image-substitution-" + chart.name,
			Verified: false,
			Reason:   powerImageSubstitutionReason,
		},
		Status:    IntegrationStatusNonElementary,
		Semantics: IntegrationSemanticProvedNonElementary,
	}
	if nested {
		if debug {
			fmt.Fprintf(os.Stderr, "power-image substitution pre-core (%s): nested request %q certified in %.2fs, verdict only\n",
				chart.name, expr, time.Since(start).Seconds())
		}
		return verdict, true
	}
	answer, ver, ok := pisAnswer(parsed, expr, variable, chart)
	if debug {
		fmt.Fprintf(os.Stderr, "power-image substitution pre-core (%s): image %q certified, answered=%v in %.2fs for %q\n",
			chart.name, formatExpr(chart.image), ok, time.Since(start).Seconds(), expr)
	}
	if !ok {
		return verdict, true
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "power-image-substitution-"+chart.name,
		"Power image in special functions", powerImageSubstitutionReason+powerImageSubstitutionAnswerReason), true
}

// pisAnswer builds A = f*G(U)/(h(U)*U') from the Appell F1 fallback's antiderivative G of the image and certifies
// it against the integrand as written.
func pisAnswer(parsed ast.Expr, expr, variable string, chart *powerImageChart) (string, *VerificationResult, bool) {
	inner, ok := appellF1FallbackOutcome(formatExpr(chart.image), chart.uVar, nil, nil, nil)
	if !ok || inner == nil || inner.Certificate == nil || !inner.Certificate.Verified {
		return "", nil, false
	}
	g, err := parseStandaloneExpr(strings.TrimSpace(inner.Formatted))
	if err != nil || g == nil {
		return "", nil, false
	}
	back := func(e ast.Expr) ast.Expr {
		return substituteSymbolAST(cloneExprAST(e), chart.uVar, cloneExprAST(chart.u))
	}
	answer := ast.NewDiv(ast.NewMul(cloneExprAST(parsed), back(g)), ast.NewMul(back(chart.image), cloneExprAST(chart.du)))
	text := strings.TrimSpace(formatExpr(answer))
	ver := verifyHypergeometricAnswerByComplexAD(expr, text, variable)
	if !ver.Certifies() {
		return "", ver, false
	}
	return text, ver, true
}
