package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Radicals of a tangent with the variable outside it (Ferratica-uj1wd, the tangent case).
//
// Let f = R(x, θ, y) with θ = tan(a·x + b), a a nonzero rational, and every radical of f a power of one
// radicand y^n = α·θ + β. Bronstein 1990 covers curves over log and exp monomials only, so the exact core
// has no algorithm for this tower. The pre-exact tangent substitution (tryIntegrateTanQuadratic-
// RadicalSubstitution) declines when x occurs outside the tangent: x/sqrt(tan(x)+5) went to integration by
// parts, whose remainder grew past 2,000 characters and timed out.
//
// The field needs no curve at all. With u = y,
//
//	θ = (u^n − β)/α,   X = a·x + b,   x = (X − b)/a,
//
// the map θ ↦ (u^n − β)/α, y ↦ u, x ↦ (X − b)/a is an isomorphism of Q(x, θ, y) onto Q(u, X), and it
// carries D = d/dx to w·D_u with w = du/dx = a·α·(1 + θ^2)/(n·u^(n−1)), a nonzero element: D_u θ = (dθ/du)
// and D θ = a·(1 + θ^2) agree after the factor, and D_u X = (dθ/du)/(1 + θ^2) makes D x = 1. On Q(u) the
// element X is the primitive arctan((u^n − β)/α), a monomial because tan(a·x + b) is transcendental over
// C(x). Multiplying the derivation by a unit keeps every log and exp relation (D v = D g/g iff
// (wD) v = (wD) g/g, likewise for exponentials), so f has an elementary antiderivative exactly when
// f·dx/du has one over the purely transcendental tower Q(u)(X), which Bronstein's algorithm decides
// (§5.2, printed p.134: every generator a monomial; Ch.5 §5.8 for a primitive). The answer is pushed
// forward by u ↦ y and the image of X, which is the function arctan(θ) = a·x + b up to a locally constant
// multiple of π.
//
// A square root of a radicand QUADRATIC in θ, y^2 = A·θ^2 + B·θ + C, is a conic. When it has a rational point
// (A a rational square, or Q(p) = g^2 for a rational p), Euler's substitution (unlike_radical_base_change.go)
// gives θ = θ(u) and y = s(u) rational in u with Q(θ, y) = Q(u), and the argument above applies word for word:
// Q(x, θ, y) ≅ Q(u, X) with X the primitive arctan(θ(u)), a monomial over Q(u) because x is transcendental
// over Q(θ, y). With A = 1, θ(u) = (u^2 − C)/(2u + B) and X' = θ'/(1 + θ^2); for sqrt(θ^2 + 1) that is
// 2/(1 + u^2), so the core's answer may hold arctan(u) beside X, a logarithm of the answer like any other.
//
// Scope: one tangent argument, affine with a rational slope; one radicand, linear in θ, or quadratic in θ with
// square roots only and a rational point; the variable outside the tangent; no function other than the
// tangent and the radicals. Other radicands (a cubic in θ, or sqrt(3 − θ^2) with no rational point) are
// curves of positive genus or without a rational parametrization, and without a bare x the pre-exact tangent
// routes keep the integrand.

const tangentRadicalMethod = "tangent-radical-reparametrization"

// tangentRadicalImage is the change of variable of an integrand of the scope above.
type tangentRadicalImage struct {
	arg    ast.Expr                // a·x + b
	t      string                  // the tangent's name in the intermediate image
	info   *linearRadicandRadicals // the radicand α·t + β; nil for a conic
	conic  *radicalBaseChange      // Euler's substitution of a radicand quadratic in t, written in t; nil for a linear one
	tOfU   ast.Expr                // (u^n − β)/α, or Euler's t(u)
	dxdu   ast.Expr                // (dt/du)/(a·(1 + t(u)^2))
	imageU ast.Expr                // f·dx/du in u, spelled with the integration variable's name
}

// tangentRadicalCallsOnly reports that the only calls in e are tangents and radicals.
func tangentRadicalCallsOnly(e ast.Expr) bool {
	ok := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || !ok {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			name := ""
			if v.Callee != nil {
				name = strings.ToLower(strings.TrimSpace(v.Callee.Name))
			}
			if name != "tan" && name != "sqrt" && name != "cbrt" {
				ok = false
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if _, isRat := evalNumericRationalConstant(v.Right); !isRat {
					ok = false
					return
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(e)
	return ok
}

// newTangentRadicalImage builds the change of variable, or false when e is outside the scope.
func newTangentRadicalImage(e ast.Expr, variable string) (*tangentRadicalImage, bool) {
	if !containsRadicalOfVariable(e, variable) || !tangentRadicalCallsOnly(e) {
		return nil, false
	}
	cands := collectTanCallCandidates(e, variable)
	if len(cands) != 1 {
		return nil, false
	}
	arg := cands[0].arg
	slope, ok := affineTrigRationalScale(strings.TrimSpace(formatExpr(arg)), variable)
	if !ok || slope == nil || slope.Sign() == 0 {
		return nil, false
	}
	offset := substituteSymbolAST(cloneExprAST(arg), variable, ast.NewNumberLiteral(new(big.Rat)))
	t := freshVariableName("__tan_t", e)
	transformed, ok := transformExactTrigCallToTmp(e, "tan", arg, ast.NewVariable(t))
	if !ok || transformed == nil {
		return nil, false
	}
	free := map[string]bool{}
	collectFreeSymbols(transformed, free)
	if !free[variable] {
		// No bare x: the pre-exact tangent routes answer these in a compact real form (affine-tan-linear-radical-
		// power, tan-quadratic-radical-substitution), pending review. This route's answer for them is verified
		// but three times longer ((1+tan(x))^(-1/2): 1,721 characters against a guard of 600, Ferratica-7ppr).
		return nil, false
	}
	// x = (arctan(t) − b)/a and dx/dt = 1/(a·(1 + t^2)).
	slopeLit := ast.NewNumberLiteral(new(big.Rat).Set(slope))
	xOfT := ast.NewDiv(ast.NewSub(&ast.CallExpr{Callee: &ast.Symbol{Name: "atan"}, Args: []ast.Expr{ast.NewVariable(t)}}, offset), slopeLit)
	onePlusT2 := ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(ast.NewVariable(t), ast.NewNumberLiteral(big.NewRat(2, 1))))
	imageT := ast.NewDiv(substituteSymbolAST(transformed, variable, xOfT), ast.NewMul(cloneExprAST(slopeLit), onePlusT2))
	u := variable
	var info *linearRadicandRadicals
	var conic *radicalBaseChange
	var tOfU, dtdu, imageU ast.Expr
	if linear, isLinear := collectLinearRadicandRadicals(imageT, t); isLinear {
		info = linear
		tOfU, dtdu = linearRadicalSubstitution(info, u)
		imageU = ast.NewMul(pullBackToRadicalVariable(imageT, t, info, u, tOfU), dtdu)
	} else if conic, ok = tangentConicBaseChange(imageT, t); ok {
		// Euler's substitution names its new variable t; the image is in u.
		inU := func(e ast.Expr) ast.Expr { return substituteSymbolAST(cloneExprAST(e), t, ast.NewVariable(u)) }
		tOfU, dtdu = inU(conic.xOfU), inU(conic.dxdu)
		imageU = inU(conic.image(imageT, t))
	} else {
		return nil, false
	}
	free = map[string]bool{}
	collectFreeSymbols(imageU, free)
	if free[t] || containsRadicalOfVariable(imageU, u) {
		return nil, false
	}
	dxdu := ast.NewDiv(dtdu, ast.NewMul(cloneExprAST(slopeLit), substituteSymbolAST(cloneExprAST(onePlusT2), t, tOfU)))
	return &tangentRadicalImage{arg: arg, t: t, info: info, conic: conic, tOfU: tOfU, dxdu: dxdu, imageU: imageU}, true
}

// tangentConicBaseChange is Euler's substitution for the one radicand of imageT when that radicand is quadratic
// in t, every radical of it is a square root, and the conic has a rational point; false otherwise.
func tangentConicBaseChange(imageT ast.Expr, t string) (*radicalBaseChange, bool) {
	radicands, indices, spellings, nested := collectInnermostRadicals(imageT, t)
	if nested || len(radicands) == 0 {
		return nil, false
	}
	for _, r := range radicands[1:] {
		if formatExpr(r) != formatExpr(radicands[0]) {
			return nil, false
		}
	}
	return quadraticBaseChange(radicands[0], t, indices, spellings)
}

// pushForward maps an antiderivative in u back to the variable by the field isomorphism: X ↦ a·x + b
// and u ↦ the radical of tan(a·x + b). X must go to a·x + b itself. Written as arctan(tan(a·x + b)) it
// is off by a multiple of π that is only LOCALLY constant, and X multiplies functions of u in the
// answer, so that offset is not a constant of integration (x*sqrt(tan(x)+5) was refuted at x = -1.7).
// An arctan whose argument is ±(u^n − β)/α as an element of Q(u) is X or −X; every other arctan is a
// logarithm of the answer and stays as it is. A form of X the match misses leaves arctan(tan(...)),
// which the verification of the pushed answer then rejects.
func (c *tangentRadicalImage) pushForward(answer ast.Expr, variable string, params []string) ast.Expr {
	placeholder := freshVariableName("__tan_X", answer)
	withX := c.replacePrimitive(answer, variable, params, placeholder)
	var inT ast.Expr
	if c.conic != nil {
		// u is the Euler variable, written in t (r·t + sqrt(Q(t)), or (sqrt(Q(t)) − g)/(t − p)).
		inT = c.conic.normalForm(substituteSymbolAST(withX, variable, cloneExprAST(c.conic.u)), c.t)
	} else {
		inT = pushForwardRadicalVariable(withX, variable, c.info)
	}
	inX := substituteSymbolAST(inT, c.t, tanCall(c.arg))
	inX = substituteSymbolAST(inX, placeholder, cloneExprAST(c.arg))
	return simplifyOutputAST(inX, variable)
}

// replacePrimitive replaces every arctan(±tOfU) in e by ±placeholder, the symbol that stands for X until
// the substitution u ↦ radical is done (it would otherwise rewrite the x of a·x + b).
func (c *tangentRadicalImage) replacePrimitive(e ast.Expr, variable string, params []string, placeholder string) ast.Expr {
	neg := ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), cloneExprAST(c.tOfU))
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.CallExpr:
			name := ""
			if v.Callee != nil {
				name = strings.ToLower(strings.TrimSpace(v.Callee.Name))
			}
			if (name == "atan" || name == "arctan") && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				if signCarrierSquaresEqual(v.Args[0], c.tOfU, variable, params) {
					return ast.NewVariable(placeholder)
				}
				if signCarrierSquaresEqual(v.Args[0], neg, variable, params) {
					return ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), ast.NewVariable(placeholder))
				}
			}
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		}
		return cloneExprAST(n)
	}
	return walk(e)
}

// integrateByTangentRadicalReparametrization integrates an integrand of the scope above over Q(u)(X).
// false means that the integrand is outside the scope or that its image was not decided.
func integrateByTangentRadicalReparametrization(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || strings.TrimSpace(expr) == "" || opts.integrationDeadlineExpired() {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	change, ok := newTangentRadicalImage(parsed, variable)
	if !ok {
		return nil, false
	}
	imageText := strings.TrimSpace(formatExpr(change.imageU))
	if imageText == "" {
		return nil, false
	}
	inU := func(e ast.Expr) string {
		return formatExpr(substituteSymbolAST(cloneExprAST(e), variable, ast.NewVariable("u")))
	}
	tan := formatExpr(tanCall(change.arg))
	uOfT, kind := ast.Expr(nil), ""
	if change.conic != nil {
		uOfT = change.conic.u
		kind = "the only radical is a square root of a radicand quadratic in %s with a rational point, so with u Euler's substitution"
	} else {
		uOfT = change.info.display
		kind = "the only radical is a root of a radicand linear in %s, so with u that radical"
	}
	substitution := fmt.Sprintf("u = %s, %s = %s, d%s = (%s) du",
		formatExpr(substituteSymbolAST(cloneExprAST(uOfT), change.t, tanCall(change.arg))),
		tan, inU(change.tOfU), variable, inU(change.dxdu))
	premise := fmt.Sprintf(kind+", Q(%s, %s, u) is Q(u, X) with X = %s the primitive arctan(%s) (%s). "+
		"The change of variable multiplies the derivation by a unit, so the integrand has an elementary antiderivative exactly when its image %s du has one over the purely transcendental tower Q(u)(X), "+
		"where Bronstein's algorithm decides (§5.2 p.134: every generator a monomial).",
		tan, variable, tan, formatExpr(change.arg), inU(change.tOfU), substitution, inU(change.imageU))
	// The exact core decides the image in milliseconds; asked first, its proof is the verdict. The full
	// pipeline on a proved image goes on to search for special-function answers, and on
	// 2*atan(u^2-5)/(1+(u^2-5)^2), the image of x/sqrt(tan(x)+5), that search outlived the request.
	if proof, proved := tangentRadicalImageCoreProof(imageText, variable, opts); proved {
		return tangentRadicalNonElementaryOutcome(expr, variable, premise+" The exact core proves that the image has none: "+proof), true
	}
	sub, ok := integrateRadicalImage(imageText, variable, opts.sameFunctionAs(expr, variable, imageText, variable), tracers)
	if !ok {
		return nil, false
	}
	reason := premise + " Image: " + describeImageCertificate(sub) + "."
	if outcomeProvesNonElementary(sub) {
		return tangentRadicalNonElementaryOutcome(expr, variable, reason), true
	}
	got, ok := acceptedRadicalImageAnswer(sub)
	if !ok {
		return nil, false
	}
	answer, perrs := parser.Parse(got)
	if len(perrs) > 0 || answer == nil {
		return nil, false
	}
	formatted := normalizeRedundantSymbolParens(strings.TrimSpace(formatExpr(change.pushForward(answer, variable, opts.Params))))
	if formatted == "" || containsExposedInternalVar(formatted, variable) || strings.Contains(formatted, change.t) {
		return nil, false
	}
	return transcendentalPullbackOutcome(expr, variable, formatted, tangentRadicalMethod, substitution, reason, sub), true
}

// tangentRadicalNonElementaryOutcome is the proved verdict of the route; reason holds the proof.
func tangentRadicalNonElementaryOutcome(expr, variable, reason string) *IntegrationOutcome {
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: "Non-elementary integral",
		Certificate: &IntegrationCertificate{
			Engine: "linear-radical-reparametrization",
			Method: tangentRadicalMethod,
			Reason: reason,
		},
		Status:    IntegrationStatusNonElementary,
		Semantics: IntegrationSemanticProvedNonElementary,
	}
}

// tangentRadicalImageCoreProof runs the exact core alone on the image, under the parent's deadline, and
// returns its proof that the image has no elementary antiderivative. false decides nothing: an error, an
// elementary answer (the full pipeline then formats and checks it), or a negative without a proof.
// The proofs read are the ones the service itself reads as verdicts: a residue-criterion proof, the
// Theorem 5.8.1 and 5.9.1 obstructions of the polynomial part (pp.158-161), and a certified reason.
func tangentRadicalImageCoreProof(imageText, variable string, opts *IntegrateOptions) (proof string, proved bool) {
	defer func() {
		if recover() != nil {
			proof, proved = "", false
		}
	}()
	imageOpts := &IntegrateOptions{
		Params:          append([]string(nil), opts.Params...),
		AllowSplit:      opts.AllowSplit,
		AllowHeuristics: opts.AllowHeuristics,
		Verify:          opts.Verify,
		DisplayMode:     opts.DisplayMode,
		TimeLimit:       opts.TimeLimit,
		nestedWork:      true,
		deadlineNano:    opts.deadlineNano,
	}
	imageOpts.resolveIntegrationDeadline()
	core, err := integrateExprExactCore(imageText, variable, imageOpts, nil)
	if err != nil || core == nil || core.Result == nil || core.Result.IsElementary {
		return "", false
	}
	r := core.Result
	if r.provesNoElementaryIntegral() {
		return r.residueCriterionProof, true // checked at the values of the constants when it was recorded
	}
	if mixedProofBlockedByConstants(core.Field, core.FNum, core.FDen) != "" {
		return "", false
	}
	switch {
	case r.hasPrimitiveLimitedIntegrationObstruction(), r.hasProvedHyperexponentialObstruction(core.Field):
		return r.NonElementaryCertificate.String(), true
	case strings.TrimSpace(r.NonElementaryReason) != "":
		return r.NonElementaryReason, true
	}
	return "", false
}
