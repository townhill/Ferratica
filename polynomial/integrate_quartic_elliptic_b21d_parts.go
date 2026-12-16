package polynomial

// The even and odd parts of the dimensionless image (integrate_quartic_elliptic_b21d_reparam_image.go).
//
// A rational factor that is not even in z (a pole (d + e x) of the user, a power (x - s)^j after the shift) is made
// even in the denominator by g(z)^(-e) = g(-z)^e / (g(z) g(-z))^e, an exact rational identity (g(z) g(-z) is a
// polynomial in z^2), and the numerator is split by parity: N(z) = N_even(z^2) + z N_odd(z^2). The integrand is the
// sum of an EVEN part E(z^2) * radicals (the quadratic-radical route, a genuine elliptic integral) and an ODD part
// z W(z^2) * radicals, which the substitution u = z^2, dz z = du/2 turns into W(u) (u-1)^r (u-tau)^r du/2: a rational
// function times a square root of a QUADRATIC in u, an elementary integral that the ordinary pipeline answers as a
// nested request. The two answers are added.

import (
	"ferratica/ast"
	"ferratica/parser"
)

// qebPart is one parity class of the image: constant K, monomial z^mono and the other normalized factors.
type qebPart struct {
	syms *qebSyms
	odd  bool
	k    ast.Expr
	mono int64
	facs []ast.Expr
}

// qebFactors is the classified flattened image.
type qebFactors struct {
	k        []ast.Expr // constants
	mono     int64      // total exponent of z
	facs     []ast.Expr // normalized even factors and the radical factors
	numer    []ast.Expr // mixed-parity polynomial numerators
	variable string
	syms     *qebSyms
}

// qebBuildParts splits the user's integrand, in z, into its even and odd parts.
func qebBuildParts(parsed ast.Expr, plan *qebPlan, params []string) ([]qebPart, bool) {
	shifted := ast.NewMul(ast.NewVar(plan.pName), qebShifted(parsed, plan))
	factors := spFlatten(sfbpNormalForm(shifted, plan.variable), false, nil)
	eng := &sfbpEngine{variable: plan.variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	qf := &qebFactors{variable: plan.variable, syms: newQebSyms()}
	for _, f := range factors {
		if !containsVariable(f.base, plan.variable) {
			qf.k = append(qf.k, qebPowerOf(f.base, f.exp))
			continue
		}
		if !qf.add(f, eng) {
			return nil, false
		}
	}
	return qf.parts(eng)
}

// add classifies one x-dependent factor.
func (q *qebFactors) add(f spFactor, eng *sfbpEngine) bool {
	if !spIsIntegerExponent(f.exp) {
		q.facs = append(q.facs, qebPowerOf(f.base, f.exp))
		return true
	}
	e, okE := sfbpSmallInteger(f.exponent())
	coeffs, deg, okC := sharedFactorCoefficients(f.base, q.variable, eng)
	if !okE || !okC || deg < 1 {
		return false
	}
	k0 := 0
	for k0 <= deg && sfbpIsZero(coeffs[k0]) {
		k0++
	}
	if k0 > deg {
		return false
	}
	if k0 == deg { // a monomial c z^k0
		q.mono += int64(k0) * e
		q.k = append(q.k, qebPowerOf(coeffs[k0], qebInt(e)))
		return true
	}
	allEven, allOdd := true, true
	for j := k0; j <= deg; j++ {
		if sfbpIsZero(coeffs[j]) {
			continue
		}
		if j%2 == 0 {
			allOdd = false
		} else {
			allEven = false
		}
	}
	if allEven || allOdd {
		return q.addParity(f, k0, e, eng)
	}
	return q.addMixed(f, e, eng)
}

// addParity handles a polynomial all of whose terms have one parity: z^k0 * (even polynomial in z^2).
func (q *qebFactors) addParity(f spFactor, k0 int, e int64, eng *sfbpEngine) bool {
	k, n, ok := qebNormalizeFactor(f, q.variable, eng, q.syms)
	if !ok {
		return false
	}
	q.k = append(q.k, k...)
	for _, part := range n {
		// qebNormalizeFactor emits z^(k0 e) as a power of the variable: count it in mono instead.
		if pw, isPow := part.(*ast.BinaryExpr); isPow && pw.Op == ast.BinaryPow && sfbpKey(pw.Left) == q.variable {
			q.mono += int64(k0) * e
			continue
		}
		q.facs = append(q.facs, part)
	}
	return true
}

// addMixed handles a polynomial with both parities.
func (q *qebFactors) addMixed(f spFactor, e int64, eng *sfbpEngine) bool {
	if e > 0 {
		q.numer = append(q.numer, ast.NewPower(cloneExprAST(f.base), qebInt(e)))
		return true
	}
	neg := substituteSymbolAST(cloneExprAST(f.base), q.variable, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVar(q.variable)})
	q.numer = append(q.numer, ast.NewPower(neg, qebInt(-e)))
	even := eng.tidy(ast.NewMul(cloneExprAST(f.base), neg))
	k, n, ok := qebNormalizeFactor(spFactor{base: even, exp: qebInt(e)}, q.variable, eng, q.syms)
	if !ok {
		return false
	}
	q.k = append(q.k, k...)
	for _, part := range n {
		q.facs = append(q.facs, part)
	}
	return true
}

// maxQebNumeratorDegree bounds the expanded mixed-parity numerator (a cost guard, CLAUDE.md section 7: exceeding it
// declines the route).
const maxQebNumeratorDegree = 24

// parts expands the mixed numerators and splits them by parity.
func (q *qebFactors) parts(eng *sfbpEngine) ([]qebPart, bool) {
	coeffs := map[int]ast.Expr{0: sfbpOne()}
	if len(q.numer) > 0 {
		var prod ast.Expr
		for _, p := range q.numer {
			if prod == nil {
				prod = p
			} else {
				prod = ast.NewMul(prod, p)
			}
		}
		var ok bool
		if coeffs, ok = sfbpCollect(eng.tidy(prod), sfbpKey(ast.NewVar(q.variable))); !ok {
			return nil, false
		}
	}
	var out []qebPart
	for parity := int64(0); parity < 2; parity++ {
		part, has, ok := q.partOf(coeffs, parity, eng)
		if !ok {
			return nil, false
		}
		if has {
			out = append(out, part)
		}
	}
	return out, len(out) > 0
}

// partOf builds the part of the numerator terms z^k with (k + mono) of the given parity.
func (q *qebFactors) partOf(coeffs map[int]ast.Expr, parity int64, eng *sfbpEngine) (qebPart, bool, bool) {
	var ks []int
	for k, c := range coeffs {
		if k < 0 || k > maxQebNumeratorDegree {
			return qebPart{}, false, false
		}
		if sfbpIsZero(eng.tidy(c)) {
			continue
		}
		if ((int64(k)+q.mono)%2+2)%2 == parity {
			ks = append(ks, k)
		}
	}
	if len(ks) == 0 {
		return qebPart{}, false, true
	}
	lowest := ks[0]
	for _, k := range ks {
		if k < lowest {
			lowest = k
		}
	}
	lead := eng.tidy(coeffs[lowest])
	var poly ast.Expr
	for _, k := range ks {
		if k == lowest {
			continue
		}
		term := ast.NewMul(q.syms.symbolize(eng.tidy(ast.NewDiv(cloneExprAST(coeffs[k]), cloneExprAST(lead)))), ast.NewPower(ast.NewVar(q.variable), qebInt(int64(k-lowest))))
		if poly == nil {
			poly = ast.NewAdd(sfbpOne(), term)
		} else {
			poly = ast.NewAdd(poly, term)
		}
	}
	part := qebPart{syms: q.syms, odd: parity == 1, mono: q.mono + int64(lowest)}
	part.k = buildMulFromFactors(append(append([]ast.Expr{}, q.k...), lead))
	part.facs = append([]ast.Expr{}, q.facs...)
	if poly != nil {
		part.facs = append(part.facs, poly)
	}
	return part, true, true
}

// integrand is the even part as an integrand in z (monomial included).
func (p qebPart) integrand(variable string) ast.Expr {
	facs := append([]ast.Expr{}, p.facs...)
	if p.mono != 0 {
		facs = append(facs, ast.NewPower(ast.NewVar(variable), qebInt(p.mono)))
	}
	if len(facs) == 0 {
		return sfbpOne()
	}
	return buildMulFromFactors(facs)
}

// oddIntegrand is W(u) = (z^(mono-1) * facs)(u = z^2) / 2 of an odd part, in the variable uName.
func (p qebPart) oddIntegrand(variable, uName string) (ast.Expr, bool) {
	facs := make([]ast.Expr, 0, len(p.facs)+2)
	for _, f := range p.facs {
		g, ok := quadradToU(f, variable, uName)
		if !ok {
			return nil, false
		}
		facs = append(facs, g)
	}
	if e := (p.mono - 1) / 2; e != 0 {
		facs = append(facs, ast.NewPower(ast.NewVar(uName), qebInt(e)))
	}
	facs = append(facs, ast.NewDiv(sfbpOne(), qebInt(2)))
	return buildMulFromFactors(facs), true
}

const qebUName = "qeU"

// qebIntegrateParts integrates every part in z and writes the sum back in x. The odd part is elementary (one
// answer); the even part has the candidate answers of every chart of the quadratic-radical route, each tried through
// accept (the full check against the ORIGINAL integrand): the quadratic-radical route's own jump test and sample
// parameter set belong to the image, whose parameters (tau, the coefficient ratios) the user's real parameters map
// to in sign patterns that its sample does not cover, so the decision is made on the original.
func qebIntegrateParts(parts []qebPart, plan *qebPlan, params []string, opts *IntegrateOptions, accept func(string) bool) (string, bool) {
	var fixed []ast.Expr
	var evenCands []ast.Expr
	var evenPart *qebPart
	for i := range parts {
		part := parts[i]
		imgParams := append(append([]string{}, part.syms.names...), qebRootT)
		for _, p := range params { // the plain parameters that the normalized factors still mention
			if qebMentions(part, p) {
				imgParams = append(imgParams, p)
			}
		}
		if part.odd {
			ans, ok := qebIntegrateOdd(part, plan, imgParams, opts)
			if !ok {
				return "", false
			}
			fixed = append(fixed, ast.NewMul(part.syms.restore(cloneExprAST(part.k)), part.syms.restore(ans)))
			continue
		}
		evenPart = &parts[i]
		for _, c := range qebEvenCandidates(part, plan, imgParams) {
			evenCands = append(evenCands, ast.NewMul(part.syms.restore(cloneExprAST(part.k)), part.syms.restore(c)))
		}
		if len(evenCands) == 0 {
			return "", false
		}
	}
	if evenPart == nil {
		return qebFinish(fixed, nil, plan, accept)
	}
	for _, c := range evenCands {
		if answer, ok := qebFinish(fixed, c, plan, accept); ok {
			return answer, true
		}
	}
	return "", false
}

// qebFinish adds the answers, assembles and tests the result.
func qebFinish(fixed []ast.Expr, even ast.Expr, plan *qebPlan, accept func(string) bool) (string, bool) {
	var total ast.Expr
	for _, f := range fixed {
		if total == nil {
			total = cloneExprAST(f)
		} else {
			total = ast.NewAdd(total, cloneExprAST(f))
		}
	}
	if even != nil {
		if total == nil {
			total = cloneExprAST(even)
		} else {
			total = ast.NewAdd(total, cloneExprAST(even))
		}
	}
	answer, ok := qebAssemble(total, plan)
	if !ok || !accept(answer) {
		return "", false
	}
	return answer, true
}

// qebEvenCandidates lists the candidate answers (in z) of the even part: the chart answers of the quadratic-radical
// route, those that evaluate on the real axis first.
func qebEvenCandidates(part qebPart, plan *qebPlan, imgParams []string) []ast.Expr {
	text := sfbpKey(part.integrand(plan.variable))
	var out []ast.Expr
	for _, answer := range quadradImageCandidates(text, plan.variable, imgParams) {
		if parsed, ok := sfbpParse(answer); ok {
			out = append(out, parsed)
		}
	}
	return out
}

func qebIntegrateOdd(part qebPart, plan *qebPlan, imgParams []string, opts *IntegrateOptions) (ast.Expr, bool) {
	w, ok := part.oddIntegrand(plan.variable, qebUName)
	if !ok {
		return nil, false
	}
	inherit := func(inner *IntegrateOptions) {
		if opts != nil {
			inheritRequestLimits(opts)(inner)
		}
	}
	g, okG := postFailureFormula(integrateInnerOutcomeWith(sfbpKey(w), qebUName, imgParams, inherit))
	if !okG {
		return nil, false
	}
	parsed, okP := sfbpParse(g)
	if !okP {
		return nil, false
	}
	return substituteSymbolAST(parsed, qebUName, ast.NewPower(ast.NewVar(plan.variable), qebInt(2))), true
}

// qebAssemble writes the sum of the parts' answers (in z) back in x: rho * answer(z = (x - s)/P), with P and tau
// replaced by sqrt(u1) and u2/u1; rho is the locally constant ratio of the user's radical to the image radical.
func qebAssemble(sum ast.Expr, plan *qebPlan) (string, bool) {
	v := plan.variable
	var z ast.Expr = ast.NewVar(v)
	if plan.shift != nil {
		z = ast.NewSub(z, cloneExprAST(plan.shift))
	}
	z = ast.NewDiv(z, ast.NewVar(plan.pName))
	radical := func(b ast.Expr) ast.Expr { return ast.NewCall("sqrt", b) }
	zz := ast.NewPower(cloneExprAST(z), qebInt(2))
	den := ast.NewMul(ast.NewMul(radical(cloneExprAST(plan.lead)), ast.NewPower(ast.NewVar(plan.pName), qebInt(2))),
		ast.NewMul(radical(ast.NewSub(cloneExprAST(zz), qebInt(1))), radical(ast.NewSub(cloneExprAST(zz), ast.NewVar(plan.tName)))))
	rho := ast.NewDiv(radical(cloneExprAST(plan.base)), den)
	total := ast.Expr(ast.NewMul(rho, substituteSymbolAST(sum, v, z)))
	total = substituteSymbolAST(total, plan.pName, radical(cloneExprAST(plan.u1)))
	total = substituteSymbolAST(total, plan.tName, ast.NewDiv(cloneExprAST(plan.u2), cloneExprAST(plan.u1)))
	return formatExpr(total), true
}

// qebMentions reports whether a factor of the part mentions the symbol.
func qebMentions(part qebPart, name string) bool {
	for _, f := range part.facs {
		if containsVariable(f, name) {
			return true
		}
	}
	return false
}

// quadradImageCandidates lists the chart answers of the quadratic-radical route for an image integrand, NOT certified:
// the caller decides on the original integrand. Those that evaluate on the real axis come first.
func quadradImageCandidates(expr, variable string, params []string) []string {
	defer func() { _ = recover() }()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !quadradShape(parsed, variable) {
		return nil
	}
	data, ok := quadradRead(parsed, variable, params)
	if !ok {
		return nil
	}
	charts := len(data.atoms)
	if charts == 3 {
		charts = 6
	}
	opts := DefaultIntegrateOptions()
	opts.Params = params
	var first, deferred []string
	for chart := 0; chart < charts; chart++ {
		for _, answer := range quadradAnswers(data, chart, variable, params, opts) {
			if quadradRealEvaluable(answer, variable, params) {
				first = append(first, answer)
			} else {
				deferred = append(deferred, answer)
			}
		}
	}
	return append(first, deferred...)
}
