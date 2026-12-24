package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// The planner of the constant-rescaling verdict (exp_radical_constant_rescale_verdict.go, where the
// claim and its proof are; Ferratica-k4jxt): it reads the tower the builder made, looks for
// lambda, kappa, c and C, and checks the identities (I1)-(I3) exactly in the constant field K.

// expRescaleAlgebra is the constant field K and the tower symbols of one request.
type expRescaleAlgebra struct {
	x, theta, y string
	// constants are the algebraic-number generators of K with their defining polynomials, in
	// tower order.
	constants []expRescaleConstant
	kSymbols  map[string]bool // every symbol of K: generators, parameters, pi
}

type expRescaleConstant struct {
	name string
	mod  *PolyOverField
}

// canon reduces r modulo the defining polynomials of the algebraic constants, to the power-basis
// representative.
func (a *expRescaleAlgebra) canon(r *RationalFunc) (*RationalFunc, bool) {
	if r == nil {
		return nil, false
	}
	out := r.Simplify()
	for i := len(a.constants) - 1; i >= 0; i-- {
		reduced, err := reduceRationalFuncModuloAlgebraic(out, a.constants[i].mod, a.constants[i].name, true, nil)
		if err != nil || reduced == nil {
			return nil, false
		}
		out = reduced
	}
	return out.Simplify(), true
}

// isZero reports that r is 0 in K(x, theta, y) as presented.
func (a *expRescaleAlgebra) isZero(r *RationalFunc) bool {
	c, ok := a.canon(r)
	return ok && c.IsZero()
}

// inK reports that r has no tower symbol.
func (a *expRescaleAlgebra) inK(r *RationalFunc) bool {
	vars := map[string]bool{}
	addRationalFuncVariables(r, vars)
	for v := range vars {
		if !a.kSymbols[v] {
			return false
		}
	}
	return true
}

// constantFree reports that r involves the tower symbols only: its coefficients are rational
// numbers.
func (a *expRescaleAlgebra) constantFree(r *RationalFunc) bool {
	vars := map[string]bool{}
	addRationalFuncVariables(r, vars)
	for v := range vars {
		if v != a.x && v != a.theta && v != a.y {
			return false
		}
	}
	return true
}

// unit returns the canonical form of c and its inverse when c is an element of K with
// c * inverse = 1 after reduction; ok=false otherwise (c may then be zero at the constants'
// values).
func (a *expRescaleAlgebra) unit(c *RationalFunc) (value, inverse *RationalFunc, ok bool) {
	value, ok = a.canon(c)
	if !ok || value.IsZero() || !a.inK(value) {
		return nil, nil, false
	}
	inverse, ok = a.canon(rationalOne.Div(value))
	if !ok || !a.inK(inverse) {
		return nil, nil, false
	}
	product, ok := a.canon(value.Mul(inverse))
	if !ok || !product.IsOne() {
		return nil, nil, false
	}
	return value, inverse, true
}

// coefficientsIn returns the coefficients of r as a polynomial in v (exponent -> coefficient);
// ok=false when v occurs in the denominator.
func coefficientsIn(r *RationalFunc, v string) (map[int]*RationalFunc, bool) {
	if r == nil || polyHasVariable(r.Den, v) {
		return nil, false
	}
	pof, err := polyMVToPolyOverFieldByVar(r.Num, v)
	if err != nil || pof == nil {
		return nil, false
	}
	den := NewRationalFunc(r.Den, polyOne)
	out := map[int]*RationalFunc{}
	add := func(exp int, coeff *RationalFunc) {
		if coeff == nil || coeff.IsZero() {
			return
		}
		c := coeff.Div(den).Simplify()
		if prev, seen := out[exp]; seen {
			c = prev.Add(c).Simplify()
		}
		if c.IsZero() {
			delete(out, exp)
			return
		}
		out[exp] = c
	}
	for term := pof.Head; term != nil; term = term.Next {
		add(term.Exp, term.Coeff)
	}
	add(0, pof.Const)
	return out, true
}

func sortedExponents(coeffs map[int]*RationalFunc) []int {
	exps := make([]int, 0, len(coeffs))
	for e := range coeffs {
		exps = append(exps, e)
	}
	sort.Ints(exps)
	return exps
}

// leadingScalar descends through the given variables in order, taking at each the leading
// coefficient of numerator and of denominator, and returns the quotient of the two; ok=false when
// a conversion fails.
func leadingScalar(r *RationalFunc, vars ...string) (*RationalFunc, bool) {
	lead := func(p *PolyMV) (*RationalFunc, bool) {
		cur := NewRationalFunc(p, polyOne)
		for _, v := range vars {
			coeffs, ok := coefficientsIn(cur, v)
			if !ok || len(coeffs) == 0 {
				return nil, false
			}
			exps := sortedExponents(coeffs)
			cur = coeffs[exps[len(exps)-1]]
		}
		return cur, true
	}
	if r == nil || r.IsZero() {
		return nil, false
	}
	num, ok := lead(r.Num)
	if !ok {
		return nil, false
	}
	den, ok := lead(r.Den)
	if !ok || den.IsZero() {
		return nil, false
	}
	return num.Div(den).Simplify(), true
}

// singlePowerOf reports that p is q*v^e with q free of v.
func singlePowerOf(p *PolyMV, v string) bool {
	coeffs, ok := coefficientsIn(NewRationalFunc(p, polyOne), v)
	return ok && len(coeffs) == 1
}

// expRescaleProblem is the integrand as the builder presents it: f = u*y^k with theta = exp(eta)
// and y^n = g. etaCoeffs holds the coefficients e_i of eta for i >= 1, reduced; e0 is eta(0).
type expRescaleProblem struct {
	fb        *FieldBuilder
	alg       *expRescaleAlgebra
	f, eta, g *RationalFunc
	n         int
	etaCoeffs map[int]*RationalFunc
	e0        *RationalFunc
}

// planExpRadicalRescale builds the integrand and returns a verified rescaling to a constant-free
// image, or ok=false.
func planExpRadicalRescale(parsed ast.Expr, variable string, params []string) (*expRadicalRescalePlan, bool) {
	p, ok := newExpRescaleProblem(parsed, variable, params)
	if !ok {
		return nil, false
	}
	for _, lambda := range expRescaleLambdaCandidates(p.etaCoeffs) {
		if plan, ok := p.planWithLambda(lambda); ok {
			return plan, true
		}
	}
	return nil, false
}

// newExpRescaleProblem builds the field and reads the tower; ok=false when the request is outside
// the class or has no constant to remove.
func newExpRescaleProblem(parsed ast.Expr, variable string, params []string) (*expRescaleProblem, bool) {
	fb := NewFieldBuilderWithParams(variable, params)
	f, err := fb.Build(parsed)
	if err != nil || f == nil || f.IsZero() || fb.Field == nil || fb.Field.DerivOp == nil || fb.Field.HasAlgebraicConstants() {
		return nil, false
	}
	alg, eta, g, n, ok := readExpRadicalTower(fb, variable, params, f)
	if !ok {
		return nil, false
	}
	// The integrand must carry the radical, as a single power.
	if !rationalFuncDependsOnVar(f, alg.y) || !singlePowerOf(f.Num, alg.y) || !singlePowerOf(f.Den, alg.y) {
		return nil, false
	}
	// A request without a constant is the core's own; there is nothing to remove.
	if alg.constantFree(f) && alg.constantFree(eta) && alg.constantFree(g) {
		return nil, false
	}
	etaCoeffs, ok := coefficientsIn(eta, variable)
	if !ok {
		return nil, false
	}
	for _, exp := range sortedExponents(etaCoeffs) {
		if !alg.inK(etaCoeffs[exp]) {
			return nil, false
		}
		reduced, ok := alg.canon(etaCoeffs[exp])
		if !ok {
			return nil, false
		}
		if reduced.IsZero() {
			delete(etaCoeffs, exp)
			continue
		}
		etaCoeffs[exp] = reduced
	}
	e0 := etaCoeffs[0]
	if e0 == nil {
		e0 = rationalZero
	}
	delete(etaCoeffs, 0)
	if len(etaCoeffs) == 0 {
		return nil, false // the exponential of a constant
	}
	return &expRescaleProblem{fb: fb, alg: alg, f: f, eta: eta, g: g, n: n, etaCoeffs: etaCoeffs, e0: e0}, true
}

// variableRF returns the tower symbol name as an element of the field.
func variableRF(name string) *RationalFunc {
	return NewRationalFunc(NewPolyVar(name), polyOne)
}

// planWithLambda tries t = lambda*x: eta~ must get rational coefficients, and then some kappa must
// clear the radicand and the integrand.
func (p *expRescaleProblem) planWithLambda(candidate *RationalFunc) (*expRadicalRescalePlan, bool) {
	alg := p.alg
	lambda, lambdaInv, ok := alg.unit(candidate)
	if !ok {
		return nil, false
	}
	x := variableRF(alg.x)
	etaImage, ok := alg.rescaledExponent(p.etaCoeffs, lambdaInv, x)
	if !ok {
		return nil, false
	}
	xOverLambda := x.Mul(lambdaInv)
	g1, ok1 := alg.canon(substituteVarInRationalFunc(p.g, alg.x, xOverLambda))
	f1, ok2 := alg.canon(substituteVarInRationalFunc(p.f, alg.x, xOverLambda))
	if !ok1 || !ok2 {
		return nil, false
	}
	gCoeffs, ok := coefficientsIn(g1, alg.theta)
	if !ok {
		return nil, false
	}
	for _, kappa := range alg.kappaCandidates(gCoeffs) {
		if plan, ok := p.planWithKappa(lambda, etaImage, g1, f1, kappa); ok {
			return plan, true
		}
	}
	return nil, false
}

// planWithKappa tries T = theta/kappa on g1 and f1, the radicand and the integrand in t = lambda*x.
// It divides out the constants c and C and accepts when what remains is free of constants and the
// identities (I1)-(I3) hold on substituting back.
func (p *expRescaleProblem) planWithKappa(lambda, etaImage, g1, f1, candidate *RationalFunc) (*expRadicalRescalePlan, bool) {
	alg := p.alg
	kappa, kappaInv, ok := alg.unit(candidate)
	if !ok {
		return nil, false
	}
	theta := variableRF(alg.theta)
	g2, ok1 := alg.canon(substituteVarInRationalFunc(g1, alg.theta, theta.Mul(kappa)))
	f2, ok2 := alg.canon(substituteVarInRationalFunc(f1, alg.theta, theta.Mul(kappa)))
	if !ok1 || !ok2 {
		return nil, false
	}
	c, cInv := rationalOne, rationalOne
	if !alg.constantFree(g2) {
		lead, ok := leadingScalar(g2, alg.theta, alg.x)
		if !ok {
			return nil, false
		}
		if c, cInv, ok = alg.unit(lead); !ok {
			return nil, false
		}
	}
	gImage, ok := alg.canon(g2.Mul(cInv))
	if !ok || !alg.constantFree(gImage) || !rationalFuncDependsOnVar(gImage, alg.theta) {
		return nil, false
	}
	lead, ok := leadingScalar(f2, alg.y, alg.theta, alg.x)
	if !ok {
		return nil, false
	}
	scale, scaleInv, ok := alg.unit(lead)
	if !ok {
		return nil, false
	}
	fImage, ok := alg.canon(f2.Mul(scaleInv))
	if !ok || !alg.constantFree(fImage) {
		return nil, false
	}
	// (I1)-(I3), by substituting back.
	xBack := variableRF(alg.x).Mul(lambda)
	thetaBack := theta.Mul(kappaInv)
	back := func(r *RationalFunc) *RationalFunc {
		return substituteVarInRationalFunc(substituteVarInRationalFunc(r, alg.x, xBack), alg.theta, thetaBack)
	}
	if !alg.isZero(substituteVarInRationalFunc(etaImage, alg.x, xBack).Add(p.e0).Sub(p.eta)) ||
		!alg.isZero(back(gImage).Mul(c).Sub(p.g)) ||
		!alg.isZero(back(fImage).Mul(scale).Sub(p.f)) {
		return nil, false
	}
	image, ok := expRescaleImageText(alg, etaImage, gImage, fImage, p.n)
	if !ok {
		return nil, false
	}
	subst, legend := expRescaleDisplay(p.fb, alg, lambda, kappa, c, scale, p.e0)
	display := func(r *RationalFunc) string {
		return strings.TrimSpace(formatExpr(tidyDisplayAST(rationalFuncToASTSubst(r, subst))))
	}
	plan := &expRadicalRescalePlan{
		image:  image,
		lambda: display(lambda),
		kappa:  display(kappa),
		c:      display(c),
		scale:  display(scale),
		shift:  display(p.e0),
		legend: legend,
	}
	for _, constant := range []*RationalFunc{lambda, kappa, c, scale} {
		if text := display(constant); p.hasDeclaredParameter(constant) && !containsString(plan.parametric, text) {
			plan.parametric = append(plan.parametric, text)
		}
	}
	return plan, true
}

// hasDeclaredParameter reports that r contains a parameter of the request.
func (p *expRescaleProblem) hasDeclaredParameter(r *RationalFunc) bool {
	vars := map[string]bool{}
	addRationalFuncVariables(r, vars)
	for v := range vars {
		if p.fb.Field.FreeParameters.IsDeclared(v) {
			return true
		}
	}
	return false
}

// expRescaleDisplay maps the builder's names for the constants of K back to what the request
// wrote (sqrt(2), pi, log(2)), for the certificate text only. A name it cannot spell stays, and the
// legend says what it is.
func expRescaleDisplay(fb *FieldBuilder, alg *expRescaleAlgebra, shown ...*RationalFunc) (map[string]ast.Expr, string) {
	used := map[string]bool{}
	for _, r := range shown {
		addRationalFuncVariables(r, used)
	}
	definitions := map[string]string{}
	for _, c := range alg.constants {
		definitions[c.name] = "a root of " + c.mod.String()
	}
	subst := map[string]ast.Expr{}
	var legend []string
	names := make([]string, 0, len(used))
	for name := range used {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		info, known := fb.VarToExpr[name]
		text := ""
		switch {
		case !known:
		case info.Display != "":
			text = info.Display
		case info.FuncName == "const" || info.FuncName == "pow":
			text = info.ArgStr // the whole expression: pi, cbrt(2), (2)^(1/5)
		case info.FuncName != "" && info.ArgStr != "":
			text = info.FuncName + "(" + info.ArgStr + ")"
		}
		if text != "" {
			if e, err := parseStandaloneExpr(strings.TrimSpace(text)); err == nil && e != nil {
				subst[name] = e
				continue
			}
		}
		if fb.Field != nil && fb.Field.FreeParameters.IsDeclared(name) {
			continue // a parameter prints under its own name
		}
		definition, isAlgebraic := definitions[name]
		if !isAlgebraic {
			definition = "the builder's name for a constant of the integrand"
		}
		legend = append(legend, name+" is "+definition)
	}
	return subst, strings.Join(legend, "; ")
}

// readExpRadicalTower checks that the built tower is constants, one exponential of a polynomial
// and one radical over it, and returns the algebra, eta, the radicand g and the index n.
func readExpRadicalTower(fb *FieldBuilder, variable string, params []string, f *RationalFunc) (*expRescaleAlgebra, *RationalFunc, *RationalFunc, int, bool) {
	field := fb.Field
	alg := &expRescaleAlgebra{x: variable, kSymbols: map[string]bool{}}
	declared := map[string]bool{}
	for _, p := range params {
		declared[p] = true
	}
	var thetaExt, yExt *Extension
	for _, ext := range field.Extensions {
		if ext == nil || ext.OpenDerivative {
			return nil, nil, nil, 0, false
		}
		switch ext.Type {
		case ExtensionExp:
			if thetaExt != nil || yExt != nil {
				return nil, nil, nil, 0, false
			}
			thetaExt = ext
		case ExtensionAlgebraic:
			if ext.MinimalPoly == nil || ext.MinimalPoly.Var != ext.Var {
				return nil, nil, nil, 0, false
			}
			if ext.Deriv == nil || ext.Deriv.IsZero() {
				// An algebraic number: its defining polynomial may involve only constants read
				// before it and declared parameters.
				vars := map[string]bool{}
				addPolyOverFieldCoefficientVariables(ext.MinimalPoly, vars)
				for v := range vars {
					if !alg.kSymbols[v] && !declared[v] {
						return nil, nil, nil, 0, false
					}
				}
				alg.constants = append(alg.constants, expRescaleConstant{name: ext.Var, mod: ext.MinimalPoly})
				alg.kSymbols[ext.Var] = true
				continue
			}
			if thetaExt == nil || yExt != nil {
				return nil, nil, nil, 0, false
			}
			yExt = ext
		default:
			return nil, nil, nil, 0, false
		}
	}
	if thetaExt == nil || yExt == nil || thetaExt.Operand == nil {
		return nil, nil, nil, 0, false
	}
	alg.theta, alg.y = thetaExt.Var, yExt.Var
	for p := range declared {
		if !field.FreeParameters.IsDeclared(p) {
			return nil, nil, nil, 0, false // a name the builder also uses for one of its constants
		}
		alg.kSymbols[p] = true
	}
	// The builder's own constants: at most one, of known transcendental value (see THE CONSTANTS).
	var builderConstants []string
	for v, isConst := range field.DerivOp.ConstantVars {
		if isConst && !alg.kSymbols[v] {
			builderConstants = append(builderConstants, v)
		}
	}
	if !field.FreeParameters.IndeterminatesAtTheirValues(builderConstants) {
		return nil, nil, nil, 0, false
	}
	for _, v := range builderConstants {
		alg.kSymbols[v] = true
	}

	// y^n = g, a monic binomial.
	mp := yExt.MinimalPoly
	n := mp.Degree()
	if n < 2 || mp.Head == nil || mp.Head.Exp != n || mp.Head.Next != nil || mp.Head.Coeff == nil ||
		!mp.Head.Coeff.Simplify().IsOne() || mp.Const == nil || mp.Const.IsZero() {
		return nil, nil, nil, 0, false
	}
	g := mp.Const.Neg().Simplify()
	eta := thetaExt.Operand.Simplify()

	// Every symbol must be a tower symbol or a symbol of K, with eta over K[x] and g over
	// K(x)[theta].
	allowed := func(r *RationalFunc, tower ...string) bool {
		vars := map[string]bool{}
		addRationalFuncVariables(r, vars)
		for v := range vars {
			if alg.kSymbols[v] {
				continue
			}
			found := false
			for _, t := range tower {
				found = found || v == t
			}
			if !found {
				return false
			}
		}
		return true
	}
	if !allowed(eta, variable) || !allowed(g, variable, alg.theta) || !allowed(f, variable, alg.theta, alg.y) {
		return nil, nil, nil, 0, false
	}
	if polyHasVariable(eta.Den, variable) || !rationalFuncDependsOnVar(g, alg.theta) {
		return nil, nil, nil, 0, false
	}
	return alg, eta, g, n, true
}

// expRescaleLambdaCandidates lists the candidates for lambda from the coefficients e_i (i >= 1) of
// eta: 1, e_1, and the ratios of consecutive coefficients. e_i/lambda^i rational for all i forces
// lambda to be a rational multiple of each of them that is defined.
func expRescaleLambdaCandidates(etaCoeffs map[int]*RationalFunc) []*RationalFunc {
	out := []*RationalFunc{rationalOne}
	if e1 := etaCoeffs[1]; e1 != nil {
		out = append(out, e1)
	}
	for _, i := range sortedExponents(etaCoeffs) {
		if next := etaCoeffs[i+1]; next != nil {
			out = append(out, next.Div(etaCoeffs[i]).Simplify())
		}
	}
	return out
}

// rescaledExponent returns eta~(t) = sum over i >= 1 of (e_i/lambda^i)*t^i when every coefficient
// is a rational number.
func (a *expRescaleAlgebra) rescaledExponent(etaCoeffs map[int]*RationalFunc, lambdaInv, xRF *RationalFunc) (*RationalFunc, bool) {
	image := rationalZero
	for _, i := range sortedExponents(etaCoeffs) {
		coeff, ok := a.canon(etaCoeffs[i].Mul(rfIntPower(lambdaInv, int64(i))))
		if !ok {
			return nil, false
		}
		if _, isRat := rationalFuncAsRat(coeff); !isRat {
			return nil, false
		}
		image = image.Add(coeff.Mul(rfIntPower(xRF, int64(i))))
	}
	image = image.Simplify()
	if image.IsZero() {
		return nil, false
	}
	return image, true
}

// kappaCandidates lists the candidates for kappa from the theta-coefficients of the radicand: 1,
// and the ratio of the leading scalars of the two lowest when their degrees differ by 1 (theta^j0
// and theta^(j0+1) then get the same scalar).
func (a *expRescaleAlgebra) kappaCandidates(gCoeffs map[int]*RationalFunc) []*RationalFunc {
	out := []*RationalFunc{rationalOne}
	exps := sortedExponents(gCoeffs)
	if len(exps) < 2 || exps[1] != exps[0]+1 {
		return out
	}
	low, ok1 := leadingScalar(gCoeffs[exps[0]], a.x)
	next, ok2 := leadingScalar(gCoeffs[exps[1]], a.x)
	if !ok1 || !ok2 || next.IsZero() {
		return out
	}
	return append(out, low.Div(next).Simplify())
}

// expRescaleImageText prints the image integrand with theta = exp(eta~) and y = g~^(1/n).
func expRescaleImageText(alg *expRescaleAlgebra, etaImage, gImage, fImage *RationalFunc, n int) (string, bool) {
	thetaAST := ast.NewCall("exp", rationalFuncToASTSubst(etaImage, nil))
	gAST := rationalFuncToASTSubst(gImage, map[string]ast.Expr{alg.theta: thetaAST})
	var yAST ast.Expr
	if n == 2 {
		yAST = ast.NewCall("sqrt", gAST)
	} else {
		yAST = ast.NewPower(gAST, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewNumberLiteral(big.NewRat(int64(n), 1))))
	}
	fAST := rationalFuncToASTSubst(fImage, map[string]ast.Expr{alg.theta: cloneExprAST(thetaAST), alg.y: yAST})
	// One text serves the inner request and the certificate, so that what is shown is what was run.
	text := strings.TrimSpace(formatExpr(tidyDisplayAST(fAST)))
	if text == "" {
		return "", false
	}
	if reparsed, errs := parser.Parse(text); len(errs) > 0 || reparsed == nil {
		return "", false
	}
	return text, true
}
