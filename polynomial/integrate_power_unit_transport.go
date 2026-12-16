package polynomial

// Powers of powers, of exponentials and of factored polynomials, merged up to a locally constant unit
// (Ferratica-hrw3r and -mpedz; RUBI batch 9, 2.1 F^(c*(a+b*x))*((d+e*x)^n)^m and
// F^(c*(a+b*x))*(d^2+2*d*e*x+e^2*x^2)^m, 2.2 (a+b*(F^(g*(e+f*x)))^n)^p*(c+d*x)^m, 1.3 (b*x+c*x^2+d*x^3)^n).
//
// THE GAP. Every route reads (d+e*x)^q and F^u, and none reads ((d+e*x)^n)^m, (F^u)^n or (x*Q(x))^n next to other
// factors: with principal powers the merged forms (d+e*x)^(m*n), F^(n*u), x^n*Q^n are different functions, so no
// route may rewrite one into the other.
//
// MATHEMATICS. Let p be free of x and B = C * prod_i B_i^(q_i), C and the q_i free of x and C != 0 (G^u, G free of
// x, counts as exp(u*log(G)) to the power 1). Put M = prod_i B_i^(p*q_i), with G^(p*u) for G^u. For principal powers
// D(B^p) = p*(DB/B)*B^p wherever B is off its cut (-inf, 0], and likewise for M (the chain rule for Log, on every
// branch region), so
//
//	D(B^p)/B^p = p * sum_i q_i*(DB_i/B_i) = DM/M,      hence    kappa = B^p/M    has    D(kappa) = 0:
//
// kappa is LOCALLY CONSTANT. Corless-Jeffrey, The Unwinding Number (SIGSAM Bulletin 1996), Theorem 5 p.31, give the
// factors explicitly: (b) (z1*z2)^w = z1^w*z2^w*exp(2*pi*i*w*K(ln z1 + ln z2)), and
// (c) (z^v)^w = z^(v*w)*exp(2*pi*i*w*K(v*ln z)). So let G(x, k) be an antiderivative of the image g(x, k), the
// integrand f with every such B^p written k*M and k an undetermined constant. Where kappa is constant,
//
//	d/dx G(x, kappa(x)) = g(x, kappa) = f(x),
//
// and G(x, B^p/M) is an antiderivative of f in f's OWN principal powers. No power is merged in the answer.
//
// READING B. Products, quotients, powers with an exponent free of x, sqrt, exp(u) and G^u are read off the tree. A
// polynomial in x over K = Q(parameters) is written c*x^j*prod_i Q_i^i with the square-free layers Q_i of its part
// prime to x (Yun; Bronstein, Symbolic Integration I, 2nd ed., Sec. 1.7, pp.28-32), an exact identity over K: that
// is d^2+2*d*e*x+e^2*x^2 = (d+e*x)^2 and b*x+c*x^2+d*x^3 = x*(b+c*x+d*x^2). The constants c, and the units of the
// layers, are absorbed by kappa.
//
// SCOPE. A power is rewritten when the split is not trivial (B is not itself one B_i) and the power is not an
// algebraic function of x: p or some p*q_i is not a rational number, or some B_i is an exponential. Roots of
// polynomials belong to Trager's algorithm and to the routes for them. An integer p is exact without a unit and is
// left alone.
//
// IT DISPLACES NOTHING. Last in the post-failure chain, on the outermost request only, not after a proof of the core
// and not when any route left a formula. The image is integrated by the pipeline as an inner request, which does not reach this route again.
// The answer written back is certified against the ORIGINAL integrand by branch-aware complex AD and checked on the
// real axis: a k for which G is singular, or a misread power, is a decline, never an answer. A decline is "not
// handled", never a verdict: that the image has no elementary antiderivative for a generic k says nothing here.
//
// WORK LIMIT (CLAUDE.md section 7 override, inherited from ekCtx): the arithmetic that reads a base as a polynomial
// is metered and leaves the base unsplit at powerUnitWorkLimit. The correct version has no bound. The bound is on
// operand sizes, not on time.

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	powerUnitMethod = "power-unit-transport"
	// powerUnitWorkLimit bounds the monomial operations of reading one base as a polynomial over K (see ekCtx).
	powerUnitWorkLimit = 200000
	// powerUnitPrefix starts the names of the undetermined constants.
	powerUnitPrefix = "kappa"
)

// powerUnitFactor is one factor of M: base^exponent, where exponential marks G^u (base = G, nil for exp) with u
// depending on x.
type powerUnitFactor struct {
	base, exponent ast.Expr
	exponential    bool
}

// powerUnit is one rewritten power: B^p as written, and M.
type powerUnit struct {
	name          string
	power, merged ast.Expr
}

// powerUnitReader rewrites an integrand into its image.
type powerUnitReader struct {
	variable string
	eg       *egCtx
	taken    map[string]bool // names the constants must avoid
	units    map[string]*powerUnit
	order    []*powerUnit
}

func newPowerUnitReader(parsed ast.Expr, variable string, params []string) *powerUnitReader {
	taken := map[string]bool{variable: true}
	for _, p := range params {
		taken[p] = true
	}
	for _, p := range extractSymbolicParams(parsed, variable) {
		taken[p] = true
	}
	return &powerUnitReader{variable: variable, eg: newEgCtx(variable, parsed), taken: taken, units: map[string]*powerUnit{}}
}

// powerUnitNode reads e as base^exponent with an exponent that is free of the variable and not an integer.
func powerUnitNode(e ast.Expr, variable string) (base, exponent ast.Expr, ok bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			return n.Args[0], egRat(big.NewRat(1, 2)), true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !containsVariable(n.Right, variable) && !speIsIntegerLiteral(n.Right) {
			return n.Left, n.Right, true
		}
	}
	return nil, nil, false
}

// factors appends the factors B_i^(q_i*exponent) of e^exponent; what is free of the variable belongs to the unit.
func (r *powerUnitReader) factors(e, exponent ast.Expr, out []powerUnitFactor) []powerUnitFactor {
	if !containsVariable(e, r.variable) {
		return out
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return r.factors(n.Expr, exponent, out)
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "exp":
				return append(out, powerUnitFactor{nil, egMul(cloneExprAST(n.Args[0]), cloneExprAST(exponent)), true})
			case "sqrt":
				return r.factors(n.Args[0], egMul(cloneExprAST(exponent), egRat(big.NewRat(1, 2))), out)
			}
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return r.factors(n.Right, exponent, r.factors(n.Left, exponent, out))
		case ast.BinaryDiv:
			return r.factors(n.Right, egNeg(cloneExprAST(exponent)), r.factors(n.Left, exponent, out))
		case ast.BinaryPow:
			if !containsVariable(n.Right, r.variable) {
				return r.factors(n.Left, egMul(cloneExprAST(n.Right), cloneExprAST(exponent)), out)
			}
			if !containsVariable(n.Left, r.variable) {
				return append(out, powerUnitFactor{n.Left, egMul(cloneExprAST(n.Right), cloneExprAST(exponent)), true})
			}
		}
	}
	for _, layer := range r.polynomialLayers(e) {
		out = append(out, powerUnitFactor{layer.base, egMul(egNum(layer.multiplicity), cloneExprAST(exponent)), false})
	}
	return out
}

type powerUnitLayer struct {
	base         ast.Expr
	multiplicity int64
}

// polynomialLayers writes a polynomial e over K as x^j * prod Q_i^i up to a constant of K. An e that is not a
// polynomial, or whose arithmetic exceeds the limit, is the one layer e.
func (r *powerUnitReader) polynomialLayers(e ast.Expr) []powerUnitLayer {
	unsplit := []powerUnitLayer{{e, 1}}
	p, ok := powerUnitPolynomial(e, r.variable)
	if !ok || p.deg() < 2 {
		return unsplit
	}
	content := 0
	for p[content].IsZero() {
		content++
	}
	var layers []powerUnitLayer
	if content > 0 {
		layers = append(layers, powerUnitLayer{ast.NewVar(r.variable), int64(content)})
	}
	if rest := p[content:]; rest.deg() > 0 {
		squarefree, err := Squarefree(polyOverFieldFromCoeffs(r.variable, rest))
		if err != nil {
			return unsplit
		}
		for i, layer := range squarefree[1:] {
			if layer.Degree() < 1 {
				continue
			}
			base, ok := r.layerAST(layer)
			if !ok {
				return unsplit
			}
			layers = append(layers, powerUnitLayer{base, int64(i + 1)})
		}
	}
	if len(layers) == 1 && layers[0].multiplicity == 1 {
		return unsplit // square-free and prime to x: kept as written
	}
	return layers
}

// layerAST writes a square-free layer made monic, with its denominator dropped (both are constants of K, absorbed by
// the unit): e^4*x + d*e^3 is written d + e*x.
func (r *powerUnitReader) layerAST(layer *PolyOverField) (ast.Expr, bool) {
	text, ok := sfbpParse(layer.String())
	if !ok {
		return nil, false
	}
	lead, ok := sfbpParse(layer.LeadingCoeff().String())
	if !ok {
		return nil, false
	}
	num, den, ok := r.eg.norm(ast.NewDiv(text, lead))
	if !ok || containsVariable(den, r.variable) {
		return nil, false
	}
	return r.eg.restore(num), true
}

// powerUnitPolynomial reads e as a polynomial over K within the work limit.
func powerUnitPolynomial(e ast.Expr, variable string) (p ekPoly, ok bool) {
	defer func() {
		if rec := recover(); rec != nil {
			if err, isErr := rec.(error); !isErr || !errors.Is(err, errEllipticDecline) {
				panic(rec)
			}
			p, ok = nil, false
		}
	}()
	cx := &ekCtx{limit: powerUnitWorkLimit}
	w, err := qeToEkw(cx, e, variable)
	if err != nil {
		return nil, false
	}
	den := w.den.trim()
	if len(den) != 1 {
		return nil, false
	}
	inverse, err := ekInv(cx, den[0])
	if err != nil {
		return nil, false
	}
	p = ekpScale(cx, w.num, inverse).trim()
	return p, len(p) > 0
}

// merged returns M for B^p, or ok=false when the power is not of this route's scope.
func (r *powerUnitReader) merged(base, p ast.Expr) (ast.Expr, bool) {
	if !containsVariable(base, r.variable) {
		return nil, false
	}
	fs := r.factors(base, p, nil)
	if len(fs) == 0 || len(fs) == 1 && !fs[0].exponential && sfbpKey(fs[0].base) == sfbpKey(base) {
		return nil, false
	}
	transcendental := false
	var m ast.Expr
	for _, f := range fs {
		if _, rational := evalNumericRationalConstant(f.exponent); f.exponential || !rational {
			transcendental = true
		}
		var factor ast.Expr
		if f.base == nil {
			factor = egCall("exp", f.exponent)
		} else {
			factor = ast.NewPower(cloneExprAST(f.base), f.exponent)
		}
		if m == nil {
			m = factor
		} else {
			m = egMul(m, factor)
		}
	}
	return m, transcendental
}

// unit returns the constant standing for B^p/M; equal powers share one.
func (r *powerUnitReader) unit(power, merged ast.Expr) *powerUnit {
	key := sfbpKey(power)
	if u, seen := r.units[key]; seen {
		return u
	}
	name := ""
	for i := len(r.order) + 1; name == "" || r.taken[name]; i++ {
		name = fmt.Sprintf("%s%d", powerUnitPrefix, i)
	}
	r.taken[name] = true
	u := &powerUnit{name: name, power: cloneExprAST(power), merged: merged}
	r.units[key] = u
	r.order = append(r.order, u)
	return u
}

// image rewrites the maximal powers B^p of e into kappa*M.
func (r *powerUnitReader) image(e ast.Expr) ast.Expr {
	if base, p, ok := powerUnitNode(e, r.variable); ok {
		if m, ok := r.merged(base, p); ok {
			u := r.unit(e, m)
			return ast.NewMul(ast.NewVar(u.name), cloneExprAST(u.merged))
		}
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = r.image(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: r.image(n.Left), Right: r.image(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: r.image(n.Expr)}
	}
	return e
}

// writeBack puts B^p/M for every constant of the image's answer.
func (r *powerUnitReader) writeBack(answer ast.Expr) ast.Expr {
	for _, u := range r.order {
		answer = substituteSymbolAST(answer, u.name, ast.NewDiv(cloneExprAST(u.power), cloneExprAST(u.merged)))
	}
	return answer
}

func powerUnitTrace(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, powerUnitMethod+": "+format+"\n", args...)
	}
}

// powerUnitImageOutcome integrates the image by the pipeline, then by the polynomial-exponential route, which the
// pipeline offers to the outermost request only. Both are stages of the request opts and keep its deadline.
func powerUnitImageOutcome(image, variable string, params []string, opts *IntegrateOptions) (*IntegrationOutcome, bool) {
	withinDeadline := shareCoreMemoWithinDeadline(opts)
	inner, err := integrateInnerSplitOutcomeWith(image, variable, params, withinDeadline)
	if err == nil && inner != nil && inner.Status == IntegrationStatusSuccess && !outcomeHasNoAntiderivative(inner) {
		return inner, true
	}
	if opts.integrationDeadlineExpired() {
		return nil, false // the inner request used up the time of this one: no further stage
	}
	fallback := &IntegrateOptions{Params: params}
	withinDeadline(fallback)
	return spePolynomialOutcome(image, variable, nil, fallback, nil)
}

// powerUnitTransportOutcome is the last-resort route of integrateExprPipeline (see the file comment); request is
// bppfLastResortRequest of the pipeline's frame.
func powerUnitTransportOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request != lastResortOutermost || outcomeProvesNonElementary(failed) || !outcomeHasNoAntiderivative(failed) ||
		opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	r := newPowerUnitReader(parsed, variable, params)
	image := sfbpKey(r.image(parsed))
	if len(r.order) == 0 {
		return nil, false
	}
	for _, u := range r.order {
		params = append(params, u.name)
	}
	powerUnitTrace("image of %q: %s", expr, image)
	inner, answered := powerUnitImageOutcome(image, variable, params, opts)
	if !answered {
		powerUnitTrace("no antiderivative of the image %s", image)
		return nil, false
	}
	imageAnswer, errs := parser.Parse(inner.Formatted)
	if len(errs) > 0 || imageAnswer == nil {
		powerUnitTrace("image answer does not parse: %s", inner.Formatted)
		return nil, false
	}
	answer := sfbpKey(r.writeBack(imageAnswer))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		powerUnitTrace("not certified on %q: %s (%s)", expr, answer, ver.Details)
		return nil, false
	}
	if bppfRefutedOnRealAxis(powerUnitMethod, expr, answer, variable, opts, parsed) ||
		opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, powerUnitMethod, "Powers Merged up to a Locally Constant Unit",
		r.reason(image, inner, failed)), true
}

// reason is the certificate text.
func (r *powerUnitReader) reason(image string, inner, failed *IntegrationOutcome) string {
	units := make([]string, 0, len(r.order))
	for _, u := range r.order {
		units = append(units, u.name+" = "+sfbpKey(u.power)+"/("+sfbpKey(u.merged)+")")
	}
	method := ""
	if inner.Certificate != nil {
		method = inner.Certificate.Method
	}
	reason := "Every power of a power, of an exponential or of a factored polynomial equals its merged form times a factor of zero " +
		"logarithmic derivative, hence locally constant (Corless-Jeffrey, The Unwinding Number, Theorem 5 p.31): " +
		strings.Join(units, ", ") + ". The image " + image + ", with that factor an undetermined constant, was integrated by the route " +
		method + ", and the answer written back in the integrand's own powers was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return reason
}
