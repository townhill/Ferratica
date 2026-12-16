package polynomial

// The Legendre data of one assignment of the roots of a cubic radicand (integrate_cubic_elliptic_b21.go).

import (
	"fmt"
	"math/big"
	"reflect"
	"runtime"

	"ferratica/ast"
	"ferratica/parser"
)

// ceMergeLins merges linear factors of equal root (c0 c1' = c0' c1) and drops those of exponent zero; the constant
// that proportional factors differ by is returned as a scalar.
func ceMergeLins(cx *ekCtx, in []ceLin) ([]ceLin, *RationalFunc, error) {
	var out []ceLin
	scalar := ekConst(1)
	for _, l := range in {
		merged := false
		for i := range out {
			if !ekSub(cx, ekMul(cx, l.c0, out[i].c1), ekMul(cx, out[i].c0, l.c1)).IsZero() {
				continue
			}
			inv, err := ekInv(cx, out[i].c1)
			if err != nil {
				return nil, nil, err
			}
			sc, err := ekPowInt(cx, ekMul(cx, l.c1, inv), l.k)
			if err != nil {
				return nil, nil, err
			}
			scalar = ekMul(cx, scalar, sc)
			out[i].k += l.k
			merged = true
			break
		}
		if !merged {
			out = append(out, l)
		}
	}
	var kept []ceLin
	for _, l := range out {
		if l.k != 0 {
			kept = append(kept, l)
		}
	}
	return kept, scalar, nil
}

// ceGOfW is g(w)/(1 - m w) = alpha G(e0 + alpha w)/(1 - m w) for G = A prod_i [lc_i prod_j (x - r_ij)]^(n_i+1),
// assembled from linear factors without a polynomial gcd: the numerator and denominator are products of the
// composed factors, and coprimality is established by evaluating the generic numerator at each denominator root.
func ceGOfW(cx *ekCtx, t *ceTerm, e0, alpha, m *RationalFunc) (ekw, error) {
	x := ekPoly{e0, alpha}
	ngen := ekpCompose(cx, t.ngen, x)
	dgen := ekpCompose(cx, t.dgen, x)
	scalar := alpha
	lins := append([]ceLin{}, t.lins...)
	for i, b := range t.bases {
		k := t.n[i] + 1
		pw, err := ekPowInt(cx, b.leading(), k)
		if err != nil {
			return ekw{}, err
		}
		scalar = ekMul(cx, scalar, pw)
		for _, r := range b.roots {
			lins = append(lins, ceLin{ekNeg(r.k), ekConst(1), k})
		}
	}
	// into w: c0 + c1 x = (c0 + c1 e0) + c1 alpha w; the factor 1/(1 - m w) is the linear factor (1, -m)^-1.
	var wl []ceLin
	for _, l := range lins {
		wl = append(wl, ceLin{ekAdd(cx, l.c0, ekMul(cx, l.c1, e0)), ekMul(cx, l.c1, alpha), l.k})
	}
	wl = append(wl, ceLin{ekConst(1), ekNeg(m), -1})
	wl, sc, err := ceMergeLins(cx, wl)
	if err != nil {
		return ekw{}, err
	}
	scalar = ekMul(cx, scalar, sc)
	num, den := ngen, dgen
	var denRoots []*RationalFunc
	for _, l := range wl {
		lin := ekPoly{l.c0, l.c1}
		if l.k > 0 {
			num = ekpMul(cx, num, ekpPow(cx, lin, l.k))
			continue
		}
		den = ekpMul(cx, den, ekpPow(cx, lin, -l.k))
		inv, err := ekInv(cx, l.c1)
		if err != nil {
			return ekw{}, err
		}
		denRoots = append(denRoots, ekNeg(ekMul(cx, l.c0, inv)))
	}
	// coprimality: the generic numerator must not vanish at a linear denominator root; a generic denominator
	// (non-linear) falls back to the reduced fraction.
	if len(dgen.trim()) > 1 {
		return ekwNew(cx, ekpScale(cx, num, scalar), den)
	}
	for _, r := range denRoots {
		if ekpEval(cx, ngen, r).IsZero() {
			return ekwNew(cx, ekpScale(cx, num, scalar), den)
		}
	}
	monic, lead, err := ekpMonic(cx, den)
	if err != nil {
		return ekw{}, err
	}
	inv, err := ekInv(cx, lead)
	if err != nil {
		return ekw{}, err
	}
	return ekw{ekpScale(cx, num, ekMul(cx, scalar, inv)), monic}, nil
}

// ceParts builds the ellipticParts of the term for the assignment perm of the flattened roots.
func ceParts(cx *ekCtx, t *ceTerm, variable string, roots []ceRoot, perm [3]int, rename map[string]ast.Expr) (*ellipticParts, error) {
	e := [3]ceRoot{roots[perm[0]], roots[perm[1]], roots[perm[2]]}
	alpha := ekSub(cx, e[1].k, e[0].k)
	d20 := ekSub(cx, e[2].k, e[0].k)
	inv, err := ekInv(cx, d20)
	if err != nil {
		return nil, err
	}
	m := ekMul(cx, alpha, inv)
	if m.IsZero() || ekEq(cx, m, ekConst(1)) {
		return nil, errEllipticDecline
	}
	c0, err := ceGOfW(cx, t, e[0].k, alpha, m)
	if err != nil {
		return nil, err
	}
	F := algZero()
	F[0] = c0
	mA, err := ekToAST(m)
	if err != nil {
		return nil, err
	}
	alphaA, err := ekToAST(alpha)
	if err != nil {
		return nil, err
	}
	return cePartsAST(cx, t, variable, F, m, cloneExprAST(e[0].expr), alphaA, mA, rename), nil
}

func cePartsAST(cx *ekCtx, t *ceTerm, variable string, F talg, m *RationalFunc, e0A, alphaA, mA ast.Expr, rename map[string]ast.Expr) *ellipticParts {
	x := ast.NewVar(variable)
	wA := ast.NewDiv(ast.NewSub(cloneExprAST(x), cloneExprAST(e0A)), cloneExprAST(alphaA))
	oneMinusMW := ast.NewSub(sfbpOne(), ast.NewMul(cloneExprAST(mA), cloneExprAST(wA)))
	sqrtW := ast.NewCall("sqrt", cloneExprAST(wA))
	sqrtOneMinusW := ast.NewCall("sqrt", ast.NewSub(sfbpOne(), cloneExprAST(wA)))
	yw := ast.NewMul(ast.NewMul(cloneExprAST(sqrtW), cloneExprAST(sqrtOneMinusW)), ast.NewCall("sqrt", cloneExprAST(oneMinusMW)))
	var yloc ast.Expr
	for _, b := range t.bases {
		s := ast.NewCall("sqrt", cloneExprAST(b.ast))
		if yloc == nil {
			yloc = s
		} else {
			yloc = ast.NewMul(yloc, s)
		}
	}
	two := ast.NewInteger(big.NewInt(2))
	return &ellipticParts{
		cx: cx, mode: ellipticModeT, F: F, t0: ekConst(1), m: m,
		TAST:     cloneExprAST(oneMinusMW),
		lc:       ast.NewDiv(yw, yloc),
		arg:      x,
		wExpr:    wA,
		phi:      ast.NewCall("arcsin", cloneExprAST(sqrtW)),
		jac:      ast.NewMul(cloneExprAST(two), cloneExprAST(t.c)),
		basis:    [4]ast.Expr{nil, nil, nil, ast.NewMul(cloneExprAST(sqrtW), cloneExprAST(sqrtOneMinusW))},
		variable: variable,
		rename:   rename,
	}
}

// cubicEllipticShape is a cheap necessary test: only sqrt calls, and some half-integer power of a polynomial.
func cubicEllipticShape(e ast.Expr, variable string) bool {
	half, onlySqrt := false, true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() && r.Denom().Cmp(big.NewInt(2)) == 0 && containsVariable(v.Left, variable) {
					half = true
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee == nil || v.Callee.Name != "sqrt" || len(v.Args) != 1 {
				onlySqrt = false
				return
			}
			if containsVariable(v.Args[0], variable) {
				half = true
			}
			walk(v.Args[0])
		}
	}
	walk(e)
	return half && onlySqrt
}

var ceReparamFuncName string

func init() {
	ceReparamFuncName = runtime.FuncForPC(reflect.ValueOf(integrateByReparametrizingParameterRadicals).Pointer()).Name()
}

// ceOutermostRequest: the outermost request, or its image under the parameter-radical reparametrization
// (integrate_parameter_radical_reparam.go), which the pipeline integrates through one inner call of itself and
// whose answer is written back with the exact map R^(1/Q) -> symbol. The image is the request of the same
// function in other parameters, so it counts as the outermost one (as rotationRouteFuncNames do).
func ceOutermostRequest(opts *IntegrateOptions) bool {
	if opts != nil && opts.nestedWork {
		return false
	}
	frames := routeFramesOnStack(integrateExprPipelineFuncName)
	return frames <= 1 || frames == 2 && routeFramesOnStack(ceReparamFuncName) == 1
}

// cubicEllipticFallbackOutcome is the post-failure route of integrateExprPipeline.
func cubicEllipticFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !ceOutermostRequest(opts) {
		ceTrace("nested/frames on %q", expr)
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !cubicEllipticShape(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	consts := map[string]ast.Expr{}
	abstracted := ceAbstractConstants(parsed, variable, consts, map[string]string{})
	total, ok := ceIntegrateByTerms(abstracted, variable, params, consts, opts)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, total, variable)
	if !ver.Certifies() {
		return nil, false
	}
	if okReal, why := lpRealAxisAccept(expr, total, variable); !okReal && why != lpNoRealSample {
		return nil, false
	}
	if _, bad := radicalRelationDefect(total, variable, params); bad {
		return nil, false
	}
	reason := "Affine map w = (x - e0)/(e1 - e0) of the cubic y^2 = B(x) to Legendre form (NIST Handbook 19.2.4, 19.2.5, 19.2.7, 19.29) with " +
		"the roots of B in radicals, reduced to F, E, Pi by the exact Legendre reduction; the locally constant ratio of the user's radical to " +
		"the principal radicals of w is kept as written. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, total, ver, "cubic-elliptic-b21", "Cubic Elliptic Reduction", reason), true
}
