package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Rational descent of a differential need not rationalize its entire curve.
// In K(x,y), y^n=g, set t=h/y. Then t^n=h^n/g and
// Dt=(h'-h*g'/(n*g))/y. Membership in K(t^n) is proved by
// polynomial remainders modulo h^n-z*g over K(z), not by sampling.
// Bronstein 5.2 (printed p.137) separates reduction from elementarity;
// Trager 5.3 (printed pp.276-277) requires principal divisors, not a
// genus-zero gcd assumption on a positive-genus curve. This route constructs
// the logarithmic differentials by descent to a rational subfield instead.
func tryIntegrateRadicalRationalPullback(expr ast.Expr, variable string) (string, bool) {
	return radicalRationalPullback(expr, variable, false, nil)
}

// radicalRationalPullback is the route; radicandFactors adds the radicand's linear factors to the
// coordinates and declines when there are no new ones (radicalPullbackOverRadicandFactorsAnswer).
// share adjusts the image's inner request (shareAlgebraicCoreMemo from the post-failure step,
// Ferratica-i6r87); nil is a fresh request, as the pre-core route uses it.
func radicalRationalPullback(expr ast.Expr, variable string, radicandFactors bool, share func(*IntegrateOptions)) (string, bool) {
	if expr == nil || exprHasNonAlgebraicCall(expr) {
		return "", false
	}
	// Keep the input root itself as the generator. Building g^(2/3)
	// directly may instead introduce a root of g^2, losing this chart.
	yvar := freshVariableName("pullbackY", expr)
	var base ast.Expr
	n := 0
	rootText := ""
	var rewrite func(ast.Expr) (ast.Expr, bool)
	rewrite = func(a ast.Expr) (ast.Expr, bool) {
		var rad ast.Expr
		p, q := 0, 0
		switch v := a.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				if v.Callee.Name == "sqrt" {
					rad = v.Args[0]
					p = 1
					q = 2
				}
				if v.Callee.Name == "cbrt" {
					rad = v.Args[0]
					p = 1
					q = 3
				}
			}
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				pp, qq, ok := extractRationalLiteralExponent(v.Right)
				if ok && qq > 1 {
					rad = v.Left
					p = pp
					q = qq
				}
			}
		}
		if rad != nil {
			// The descent proof below (radicalPullbackCompose: remainder
			// proportionality modulo h^n-z*g over K(z)) holds for every root
			// index n>=2; nothing in it depends on n. The former q<=4 cap had
			// no mathematical basis and sent e.g. 1/((a+b*x^5)^(1/5)*(c+d*x^5))
			// to the exact core, which hangs on its parametric residue
			// polynomial (Ferratica-4ynj). No upper cap is imposed.
			if q < 2 {
				return nil, false
			}
			if base == nil {
				base = rad
				n = q
				rootText = "(" + formatExpr(rad) + ")^(1/" + big.NewInt(int64(n)).String() + ")"
				if p == 1 {
					rootText = formatExpr(a)
				}
			}
			// Do not identify an explicit real cube root with a principal power.
			explicitCubeRoot := false
			if call, ok := a.(*ast.CallExpr); ok && call.Callee != nil {
				explicitCubeRoot = call.Callee.Name == "cbrt"
			}
			if q != n || formatExpr(rad) != formatExpr(base) || (strings.HasPrefix(rootText, "cbrt(") != explicitCubeRoot && n == 3) {
				return nil, false
			}
			return ast.NewPower(&ast.Symbol{Name: yvar}, ast.NewInteger(big.NewInt(int64(p)))), true
		}
		switch v := a.(type) {
		case *ast.BinaryExpr:
			l, ok := rewrite(v.Left)
			if !ok {
				return nil, false
			}
			r, ok := rewrite(v.Right)
			if !ok {
				return nil, false
			}
			return &ast.BinaryExpr{Op: v.Op, Left: l, Right: r}, true
		case *ast.UnaryExpr:
			r, ok := rewrite(v.Expr)
			return &ast.UnaryExpr{Op: v.Op, Expr: r}, ok
		case *ast.CallExpr:
			if containsVariable(v, variable) {
				return nil, false
			}
		}
		return a, true
	}
	rewritten, ok := rewrite(expr)
	if !ok || base == nil {
		return "", false
	}
	gb := NewFieldBuilder(variable)
	g, err := gb.BuildNormalized(base)
	if err != nil || g == nil || len(gb.Field.Extensions) != 0 || !g.Den.IsOne() {
		return "", false
	}
	_, gd, ok := polyMVCoeffsByVar(g.Num, variable)
	// Same as above: the proportionality proof is degree-agnostic in g, so no
	// deg(g)<=4 cap is imposed either. The former cap sent higher-degree
	// radicands (e.g. deg 5) to the exact core instead of this route, with the
	// same hang (Ferratica-4ynj). n==2 && gd<3 is kept: a quadratic
	// radicand under a square root is already handled by the dedicated
	// sqrt-of-quadratic route, so only gd>=3 is new territory here for n=2.
	if !ok || gd < 2 || (n == 2 && gd < 3) {
		return "", false
	}
	b := NewFieldBuilder(variable)
	f, err := b.BuildNormalized(rewritten)
	if err != nil || f == nil || f.IsZero() || len(b.Field.Extensions) != 0 {
		return "", false
	}
	monomial := func(p *PolyMV) (*PolyMV, int, bool) {
		c, d, ok := polyMVCoeffsByVar(p, yvar)
		if !ok {
			return nil, 0, false
		}
		for i := 0; i < d; i++ {
			if c[i] != nil && !c[i].IsZero() {
				return nil, 0, false
			}
		}
		return c[d], d, true
	}
	num, jn, ok := monomial(f.Num)
	if !ok {
		return "", false
	}
	den, jd, ok := monomial(f.Den)
	if !ok {
		return "", false
	}
	j := jn - jd
	if j%n == 0 {
		return "", false
	}
	hs := []*RationalFunc{NewRationalFunc(NewPolyVar(variable), polyOne), rationalOne}
	seen := map[string]bool{hs[0].String(): true, "1": true}
	var walk func(ast.Expr)
	walk = func(a ast.Expr) {
		if a == nil {
			return
		}
		if containsVariable(a, variable) && !exprHasNonAlgebraicCall(a) {
			cb := NewFieldBuilder(variable)
			r, err := cb.BuildNormalized(a)
			if err == nil && r != nil && len(cb.Field.Extensions) == 0 && !polyMVContainsVar(r.Den, variable) {
				hc, d, ok := polyMVCoeffsByVar(r.Num, variable)
				if ok && d == 1 {
					r = r.Div(NewRationalFunc(hc[1], r.Den))
				}
				if ok && d == 1 && !seen[r.String()] {
					seen[r.String()] = true
					hs = append(hs, r)
				}
			}
		}
		switch v := a.(type) {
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
	walk(expr)
	if radicandFactors {
		added := false
		for _, factor := range radicandLinearCoordinates(g, variable) {
			if !seen[factor.String()] {
				seen[factor.String()] = true
				hs = append(hs, factor)
				added = true
			}
		}
		if !added {
			return "", false
		}
	}
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{variable: rationalOne}}
	gp := D.DerivRationalFunc(g)
	zvar := freshVariableName("pullbackZ", expr)
	tvar := freshVariableName("pullbackT", expr)
	z := NewRationalFunc(NewPolyVar(zvar), polyOne)
	integrate := func(r *RationalFunc) (string, bool) {
		for _, h := range hs {
			v := D.DerivRationalFunc(h).Sub(h.Mul(gp).Div(g).Mul(NewRationalConst(big.NewRat(1, int64(n)))))
			if v.IsZero() {
				continue
			}
			s := (-(j+1)%n + n) % n
			A := r.Mul(rationalFuncPow(g, (j+1+s)/n)).Div(rationalFuncPow(h, s)).Div(v)
			H := rationalFuncPow(h, n).Div(g)
			image, ok := radicalPullbackCompose(A, H, z, variable)
			if !ok {
				continue
			}
			imageText := replaceFreshStandaloneIdentifier(image.String(), zvar, "("+tvar+"^"+big.NewInt(int64(n)).String()+")")
			if s != 0 {
				imageText = "(" + tvar + "^" + big.NewInt(int64(s)).String() + ")*(" + imageText + ")"
			}
			// Inner evidence (Ferratica-23vv, route_inner_evidence.go): the image answer is
			// accepted only if the inner integration is a Success carrying a genuine verification or
			// theorem certificate. An unsupported or skipped inner result used to be accepted as
			// long as it printed some formula.
			innerOutcome, err := integrateInnerOutcomeWith(imageText, tvar, nil, share)
			if err != nil {
				continue
			}
			if ok, why := innerOutcomeEvidenceOrPending("radical-rational-subfield-descent", imageText, tvar, innerOutcome); !ok {
				reportInnerEvidenceDecline("radical-rational-subfield-descent", why, imageText)
				continue
			}
			answer := normalizeRedundantSymbolParens(normalizeKeptPatternResult(innerOutcome.Formatted))
			if answer == "" || strings.Contains(strings.ToLower(answer), "non-elementary") {
				continue
			}
			replacement := "((" + h.String() + ")/(" + rootText + "))"
			return replaceFreshStandaloneIdentifier(answer, tvar, replacement), true
		}
		return "", false
	}
	if answer, ok := integrate(NewRationalFunc(num, den)); ok {
		return answer, true
	}
	// Split in each affine coordinate as well as x. A translated numerator
	// may combine terms belonging to different rational subfields.
	for _, coordinate := range hs {
		hc, hd, ok := polyMVCoeffsByVar(coordinate.Num, variable)
		if !ok || hd != 1 || polyMVContainsVar(coordinate.Den, variable) {
			continue
		}
		slope := NewRationalFunc(hc[1], coordinate.Den)
		intercept := rationalZero
		if hc[0] != nil {
			intercept = NewRationalFunc(hc[0], coordinate.Den)
		}
		// Horner composition num((u-intercept)/slope), with u coefficients.
		nc, degree, ok := polyMVCoeffsByVar(num, variable)
		if !ok || degree == 0 {
			continue
		}
		coeff := []*RationalFunc{rationalZero}
		for i := degree; i >= 0; i-- {
			next := make([]*RationalFunc, len(coeff)+1)
			for j := range next {
				next[j] = rationalZero
			}
			for j, c := range coeff {
				next[j] = next[j].Sub(c.Mul(intercept).Div(slope))
				next[j+1] = next[j+1].Add(c.Div(slope))
			}
			if nc[i] != nil {
				next[0] = next[0].Add(NewRationalFunc(nc[i], polyOne))
			}
			coeff = next
		}
		// Exact recomposition check (Ferratica-23vv): the Horner re-expansion must
		// reproduce the numerator, num(x) = sum_i coeff_i * coordinate^i, as an identity of rational
		// functions. The split below is only valid if it does.
		if !radicalPullbackHornerRecomposes(coeff, coordinate, num) {
			continue
		}
		parts := []string{}
		solved := true
		for i, c := range coeff {
			if c.IsZero() {
				continue
			}
			r := c.Mul(rationalFuncPow(coordinate, i)).Div(NewRationalFunc(den, polyOne))
			a, ok := integrate(r)
			if !ok {
				solved = false
				break
			}
			parts = append(parts, "("+a+")")
		}
		if solved && len(parts) > 0 {
			return strings.Join(parts, "+"), true
		}
	}
	return "", false
}

// A belongs to K(H) iff the numerator and denominator remainders are
// proportional over K(z). H is nonconstant, so H.num-z*H.den is the
// minimal polynomial of x over K(z). A successful proportionality test
// therefore proves the identity on every branch.
func radicalPullbackCompose(A, H, z *RationalFunc, variable string) (*RationalFunc, bool) {
	// Degrees multiply under nonconstant rational composition. This exact
	// necessary condition avoids polynomial remainders for impossible charts.
	degree := func(r *RationalFunc) int {
		_, a, _ := polyMVCoeffsByVar(r.Num, variable)
		_, b, _ := polyMVCoeffsByVar(r.Den, variable)
		if a > b {
			return a
		}
		return b
	}
	dh := degree(H)
	if dh == 0 || degree(A)%dh != 0 {
		return nil, false
	}
	toPoly := func(p *PolyMV) *PolyOverField {
		cs, _, ok := polyMVCoeffsByVar(p, variable)
		if !ok {
			return nil
		}
		out := NewPolyOverFieldZero()
		for i, c := range cs {
			if c != nil && !c.IsZero() {
				out = out.Add(NewPolyOverFieldMonomial(variable, NewRationalFunc(c, polyOne), i))
			}
		}
		return out
	}
	modulus := toPoly(H.Num).Sub(toPoly(H.Den).Mul(NewPolyOverFieldConst(z)))
	if modulus.IsZero() || modulus.Degree() == 0 {
		return nil, false
	}
	rem := func(p *PolyMV) *PolyOverField {
		r := toPoly(p)
		for !r.IsZero() && r.Degree() >= modulus.Degree() {
			r = r.Sub(modulus.Mul(NewPolyOverFieldMonomial(variable, r.LeadingCoeff().Div(modulus.LeadingCoeff()), r.Degree()-modulus.Degree())))
		}
		return r
	}
	a, d := rem(A.Num), rem(A.Den)
	if d.IsZero() {
		return nil, false
	}
	result := a.LeadingCoeff().Div(d.LeadingCoeff())
	if !a.Sub(d.Mul(NewPolyOverFieldConst(result))).IsZero() {
		return nil, false
	}
	return result, true
}

// radicalPullbackHornerRecomposes reports whether sum_i coeff[i]*coordinate^i equals num exactly (as
// rational functions over the parameter field). It is the hypothesis of the affine-coordinate split in
// tryIntegrateRadicalRationalPullback: each coefficient is integrated separately against
// coordinate^i, which is the integrand only if the expansion recomposes to the numerator.
func radicalPullbackHornerRecomposes(coeff []*RationalFunc, coordinate *RationalFunc, num *PolyMV) bool {
	if coordinate == nil || num == nil {
		return false
	}
	sum := rationalZero
	for i, c := range coeff {
		if c == nil {
			return false
		}
		sum = sum.Add(c.Mul(rationalFuncPow(coordinate, i)))
	}
	return sum.Sub(NewRationalFunc(num, polyOne)).IsZero()
}

// radicalPullbackOverRadicandFactorsAnswer runs the route with the radicand's own linear factors as
// coordinates. Those the integrand writes are the linear subexpressions the walk finds, so an expanded
// radicand offers none of its roots: (-2+a+x)/((-a+x)*sqrt((2-a)*a*x+(-1-2*a+a^2)*x^2+x^3)) (RUBI Welz) has
// t = (x-1)/sqrt(...) exactly as its factored spelling does. It is a post-failure step and not part of the
// pre-core route, whose answers would displace the core's: x/((1+x)*(1-x^3)^(1/3)) is the mixed
// finite/infinite residue row, and 1-x^3 has the factor x-1.
func radicalPullbackOverRadicandFactorsAnswer(expr, variable string, _ []string, share func(*IntegrateOptions)) (string, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", false
	}
	answer, ok := radicalRationalPullback(parsed, variable, true, share)
	if !ok {
		return "", "", false
	}
	return answer, "a linear factor of the radicand as the coordinate", true
}

// radicandLinearCoordinates returns the monic linear factors x - r of g over Q(params): the content in
// each parameter and the bivariate factorization are applied until no factor splits further
// (rationalFactorizationCandidatesMV), and an unfactorable part simply offers no coordinate.
func radicandLinearCoordinates(g *RationalFunc, variable string) []*RationalFunc {
	if g == nil || g.Num == nil {
		return nil
	}
	var out []*RationalFunc
	var visit func(p *PolyMV, depth int)
	visit = func(p *PolyMV, depth int) {
		if p == nil || p.IsZero() || !polyMVContainsVar(p, variable) {
			return
		}
		if coeffs, degree, ok := polyMVCoeffsByVar(p, variable); ok && degree == 1 && coeffs[1] != nil && !polyMVContainsVar(coeffs[1], variable) {
			out = append(out, NewRationalFunc(p, polyOne).Div(NewRationalFunc(coeffs[1], polyOne)).Simplify())
			return
		}
		if depth <= 0 {
			return
		}
		factors := rationalFactorizationCandidatesMV(p)
		if len(factors) < 2 {
			return
		}
		for _, factor := range factors {
			visit(factor, depth-1)
		}
	}
	visit(g.Num, 8)
	return out
}
