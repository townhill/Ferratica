package polynomial

import (
	"fmt"
	"math/big"
	"sort"

	"ferratica/ast"
)

// Unilateral inverse Z-transform of a rational function (Ferratica-8v97t).
//
// Sources, read off the rendered pages: Debnath and Bhatta, Integral Transforms and Their
// Applications, 3rd ed., Ch. 12 (PDF page = printed page + 27), and M337 Unit C1 (residues).
//
// Z{f}(z) = F(z) = sum_{n >= 0} f(n) z^-n, convergent for |z| > R (12.3.3, p.477). So F is
// analytic at infinity with F(infinity) = f(0): a rational F is the transform of a sequence with
// f(n) = 0 for n < 0 only when deg numerator <= deg denominator, and an improper F is declined.
// Once that region of convergence is fixed the inverse is unique (Section 12.5, p.487; Example
// 12.5.7, p.490, shows that it is not without it), and it is the inversion integral (12.3.4):
//
//	f(n) = (1/(2 pi i)) closed integral over C of F(z) z^(n-1) dz,
//
// C a simple closed contour enclosing the origin and every pole. By the Residue Theorem (M337 C1
// Thm 2.1), f(n) is the sum of the residues of (F(z)/z) z^n at the poles of F(z)/z. Write the
// principal part of F(z)/z at a pole rho as sum_{l=1..k} a_l (z - rho)^-l. For n >= 0, z^n is
// entire, so the analytic remainder contributes nothing, and by Thm 1.2 (pole of order l):
//
//	rho != 0: Res(z^n (z - rho)^-l, rho) = (1/(l-1)!) (d/dz)^(l-1) z^n at rho = C(n, l-1) rho^(n-l+1),
//	rho  = 0: Res(z^(n-l), 0) = 1 when n = l-1 and 0 otherwise, that is delta(n - (l-1)).
//
// So Z^-1{z/(z-a)^k} = C(n, k-1) a^(n-k+1) and Z^-1{z^-j} = delta(n-j), the Kronecker delta of
// Table B-12 entry 1 (p.671) shifted as in entry 21 (p.672), printed kroneckerdelta(n - j).
// C(n, l-1) = n(n-1)...(n-l+2)/(l-1)! vanishes at n = 0..l-2, so writing rho^(n-l+1) as
// rho^n * rho^(1-l) is harmless there. The table checks: entries 2-5 (1, a^n, n, n^2), Example
// 12.5.5 (p.489) and Example 12.5.6 (z(z+1)/(z-1)^3 -> n^2).
//
// The poles other than 0 are the roots of the factors q of the denominator over K = Q(parameters):
// irreducible factors as a rule, though any squarefree q coprime to the rest will do (see
// ztiFactorDenominator). The principal parts at all roots of one q are computed at once in K[t]/(q)
// with rho = t mod q (z_transform_inverse_ring.go), which gives f(n) = sum over q(rho) = 0 of
// P(n, rho) rho^n with P(n, t) = sum_l a_l(t) t^(1-l) C(n, l-1). For deg q = 1 and simple roots
// this is the g/h rule (M337 C1 Corollary 1): a_1 = N(rho)/D'(rho).
//
// Verification (ztiResult.verifySeries) is exact and is a proof: the transform of the result has
// a denominator dividing that of F, because Z{n^i rho^n} has the denominator (z - rho)^(i+1)
// (Table B-12 entries 3-5 and 10) and Z{delta(n-j)} = z^-j. Both are proper, so
// F - Z{result} = R/B with deg R <= deg B = d; if the first d + 1 coefficients of its expansion in
// 1/z vanish, R/B = O(z^-(d+1)) forces R = 0. The coefficients of F come from its expansion at
// infinity (12.5.1)-(12.5.2), those of the result from evaluating it exactly at n = 0..d (a sum
// over the roots of q is the trace of K[t]/(q)), and the two are compared in K.

// ztiDeltaName is the printed name of the Kronecker delta: kroneckerdelta(m) is 1 at m = 0 and 0
// at every other integer m. The forward transform reads it back (z_transform.go).
const ztiDeltaName = "kroneckerdelta"

// ztiRootPart is the contribution of the roots of one factor q of the denominator:
// sum over q(rho) = 0 of P(n, rho) rho^n, with P(n, t) = sum_i p[i] n^i and p[i] in K[t]/(q).
type ztiRootPart struct {
	factor ztiPoly // the factor as the factorization returned it (primitive), for display
	ring   ztiRing // K[t]/(the monic factor)
	mult   int     // its multiplicity in the denominator
	p      []ztiPoly
}

// ztiResult is the sequence sum_j deltas[j] delta(n - j) + sum of the root parts.
type ztiResult struct {
	deltas []*RationalFunc
	roots  []ztiRootPart
}

// ztiInput is the transform num/den, with num and den polynomials in z over K.
type ztiInput struct {
	z, n     string
	rf       *RationalFunc // the transform, with its constants abstracted
	num, den ztiPoly
	denMV    *PolyMV
	params   []string // the free symbols of the transform, inside its constants too, other than z
}

type ztiFactor struct {
	poly ztiPoly
	mult int
}

// InverseZTransformString returns the unilateral inverse Z-transform of expr, a rational function
// of transformVar, as a sequence in indexVar. Anything else is declined with an error: the result
// is never an unevaluated transform, and it is returned only after the exact verification above.
func InverseZTransformString(expr, transformVar, indexVar string) (string, error) {
	z := normalizeStandaloneVariable(transformVar, "z")
	n := normalizeStandaloneVariable(indexVar, "n")
	if n == z {
		return "", fmt.Errorf("the transform and the index variable are both %s", z)
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	if containsVariable(parsed, n) {
		return "", fmt.Errorf("the transform already contains the index variable %s", n)
	}
	if !exprRationalInVariable(parsed, z) {
		return "", fmt.Errorf("no inverse Z-transform rule for %s: only rational functions of %s are inverted", ast.Format(parsed), z)
	}
	consts := newZtiConstants(parsed, z, n)
	in, err := ztiReadRational(consts.abstract(parsed, z), z, n, consts)
	if err != nil {
		return "", err
	}
	res, degD, err := ztiInvert(in)
	if err != nil {
		return "", err
	}
	if err := res.verifySeries(in, degD); err != nil {
		return "", fmt.Errorf("internal error: the inverse Z-transform failed its exact check: %w", err)
	}
	return res.render(in, consts)
}

// ztiReadRational reads the abstracted transform as num/den over K and declines an improper one.
func ztiReadRational(e ast.Expr, z, n string, consts *ztiConstants) (*ztiInput, error) {
	rf, _, err := parseStandaloneRational(ast.Format(e), z)
	if err != nil {
		return nil, fmt.Errorf("cannot read the transform as a rational function of %s: %w", z, err)
	}
	allowed := ztiSymbols(e)
	allowed[z] = true
	for _, v := range append(collectPolyVariables(rf.Num), collectPolyVariables(rf.Den)...) {
		if !allowed[v] {
			return nil, fmt.Errorf("internal error: the transform was read with the foreign symbol %s", v)
		}
	}
	num, err := ztiPolyFromMV(rf.Num, z)
	if err != nil {
		return nil, err
	}
	den, err := ztiPolyFromMV(rf.Den, z)
	if err != nil {
		return nil, err
	}
	if ztiDeg(den) < 0 {
		return nil, fmt.Errorf("the transform has a zero denominator")
	}
	if ztiDeg(num) > ztiDeg(den) {
		return nil, fmt.Errorf("not the transform of a sequence with f(n) = 0 for n < 0: the numerator has degree %d in %s and the denominator %d, but a unilateral Z-transform is analytic at infinity (Debnath and Bhatta (12.3.3))",
			ztiDeg(num), z, ztiDeg(den))
	}
	var params []string
	for name := range ztiSymbols(consts.restore(e)) {
		if name != z && !ztiNamedConstant(name) {
			params = append(params, name)
		}
	}
	sort.Strings(params)
	return &ztiInput{z: z, n: n, rf: rf, num: num, den: den, denMV: rf.Den, params: params}, nil
}

// ztiPolyFromMV reads a polynomial in z, with coefficients in the other symbols, over K.
func ztiPolyFromMV(p *PolyMV, z string) (ztiPoly, error) {
	if p == nil || p.IsZero() {
		return nil, nil
	}
	pf, err := PolyMVToPolyOverFieldSafe(p, z)
	if err != nil {
		return nil, fmt.Errorf("cannot read a polynomial in %s: %w", z, err)
	}
	if pf.IsZero() {
		return nil, nil
	}
	out := make(ztiPoly, pf.Degree()+1)
	for i := range out {
		out[i] = polyOverFieldCoeffAt(pf, i)
	}
	return ztiTrim(out), nil
}

// ztiFactorDenominator writes den = c * z^zMult * prod factors[i].poly^mult over K. The
// squarefree decomposition comes first (Squarefree, Yun's algorithm over K, exact with its
// unit), so that only squarefree layers reach the multivariate factorizer, which declines or
// takes minutes on a repeated factor ((z-a)^2 (z-b)^2 exceeds its recombination bound). Each
// layer is then factored over Q in all the symbols (FactorExprString); a factor of positive
// degree in z is primitive, so by Gauss's lemma it is irreducible in K[z]. A layer the
// factorizer declines is kept whole. Nothing rests on irreducibility: the principal parts and
// traces in K[t]/(q) need q squarefree and coprime to the other factors only, the inversions in
// principalPart check exactly that, and the product of the factors is checked here.
func ztiFactorDenominator(in *ztiInput) (int, []ztiFactor, error) {
	pf, err := PolyMVToPolyOverFieldSafe(in.denMV, in.z)
	if err != nil {
		return 0, nil, fmt.Errorf("cannot read the denominator %s: %w", in.denMV.String(), err)
	}
	layers, err := Squarefree(pf)
	if err != nil {
		return 0, nil, fmt.Errorf("cannot take the squarefree decomposition of %s: %w", in.denMV.String(), err)
	}
	zMult := 0
	var factors []ztiFactor
	product := ztiPoly{rationalOne}
	for mult := 1; mult < len(layers); mult++ {
		layer := ztiPolyFromField(layers[mult])
		if ztiDeg(layer) < 1 {
			continue
		}
		if ztiIsZero(layer[0]) { // z divides the squarefree layer once
			zMult += mult
			product = ztiMul(product, ztiPow(ztiPoly{rationalZero, rationalOne}, mult))
			layer = layer[1:]
			if ztiDeg(layer) < 1 {
				continue
			}
		}
		parts, err := ztiFactorLayer(layer, in.z)
		if err != nil {
			return 0, nil, err
		}
		for _, f := range parts {
			product = ztiMul(product, ztiPow(f.poly, f.mult*mult))
			factors = append(factors, ztiFactor{poly: f.poly, mult: f.mult * mult})
		}
	}
	if ztiDeg(product) != ztiDeg(in.den) {
		return 0, nil, fmt.Errorf("internal error: the factorization of %s has the wrong degree", in.denMV.String())
	}
	scale := in.den[len(in.den)-1].Div(product[len(product)-1])
	if len(ztiSub(in.den, ztiScale(product, scale))) != 0 {
		return 0, nil, fmt.Errorf("internal error: the factorization does not reproduce %s", in.denMV.String())
	}
	return zMult, factors, nil
}

// ztiPolyFromField reads a PolyOverField as a dense ztiPoly.
func ztiPolyFromField(pf *PolyOverField) ztiPoly {
	if pf == nil || pf.IsZero() {
		return nil
	}
	out := make(ztiPoly, pf.Degree()+1)
	for i := range out {
		out[i] = polyOverFieldCoeffAt(pf, i)
	}
	return ztiTrim(out)
}

// ztiFactorLayer factors one squarefree layer, free of the factor z, over Q in all the symbols;
// when the factorizer declines, the layer is its own (squarefree) factor.
func ztiFactorLayer(layer ztiPoly, z string) ([]ztiFactor, error) {
	expr := rationalZero
	for i, c := range layer {
		expr = expr.Add(c.Mul(NewRationalFunc(NewPolyMVTerm(z, i), polyOne)))
	}
	factored, err := FactorExprString(expr.Num.String())
	if err != nil {
		return []ztiFactor{{poly: layer, mult: 1}}, nil
	}
	var out []ztiFactor
	for _, f := range factored.Factors {
		frf, _, err := parseStandaloneRational(f.Factor, z)
		if err != nil {
			return nil, fmt.Errorf("cannot read the factor %s: %w", f.Factor, err)
		}
		poly, err := ztiPolyFromMV(frf.Num, z)
		if err != nil {
			return nil, err
		}
		poly = ztiScale(poly, NewRationalFunc(polyOne, frf.Den))
		if ztiDeg(poly) < 1 || f.Multiplicity < 1 {
			continue // a constant of K
		}
		out = append(out, ztiFactor{poly: poly, mult: f.Multiplicity})
	}
	return out, nil
}

// ztiInvert computes the principal parts of num/(z*den) at 0 and at the roots of every factor.
// It also returns deg(z*den), which bounds the verification (see verifySeries).
func ztiInvert(in *ztiInput) (*ztiResult, int, error) {
	zMult, factors, err := ztiFactorDenominator(in)
	if err != nil {
		return nil, 0, err
	}
	full := ztiMul(ztiPoly{rationalZero, rationalOne}, in.den)
	res := &ztiResult{}
	origin, err := newZtiRing(ztiPoly{rationalZero, rationalOne})
	if err != nil {
		return nil, 0, err
	}
	atZero, err := origin.principalPart(in.num, full, zMult+1)
	if err != nil {
		return nil, 0, err
	}
	res.deltas = make([]*RationalFunc, len(atZero))
	for l, a := range atZero {
		res.deltas[l] = ztiCoeff(a, 0) // a_(l+1) z^-(l+1) in F/z is a_(l+1) delta(n - l)
	}
	for _, f := range factors {
		ring, err := newZtiRing(f.poly)
		if err != nil {
			return nil, 0, err
		}
		pp, err := ring.principalPart(in.num, full, f.mult)
		if err != nil {
			return nil, 0, err
		}
		p, err := ztiSequencePolynomial(ring, pp)
		if err != nil {
			return nil, 0, err
		}
		res.roots = append(res.roots, ztiRootPart{factor: f.poly, ring: ring, mult: f.mult, p: p})
	}
	return res, ztiDeg(full), nil
}

// ztiSequencePolynomial returns P(n, t) = sum_l a_l t^(1-l) C(n, l-1) as its coefficients in n,
// from the principal part a_1..a_k (Thm 1.2, see the file comment).
func ztiSequencePolynomial(ring ztiRing, pp []ztiPoly) ([]ztiPoly, error) {
	tInv, err := ring.inv(ztiPoly{rationalZero, rationalOne})
	if err != nil {
		return nil, fmt.Errorf("a factor of the denominator vanishes at 0: %w", err)
	}
	p := make([]ztiPoly, len(pp))
	scale := ring.reduce(ztiPoly{rationalOne}) // t^(1-l), from l = 1
	for l := 1; l <= len(pp); l++ {
		term := ring.mul(pp[l-1], scale)
		for i, c := range ztiBinomialInN(l - 1) {
			if c.Sign() != 0 {
				p[i] = ztiAdd(p[i], ztiScale(term, ztiRat(c)))
			}
		}
		scale = ring.mul(scale, tInv)
	}
	return p, nil
}

// values returns f(0), ..., f(count-1) exactly.
func (res *ztiResult) values(count int) []*RationalFunc {
	out := make([]*RationalFunc, count)
	for i := range out {
		out[i] = rationalZero
	}
	for j, c := range res.deltas {
		if j < count && !ztiIsZero(c) {
			out[j] = out[j].Add(c)
		}
	}
	for _, part := range res.roots {
		sums := part.ring.powerSums()
		tn := part.ring.reduce(ztiPoly{rationalOne})
		for n := 0; n < count; n++ {
			var e ztiPoly
			nPow := big.NewRat(1, 1)
			for _, pi := range part.p {
				e = ztiAdd(e, ztiScale(pi, ztiRat(nPow)))
				nPow = new(big.Rat).Mul(nPow, big.NewRat(int64(n), 1))
			}
			out[n] = out[n].Add(part.ring.trace(part.ring.mul(e, tn), sums))
			tn = part.ring.mul(tn, ztiPoly{rationalZero, rationalOne})
		}
	}
	return out
}

// verifySeries proves the result: see the file comment. degD = deg(z*den) exceeds deg den.
func (res *ztiResult) verifySeries(in *ztiInput, degD int) error {
	count := degD + 1
	want := ztiSeriesAtInfinity(in.num, in.den, count)
	got := res.values(count)
	for i := range want {
		if !ztiEqual(want[i], got[i]) {
			return fmt.Errorf("f(%d) is %s, but the coefficient of %s^-%d is %s", i, got[i].String(), in.z, i, want[i].String())
		}
	}
	return nil
}

// ztiSymbols returns the names of the symbols of e.
func ztiSymbols(e ast.Expr) map[string]bool {
	out := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch v := e.(type) {
		case *ast.Symbol:
			out[v.Name] = true
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// ztiConstants abstracts the constants of the transform that are not rational in its symbols: a
// function call (cos(b), sqrt(2), exp(1)), a power with a non-integer exponent, and the named
// constants pi, e and i. Each becomes a fresh symbol, so that the transform is a rational
// function over K = Q(symbols). The fresh symbols are independent transcendentals over Q; an
// identity over K therefore holds at the actual values of the constants wherever its
// denominators do not vanish there, which ztiGuard checks before the answer is returned.
type ztiConstants struct {
	byName map[string]ast.Expr
	byText map[string]string
	taken  map[string]bool
	order  []string
}

func newZtiConstants(e ast.Expr, reserved ...string) *ztiConstants {
	taken := ztiSymbols(e)
	for _, r := range reserved {
		taken[r] = true
	}
	return &ztiConstants{byName: map[string]ast.Expr{}, byText: map[string]string{}, taken: taken}
}

// ztiNamedConstant reports whether a symbol names a constant rather than a parameter.
func ztiNamedConstant(name string) bool {
	switch name {
	case "pi", "e", "E", "i", "I":
		return true
	}
	return false
}

func (c *ztiConstants) fresh(prefix string) string {
	for i := 1; ; i++ {
		name := fmt.Sprintf("%s%d", prefix, i)
		if !c.taken[name] {
			c.taken[name] = true
			return name
		}
	}
}

// symbolFor returns the symbol standing for the constant e, the same one for the same text.
func (c *ztiConstants) symbolFor(e ast.Expr) string {
	text := ast.Format(e)
	if name, ok := c.byText[text]; ok {
		return name
	}
	name := c.fresh("ztc")
	c.byName[name] = cloneExprAST(e)
	c.byText[text] = name
	c.order = append(c.order, name)
	return name
}

// abstract replaces the constants of e (free of z) by symbols; the rest is +, -, *, / and
// integer powers, as exprRationalInVariable has checked for the subexpressions that contain z.
func (c *ztiConstants) abstract(e ast.Expr, z string) ast.Expr {
	switch v := e.(type) {
	case *ast.NumberLiteral:
		return v
	case *ast.Symbol:
		if v.Name != z && ztiNamedConstant(v.Name) {
			return &ast.Symbol{Name: c.symbolFor(v)}
		}
		return v
	case *ast.UnaryExpr:
		if v.Op == ast.UnaryMinus || v.Op == ast.UnaryPlus {
			return &ast.UnaryExpr{Op: v.Op, Expr: c.abstract(v.Expr, z)}
		}
	case *ast.BinaryExpr:
		switch v.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return &ast.BinaryExpr{Op: v.Op, Left: c.abstract(v.Left, z), Right: c.abstract(v.Right, z)}
		case ast.BinaryPow:
			if _, ok := spSmallInteger(v.Right); ok {
				return &ast.BinaryExpr{Op: v.Op, Left: c.abstract(v.Left, z), Right: v.Right}
			}
		}
	}
	if containsVariable(e, z) {
		return e
	}
	return &ast.Symbol{Name: c.symbolFor(e)}
}

// restore puts the constants back in place of their symbols.
func (c *ztiConstants) restore(e ast.Expr) ast.Expr {
	switch v := e.(type) {
	case *ast.Symbol:
		if orig, ok := c.byName[v.Name]; ok {
			return cloneExprAST(orig)
		}
		return v
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: v.Op, Expr: c.restore(v.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: v.Op, Left: c.restore(v.Left), Right: c.restore(v.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(v.Args))
		for i, a := range v.Args {
			args[i] = c.restore(a)
		}
		return &ast.CallExpr{Callee: v.Callee, Args: args}
	}
	return e
}
