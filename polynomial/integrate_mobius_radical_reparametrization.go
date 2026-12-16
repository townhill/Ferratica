package polynomial

import (
	"fmt"
	"math/big"
	"reflect"
	"runtime"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Genus-0 reparametrization of a MIXED tower whose algebraic generator is a root of a MOBIUS
// quotient of linear radicands (Ferratica-unfbp), the sibling of
// integrate_linear_radical_reparametrization.go (Ferratica-cgs9b).
//
// Let P = alpha*x + beta and Q = gamma*x + delta with det = alpha*delta - beta*gamma not zero, and
// y^n = P/Q. Then
//
//	x = (delta*y^n - beta) / (alpha - gamma*y^n)    lies in K(y),
//	dx/dy = n*y^(n-1)*det / (alpha - gamma*y^n)^2,
//	Q(x(y)) = det / (alpha - gamma*y^n),   P(x(y)) = det*y^n / (alpha - gamma*y^n),
//
// so K(x, y) = K(y) is a rational function field. The curve has genus 0 (Stichtenoth, Algebraic
// Function Fields and Codes, 2nd ed., Cor 3.7.4 p.123: the radicand P/Q has exactly one simple zero
// and one simple pole on the projective line, so g' = 1 + n(0-1) + (n-1) = 0). An integrand such as
//
//	sinh(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2)
//
// has a radical below the transcendental generator sinh(u), a tower outside both sources as
// written: Bronstein's algorithm needs every generator to be a monomial (§5.2 p.134), p.135 excludes
// algebraic generators, and the Risch differential equation of Ch.6 is stated only for k(t) with t a
// monomial over k (p.181), exactly as the linear route argues. After the change of variable the
// integrand f(x(y)) dx/dy is a purely transcendental tower over K(y), where Ch.5 and Ch.6 apply
// verbatim, and d/dx G(y(x)) = G'(y) dy/dx = f(x) wherever y(x) is analytic (chain rule), so an
// antiderivative of the image pulled back by y -> y(x) is an antiderivative of the original.
// Elementarity is invariant under the change of variable (the derivation is multiplied by the unit
// dx/dy), but a non-elementary image verdict is not returned (see acceptedRadicalImageAnswer): the
// original form keeps its later routes.
//
// Two shapes reach this route; every radical of the variable must belong to one of them.
//
//  1. Single Mobius radicand: all radicals share ONE radicand R = P/Q written as a quotient, e.g.
//     sqrt((1-x)/(1+x)). y = R^(1/n), n the lcm of the root indices, and every radical R^(k/m) is
//     y^(k*n/m) EXACTLY, as in the linear route. pullBackToRadicalVariable and
//     pushForwardRadicalVariable are reused; only x(y) and dx/dy differ.
//
//  2. Pair: the radicals have exactly TWO distinct radicands P and Q, both affine, e.g.
//     sqrt(1-a*x)/sqrt(1+a*x). y = P^(1/n)/Q^(1/n) (principal radicals, as the input writes them),
//     so y^n = P/Q holds exactly. A product P^(i/n)*Q^(j/n) with n | i+j equals
//     y^i*Q^((i+j)/n) EXACTLY: (P^(1/n))^i = P^(i/n) and (Q^(1/n))^(n*s) = Q^s for integers i, s
//     (Corless-Jeffrey, The Unwinding Number, Thm 5(c) p.31: (z^v)^w = z^(vw) exp(2 pi i w K(v ln z)),
//     factor 1 for an integer w), and Q(x(y)) = det/(alpha - gamma*y^n) in K(y). So each maximal
//     product of such radicals (mobiusPairPullback.pullGroup) is replaced by
//     y^i * (det/(alpha - gamma*y^n))^s. A product with n not dividing i+j (sqrt(1-x) alone) is NOT
//     in K(x, y), so the route declines. Both orientations (which radicand is P) are valid, because
//     swapping them replaces y by 1/y; the numerator is chosen so that the first quotient of the
//     integrand reads y, not 1/y.
//
// Pushing the answer forward is the chain rule again: y(x)^n = P/Q holds exactly for both spellings.
// An integer power y^m with n | m is (P/Q)^(m/n), exact by the same Thm 5(c); any other power is the
// displayed root to the power m.
//
// The gate is narrow on purpose: a radical of the variable below a transcendental generator (inside
// the argument of a call other than sqrt/cbrt, or in a power with a non-numeric exponent such as
// F^(sqrt(..)/sqrt(..))), det not provably zero, n bounded by maxLinearRadicalReparametrizationIndex,
// and no radical left in the image. Declining is never a verdict. The route runs last, once every
// other route produced no antiderivative (integrateMobiusRadicalAfterCoreDecline), so it never
// preempts an answer.

// mobiusRadicalReparam describes the substitution y^n = P/Q of one Mobius integrand.
type mobiusRadicalReparam struct {
	alpha, beta, gamma, delta ast.Expr // P = alpha*x + beta, Q = gamma*x + delta; nil stands for zero
	det                       ast.Expr // alpha*delta - beta*gamma
	n                         int64    // lcm of the root indices: y^n = P/Q
	quotient                  ast.Expr // P/Q as an expression in x
	display                   ast.Expr // y(x) in the input's own spelling
	single                    *linearRadicandRadicals
	// pKey and qKey are the formatted radicands of the pair form (single is nil there).
	pKey, qKey string
}

// variableRadical is one radical of the variable found in an integrand.
type variableRadical struct {
	radicand ast.Expr
	den      int64
	spelling string
}

// productLeaf is one factor of a maximal product chain; inverse marks a factor that divides.
type productLeaf struct {
	expr    ast.Expr
	inverse bool
}

// collectVariableRadicals lists every radical of the variable in e in pre-order, descending into
// radicands (a radical nested in a radicand is listed too, which makes the radicands differ).
func collectVariableRadicals(e ast.Expr, variable string) []variableRadical {
	var out []variableRadical
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil {
			return
		}
		if rad, _, den, spelling, ok := radicalOfVariable(n, variable); ok {
			out = append(out, variableRadical{radicand: rad, den: den, spelling: spelling})
			walk(rad)
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return out
}

// powerHasVariableExponent reports a power whose exponent contains the variable, e.g.
// F^(sqrt(1-a*x)/sqrt(1+a*x)): exp(exponent*log(F)) in the tower, a transcendental generator that
// integrandHasTranscendentalPart does not count when the base is free of the variable.
func powerHasVariableExponent(e ast.Expr, variable string) bool {
	switch t := e.(type) {
	case *ast.CallExpr:
		for _, a := range t.Args {
			if powerHasVariableExponent(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow && containsVariable(t.Right, variable) {
			return true
		}
		return powerHasVariableExponent(t.Left, variable) || powerHasVariableExponent(t.Right, variable)
	case *ast.UnaryExpr:
		return powerHasVariableExponent(t.Expr, variable)
	}
	return false
}

// radicalIndexLCM is the lcm of the root indices, bounded by maxLinearRadicalReparametrizationIndex.
func radicalIndexLCM(rads []variableRadical) (int64, bool) {
	n := int64(1)
	for _, r := range rads {
		n = n / gcdInt64(n, r.den) * r.den
		if n > maxLinearRadicalReparametrizationIndex {
			return 0, false
		}
	}
	return n, true
}

// collectMobiusRadicals accepts the integrand when its radicals are a single Mobius radicand or a
// pair of affine radicands (the two shapes of the header comment).
func collectMobiusRadicals(e ast.Expr, variable string) (*mobiusRadicalReparam, bool) {
	rads := collectVariableRadicals(e, variable)
	if len(rads) == 0 {
		return nil, false
	}
	n, ok := radicalIndexLCM(rads)
	if !ok {
		return nil, false
	}
	spellings := map[string]bool{}
	for _, r := range rads {
		spellings[r.spelling] = true
	}
	if m, ok := newMobiusSingleRadicand(rads, n, spellings, variable); ok {
		return m, true
	}
	return newMobiusRadicalPair(e, rads, n, spellings, variable)
}

// newMobiusSingleRadicand is form 1: every radical shares one radicand written as a quotient P/Q
// whose parts are each affine in the variable or free of it, with at least one affine.
func newMobiusSingleRadicand(rads []variableRadical, n int64, spellings map[string]bool, variable string) (*mobiusRadicalReparam, bool) {
	radicand := rads[0].radicand
	key := formatExpr(radicand)
	for _, r := range rads[1:] {
		if formatExpr(r.radicand) != key {
			return nil, false
		}
	}
	quotient, ok := radicand.(*ast.BinaryExpr)
	if !ok || quotient.Op != ast.BinaryDiv {
		return nil, false
	}
	m, ok := newMobiusRadicalReparam(quotient.Left, quotient.Right, variable, n)
	if !ok {
		return nil, false
	}
	display := radicandRootDisplay(radicand, n, spellings)
	m.quotient = cloneExprAST(radicand)
	m.display = display
	m.single = &linearRadicandRadicals{radicand: radicand, n: n, display: display}
	return m, true
}

// newMobiusRadicalPair is form 2: exactly two distinct radicands, both affine in the variable.
func newMobiusRadicalPair(e ast.Expr, rads []variableRadical, n int64, spellings map[string]bool, variable string) (*mobiusRadicalReparam, bool) {
	var keys []string
	byKey := map[string]ast.Expr{}
	for _, r := range rads {
		k := formatExpr(r.radicand)
		if _, seen := byKey[k]; !seen {
			keys = append(keys, k)
			byKey[k] = r.radicand
		}
	}
	if len(keys) != 2 {
		return nil, false
	}
	pKey, qKey := keys[0], keys[1]
	if !mobiusFirstKeyIsNumerator(e, variable, keys[0], keys[1]) {
		pKey, qKey = qKey, pKey
	}
	p, q := byKey[pKey], byKey[qKey]
	m, ok := newMobiusRadicalReparam(p, q, variable, n)
	if !ok || m.alpha == nil || m.gamma == nil {
		return nil, false
	}
	m.pKey, m.qKey = pKey, qKey
	m.quotient = ast.NewDiv(cloneExprAST(p), cloneExprAST(q))
	m.display = ast.NewDiv(radicandRootDisplay(p, n, spellings), radicandRootDisplay(q, n, spellings))
	return m, true
}

// mobiusAffinePart splits e = alpha*x + beta. alpha is nil for an e free of the variable; ok is false
// when e is neither free of the variable nor affine with a slope that is not the numeric zero.
func mobiusAffinePart(e ast.Expr, variable string) (alpha, beta ast.Expr, ok bool) {
	if !containsVariable(e, variable) {
		return nil, e, true
	}
	offset, slope, isAffine := affineLinearCoeffs(e, variable)
	if !isAffine || slope == nil {
		return nil, nil, false
	}
	if s, isRat := evalNumericRationalConstant(slope); isRat && s.Sign() == 0 {
		return nil, nil, false
	}
	return slope, offset, true
}

// mobiusDetString spells det = alpha*delta - beta*gamma with a missing part as 0, for the zero test.
func mobiusDetString(alpha, beta, gamma, delta ast.Expr) string {
	part := func(e ast.Expr) string {
		if e == nil {
			return "0"
		}
		return formatExpr(e)
	}
	return fmt.Sprintf("((%s)*(%s)-(%s)*(%s))", part(alpha), part(delta), part(beta), part(gamma))
}

// newMobiusRadicalReparam validates P and Q (each affine or free of the variable, at least one
// affine, det not provably zero) and fills the coefficients and det. quotient, display and the
// form-specific fields are set by the caller.
func newMobiusRadicalReparam(p, q ast.Expr, variable string, n int64) (*mobiusRadicalReparam, bool) {
	alpha, beta, ok := mobiusAffinePart(p, variable)
	if !ok {
		return nil, false
	}
	gamma, delta, ok := mobiusAffinePart(q, variable)
	if !ok {
		return nil, false
	}
	if alpha == nil && gamma == nil {
		return nil, false
	}
	// det = 0 means P and Q are proportional, so P/Q is a constant and y does not generate K(x).
	if radicalStringIsZero(mobiusDetString(alpha, beta, gamma, delta)) {
		return nil, false
	}
	return &mobiusRadicalReparam{
		alpha: alpha, beta: beta, gamma: gamma, delta: delta, n: n,
		det: mobiusFold(mobiusSub(mobiusMul(alpha, delta), mobiusMul(beta, gamma))),
	}, true
}

// mobiusFold replaces a numeric constant expression by a literal.
func mobiusFold(e ast.Expr) ast.Expr {
	if q, ok := evalNumericRationalConstant(e); ok && q != nil {
		return ast.NewNumberLiteral(q)
	}
	return e
}

func isNumericOne(e ast.Expr) bool {
	q, ok := evalNumericRationalConstant(e)
	return ok && q != nil && q.Cmp(big.NewRat(1, 1)) == 0
}

// mobiusMul multiplies two coefficients, nil standing for zero and a literal 1 being dropped.
func mobiusMul(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil || b == nil:
		return nil
	case isNumericOne(a):
		return cloneExprAST(b)
	case isNumericOne(b):
		return cloneExprAST(a)
	}
	return mobiusFold(ast.NewMul(cloneExprAST(a), cloneExprAST(b)))
}

// mobiusSub subtracts two coefficients, nil standing for zero.
func mobiusSub(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil && b == nil:
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	case a == nil:
		return mobiusFold(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(b)})
	case b == nil:
		return cloneExprAST(a)
	}
	return mobiusFold(ast.NewSub(cloneExprAST(a), cloneExprAST(b)))
}

// substitution returns x(y), dx/dy and Q(x(y)) as expressions in the variable y.
func (m *mobiusRadicalReparam) substitution(y string) (xOfY, dxdy, qOfY ast.Expr) {
	var t ast.Expr = ast.NewVariable(y)
	if m.n != 1 {
		t = ast.NewPower(ast.NewVariable(y), ast.NewNumberLiteral(big.NewRat(m.n, 1)))
	}
	numer := mobiusFold(mobiusSub(mobiusMul(m.delta, t), m.beta))
	denom := mobiusFold(mobiusSub(m.alpha, mobiusMul(m.gamma, t)))
	denomOne := isNumericOne(denom)

	xOfY = numer
	qOfY = cloneExprAST(m.det)
	if !denomOne {
		xOfY = ast.NewDiv(numer, cloneExprAST(denom))
		qOfY = ast.NewDiv(cloneExprAST(m.det), cloneExprAST(denom))
	}
	// dx/dy = n y^(n-1) det / (alpha - gamma y^n)^2
	dxdy = ast.NewNumberLiteral(big.NewRat(m.n, 1))
	if m.n-1 == 1 {
		dxdy = ast.NewMul(dxdy, ast.NewVariable(y))
	} else if m.n-1 > 1 {
		dxdy = ast.NewMul(dxdy, ast.NewPower(ast.NewVariable(y), ast.NewNumberLiteral(big.NewRat(m.n-1, 1))))
	}
	if !isNumericOne(m.det) {
		dxdy = ast.NewMul(dxdy, cloneExprAST(m.det))
	}
	if !denomOne {
		dxdy = ast.NewDiv(dxdy, ast.NewPower(cloneExprAST(denom), ast.NewNumberLiteral(big.NewRat(2, 1))))
	}
	return xOfY, dxdy, qOfY
}

// isProductChainNode reports a node that flattenProductChain expands: a product, a quotient or a
// unary sign.
func isProductChainNode(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.BinaryExpr:
		return t.Op == ast.BinaryMul || t.Op == ast.BinaryDiv
	case *ast.UnaryExpr:
		return true
	}
	return false
}

// flattenProductChain expands a maximal chain of products, quotients and unary signs into its
// factors (a divisor is marked inverse) and the parity of the unary minus signs.
func flattenProductChain(e ast.Expr) (leaves []productLeaf, negated bool) {
	var rec func(n ast.Expr, inverse bool)
	rec = func(n ast.Expr, inverse bool) {
		switch t := n.(type) {
		case *ast.BinaryExpr:
			switch t.Op {
			case ast.BinaryMul:
				rec(t.Left, inverse)
				rec(t.Right, inverse)
				return
			case ast.BinaryDiv:
				rec(t.Left, inverse)
				rec(t.Right, !inverse)
				return
			}
		case *ast.UnaryExpr:
			if t.Op == ast.UnaryMinus {
				negated = !negated
			}
			rec(t.Expr, inverse)
			return
		}
		leaves = append(leaves, productLeaf{expr: n, inverse: inverse})
	}
	rec(e, false)
	return leaves, negated
}

// radicalLeafExponent recognizes a radical of the variable, or such a radical raised to an integer
// power, and returns its formatted radicand and its exponent on the radicand (k*num/den).
func radicalLeafExponent(e ast.Expr, variable string) (key string, exp *big.Rat, ok bool) {
	if rad, num, den, _, isRad := radicalOfVariable(e, variable); isRad {
		return formatExpr(rad), big.NewRat(num, den), true
	}
	pw, isPow := e.(*ast.BinaryExpr)
	if !isPow || pw.Op != ast.BinaryPow {
		return "", nil, false
	}
	k, isConst := evalNumericRationalConstant(pw.Right)
	if !isConst || k == nil || !k.IsInt() {
		return "", nil, false
	}
	if rad, num, den, _, isRad := radicalOfVariable(pw.Left, variable); isRad {
		return formatExpr(rad), new(big.Rat).Mul(k, big.NewRat(num, den)), true
	}
	return "", nil, false
}

// radicalExponents are the summed exponents of the radical factors of one product group.
type radicalExponents struct {
	p, q    *big.Rat
	leaves  int  // number of radical factors
	foreign bool // a radical factor of neither P nor Q
}

// sumRadicalExponents adds up, per radicand, the exponents of the radical factors of a group (a
// divisor contributes its exponent negated).
func sumRadicalExponents(leaves []productLeaf, variable, pKey, qKey string) radicalExponents {
	out := radicalExponents{p: new(big.Rat), q: new(big.Rat)}
	for _, lf := range leaves {
		key, ex, ok := radicalLeafExponent(lf.expr, variable)
		if !ok {
			continue
		}
		out.leaves++
		if lf.inverse {
			ex = new(big.Rat).Neg(ex)
		}
		switch key {
		case pKey:
			out.p.Add(out.p, ex)
		case qKey:
			out.q.Add(out.q, ex)
		default:
			out.foreign = true
		}
	}
	return out
}

// walkProductGroups visits, in pre-order, every maximal product group of e: a chain of products and
// quotients, or a lone radical factor that is not inside a chain.
func walkProductGroups(e ast.Expr, variable string, visit func(leaves []productLeaf)) {
	if e == nil {
		return
	}
	if isProductChainNode(e) {
		leaves, _ := flattenProductChain(e)
		visit(leaves)
		for _, lf := range leaves {
			if _, _, ok := radicalLeafExponent(lf.expr, variable); ok {
				continue
			}
			walkProductGroups(lf.expr, variable, visit)
		}
		return
	}
	if _, _, ok := radicalLeafExponent(e, variable); ok {
		visit([]productLeaf{{expr: e}})
		return
	}
	switch t := e.(type) {
	case *ast.CallExpr:
		for _, a := range t.Args {
			walkProductGroups(a, variable, visit)
		}
	case *ast.BinaryExpr:
		walkProductGroups(t.Left, variable, visit)
		walkProductGroups(t.Right, variable, visit)
	}
}

// mobiusFirstKeyIsNumerator decides the orientation of the pair: in the first product group whose
// two exponents have opposite signs the radicand with the positive exponent is P; with no such
// group the radicand met first (keyA) is P.
func mobiusFirstKeyIsNumerator(e ast.Expr, variable, keyA, keyB string) bool {
	decided := false
	aFirst := true
	walkProductGroups(e, variable, func(leaves []productLeaf) {
		if decided {
			return
		}
		ex := sumRadicalExponents(leaves, variable, keyA, keyB)
		if ex.p.Sign()*ex.q.Sign() < 0 {
			aFirst = ex.p.Sign() > 0
			decided = true
		}
	})
	return aFirst
}

// mobiusPairPullback rewrites an integrand of the pair form in terms of y.
type mobiusPairPullback struct {
	m        *mobiusRadicalReparam
	variable string
	xOfY     ast.Expr
	qOfY     ast.Expr
}

// pull rewrites e: a product group goes through pullGroup, a lone radical factor is a one-factor
// group, the variable becomes x(y), and every other node recurses structurally. It reports false
// when some group is not in K(x, y), which declines the whole route.
func (c *mobiusPairPullback) pull(e ast.Expr) (ast.Expr, bool) {
	if e == nil {
		return nil, true
	}
	if isProductChainNode(e) {
		return c.pullGroup(e)
	}
	if _, _, ok := radicalLeafExponent(e, c.variable); ok {
		return c.pullGroup(e)
	}
	return c.pullChildren(e)
}

func (c *mobiusPairPullback) pullChildren(e ast.Expr) (ast.Expr, bool) {
	switch t := e.(type) {
	case *ast.Symbol:
		if t.Name == c.variable {
			return cloneExprAST(c.xOfY), true
		}
		return t, true
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			pulled, ok := c.pull(a)
			if !ok {
				return nil, false
			}
			args[i] = pulled
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}, true
	case *ast.BinaryExpr:
		left, ok := c.pull(t.Left)
		if !ok {
			return nil, false
		}
		right, ok := c.pull(t.Right)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: t.Op, Left: left, Right: right}, true
	case *ast.UnaryExpr:
		inner, ok := c.pull(t.Expr)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: t.Op, Expr: inner}, true
	}
	return e, true
}

// pullGroup rewrites one maximal product group. With radical factors P^(eP) Q^(eQ), i = n*eP and
// j = n*eQ must be integers with n | i+j; the radical part is then y^i (det/(alpha - gamma y^n))^s,
// s = (i+j)/n, exactly (header comment). The other factors are pulled back recursively and kept
// with their sign.
func (c *mobiusPairPullback) pullGroup(e ast.Expr) (ast.Expr, bool) {
	leaves, negated := flattenProductChain(e)
	ex := sumRadicalExponents(leaves, c.variable, c.m.pKey, c.m.qKey)
	if ex.leaves == 0 {
		return c.pullChildren(e)
	}
	if ex.foreign {
		return nil, false
	}
	n := big.NewRat(c.m.n, 1)
	iRat := new(big.Rat).Mul(ex.p, n)
	jRat := new(big.Rat).Mul(ex.q, n)
	if !iRat.IsInt() || !jRat.IsInt() {
		return nil, false
	}
	nInt := big.NewInt(c.m.n)
	sum := new(big.Int).Add(iRat.Num(), jRat.Num())
	if new(big.Int).Rem(sum, nInt).Sign() != 0 {
		return nil, false
	}
	s := new(big.Int).Quo(sum, nInt)

	var numerator, denominator []ast.Expr
	if iRat.Num().Sign() != 0 {
		y := ast.Expr(ast.NewVariable(c.variable))
		if iRat.Num().Cmp(big.NewInt(1)) != 0 {
			y = ast.NewPower(y, ast.NewNumberLiteral(new(big.Rat).SetInt(iRat.Num())))
		}
		numerator = append(numerator, y)
	}
	if s.Sign() != 0 {
		qPart := cloneExprAST(c.qOfY)
		if s.Cmp(big.NewInt(1)) != 0 {
			qPart = ast.NewPower(qPart, ast.NewNumberLiteral(new(big.Rat).SetInt(s)))
		}
		numerator = append(numerator, qPart)
	}
	for _, lf := range leaves {
		if _, _, isRadical := radicalLeafExponent(lf.expr, c.variable); isRadical {
			continue
		}
		pulled, ok := c.pull(lf.expr)
		if !ok {
			return nil, false
		}
		if lf.inverse {
			denominator = append(denominator, pulled)
		} else {
			numerator = append(numerator, pulled)
		}
	}
	var acc ast.Expr
	for _, f := range numerator {
		if acc == nil {
			acc = f
		} else {
			acc = ast.NewMul(acc, f)
		}
	}
	if acc == nil {
		acc = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	for _, f := range denominator {
		acc = ast.NewDiv(acc, f)
	}
	if negated {
		acc = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: acc}
	}
	return acc, true
}

// pushForwardMobiusVariable substitutes y -> y(x) into an answer in y. Form 1 reuses
// pushForwardRadicalVariable. For the pair, y itself is the displayed quotient of roots, y^m with
// n | m is (P/Q)^(m/n) (an integer power of the quotient), and any other y^m is the display to the
// power m.
func pushForwardMobiusVariable(e ast.Expr, y string, m *mobiusRadicalReparam) ast.Expr {
	if m.single != nil {
		return pushForwardRadicalVariable(e, y, m.single)
	}
	if e == nil {
		return nil
	}
	switch t := e.(type) {
	case *ast.Symbol:
		if t.Name == y {
			return cloneExprAST(m.display)
		}
		return t
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow {
			if base, ok := t.Left.(*ast.Symbol); ok && base.Name == y {
				if k, ok := evalNumericRationalConstant(t.Right); ok && k.IsInt() && k.Num().IsInt64() {
					return mobiusPairPower(m, k.Num().Int64())
				}
			}
		}
		return &ast.BinaryExpr{
			Op:    t.Op,
			Left:  pushForwardMobiusVariable(t.Left, y, m),
			Right: pushForwardMobiusVariable(t.Right, y, m),
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = pushForwardMobiusVariable(a, y, m)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: pushForwardMobiusVariable(t.Expr, y, m)}
	}
	return e
}

// mobiusPairPower renders y(x)^k for the pair form.
func mobiusPairPower(m *mobiusRadicalReparam, k int64) ast.Expr {
	if k%m.n == 0 {
		return rationalPowerExpr(cloneExprAST(m.quotient), big.NewRat(k/m.n, 1))
	}
	if k == 1 {
		return cloneExprAST(m.display)
	}
	return ast.NewPower(cloneExprAST(m.display), ast.NewNumberLiteral(big.NewRat(k, 1)))
}

// mobiusReason is the certificate text of an accepted Mobius pullback.
func mobiusReason(variable string, m *mobiusRadicalReparam, substitution, imageIntegrand, imageCertificate string) string {
	shape := fmt.Sprintf("the radicals of %s all lie in the root %s of the Mobius quotient %s", variable, formatExpr(m.display), formatExpr(m.quotient))
	exactness := ""
	if m.single == nil {
		shape = fmt.Sprintf("the radicals of %s are roots of the two affine radicands P = %s and Q = %s, and u = %s", variable, m.pKey, m.qKey, formatExpr(m.display))
		exactness = "; each product P^(i/n) Q^(j/n) with n | i+j equals u^i Q^((i+j)/n) exactly " +
			"(Corless-Jeffrey, The Unwinding Number, Thm 5(c) p.31: (z^v)^w = z^(vw) exp(2 pi i w K(v ln z)), factor 1 for an integer w), " +
			"and a product with n not dividing i+j is not in K(x, u), which declines"
	}
	return fmt.Sprintf("%s, u^%d = P/Q with det = %s, so x = (delta u^%d - beta)/(alpha - gamma u^%d) lies in K(u) and K(%s, u) is the rational function field K(u) "+
		"(genus 0: the radicand P/Q has exactly one simple zero and one simple pole, Stichtenoth, Algebraic Function Fields and Codes 2nd ed., Cor 3.7.4 p.123)%s; "+
		"the integrand was pulled back to the purely transcendental tower over K(u), where Bronstein's algorithm applies "+
		"(§5.2 p.134 requires every generator to be a monomial, p.135 excludes algebraic generators, Ch.6 p.181 states the Risch DE for k(t) with t a monomial over k), "+
		"and the image integral %s du was pushed forward by u = %s, which is exact wherever that root is analytic (chain rule). Substitution: %s. Image certificate: %s. Ferratica-unfbp",
		shape, m.n, formatExpr(m.det), m.n, m.n, variable, exactness, imageIntegrand, formatExpr(m.display), substitution, imageCertificate)
}

// mobiusImage is the pullback of an integrand to K(y): the substitution, the integrand rewritten in
// y (pulled, the integrand as a function of y) and the image pulled*dx/dy that is integrated.
type mobiusImage struct {
	m            *mobiusRadicalReparam
	xOfY, dxdy   ast.Expr
	pulled, full ast.Expr
}

// buildMobiusImage collects the radicals of parsed and pulls the integrand back. It reports false
// when the integrand is not one of the two shapes, when some product group is not in K(x, y), or when
// a radical survives in the image. The image keeps the integration variable's name, as the linear
// route does; the certificate text uses the letter u.
func buildMobiusImage(parsed ast.Expr, variable string) (*mobiusImage, bool) {
	m, ok := collectMobiusRadicals(parsed, variable)
	if !ok {
		return nil, false
	}
	y := variable
	xOfY, dxdy, qOfY := m.substitution(y)
	var pulled ast.Expr
	if m.single != nil {
		pulled = pullBackToRadicalVariable(parsed, variable, m.single, y, xOfY)
	} else {
		c := &mobiusPairPullback{m: m, variable: variable, xOfY: xOfY, qOfY: qOfY}
		if pulled, ok = c.pull(parsed); !ok {
			return nil, false
		}
	}
	full := ast.NewMul(pulled, dxdy)
	if containsRadicalOfVariable(full, y) {
		return nil, false // a radical survived the rewrite: not one of the two shapes after all
	}
	return &mobiusImage{m: m, xOfY: xOfY, dxdy: dxdy, pulled: pulled, full: full}, true
}

// integrateByMobiusRadicalReparametrization integrates a mixed-tower integrand whose radicals are
// roots of a Mobius quotient of linear radicands by pulling it back to the rational function field
// K(y), y^n = P/Q, and pushing the image antiderivative forward. It reports false whenever the gate
// does not apply, the image integration errors, or the image is non-elementary or carries an
// unverifiable shape, so the caller's normal path is untouched in each of those cases.
func integrateByMobiusRadicalReparametrization(parsed ast.Expr, expr, variable string, opts *IntegrateOptions, tracers []Tracer) (*IntegrationOutcome, bool) {
	img, ok := buildMobiusImage(parsed, variable)
	if !ok {
		return nil, false
	}
	m, y := img.m, variable
	img.full = normalizeImageRationalCofactor(img.full, y, opts.Params)
	imageText := strings.TrimSpace(formatExpr(img.full))
	if imageText == "" {
		return nil, false
	}
	sub, ok := integrateRadicalImage(imageText, y, opts, tracers)
	if !ok {
		return nil, false
	}
	inU := func(e ast.Expr) string { return formatExpr(substituteSymbolAST(e, y, ast.NewVariable("u"))) }
	substitution := fmt.Sprintf("u = %s, %s = %s, d%s = (%s) du", formatExpr(m.display), variable, inU(img.xOfY), variable, inU(img.dxdy))
	reason := mobiusReason(variable, m, substitution, inU(img.full), describeImageCertificate(sub))
	got, ok := acceptedRadicalImageAnswer(sub)
	if !ok {
		return nil, false
	}
	answer, perrs := parser.Parse(got)
	if len(perrs) > 0 || answer == nil {
		return nil, false // an unparsable image answer (a rendered root sum) is not pushed forward lexically here
	}
	back := simplifyOutputAST(pushForwardMobiusVariable(answer, y, m), variable)
	formatted := normalizeRedundantSymbolParens(strings.TrimSpace(formatExpr(back)))
	if formatted == "" || containsExposedInternalVar(formatted, variable) {
		return nil, false
	}
	return transcendentalPullbackOutcome(expr, variable, formatted, "genus-zero-mobius-radical-reparametrization", substitution, reason, sub), true
}

// integrateMobiusRadicalAfterCoreDecline is the entry point from integrateExprPipeline. Unlike the
// linear route it runs only once the exact core, its fallbacks and every post-failure route of the
// pipeline produced no antiderivative, never before them. Earlier routes already answer several
// integrands of these shapes, some in a simpler form (the core's log(1+sqrt((1+x)/x)), the Si/Ci
// routes for the sin and cos rows), and no hang made an earlier slot necessary: the core declines
// the Mobius rows in about a second. A core NON-ELEMENTARY verdict does not block the route: the
// Shi/Chi/Ei rows are non-elementary, and a special-function antiderivative is compatible with it.
//
// The gate also asks for a radical of the variable BELOW a transcendental generator
// (radicalUnderTranscendental), the case the pullback is for (header comment). A radical that only
// multiplies transcendental functions of the variable, as in the RUBI 5.1.4 / 7.1.4 rows
// (a+b*asinh(c*x))*sqrt(f-i*c*f*x)/sqrt(d+i*c*d*x), can sit at the top of the tower and is left
// alone: there the image asinh(c*x(y)) times a rational function ran past 120 s on three rows that
// main declines (Undecided) in 2 to 5 s.
func integrateMobiusRadicalAfterCoreDecline(expr, variable string, opts *IntegrateOptions, tracers []Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || strings.TrimSpace(expr) == "" || opts.integrationDeadlineExpired() {
		return nil, false
	}
	if opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false // only the outermost request: see mobiusOutermostRequestOnly
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	if !radicalUnderTranscendental(parsed, variable) {
		return nil, false
	}
	if _, linear := collectLinearRadicandRadicals(parsed, variable); linear {
		return nil, false // one linear radicand: the pre-core linear route owns it
	}
	return integrateByMobiusRadicalReparametrization(parsed, expr, variable, opts, tracers)
}

// integrateExprPipelineFuncName is the runtime name of integrateExprPipeline, resolved from the
// function itself so that a rename cannot silently disable the outermost-request test.
//
// mobiusOutermostRequestOnly: the pullback runs only in the OUTERMOST integrateExprPipeline call on
// this goroutine. Routes that decompose an integrand integrate the pieces as fresh requests
// (integrateInnerOutcome builds new options, so nestedWork is not set at the first level). Run in
// those requests, the pullback tried every piece of the partial-fraction split of 1/(1-a^2*x^2) in
// sin(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2): the row main answers with Si in 17 s ran past 120 s,
// and the ^2 row came back as a longer Ci/Si form over sqrt(4*a^2) after 100 s. The image of the
// pullback itself is an inner request too, and it has no radical left to pull back. A decline is
// "not handled", never a verdict.
var integrateExprPipelineFuncName string

func init() {
	integrateExprPipelineFuncName = runtime.FuncForPC(reflect.ValueOf(integrateExprPipeline).Pointer()).Name()
}

// radicalUnderTranscendental reports a radical of the variable inside the argument of a call other
// than sqrt/cbrt, or in the base or the exponent of a power whose exponent is not a numeric rational
// (F^(sqrt(1-a*x)/sqrt(1+a*x)) is exp(log(F)*sqrt(..)/sqrt(..)) in the tower).
func radicalUnderTranscendental(e ast.Expr, variable string) bool {
	switch t := e.(type) {
	case *ast.CallExpr:
		if t.Callee != nil {
			name := strings.ToLower(t.Callee.Name)
			if name != "sqrt" && name != "cbrt" {
				for _, a := range t.Args {
					if containsRadicalOfVariable(a, variable) {
						return true
					}
				}
			}
		}
		for _, a := range t.Args {
			if radicalUnderTranscendental(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow {
			if _, numeric := evalNumericRationalConstant(t.Right); !numeric &&
				(containsRadicalOfVariable(t.Left, variable) || containsRadicalOfVariable(t.Right, variable)) {
				return true
			}
		}
		return radicalUnderTranscendental(t.Left, variable) || radicalUnderTranscendental(t.Right, variable)
	case *ast.UnaryExpr:
		return radicalUnderTranscendental(t.Expr, variable)
	}
	return false
}

// normalizeImageRationalCofactor rewrites the image's top-level product so that all its factors
// rational in y (built from y, declared parameters and numbers by +, -, *, / and integer powers) are
// multiplied out and reduced to one fraction over Q(params)(y). The pulled-back cofactor of
// sinh(u)^3 for 1/(1-a^2*x^2) is -1/(a*u) once reduced, but unreduced it is a nest of
// (delta*u^n - beta)/(alpha - gamma*u^n) quotients, which the image engine handles far more slowly
// (csc(u)/u declines in 0 s reduced and in 6 s unreduced) and on which some special-function
// candidates do not match at all (exp(u^3)/u, (1/3)*Ei(u^3), reduced only). The two expressions
// are the same element of K(y), so the image integral is unchanged. Anything unusual (a constant
// the field builder renames, an extension, a failed rebuild) leaves the image as it was.
func normalizeImageRationalCofactor(image ast.Expr, y string, params []string) ast.Expr {
	leaves, negated := flattenProductChain(image)
	allowed := map[string]bool{y: true}
	for _, p := range params {
		allowed[p] = true
	}
	for _, reserved := range []string{"e", "E", "pi", "i", "I"} {
		delete(allowed, reserved) // renamed or aliased by the field builder
	}
	var rational, other []productLeaf
	for _, lf := range leaves {
		if isRationalExprIn(lf.expr, allowed) {
			rational = append(rational, lf)
		} else {
			other = append(other, lf)
		}
	}
	if len(rational) < 2 && !(len(rational) == 1 && rational[0].inverse) {
		return image // nothing to combine
	}
	var cofactor ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	for _, lf := range rational {
		if lf.inverse {
			cofactor = ast.NewDiv(cofactor, cloneExprAST(lf.expr))
		} else {
			cofactor = ast.NewMul(cofactor, cloneExprAST(lf.expr))
		}
	}
	var builderParams []string
	for name := range allowed {
		if name != y {
			builderParams = append(builderParams, name)
		}
	}
	sort.Strings(builderParams)
	fb := NewFieldBuilderWithParams(y, builderParams)
	rf, err := fb.BuildNormalized(cofactor)
	if err != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 || rf.IsZero() {
		return image
	}
	reduced, ok := rationalFuncToAST(rf)
	if !ok || reduced == nil {
		return image
	}
	acc := reduced
	for _, lf := range other {
		if lf.inverse {
			acc = ast.NewDiv(acc, lf.expr)
		} else {
			acc = ast.NewMul(lf.expr, acc)
		}
	}
	if negated {
		acc = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: acc}
	}
	return acc
}

// isRationalExprIn reports an expression built only from numbers, the allowed symbols, +, -, *, /,
// unary signs and integer powers.
func isRationalExprIn(e ast.Expr, allowed map[string]bool) bool {
	switch t := e.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return allowed[t.Name]
	case *ast.UnaryExpr:
		return isRationalExprIn(t.Expr, allowed)
	case *ast.BinaryExpr:
		switch t.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return isRationalExprIn(t.Left, allowed) && isRationalExprIn(t.Right, allowed)
		case ast.BinaryPow:
			k, ok := evalNumericRationalConstant(t.Right)
			return ok && k != nil && k.IsInt() && isRationalExprIn(t.Left, allowed)
		}
	}
	return false
}
