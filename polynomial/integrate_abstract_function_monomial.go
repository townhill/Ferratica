package polynomial

// Derivative-divides through a power product with symbolic exponents (RUBI 8.10, bead
// Ferratica-at9jm.4):
//
//	f^(m-1)*g^(n-1)*(m*g*f' + n*f*g')/(1 - f^(2m)*g^(2n))        = D(atanh(f^m*g^n)),
//	f^(m-1)*g^(n-1)*(-m*g*f' + n*f*g')/(f^(2m) - g^(2n))         = D(atanh(g^n/f^m)),
//	f^(m-1)*g^(-1-n)*(-m*g*f' - n*f*g')/(f^(2m) - 1/g^(2n))      = D(atanh(1/(f^m*g^n))).
//
// One step of the total-derivative reduction (integrate_abstract_function.go) needs P with dP/dL = c, the other
// atoms M_j held fixed. When c = h(s)*ds/dL for a monomial s = L^p * prod_j M_j^(q_j), P = H(s) with H' = h: the
// chain rule (NIST 1.4.10), and for the rows above h(s) = 1/(1 - s^2), whose primitive is atanh(s) (NIST
// 4.38.11, d/dz arctanh z = 1/(1 - z^2)), or 1/(a + b*s^2) with an arctangent (NIST 4.24.9). The exponents p and
// q_j are linear forms in the parameters (integrate_abstract_function_order.go), read from the power products of
// c itself, so no table of exponents is involved. (In the NIST handbook markdown, CAS New Math Sources/Advanced
// special-function universe/NIST/NIST handbook of mathematical functions.md: 1.4.10 at line 965, 4.38.11 in
// §4.38(ii) at line 13017, 4.24.9 in §4.24(ii) at line 12244, 4.2.26-4.2.28 at line 10550, 4.7.10 at line 10843,
// 4.8.14 at line 10951.)
//
// Every power is the principal one, z^a = exp(a*ln z) (NIST 4.2.26, 4.2.28), for which
//
//	z^a * z^b = z^(a+b)  (NIST 4.8.14),   (z^a)^k = z^(a*k) for an integer k,   d/dz z^a = a*z^(a-1)  (NIST 4.7.10)
//
// hold everywhere, with no unwinding factor. Those are the only identities the rewriting uses: a product is
// flattened through integer exponents only, and a non-integer power of a product, (z1*z2)^w, is kept whole, since
// it equals z1^w*z2^w only up to exp(2*pi*i*w*K) (Corless-Jeffrey Thm 1-5, pp.30-31). A candidate s is accepted
// for the step when c/(ds/dL), rewritten in S = s, keeps no L and no M_j; its primitive is then H(s), and only
// the check of the assembled answer (integrate_abstract_function_check.go) decides. Every candidate comes from c
// (afMonomialCandidates, at most afMaxMonomialCandidates), and the rewriting is a walk of c: the step is bounded.

import (
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

const (
	// afMaxMonomialCandidates bounds the monomials tried for one step.
	afMaxMonomialCandidates = 24
	// afMaxFlattenPower bounds an integer exponent the flattening multiplies through.
	afMaxFlattenPower = 64
)

// afPowerFactor is base^exp in a flattened product, for a base that is not an atom.
type afPowerFactor struct {
	base ast.Expr
	exp  afLinear
}

// afPowerProduct is coeff * prod_a a^atoms[a] * prod factors: a product flattened through its integer powers.
type afPowerProduct struct {
	coeff   *big.Rat
	atoms   map[string]afLinear
	factors []afPowerFactor
	index   map[string]int // factor by its base's text
}

func newAfPowerProduct() *afPowerProduct {
	return &afPowerProduct{coeff: big.NewRat(1, 1), atoms: map[string]afLinear{}, index: map[string]int{}}
}

func (pp *afPowerProduct) addAtom(name string, exp afLinear) {
	pp.atoms[name] = pp.atoms[name].add(exp)
	if pp.atoms[name].isZero() {
		delete(pp.atoms, name)
	}
}

func (pp *afPowerProduct) addFactor(base ast.Expr, exp afLinear) {
	key := sfbpKey(base)
	if i, ok := pp.index[key]; ok {
		pp.factors[i].exp = pp.factors[i].exp.add(exp)
		return
	}
	pp.index[key] = len(pp.factors)
	pp.factors = append(pp.factors, afPowerFactor{base: base, exp: exp})
}

// afMonomialContext is one step's view: which symbols are atoms, and which may appear in an exponent.
type afMonomialContext struct {
	isAtom   func(string) bool
	variable string
}

func (ctx afMonomialContext) exponent(e ast.Expr) (afLinear, bool) {
	return afLinearOf(e, func(name string) bool { return name == ctx.variable || ctx.isAtom(name) })
}

// flatten multiplies e^mult into pp. ok=false on a zero raised to a negative power.
func (ctx afMonomialContext) flatten(e ast.Expr, mult *big.Rat, pp *afPowerProduct) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return false
		}
		if n.Value.Sign() == 0 {
			if mult.Sign() < 0 {
				return false
			}
			pp.coeff = new(big.Rat)
			return true
		}
		if new(big.Rat).Abs(mult).Cmp(big.NewRat(afMaxFlattenPower, 1)) > 0 {
			pp.addFactor(n, afLinearConstant(mult)) // nested powers multiply: (2^64)^64 is not expanded
			return true
		}
		power := afRatIntPower(n.Value, mult)
		pp.coeff = new(big.Rat).Mul(pp.coeff, power)
		return true
	case *ast.Symbol:
		if ctx.isAtom(n.Name) {
			pp.addAtom(n.Name, afLinearConstant(mult))
		} else {
			pp.addFactor(n, afLinearConstant(mult))
		}
		return true
	case *ast.UnaryExpr:
		switch n.Op {
		case ast.UnaryPlus:
			return ctx.flatten(n.Expr, mult, pp)
		case ast.UnaryMinus:
			pp.coeff = new(big.Rat).Mul(pp.coeff, afRatIntPower(big.NewRat(-1, 1), mult))
			return ctx.flatten(n.Expr, mult, pp)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return ctx.flatten(n.Left, mult, pp) && ctx.flatten(n.Right, mult, pp)
		case ast.BinaryDiv:
			return ctx.flatten(n.Left, mult, pp) && ctx.flatten(n.Right, new(big.Rat).Neg(mult), pp)
		case ast.BinaryPow:
			if k, ok := evalNumericRationalConstant(n.Right); ok && k.IsInt() && k.Num().IsInt64() &&
				k.Num().Int64() <= afMaxFlattenPower && k.Num().Int64() >= -afMaxFlattenPower {
				return ctx.flatten(n.Left, new(big.Rat).Mul(mult, k), pp)
			}
			if exp, ok := ctx.exponent(n.Right); ok {
				switch base := n.Left.(type) {
				case *ast.Symbol:
					if ctx.isAtom(base.Name) {
						pp.addAtom(base.Name, exp.scale(mult))
						return true
					}
					pp.addFactor(base, exp.scale(mult))
					return true
				case *ast.CallExpr, *ast.NumberLiteral:
					pp.addFactor(base, exp.scale(mult))
					return true
				case *ast.BinaryExpr:
					if base.Op == ast.BinaryAdd || base.Op == ast.BinarySub {
						pp.addFactor(base, exp.scale(mult))
						return true
					}
				}
			}
			// A non-integer power of a product, or a power whose exponent holds the variable or an atom, stays whole.
		}
	}
	pp.addFactor(e, afLinearConstant(mult))
	return true
}

// afRatIntPower is r^k for an integer k (mult is always an integer: only integer powers are multiplied through).
func afRatIntPower(r, k *big.Rat) *big.Rat {
	out := big.NewRat(1, 1)
	if !k.IsInt() {
		return out
	}
	n := new(big.Int).Abs(k.Num())
	num := new(big.Int).Exp(r.Num(), n, nil)
	den := new(big.Int).Exp(r.Denom(), n, nil)
	out.SetFrac(num, den)
	if k.Sign() < 0 {
		out.Inv(out)
	}
	return out
}

func afSumTerms(e ast.Expr) []ast.Expr {
	if n, ok := e.(*ast.BinaryExpr); ok {
		switch n.Op {
		case ast.BinaryAdd:
			return append(afSumTerms(n.Left), afSumTerms(n.Right)...)
		case ast.BinarySub:
			return append(afSumTerms(n.Left), afSumTerms(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: n.Right})...)
		}
	}
	return []ast.Expr{e}
}

// afMonomialCandidates reads the exponent vectors s = prod a^v[a] worth trying for dL from the power products of
// c: each product's vector over k = 1, 2, 3 (u^2 in 1/(1-u^2)), the top product's with one more L (c = h*ds/dL
// with a constant h), and the difference of two terms of a sum (f^(2m) - g^(2n) = f^(2m)*(1 - (g^n/f^m)^2)), each
// sign, over k = 1, 2. A vector must hold L, and s = L^p with a numeric p alone is left to the plain integral.
func (ctx afMonomialContext) afMonomialCandidates(c ast.Expr, l string) []map[string]afLinear {
	var out []map[string]afLinear
	seen := map[string]bool{}
	add := func(v map[string]afLinear, k int64) {
		if len(out) >= afMaxMonomialCandidates {
			return
		}
		scaled := map[string]afLinear{}
		for name, e := range v {
			if s := e.scale(big.NewRat(1, k)); !s.isZero() {
				scaled[name] = s
			}
		}
		// s = L^p with a numeric p is a change of variable in L alone, which the plain integral needs no help with:
		// through s = sqrt(L) it would answer log(a + b*f) as log(sqrt(f)^2 + a/b).
		p, ok := scaled[l]
		if !ok || (len(scaled) == 1 && p.isConstant()) {
			return
		}
		key := afMonomialKey(scaled)
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, scaled)
	}
	var walk func(e ast.Expr, top bool)
	walk = func(e ast.Expr, top bool) {
		if len(out) >= afMaxMonomialCandidates {
			return
		}
		terms := afSumTerms(e)
		var vectors []map[string]afLinear
		var products []*afPowerProduct
		for _, term := range terms {
			pp := newAfPowerProduct()
			if !ctx.flatten(term, big.NewRat(1, 1), pp) {
				continue
			}
			products = append(products, pp)
			vectors = append(vectors, pp.atoms)
			for k := int64(1); k <= 3; k++ {
				add(pp.atoms, k)
			}
			if top && len(terms) == 1 {
				shifted := map[string]afLinear{}
				for name, e := range pp.atoms {
					shifted[name] = e
				}
				shifted[l] = shifted[l].add(afLinearInt(1))
				add(shifted, 1)
			}
		}
		for i := range vectors {
			for j := i + 1; j < len(vectors); j++ {
				diff := map[string]afLinear{}
				for name, e := range vectors[i] {
					diff[name] = e
				}
				for name, e := range vectors[j] {
					diff[name] = diff[name].sub(e)
				}
				neg := map[string]afLinear{}
				for name, e := range diff {
					neg[name] = e.scale(big.NewRat(-1, 1))
				}
				for k := int64(1); k <= 2; k++ {
					add(diff, k)
					add(neg, k)
				}
			}
		}
		for _, pp := range products {
			for _, f := range pp.factors {
				afWalkChildren(f.base, func(child ast.Expr) { walk(child, false) })
			}
		}
	}
	walk(c, true)
	return out
}

// afWalkChildren visits the sub-expressions in which a power product of atoms can sit: a sum itself, the arguments of
// a call, the two sides of a power kept whole.
func afWalkChildren(e ast.Expr, visit func(ast.Expr)) {
	switch n := e.(type) {
	case *ast.CallExpr:
		for _, arg := range n.Args {
			visit(arg)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			visit(n)
		default:
			visit(n.Left)
			visit(n.Right)
		}
	case *ast.UnaryExpr:
		visit(n.Expr)
	}
}

func afMonomialKey(v map[string]afLinear) string {
	names := make([]string, 0, len(v))
	for name := range v {
		names = append(names, name)
	}
	sort.Strings(names)
	parts := make([]string, len(names))
	for i, name := range names {
		parts[i] = name + "^" + v[name].text()
	}
	return strings.Join(parts, "*")
}

// afMonomialAST is prod a^v[a], in the order of the names.
func afMonomialAST(v map[string]afLinear) ast.Expr {
	names := make([]string, 0, len(v))
	for name := range v {
		names = append(names, name)
	}
	sort.Strings(names)
	var out ast.Expr
	for _, name := range names {
		factor := afPowerAST(ast.NewVar(name), v[name])
		if out == nil {
			out = factor
		} else {
			out = ast.NewMul(out, factor)
		}
	}
	if out == nil {
		return sfbpOne()
	}
	return out
}

func afPowerAST(base ast.Expr, exp afLinear) ast.Expr {
	if exp.equal(afLinearInt(1)) {
		return base
	}
	return ast.NewPower(base, exp.ast())
}

// rewriteInMonomial writes e in S = s for s = prod a^v[a], with L = l; ok=false when an L cannot be expressed.
// A product's L^a is S^r with a = r*v[l] for a rational r, and the other atoms keep a - r*v[a].
func (ctx afMonomialContext) rewriteInMonomial(e ast.Expr, l string, v map[string]afLinear, s string) (ast.Expr, bool) {
	if n, ok := e.(*ast.BinaryExpr); ok && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
		left, ok1 := ctx.rewriteInMonomial(n.Left, l, v, s)
		right, ok2 := ctx.rewriteInMonomial(n.Right, l, v, s)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	}
	pp := newAfPowerProduct()
	if !ctx.flatten(e, big.NewRat(1, 1), pp) {
		return nil, false
	}
	return ctx.rewriteProduct(pp, l, v, s)
}

func (ctx afMonomialContext) rewriteProduct(pp *afPowerProduct, l string, v map[string]afLinear, s string) (ast.Expr, bool) {
	ctx.extractSumContents(pp)
	r := new(big.Rat)
	if a, ok := pp.atoms[l]; ok {
		ratio, okR := a.ratioTo(v[l])
		if !okR {
			return nil, false
		}
		r = ratio
	}
	exps := map[string]afLinear{}
	for name, e := range pp.atoms {
		exps[name] = e
	}
	for name, e := range v {
		exps[name] = exps[name].sub(e.scale(r))
	}
	var out ast.Expr = ast.NewNumberLiteral(pp.coeff)
	mul := func(f ast.Expr) { out = ast.NewMul(out, f) }
	for _, f := range pp.factors {
		if f.exp.isZero() {
			continue
		}
		base, ok := ctx.rewriteChildren(f.base, l, v, s)
		if !ok {
			return nil, false
		}
		mul(afPowerAST(base, f.exp))
	}
	if r.Sign() != 0 {
		mul(afPowerAST(ast.NewVar(s), afLinearConstant(r)))
	}
	names := make([]string, 0, len(exps))
	for name := range exps {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		if !exps[name].isZero() {
			mul(afPowerAST(ast.NewVar(name), exps[name]))
		}
	}
	return out, true
}

// extractSumContents moves the atoms of a sum's first term out of every sum raised to an integer power:
// (f*T - f)^k = f^k * (T - 1)^k. The normal form may leave such a common factor inside a denominator, where the
// L it holds is not a power of s on its own (f^m/(f*(f^(2m)*g^(2n)) - f)) although the quotient is. Only an
// integer power is split, since (z1*z2)^w = z1^w*z2^w fails for other w (Corless-Jeffrey Thm 1-5).
func (ctx afMonomialContext) extractSumContents(pp *afPowerProduct) {
	for i, f := range pp.factors {
		sum, isSum := f.base.(*ast.BinaryExpr)
		if !isSum || (sum.Op != ast.BinaryAdd && sum.Op != ast.BinarySub) || !f.exp.isConstant() || !f.exp.constantPart().IsInt() {
			continue
		}
		terms := afSumTerms(sum)
		first := newAfPowerProduct()
		if !ctx.flatten(terms[0], big.NewRat(1, 1), first) || len(first.atoms) == 0 {
			continue
		}
		inverse := map[string]afLinear{}
		for name, e := range first.atoms {
			inverse[name] = e.scale(big.NewRat(-1, 1))
			pp.addAtom(name, e.scale(f.exp.constantPart()))
		}
		quotient := afMonomialAST(inverse)
		var rebuilt ast.Expr
		for _, term := range terms {
			scaled := ast.NewMul(term, quotient)
			if rebuilt == nil {
				rebuilt = scaled
			} else {
				rebuilt = ast.NewAdd(rebuilt, scaled)
			}
		}
		pp.factors[i] = afPowerFactor{base: rebuilt, exp: f.exp}
	}
}

// rewriteChildren rewrites the sub-expressions of a factor kept whole.
func (ctx afMonomialContext) rewriteChildren(e ast.Expr, l string, v map[string]afLinear, s string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			rewritten, ok := ctx.rewriteInMonomial(arg, l, v, s)
			if !ok {
				return nil, false
			}
			args[i] = rewritten
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			return ctx.rewriteInMonomial(n, l, v, s)
		}
		left, ok1 := ctx.rewriteInMonomial(n.Left, l, v, s)
		right, ok2 := ctx.rewriteInMonomial(n.Right, l, v, s)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	case *ast.UnaryExpr:
		inner, ok := ctx.rewriteInMonomial(n.Expr, l, v, s)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	}
	return e, true
}

// afMonomialReading is h for one candidate s, and how plain it is: 0 when h is a rational function of S free of
// every atom, 1 when it is free of every atom, 2 when the atoms left in it (constants of this step) occur to
// integer powers only.
type afMonomialReading struct {
	v     map[string]afLinear
	h     ast.Expr
	class int
}

// primitiveThroughPowerProduct integrates c dL as H(s) for a monomial s with exponents read from c (see the file
// comment). It returns the primitive's text and its total derivative h(s)*D(s), as primitiveIn does.
//
// Of the candidates, the plainest h is integrated first: s = (g^n/f^m)^2 is also a monomial of
// 1/(f^(2m) - g^(2n)), with h(S) = S^(-1/2)/(2*(1-S)), whose primitive atanh(sqrt(S)) holds sqrt((g^n/f^m)^2),
// which is g^n/f^m only on part of the plane. A reading that keeps a symbolic power of an atom outside s, such as
// g^n/(g^(2n) - S^2) for s = f^m, is not used: the step's primitive would carry that power as a constant.
func (s *afEngine) primitiveThroughPowerProduct(c ast.Expr, l string) (string, ast.Expr, bool) {
	ctx := afMonomialContext{isAtom: s.isAtom, variable: s.sfbp.variable}
	scaled := "Zam" + strconv.Itoa(s.next+1)
	var readings []afMonomialReading
	for _, v := range ctx.afMonomialCandidates(c, l) {
		p := v[l]
		// ds/dL = p * L^(p-1) * prod_j M_j^(q_j) (NIST 4.7.10), divided out of c in the same flattened product.
		inverse := map[string]afLinear{}
		for name, e := range v {
			inverse[name] = e.scale(big.NewRat(-1, 1))
		}
		inverse[l] = inverse[l].add(afLinearInt(1))
		jacobian := ast.Expr(afMonomialAST(inverse))
		if p.isConstant() {
			jacobian = ast.NewDiv(jacobian, ast.NewNumberLiteral(p.constantPart()))
		} else {
			jacobian = ast.NewDiv(jacobian, p.ast())
		}
		rewritten, ok := ctx.rewriteInMonomial(ast.NewMul(cloneExprAST(c), jacobian), l, v, scaled)
		if !ok {
			continue
		}
		h := s.sfbp.tidyVariableFree(rewritten)
		if afMentionsAny(h, v) {
			continue
		}
		reading := afMonomialReading{v: v, h: h}
		switch {
		case len(s.symbols(h)) == 0 && afIntegerPowersOnly(h, func(name string) bool { return name == scaled }):
			reading.class = 0
		case len(s.symbols(h)) == 0:
			reading.class = 1
		case afIntegerPowersOnly(h, func(name string) bool { return name == scaled || ctx.isAtom(name) }):
			reading.class = 2
		default:
			continue
		}
		readings = append(readings, reading)
	}
	sort.SliceStable(readings, func(i, j int) bool { return readings[i].class < readings[j].class })
	for _, reading := range readings {
		answer, okA := postFailureFormula(integrateInnerOutcome(sfbpKey(reading.h), scaled, s.sfbp.params))
		if !okA {
			continue
		}
		monomial := afMonomialAST(reading.v)
		dMonomial, okD := s.totalDerivative(monomial)
		if !okD {
			continue
		}
		d := ast.NewMul(substituteSymbolAST(cloneExprAST(reading.h), scaled, monomial), dMonomial)
		text := afReplaceWord(answer, scaled, "("+sfbpKey(monomial)+")")
		return text, d, true
	}
	return "", nil, false
}

// afCanonicalAtomPowers writes every power A^(c_0 + sum_i c_i*p_i) of an atom A with integer c_i as
// A^c_0 * prod_i (A^p_i)^c_i. The normal form (itsTidy) reads A^p_i as an indeterminate of its own and A^(m-1),
// A^(2*m), A^m as three unrelated ones; written over the generators A^p_i they are A^(-1)*A^m, (A^m)^2 and A^m,
// and the rational-function normal form cancels them. Both identities hold for the principal power everywhere
// (NIST 4.8.14 and its integer iterate). A rational non-integer c_i is left as it is.
func afCanonicalAtomPowers(e ast.Expr, ctx afMonomialContext) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: afCanonicalAtomPowers(n.Expr, ctx)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = afCanonicalAtomPowers(arg, ctx)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if base, ok := n.Left.(*ast.Symbol); ok && ctx.isAtom(base.Name) {
				if _, numeric := evalNumericRationalConstant(n.Right); !numeric {
					if exp, okE := ctx.exponent(n.Right); okE {
						if rewritten, okR := afPowerOverGenerators(base, exp); okR {
							return rewritten
						}
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: afCanonicalAtomPowers(n.Left, ctx), Right: afCanonicalAtomPowers(n.Right, ctx)}
	}
	return e
}

func afPowerOverGenerators(base *ast.Symbol, exp afLinear) (ast.Expr, bool) {
	if !exp.constantPart().IsInt() {
		return nil, false
	}
	var out ast.Expr
	mul := func(f ast.Expr) {
		if out == nil {
			out = f
		} else {
			out = ast.NewMul(out, f)
		}
	}
	for _, name := range exp.names() {
		c := exp.coeffs[name]
		if !c.IsInt() {
			return nil, false
		}
		generator := ast.NewPower(ast.NewVar(base.Name), ast.NewVar(name))
		mul(afPowerAST(generator, afLinearConstant(c)))
	}
	if c0 := exp.constantPart(); c0.Sign() != 0 {
		mul(afPowerAST(ast.NewVar(base.Name), afLinearConstant(c0)))
	}
	return out, out != nil
}

// afHasSymbolicAtomPower reports a power of an expression in the atoms whose exponent is not a number: f^(m-1).
func afHasSymbolicAtomPower(e ast.Expr, isAtom func(string) bool) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return afHasSymbolicAtomPower(n.Expr, isAtom)
	case *ast.CallExpr:
		for _, arg := range n.Args {
			if afHasSymbolicAtomPower(arg, isAtom) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if _, numeric := evalNumericRationalConstant(n.Right); !numeric {
				for _, name := range collectFreeParams(n.Left, "\x00") {
					if isAtom(name) {
						return true
					}
				}
			}
		}
		return afHasSymbolicAtomPower(n.Left, isAtom) || afHasSymbolicAtomPower(n.Right, isAtom)
	}
	return false
}

func afMentionsAny(e ast.Expr, v map[string]afLinear) bool {
	for name := range v {
		if containsVariable(e, name) {
			return true
		}
	}
	return false
}

// afIntegerPowersOnly reports that the symbols picked by watched occur in e only to integer powers: never under
// a non-integer exponent, in an exponent, or in a call's argument.
func afIntegerPowersOnly(e ast.Expr, watched func(string) bool) bool {
	mentions := func(sub ast.Expr) bool {
		for _, name := range collectFreeParams(sub, "\x00") {
			if watched(name) {
				return true
			}
		}
		return false
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return afIntegerPowersOnly(n.Expr, watched)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if _, ok := afIntegerExponent(n.Right); ok {
				return afIntegerPowersOnly(n.Left, watched)
			}
			return !mentions(n)
		}
		return afIntegerPowersOnly(n.Left, watched) && afIntegerPowersOnly(n.Right, watched)
	case *ast.CallExpr:
		return !mentions(n)
	}
	return true
}

// afReplaceWord replaces the identifier word in text, at identifier boundaries only.
func afReplaceWord(text, word, with string) string {
	var b strings.Builder
	for i := 0; i < len(text); {
		if strings.HasPrefix(text[i:], word) && (i == 0 || !isIdentifierByte(text[i-1])) &&
			(i+len(word) == len(text) || !isIdentifierByte(text[i+len(word)])) {
			b.WriteString(with)
			i += len(word)
			continue
		}
		b.WriteByte(text[i])
		i++
	}
	return b.String()
}
