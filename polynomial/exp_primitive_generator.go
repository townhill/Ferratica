package polynomial

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

// Exponential tower normalisation: rewrite every family of dependent exponentials over ONE
// common generator before the tower is built.
//
// SOURCES.
//   - Bronstein Ch. 5, printed p.130 (Bronstein/Images/Chapter 5/page_146.png), Theorem 5.1.2:
//     t = exp(b) is a monomial over k when Db is not the logarithmic derivative of a k-radical.
//   - Bronstein Ch. 9, printed pp.283-285 (Bronstein/Images/Chapter 9/page_299.png..page_301.png),
//     Theorem 9.3.1 (Risch) and Corollary 9.3.1(ii), eq. (9.9): over an elementary extension K of
//     C(x), Db is the logarithmic derivative of a K-radical iff Db = sum r_i Dt_i + sum r_i Dt_i/t_i
//     with r_i in Q. The algorithm on p.285 draws the consequence used here: then t^e = c*u for a
//     nonzero integer e, a CONSTANT c and u in K*, so t is algebraic over K and must NOT be adjoined
//     as a new monomial.
//
// For two exponentials of elements of C(x) with no logarithms in between this specialises to: exp(A)
// and exp(B) are dependent iff A' = r*B' for some r in Q, and then A = r*B + d with d a constant. A
// family exp(A_1), ..., exp(A_m) with A_i' = r_i*delta (r_i in Q) therefore has exactly ONE
// monomial, exp(eta) with eta' = g*delta and g the rational gcd of the |r_i|, and every member is
//
//	exp(A_i) = exp(d_i) * exp(eta)^(n_i),   n_i = r_i/g in Z,   d_i = A_i - n_i*eta in C.
//
// exp(d_i) is an element of the constant field (the builder represents exp of a constant as a
// constant symbol, see FieldBuilder.expOfConstantFactor). The identity exp(a+b) = exp(a)*exp(b)
// holds for every complex a, b, so the rewrite is exact on every branch.
//
// THE GAP THIS CLOSES (Ferratica-wsbcb, review finding S2). The builder can reuse an
// existing generator when the new exponent is an INTEGER multiple of an existing one plus a
// constant (tryRewriteExpIntegerMultipleExistingOperand, reuseDependentExp), but not when the
// ratio is a proper fraction: in exp(2*x+1)+exp(x) the generator exp(2x+1) is adjoined first,
// exp(x) = exp(-1/2)*exp(2x+1)^(1/2) is algebraic over it, and ConstructElementaryExtension could
// only reject it. The earlier version of this pass handled only exp(c*x) with NO constant term.
// Rewriting before the tower is built means only the common generator is ever adjoined.
//
// SCOPE. Only exponents that are rational functions of the base variable and of nested
// exponentials, over the constant field (numbers, declared or free parameters, numeric radicals,
// e, pi), are grouped. Exponents involving logarithms, tangents or algebraic functions of x are
// left to the builder's own structure-theorem
// rewrite (tryRewriteExpWithStructure); a fractional dependency among those still reaches
// ConstructElementaryExtension, which reports it as a typed *DependentExtensionError decline.
//
// This runs BEFORE Build, not after: the rejection happens during construction, so a normalisation
// applied afterwards (as normalizeExpTanTower is) cannot reach it.

// expGeneratorMember is one distinct exponent A_i of a dependent family.
type expGeneratorMember struct {
	key   string
	arg   ast.Expr
	rf    *RationalFunc
	deriv *RationalFunc
	ratio *big.Rat // A_i' / delta, where delta is the derivative of the family's first member
	order int      // position in build order (collectExpArguments)
}

// expGeneratorRewrite says how exp(A_i) is rewritten: exp(constant) * Π exp(eta_j)^(n_j). A
// one-dimensional family has a single power; a dependency spanning several families has one per
// generator of its lattice (mergeDependentExpFamilies).
type expGeneratorRewrite struct {
	powers   []expGeneratorPower
	constant ast.Expr // nil when d_i = 0
}

// expGeneratorPower is one factor exp(eta)^n of a rewrite.
type expGeneratorPower struct {
	eta ast.Expr
	n   *big.Rat
}

// rewriteExpToPrimitiveGenerator rewrites every dependent family of exponentials in expr over a
// common generator, as described above. It returns expr unchanged when no family has two members
// with DIFFERENT rational ratios (members that differ only by an additive constant, such as
// exp(x+1) and exp(x), are already reused soundly by reuseDependentExp in either build order).
func (fb *FieldBuilder) rewriteExpToPrimitiveGenerator(expr ast.Expr) ast.Expr {
	if fb == nil || expr == nil || fb.baseVar == "" {
		return expr
	}
	baseVar := fb.baseVar

	var args []ast.Expr
	seen := map[string]bool{}
	collectExpArguments(expr, func(arg ast.Expr) {
		if !exprDependsOnVariable(arg, baseVar) || !expArgumentIsRationalInVar(arg, baseVar) {
			return
		}
		key := formatExprKey(arg)
		if seen[key] {
			return
		}
		seen[key] = true
		args = append(args, arg)
	})
	if len(args) < 2 {
		return expr
	}

	// A scratch builder over the same constants: it only evaluates the exponents as elements of
	// C(x) so that A_i' / A_j' can be computed exactly. Nothing built here reaches fb.
	params := make([]string, 0, len(fb.Parameters))
	for p := range fb.Parameters {
		params = append(params, p)
	}
	sort.Strings(params)
	scratch := NewFieldBuilderWithParams(baseVar, params)
	D := scratch.Field.DerivOp

	var families [][]*expGeneratorMember
	for order, arg := range args {
		rf, err := scratch.Build(arg)
		if err != nil || rf == nil {
			continue
		}
		rf = rf.Simplify()
		if rationalFuncDependsOnNonExpFunction(rf, scratch.Field) {
			continue
		}
		deriv := D.DerivRationalFunc(rf)
		if deriv == nil {
			continue
		}
		deriv = deriv.Simplify()
		if IsZeroInField(deriv, scratch.Field) {
			continue
		}
		m := &expGeneratorMember{key: formatExprKey(arg), arg: arg, rf: rf, deriv: deriv, order: order}
		placed := false
		for i, fam := range families {
			r, ok := rationalRatioInField(deriv, fam[0].deriv)
			if !ok {
				continue
			}
			m.ratio = r
			families[i] = append(fam, m)
			placed = true
			break
		}
		if !placed {
			m.ratio = big.NewRat(1, 1)
			families = append(families, []*expGeneratorMember{m})
		}
	}

	rewrites, families := fb.mergeDependentExpFamilies(families, scratch)
	for _, fam := range families {
		for key, rw := range fb.familyGeneratorRewrites(fam, scratch) {
			rewrites[key] = rw
		}
	}
	if len(rewrites) == 0 {
		return expr
	}
	recordTowerExpFamilies(fb.Field, rewrites, args)
	return substituteExpOverGenerators(expr, rewrites)
}

// familyGeneratorRewrites returns the rewrite of every member of one dependent family, or nil
// when the family needs none (fewer than two distinct ratios) or any step cannot be certified.
func (fb *FieldBuilder) familyGeneratorRewrites(fam []*expGeneratorMember, scratch *FieldBuilder) map[string]expGeneratorRewrite {
	if len(fam) < 2 {
		return nil
	}
	distinct := map[string]bool{}
	var g *big.Rat
	for _, m := range fam {
		distinct[m.ratio.RatString()] = true
		a := new(big.Rat).Abs(m.ratio)
		if g == nil {
			g = a
		} else {
			g = ratGCD(g, a)
		}
	}
	if len(distinct) < 2 || g == nil || g.Sign() == 0 {
		return nil
	}
	// When every exponent is an integer multiple (plus a constant) of the FIRST one built, the
	// builder already presents the family over that first generator: it is adjoined first
	// (collectExpArguments visits in build order), and tryRewriteExpIntegerMultipleExistingOperand
	// rewrites each later member as t^n * exp(d). Leave such families alone so their established
	// presentation and cost are unchanged -- regrouping (d+e^(h+i*x)*e)/(a+e^(h+i*x)*b+
	// e^(2*h+2*i*x)*c) gave the identical answer 40% slower (3.9 s -> 5.5 s). Families of pure
	// c*x exponents keep the rewrite this pass always applied to them.
	if !expFamilyIsPureLinear(fam, scratch.baseVar) && expFamilyIntegerOverFirst(fam) {
		return nil
	}

	eta, etaRF, etaRatio, ok := chooseExpFamilyGenerator(fam, g, scratch.baseVar)
	if !ok {
		return nil
	}

	out := make(map[string]expGeneratorRewrite, len(fam))
	for _, m := range fam {
		n := new(big.Rat).Quo(m.ratio, etaRatio)
		if !n.IsInt() || n.Sign() == 0 {
			return nil
		}
		// d_i = A_i - n_i*eta must be a constant (Thm 9.3.1); certify it exactly rather than
		// trusting the ratio computation.
		d := m.rf.Sub(etaRF.Mul(NewRationalConst(n))).Simplify()
		if !IsConstantInField(d, scratch.Field) {
			return nil
		}
		rw := expGeneratorRewrite{powers: []expGeneratorPower{{eta: eta, n: n}}}
		if !IsZeroInField(d, scratch.Field) {
			if dq, isRat := rationalFuncAsRat(d); isRat {
				rw.constant = ast.NewNumberLiteral(dq)
			} else {
				rw.constant = ast.NewSub(m.arg, ast.NewMul(ast.NewNumberLiteral(n), eta))
			}
		}
		out[m.key] = rw
	}
	return out
}

// expFamilyIntegerOverFirst reports whether every member's ratio is an integer multiple of the
// first member's.
func expFamilyIntegerOverFirst(fam []*expGeneratorMember) bool {
	for _, m := range fam[1:] {
		if !new(big.Rat).Quo(m.ratio, fam[0].ratio).IsInt() {
			return false
		}
	}
	return true
}

// expFamilyIsPureLinear reports whether every exponent is c*baseVar with c rational.
func expFamilyIsPureLinear(fam []*expGeneratorMember, baseVar string) bool {
	for _, m := range fam {
		if m.rf == nil || m.rf.Num == nil || m.rf.Num.Var != baseVar || m.rf.Num.Head == nil ||
			m.rf.Num.Head.Next != nil || m.rf.Num.Head.Exp != 1 {
			return false
		}
		if _, ok := rationalFuncAsRat(NewRationalFunc(m.rf.Num.Head.Coeff, polyOne)); !ok {
			return false
		}
		if _, ok := rationalFuncAsRat(NewRationalFunc(m.rf.Den, polyOne)); !ok {
			return false
		}
	}
	return true
}

// chooseExpFamilyGenerator picks the exponent eta of the common generator exp(eta), with
// eta' = +-g*delta. It prefers, in order:
//  1. g*A_1/r_1 with its constant term removed, when that is a polynomial in baseVar with rational
//     coefficients -- exp(2x+1), exp(x/3+1) and exp(x/2) all get a generator without a constant;
//  2. a member whose ratio is +-g, used verbatim (so exp(2x+a)+exp(x) is generated by exp(x));
//  3. g*A_1/r_1 itself.
//
// It returns eta as an AST, eta as an element of C(x), and eta'/delta.
func chooseExpFamilyGenerator(fam []*expGeneratorMember, g *big.Rat, baseVar string) (ast.Expr, *RationalFunc, *big.Rat, bool) {
	first := fam[0]
	scale := new(big.Rat).Quo(g, first.ratio) // eta = scale*A_1, so eta' = g*delta
	scaled := first.rf.Mul(NewRationalConst(scale)).Simplify()
	if etaAST, etaRF, ok := rationalPolyWithoutConstantTerm(scaled, baseVar); ok {
		// Orient the generator so its leading coefficient is positive: exp(-2x+1)+exp(x) is
		// generated by exp(x), not exp(-x).
		if etaRF.Num == nil || etaRF.Num.Head == nil {
			return etaAST, etaRF, g, true
		}
		if lc, isRat := rationalFuncAsRat(NewRationalFunc(etaRF.Num.Head.Coeff, polyOne)); isRat {
			if den, denRat := rationalFuncAsRat(NewRationalFunc(etaRF.Den, polyOne)); denRat && lc.Sign()*den.Sign() < 0 {
				negScaled := first.rf.Mul(NewRationalConst(new(big.Rat).Neg(scale))).Simplify()
				if negAST, negRF, negOK := rationalPolyWithoutConstantTerm(negScaled, baseVar); negOK {
					return negAST, negRF, new(big.Rat).Neg(g), true
				}
			}
		}
		return etaAST, etaRF, g, true
	}
	for _, m := range fam {
		if new(big.Rat).Abs(m.ratio).Cmp(g) == 0 {
			return m.arg, m.rf, new(big.Rat).Set(m.ratio), true
		}
	}
	return ast.NewMul(ast.NewNumberLiteral(scale), first.arg), scaled, g, true
}

// rationalPolyWithoutConstantTerm returns p - p(0) as an AST and as a RationalFunc when p is a
// polynomial in baseVar with rational coefficients and a rational constant denominator.
func rationalPolyWithoutConstantTerm(p *RationalFunc, baseVar string) (ast.Expr, *RationalFunc, bool) {
	if p == nil || p.Num == nil || p.Den == nil || p.Num.Var != baseVar {
		return nil, nil, false
	}
	den, ok := rationalFuncAsRat(NewRationalFunc(p.Den, polyOne))
	if !ok || den.Sign() == 0 {
		return nil, nil, false
	}
	type term struct {
		coeff *big.Rat
		exp   int
	}
	var terms []term
	for t := p.Num.Head; t != nil; t = t.Next {
		if t.Exp == 0 {
			// The constant term is dropped whatever it is; it is absorbed into the d_i.
			continue
		}
		c, ok := rationalFuncAsRat(NewRationalFunc(t.Coeff, polyOne))
		if !ok {
			return nil, nil, false
		}
		if c.Sign() == 0 {
			continue
		}
		terms = append(terms, term{coeff: new(big.Rat).Quo(c, den), exp: t.Exp})
	}
	if len(terms) == 0 {
		return nil, nil, false
	}
	sort.Slice(terms, func(i, j int) bool { return terms[i].exp > terms[j].exp })
	var expr ast.Expr
	rf := rationalZero
	for _, tm := range terms {
		var power ast.Expr = ast.NewVariable(baseVar)
		if tm.exp != 1 {
			power = ast.NewPower(power, ast.NewNumberLiteral(big.NewRat(int64(tm.exp), 1)))
		}
		var mono ast.Expr = power
		if tm.coeff.Cmp(big.NewRat(1, 1)) != 0 {
			mono = ast.NewMul(ast.NewNumberLiteral(tm.coeff), power)
		}
		if expr == nil {
			expr = mono
		} else {
			expr = ast.NewAdd(expr, mono)
		}
		rf = rf.Add(NewRationalFunc(newPolyVarExp(baseVar, tm.exp), polyOne).Mul(NewRationalConst(tm.coeff)))
	}
	return expr, rf.Simplify(), true
}

// rationalRatioInField returns a/b when it is a rational number.
func rationalRatioInField(a, b *RationalFunc) (*big.Rat, bool) {
	if a == nil || b == nil || b.IsZero() {
		return nil, false
	}
	r, ok := rationalFuncAsRat(a.Div(b).Simplify())
	if !ok || r.Sign() == 0 {
		return nil, false
	}
	return r, true
}

// rationalFuncDependsOnNonExpFunction reports whether r mentions a tower generator whose
// derivative is nonzero and that is not an exponential monomial: a log, tan or algebraic FUNCTION.
// Constants (numeric radicals, i) and exponential monomials are allowed; over a tower of
// exponentials alone the RationalFunc representation is canonical (the generators are
// algebraically independent), so A_i'/A_j' is computed exactly.
func rationalFuncDependsOnNonExpFunction(r *RationalFunc, field *DifferentialField) bool {
	if r == nil || field == nil {
		return false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" || !rationalFuncDependsOnVar(r, ext.Var) {
			continue
		}
		if ext.Type == ExtensionExp {
			continue
		}
		if field.DerivOp == nil || field.DerivOp.VarDeriv == nil {
			return true
		}
		if d := field.DerivOp.VarDeriv[ext.Var]; d != nil && !d.IsZero() {
			return true
		}
	}
	return false
}

// expCallArgument returns A when e is exp(A) or e^A.
func expCallArgument(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "exp" && len(n.Args) == 1 {
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if s, ok := n.Left.(*ast.Symbol); ok && s.Name == "e" {
				return n.Right, true
			}
		}
	}
	return nil, false
}

// collectExpArguments calls visit on the argument of every exp(A) / e^A in e, in the order the
// builder adjoins them: left to right, and an exponential's argument (with any exponentials inside
// it) before the exponential itself.
func collectExpArguments(e ast.Expr, visit func(ast.Expr)) {
	if e == nil {
		return
	}
	if arg, ok := expCallArgument(e); ok {
		defer visit(arg)
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		collectExpArguments(n.Expr, visit)
	case *ast.BinaryExpr:
		collectExpArguments(n.Left, visit)
		collectExpArguments(n.Right, visit)
	case *ast.CallExpr:
		for _, a := range n.Args {
			collectExpArguments(a, visit)
		}
	}
}

// expArgumentIsRationalInVar is a cheap syntactic pre-filter: every subexpression that depends on
// v is built from v and nested exponentials by +, -, *, / and integer powers. Constant
// subexpressions (sqrt(2), pi, a parameter) are allowed anywhere. Logarithms are deliberately
// excluded: exp(k*log(f)) is canonicalised to the radical f^k by buildExp, and regrouping it here
// would change that representation. The scratch build then confirms the exponent lies in a tower
// of exponentials over C(x).
func expArgumentIsRationalInVar(e ast.Expr, v string) bool {
	if !exprDependsOnVariable(e, v) {
		return true
	}
	if inner, ok := expCallArgument(e); ok {
		return expArgumentIsRationalInVar(inner, v)
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return expArgumentIsRationalInVar(n.Expr, v)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return expArgumentIsRationalInVar(n.Left, v) && expArgumentIsRationalInVar(n.Right, v)
		case ast.BinaryPow:
			k, ok := constantRat(n.Right)
			return ok && k.IsInt() && expArgumentIsRationalInVar(n.Left, v)
		}
	}
	return false
}

// substituteExpOverGenerators replaces each exp(A_i) with a rewrite by exp(d_i)*exp(eta)^(n_i).
func substituteExpOverGenerators(e ast.Expr, rewrites map[string]expGeneratorRewrite) ast.Expr {
	if e == nil {
		return e
	}
	if arg, ok := expCallArgument(e); ok {
		if rw, found := rewrites[formatExprKey(arg)]; found {
			// eta and the constant may themselves contain exponentials of other families.
			var gen ast.Expr
			for _, p := range rw.powers {
				if p.n == nil || p.n.Sign() == 0 {
					continue
				}
				var g ast.Expr = ast.NewCall("exp", substituteExpOverGenerators(p.eta, rewrites))
				if p.n.Cmp(big.NewRat(1, 1)) != 0 {
					g = ast.NewPower(g, ast.NewNumberLiteral(p.n))
				}
				if gen == nil {
					gen = g
				} else {
					gen = ast.NewMul(gen, g)
				}
			}
			if rw.constant == nil {
				if gen == nil {
					return ast.NewNumberLiteral(big.NewRat(1, 1))
				}
				return gen
			}
			c := ast.NewCall("exp", substituteExpOverGenerators(rw.constant, rewrites))
			if gen == nil {
				return c
			}
			return ast.NewMul(c, gen)
		}
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: substituteExpOverGenerators(n.Expr, rewrites)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op,
			Left:  substituteExpOverGenerators(n.Left, rewrites),
			Right: substituteExpOverGenerators(n.Right, rewrites)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = substituteExpOverGenerators(a, rewrites)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// constantRat evaluates a purely numeric AST (literals combined by +, -, *, /).
func constantRat(e ast.Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return new(big.Rat).Set(n.Value), true
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			if v, ok := constantRat(n.Expr); ok {
				return new(big.Rat).Neg(v), true
			}
		}
	case *ast.BinaryExpr:
		l, lok := constantRat(n.Left)
		r, rok := constantRat(n.Right)
		if !lok || !rok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryMul:
			return new(big.Rat).Mul(l, r), true
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(l, r), true
		case ast.BinaryAdd:
			return new(big.Rat).Add(l, r), true
		case ast.BinarySub:
			return new(big.Rat).Sub(l, r), true
		}
	}
	return nil, false
}
