package polynomial

import (
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

// Decided Risch-DE certificate for the variable-exponent power tower b(x)^g(x)
// (Ferratica-fgvm3, widened by Ferratica-qxvo9 and Ferratica-mz37d).
//
// Before fgvm3 every standalone variable-base, variable-exponent power (and every
// exp(log(b)*g)) was declined before the exact core and reported as PROVED non-elementary, with
// an unverified certificate whose reason only said the route avoided an RDE blow-up. That turned
// x^(x+1-x) = x, x^(1/log(x)) = e, exp(x)^(1/x) = e, ... into false proofs. A variable exponent
// alone is not a non-elementarity criterion, so the verdict now exists only where the Risch
// differential equation is actually DECIDED, which is the class below. Every other tower
// continues down the pipeline (the exact core simplifies the exponent through the field
// builder's structure-theorem normalization, and an unresolved tower ends as partial/unsupported,
// i.e. "Undecided", never as a proof).
//
// The class. K = Q(c_1, ..., c_s), the c_j the DECLARED parameters (constants of D, treated as
// independent transcendentals; K = Q without parameters). One tower T, written b^g or
// exp(log(b)*g), with b, g ∈ K(x) both NONCONSTANT in x, and the integrand an element
// p = Σ_{i=m..M} a_i T^i of K(x)[T, 1/T] (built exactly with T as an indeterminate) with
// a_i ≠ 0 for some i ≠ 0; since mz37d the coefficient a_0 may also involve θ = log(b) (see "The
// coefficient a_0" below). Before qxvo9 the class was the bare b^g over Q(x): a constant factor
// (x^x/a, 2*x^x), an additive term (x^x+a, x^x+1) or a parameter in b or g left the input
// Undecided although the proof below never used any of those restrictions.
//
// Proof that ∫ p dx is not elementary (on any open set where a branch of b^g = exp(g*log(b))
// is analytic). Every theorem used is stated for an arbitrary differential field of
// characteristic 0 (Bronstein, Symbolic Integration I, Ch.5-6), so the argument holds over the
// constant field K, and over C:
//
//  1. θ = log(b) is a primitive over k0 = K(x) with Dθ = b'/b. Since b is nonconstant, b'/b
//     has a simple pole with nonzero residue (the multiplicity) at some root or pole of b in
//     K̄, whereas the derivative of a rational function has zero residues everywhere. So Dθ is
//     not the derivative of an element of k0, and by Bronstein Thm 5.1.1 (p.130) θ is a
//     monomial over k0, Const(k0(θ)) = K, and S^irr = ∅: every irreducible p ∈ k0[θ] of
//     positive degree is normal.
//  2. t = b^g = exp(η), η = g*θ, is a hyperexponential over k = k0(θ) with Dt/t = Dη =
//     g'θ + g b'/b, a polynomial of θ-degree exactly 1 (g' ≠ 0). Dη is not a logarithmic
//     derivative of a k-radical: write u ∈ k* as u0 ∏ p_j^(m_j) with u0 ∈ k0* and p_j monic
//     irreducible in k0[θ]. A primitive keeps deg(D p_j) < deg(p_j) and D p_j ≠ 0 (step 1), so
//     Du/u = Du0/u0 + Σ m_j Dp_j/p_j is an element of k0 plus a proper fraction in θ that is
//     nonzero unless every m_j = 0. n*Dη is a polynomial of degree 1 in θ for n ≠ 0, hence never
//     equal to Du/u. By Bronstein Thm 5.1.2 (p.130) t is a monomial over k, Const(k(t)) = K,
//     and k⟨t⟩ = k[t, 1/t] contains p.
//  3. By Bronstein Thm 5.9.1 and its proof (pp.160-161, eq. 5.16 for i ≥ 1 and eq. 5.17 for
//     i ≤ -1), if ∫p is elementary over k(t) then  Dv + i·Dη·v = a_i  has a solution v ∈ k for
//     EVERY i ≠ 0 (the coefficient a_0 is unconstrained there). Constant factors and additive
//     terms of K(x) therefore cannot change the verdict.
//  4. For an i ≠ 0 with a_i ≠ 0 that RDE has no solution in k. The coefficient f = i·Dη ∈ k0[θ]
//     is nonzero and has no pole, so it is weakly normalized (Def 6.1.1, p.181: no normal p with
//     f ∈ R_p), and by Lemma 6.1.1 (p.182) a normal p with ν_p(v) < 0 would give
//     ν_p(Dv + f v) = ν_p(v) - 1 < 0 ≤ ν_p(a_i) (a_i ∈ k0).
//     By step 1 every p is normal, so v ∈ k0[θ]. For a primitive, deg_θ(Dv) ≤ deg_θ(v)
//     (Lemma 5.1.2, p.131, and the remark on p.133), while deg_θ(f v) = deg_θ(v) + 1 with
//     leading coefficient i·g'·lc(v) ≠ 0. Hence Dv + f v has θ-degree ≥ 1 for v ≠ 0, and is 0
//     for v = 0; it is never the nonzero θ-degree-0 element a_i.
//
// The coefficient a_0 (Ferratica-mz37d). Steps 3-4 never look at a_0: eqs. 5.16-5.17
// compare the coefficients of t^i for i ≠ 0 only, so a_0 may be ANY element of k. The class
// therefore admits a_0 ∈ k0(θ) built from logarithms: x^x + log(x), x^x + a*log(x),
// x^x + log(x)^2/x, x^x + 1/log(x). A logarithm log(u), u ∈ K(x), is recognized when
// u'/u = c·b'/b for a c ∈ K (decided exactly); then log(u) - c·θ is a constant λ_u
// (thetaLogAtoms), which is how log(x^2) = 2θ + 2πi·K differs from 2θ (Corless-Jeffrey,
// eq. 5, p.28). The steps run over the constant field C ⊇ K(λ_u), k0 = C(x), where every
// theorem cited still applies. λ_u stays an indeterminate and can only land in a_0: an a_i with
// i ≠ 0 must be free of θ and of every λ_u (a_i ∈ K(x)), so log(2)*x^x, log(1)*x^x and
// x^x*log(x) are not decided. Where a λ could vanish it must not divide: a divisor is admitted
// only when its value is provably nonzero (thetaTowerDivisorProvablyNonzero), so the formally
// built a_0 is the actual one. Logarithms of other arguments (log(x+1) with b = x) would need
// a second primitive in k0 and are not in the class.
//
// The branch of log(b) (principal or not) only shifts θ by a constant, which changes neither
// Dθ nor any step above, so the verdict does not depend on the branch (Corless-Jeffrey's
// unwinding term 2πiK is locally constant). Integer powers of T are branch-free.
//
// Parameters. Over K the c_j are transcendental, so the verdict is the GENERIC one: it holds at
// every parameter value where b and g stay nonconstant in x, the chosen a_i stays nonzero and
// the integrand is defined (the same proof over C). At the exceptional values the input can
// degenerate (x^(a*x) at a = 0 is 1, a*x^x at a = 0 is 0); the certificate says so. Only
// DECLARED parameters are admitted: an undeclared symbol is not known to be a constant of D,
// and the imaginary unit i is algebraic, so it would make the exact zero tests over K wrong.
//
// Constant-ness and nonzero-ness are decided exactly: b, g and p are built as RationalFunc over
// K, so x^(x+1-x), x^(2*x/x), (x+1-x)^x or x^x - x^x are NOT in the class and go to the core.

// powerTowerRDEMaxNodes and powerTowerRDEMaxIntPower are resource guards on building b, g and
// the integrand as rational functions: an input beyond them is NOT decided (no verdict, the
// pipeline continues), never negated.
const (
	powerTowerRDEMaxNodes    = 400
	powerTowerRDEMaxIntPower = 64
)

// rationalPowerTowerVerdict records the decided certificate.
type rationalPowerTowerVerdict struct {
	Base      string   // b(x) in lowest terms
	Exponent  string   // g(x) in lowest terms
	Index     int      // an i ≠ 0 with a_i ≠ 0 in p = Σ a_i t^i
	Bare      bool     // p = t exactly (the fgvm3 class)
	ThetaInA0 bool     // a_0 involves θ = log(b) (or a log constant): a_0 ∈ C(x)(θ) \ K(x)
	Params    []string // the declared parameters occurring in the integrand, sorted
}

// Reason is the certificate text: which RDE was decided and why it has no solution.
func (v rationalPowerTowerVerdict) Reason() string {
	field := "Q(x)"
	if len(v.Params) > 0 {
		field = "K(x), K=Q(" + strings.Join(v.Params, ",") + ")"
	}
	i := strconv.Itoa(v.Index)
	// With a_0 ∈ C(x)(θ) the RDE is posed over C(x)(θ); steps 1-4 hold over any constant field.
	rdeField := field
	if v.ThetaInA0 {
		rdeField = "C(x)"
	}
	text := "with theta=log(" + v.Base + ") (a primitive monomial over " + field + ", Bronstein Thm 5.1.1 p.130) and t=(" +
		v.Base + ")^(" + v.Exponent + ")=exp(g*theta), g=" + v.Exponent +
		" nonconstant: Dt/t=g'*theta+g*b'/b has theta-degree 1, so t is a hyperexponential monomial (Thm 5.1.2 p.130)"
	lhs, rhs := "Dv+"+i+"*(Dt/t)v", "a_"+i
	if v.Bare {
		lhs, rhs = "Dv+(Dt/t)v", "1"
		text += " and ∫t is elementary iff " + lhs + "=1 has a solution v in " + field + "(theta) (Thm 5.9.1, eq. 5.16, pp.160-161)"
	} else {
		coeffs := "a_i in " + field
		if v.ThetaInA0 {
			coeffs = "a_i in " + field + " for i!=0 and a_0 in C(x)(theta) (logarithms log(u)=c*theta+const with u'/u=c*b'/b; " +
				"Thm 5.9.1 puts no condition on a_0)"
		}
		text += "; the integrand is sum_i a_i*t^i with " + coeffs + " and a_" + i + "!=0, and by Thm 5.9.1 (eqs. 5.16-5.17, pp.160-161) " +
			"its integral is elementary only if " + lhs + "=" + rhs + " has a solution v in " + rdeField + "(theta)"
	}
	text += "; decided: no solution, since every irreducible of " + rdeField + "[theta] is normal " +
		"so v has no theta-pole (Lemma 6.1.1 p.182) and deg_theta(" + lhs + ")=deg_theta(v)+1>=1 for v!=0 " +
		"(Lemma 5.1.2 p.131) while " + rhs + " has theta-degree 0"
	if len(v.Params) > 0 {
		text += "; the parameters are transcendental constants here (generic values): the verdict holds at every value where b and g stay " +
			"nonconstant in x, a_" + i + " stays nonzero and the integrand is defined"
	}
	return text
}

// decideRationalPowerTowerNonElementary returns (verdict, true) only when expr is an element
// of K(x)[t, 1/t] \ K(x) for one tower t = b^g or exp(log(b)*g) with b, g ∈ K(x) both
// nonconstant, K = Q(params); then ∫expr dx is PROVED non-elementary by the decided Risch DE
// above. Any other input returns ok=false, which claims nothing.
func decideRationalPowerTowerNonElementary(expr ast.Expr, variable string, params []string) (rationalPowerTowerVerdict, bool) {
	if expr == nil || variable == "" || astNodeCount(expr) > powerTowerRDEMaxNodes {
		return rationalPowerTowerVerdict{}, false
	}
	towers := map[string]ast.Expr{}
	collectVariableExponentPowerTowers(expr, variable, towers)
	if len(towers) != 1 {
		return rationalPowerTowerVerdict{}, false
	}
	var key string
	var tower ast.Expr
	for k, node := range towers {
		key, tower = k, node
	}
	base, exponent, ok := variableExponentPowerTowerParts(tower, variable)
	if !ok {
		return rationalPowerTowerVerdict{}, false
	}
	constants := decidedVerdictConstantSymbols(params, variable)
	b, ok := buildKXRational(base, variable, constants, nil)
	if !ok || !rationalFuncProvablyDependsOn(b, variable) {
		return rationalPowerTowerVerdict{}, false
	}
	g, ok := buildKXRational(exponent, variable, constants, nil)
	if !ok || !rationalFuncProvablyDependsOn(g, variable) {
		return rationalPowerTowerVerdict{}, false
	}
	taken := map[string]bool{}
	placeholder := freshIndeterminateNameAvoiding(expr, "zqtower", taken)
	theta := freshIndeterminateNameAvoiding(expr, "zqtheta", taken)
	atoms, shifts := thetaLogAtoms(expr, key, variable, constants, b, theta, taken)
	atoms[key] = NewRationalFunc(NewPolyVar(placeholder), newPolyOneDetached())
	p, ok := buildKXRationalWithAtomValues(expr, variable, constants, atoms, func(divisor *RationalFunc) bool {
		return thetaTowerDivisorProvablyNonzero(divisor, theta, placeholder, shifts)
	})
	if !ok {
		return rationalPowerTowerVerdict{}, false
	}
	coeffs, ok := laurentCoefficientsInIndeterminate(p, placeholder)
	if !ok {
		return rationalPowerTowerVerdict{}, false
	}
	// a_i for i != 0 must lie in K(x): free of theta and of every shift constant (step 4 needs
	// theta-degree 0, and x^x*(1+log(x)) = (x^x)' shows that a theta in a_1 can make it elementary).
	// a_0 is unconstrained (Thm 5.9.1), so theta and the shifts may occur there.
	thetaInA0 := false
	for e, a := range coeffs {
		inKX := !rationalFuncContainsVar(a, theta)
		for _, sv := range shifts {
			inKX = inKX && !rationalFuncContainsVar(a, sv)
		}
		if e == 0 {
			thetaInA0 = !inKX
			continue
		}
		if !inKX {
			return rationalPowerTowerVerdict{}, false
		}
	}
	// Report the index nearest 0 (positive first): any i ≠ 0 with a_i ≠ 0 decides.
	index, found := 0, false
	for e := range coeffs {
		if e == 0 {
			continue
		}
		if !found || absInt(e) < absInt(index) || (absInt(e) == absInt(index) && e > index) {
			index, found = e, true
		}
	}
	if !found {
		return rationalPowerTowerVerdict{}, false
	}
	bare := false
	if len(coeffs) == 1 && index == 1 && coeffs[1].IsOne() {
		bare = true
	}
	return rationalPowerTowerVerdict{
		Base:      b.String(),
		Exponent:  g.String(),
		Index:     index,
		Bare:      bare,
		ThetaInA0: thetaInA0,
		Params:    constantSymbolsOccurring(expr, constants),
	}, true
}

// thetaLogAtoms recognizes the logarithms of expr (outside the tower, whose formatted text is
// skipKey) that lie in C(x)(θ), θ = log(b): log(u) with u ∈ K(x) nonzero and u'/u = c·b'/b for
// a c ∈ K, decided exactly. Then D(log(u) - c·θ) = 0, so log(u) = c·θ + λ_u for a constant λ_u
// on every connected open set where both logarithms are analytic. λ_u is the logarithm of the
// constant factor of u and the branch difference (log(x^2) = 2θ + 2πi·K, Corless-Jeffrey eq. 5,
// p.28), and it is kept as its OWN indeterminate even when u = b, so no branch convention is
// assumed: log(x) and the θ inside x^x = exp(x*θ) may be different branches. The returned atoms
// map each such log(u) to c·θ + λ_u; shifts lists the λ indeterminates. A logarithm that is not
// recognized is left out, so building an integrand that uses it fails (claims nothing).
func thetaLogAtoms(expr ast.Expr, skipKey, variable string, constants map[string]bool, b *RationalFunc, theta string,
	taken map[string]bool) (map[string]*RationalFunc, []string) {
	atoms := map[string]*RationalFunc{}
	var shifts []string
	db := formalDerivativeRationalFuncInVar(b, variable)
	if db == nil || db.IsZero() {
		return atoms, nil
	}
	thetaRF := NewRationalFunc(NewPolyVar(theta), newPolyOneDetached())
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		text := formatExpr(e)
		if text == skipKey {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n != nil {
				walk(n.Expr)
			}
		case *ast.BinaryExpr:
			if n != nil {
				walk(n.Left)
				walk(n.Right)
			}
		case *ast.CallExpr:
			if n == nil {
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
			call, isLog := isUnaryCallNamed(n, "log")
			if !isLog {
				call, isLog = isUnaryCallNamed(n, "ln")
			}
			if !isLog || atoms[text] != nil {
				return
			}
			u, ok := buildKXRational(call.Args[0], variable, constants, nil)
			if !ok || u == nil || u.IsZero() {
				return
			}
			du := formalDerivativeRationalFuncInVar(u, variable)
			if du == nil {
				return
			}
			// c = (u'/u)/(b'/b) = u'·b/(u·b'), required free of x after exact simplification.
			c, err := du.Mul(b).DivSafe(u.Mul(db))
			if err != nil || c == nil {
				return
			}
			c = c.Simplify()
			if rationalFuncContainsVar(c, variable) {
				return
			}
			shift := freshIndeterminateNameAvoiding(expr, "zqshift", taken)
			shifts = append(shifts, shift)
			atoms[text] = c.Mul(thetaRF).Add(NewRationalFunc(NewPolyVar(shift), newPolyOneDetached()))
		}
	}
	walk(expr)
	return atoms, shifts
}

// thetaTowerDivisorProvablyNonzero admits a divisor of the integrand build only when its VALUE is
// provably nonzero. With θ = log(b) transcendental over C(x) (Thm 5.1.1, step 1) and t
// transcendental over C(x)(θ) (Thm 5.1.2, step 2), a polynomial N = Σ n_jk(x, λ) θ^j t^k
// vanishes iff every n_jk(x, λ) does; the λ (shift constants) are complex numbers about which
// nothing is known (log(4x) - 2·log(2x) + log(x) is formally λ_1 - 2λ_2 + λ_3 and actually 0 on
// the principal branches). So N is admitted when its lexicographically leading coefficient in
// (θ, t) is free of every λ (and nonzero): that coefficient is a nonzero element of K(x), and
// the leading monomial survives the specialization. A divisor without any λ is the special case
// in which formal and actual nonzero-ness agree. The denominator of the divisor is nonzero by
// induction over the build, so the admitted divisors keep every denominator nonzero and the
// formal result specializes to the integrand.
func thetaTowerDivisorProvablyNonzero(divisor *RationalFunc, theta, tower string, shifts []string) bool {
	if divisor == nil || divisor.IsZero() {
		return false
	}
	hasShift := func(r *RationalFunc) bool {
		for _, sv := range shifts {
			if rationalFuncContainsVar(r, sv) {
				return true
			}
		}
		return false
	}
	if !hasShift(divisor) {
		return true
	}
	if hasShift(NewRationalFunc(divisor.Den, newPolyOneDetached())) {
		return false
	}
	lc, ok := leadingCoeffInVar(NewRationalFunc(divisor.Num, newPolyOneDetached()), theta)
	if !ok {
		return false
	}
	lc, ok = leadingCoeffInVar(lc, tower)
	if !ok || lc.IsZero() {
		return false
	}
	return !hasShift(lc)
}

// leadingCoeffInVar returns the leading coefficient of r ∈ F[v] (F the field of the other
// variables), r = N/D with D free of v; ok=false otherwise.
func leadingCoeffInVar(r *RationalFunc, v string) (*RationalFunc, bool) {
	if r == nil || r.IsZero() || polyHasVariable(r.Den, v) {
		return nil, false
	}
	num, err := polyMVToPolyOverFieldInVar(r.Num, v)
	if err != nil || num == nil || num.IsZero() {
		return nil, false
	}
	lc := num.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, false
	}
	out, err := lc.DivSafe(NewRationalFunc(r.Den, newPolyOneDetached()))
	if err != nil || out == nil {
		return nil, false
	}
	return out, true
}

// collectVariableExponentPowerTowers records every maximal subexpression of expr that is a
// variable-exponent power tower (variableExponentPowerTowerParts), keyed by its formatted text.
// A tower's own base and exponent are not searched: a nested tower makes b or g non-rational,
// which the caller rejects.
func collectVariableExponentPowerTowers(expr ast.Expr, variable string, out map[string]ast.Expr) {
	if expr == nil {
		return
	}
	if _, _, ok := variableExponentPowerTowerParts(expr, variable); ok {
		out[formatExpr(expr)] = expr
		return
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n != nil {
			collectVariableExponentPowerTowers(n.Expr, variable, out)
		}
	case *ast.BinaryExpr:
		if n != nil {
			collectVariableExponentPowerTowers(n.Left, variable, out)
			collectVariableExponentPowerTowers(n.Right, variable, out)
		}
	case *ast.CallExpr:
		if n != nil {
			for _, a := range n.Args {
				collectVariableExponentPowerTowers(a, variable, out)
			}
		}
	}
}

// variableExponentPowerTowerParts splits a standalone base^exponent with the variable in both
// (exponent not a literal rational) or exp(log(base)*exponent) into (base, exponent).
func variableExponentPowerTowerParts(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow && pow.Left != nil && pow.Right != nil {
		if !exprContainsSymbol(pow.Left, variable) || !exprContainsSymbol(pow.Right, variable) {
			return nil, nil, false
		}
		if _, ok := extractSimpleRationalLiteral(pow.Right); ok {
			return nil, nil, false
		}
		return pow.Left, pow.Right, true
	}
	return matchExpLogVariablePowerTower(expr, variable)
}

// decidedVerdictConstantSymbols is the set of symbols admitted as constants of K: the declared
// parameters other than the integration variable and the imaginary unit (algebraic over Q, so
// treating it as an indeterminate would make exact zero tests over K unsound). A declared pi
// or e is admitted: both are transcendental over Q, so K ≅ Q(c) either way.
func decidedVerdictConstantSymbols(params []string, variable string) map[string]bool {
	out := map[string]bool{}
	for _, p := range params {
		p = strings.TrimSpace(p)
		if p == "" || p == variable || p == "i" || p == "I" {
			continue
		}
		out[p] = true
	}
	return out
}

// constantSymbolsOccurring lists the admitted constants that occur in expr, sorted.
func constantSymbolsOccurring(expr ast.Expr, constants map[string]bool) []string {
	syms := map[string]bool{}
	collectFreeSymbols(expr, syms)
	var out []string
	for name := range syms {
		if constants[name] {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

// freshIndeterminateName returns prefix, or prefix with a numeric suffix, avoiding every
// symbol of expr.
func freshIndeterminateName(expr ast.Expr, prefix string) string {
	syms := map[string]bool{}
	collectFreeSymbols(expr, syms)
	name := prefix
	for k := 1; syms[name]; k++ {
		name = prefix + strconv.Itoa(k)
	}
	return name
}

// freshIndeterminateNameAvoiding is freshIndeterminateName that also avoids, and then records,
// the names in taken (several fresh indeterminates for one build).
func freshIndeterminateNameAvoiding(expr ast.Expr, prefix string, taken map[string]bool) string {
	syms := map[string]bool{}
	collectFreeSymbols(expr, syms)
	name := prefix
	for k := 1; syms[name] || taken[name]; k++ {
		name = prefix + strconv.Itoa(k)
	}
	taken[name] = true
	return name
}

// buildKXRational builds e exactly as an element of K(x)[atoms], K = Q(constants): only
// numbers, the variable, admitted constant symbols, + - * /, unary signs and integer powers
// with a literal exponent of absolute value at most powerTowerRDEMaxIntPower are admitted. A
// subexpression whose formatted text is a key of atoms is replaced by the named indeterminate
// (checked at calls and non-integer powers, the only nodes an atom can be). Anything else -- a
// call, a fractional or symbolic power, an undeclared symbol, a division by zero -- makes the
// input unbuildable (ok=false), which claims nothing. Pass variable "" to admit no variable.
func buildKXRational(e ast.Expr, variable string, constants map[string]bool, atoms map[string]string) (rf *RationalFunc, ok bool) {
	var values map[string]*RationalFunc
	if len(atoms) > 0 {
		values = make(map[string]*RationalFunc, len(atoms))
		for key, name := range atoms {
			if name != "" {
				values[key] = NewRationalFunc(NewPolyVar(name), newPolyOneDetached())
			}
		}
	}
	return buildKXRationalWithAtomValues(e, variable, constants, values, nil)
}

// buildKXRationalWithAtomValues is buildKXRational with each atom replaced by a given element of
// K(x)[indeterminates] instead of a bare indeterminate (log(x^2) -> 2*theta + shift, exp(2*x) ->
// theta^2), and with every divisor -- the right operand of a division, the base of a negative
// power -- first passed to divisorOK when that is non-nil. The built value is a formal element; a
// caller whose indeterminates stand for functions that are not algebraically independent uses
// divisorOK to admit only divisors whose VALUE is provably nonzero, so that the formal result
// specializes to the integrand.
func buildKXRationalWithAtomValues(e ast.Expr, variable string, constants map[string]bool, atoms map[string]*RationalFunc,
	divisorOK func(*RationalFunc) bool) (rf *RationalFunc, ok bool) {
	if e == nil || astNodeCount(e) > powerTowerRDEMaxNodes {
		return nil, false
	}
	defer func() {
		if recover() != nil {
			rf, ok = nil, false
		}
	}()
	return buildKXRationalNode(e, variable, constants, atoms, divisorOK)
}

func buildKXRationalNode(e ast.Expr, variable string, constants map[string]bool, atoms map[string]*RationalFunc,
	divisorOK func(*RationalFunc) bool) (*RationalFunc, bool) {
	atom := func() (*RationalFunc, bool) {
		if value, ok := atoms[formatExpr(e)]; ok && value != nil {
			return value, true
		}
		return nil, false
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, false
		}
		return NewRationalConst(n.Value), true
	case *ast.Symbol:
		if n == nil {
			return nil, false
		}
		name := strings.TrimSpace(n.Name)
		if name == "" {
			return nil, false
		}
		if (variable != "" && name == variable) || constants[name] {
			return NewRationalFunc(NewPolyVar(name), newPolyOneDetached()), true
		}
		return nil, false
	case *ast.UnaryExpr:
		if n == nil {
			return nil, false
		}
		inner, ok := buildKXRationalNode(n.Expr, variable, constants, atoms, divisorOK)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return inner.Neg(), true
		case ast.UnaryPlus:
			return inner, true
		}
		return nil, false
	case *ast.BinaryExpr:
		if n == nil {
			return nil, false
		}
		if n.Op == ast.BinaryPow {
			r, isLiteral := extractSimpleRationalLiteral(n.Right)
			if !isLiteral || r == nil || !r.IsInt() {
				return atom()
			}
			k := r.Num()
			if new(big.Int).Abs(k).Cmp(big.NewInt(powerTowerRDEMaxIntPower)) > 0 {
				return nil, false
			}
			base, ok := buildKXRationalNode(n.Left, variable, constants, atoms, divisorOK)
			if !ok {
				return nil, false
			}
			out := NewRationalOne()
			for j := int64(0); j < new(big.Int).Abs(k).Int64(); j++ {
				out = out.Mul(base)
			}
			if k.Sign() < 0 {
				if divisorOK != nil && !divisorOK(out) {
					return nil, false
				}
				inv, err := out.InvSafe()
				if err != nil || inv == nil {
					return nil, false
				}
				out = inv
			}
			return out, true
		}
		left, ok := buildKXRationalNode(n.Left, variable, constants, atoms, divisorOK)
		if !ok {
			return nil, false
		}
		right, ok := buildKXRationalNode(n.Right, variable, constants, atoms, divisorOK)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return left.Add(right), true
		case ast.BinarySub:
			return left.Sub(right), true
		case ast.BinaryMul:
			return left.Mul(right), true
		case ast.BinaryDiv:
			if divisorOK != nil && !divisorOK(right) {
				return nil, false
			}
			q, err := left.DivSafe(right)
			if err != nil || q == nil {
				return nil, false
			}
			return q, true
		}
		return nil, false
	case *ast.CallExpr:
		return atom()
	}
	return nil, false
}

// rationalFuncProvablyDependsOn reports true only when r ∈ K(x) is PROVED nonconstant in v
// (∂r/∂v ≠ 0), independently of whether r is in lowest terms: r = N/D is a constant c iff
// N = c·D, which forces deg_v N = deg_v D and c = lc_v(N)/lc_v(D). Any conversion failure
// reports false (not proved), which makes the caller decline.
func rationalFuncProvablyDependsOn(r *RationalFunc, v string) bool {
	if r == nil || r.IsZero() || v == "" {
		return false
	}
	num, err := polyMVToPolyOverFieldInVar(r.Num, v)
	if err != nil || num == nil || num.IsZero() {
		return false
	}
	den, err := polyMVToPolyOverFieldInVar(r.Den, v)
	if err != nil || den == nil || den.IsZero() {
		return false
	}
	if num.Degree() != den.Degree() {
		return true
	}
	lcNum, lcDen := num.LeadingCoeff(), den.LeadingCoeff()
	if lcNum == nil || lcDen == nil || lcDen.IsZero() {
		return false
	}
	c, err := lcNum.DivSafe(lcDen)
	if err != nil || c == nil {
		return false
	}
	return !r.Sub(c).Simplify().IsZero()
}

// laurentCoefficientsInIndeterminate returns the nonzero coefficients a_i of p = Σ a_i v^i when p
// is a Laurent polynomial in the indeterminate v (its denominator is c·v^m with c free of v),
// each in lowest terms; ok=false otherwise. The support is exact whether or not p is in lowest
// terms: N/(c·v^m) = Σ (N_j/c) v^(j-m) and N_j ≠ 0 by the PolyOverField invariant.
func laurentCoefficientsInIndeterminate(p *RationalFunc, v string) (map[int]*RationalFunc, bool) {
	if p == nil || p.IsZero() {
		return nil, false
	}
	den, err := polyMVToPolyOverFieldInVar(p.Den, v)
	if err != nil || den == nil {
		return nil, false
	}
	denExps := polyOverFieldExponents(den)
	if len(denExps) != 1 {
		return nil, false
	}
	c := den.LeadingCoeff()
	if c == nil || c.IsZero() {
		return nil, false
	}
	num, err := polyMVToPolyOverFieldInVar(p.Num, v)
	if err != nil || num == nil {
		return nil, false
	}
	out := map[int]*RationalFunc{}
	add := func(e int, coeff *RationalFunc) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		a, err := coeff.DivSafe(c)
		if err != nil || a == nil {
			return false
		}
		out[e-denExps[0]] = a.Simplify()
		return true
	}
	if num.Const != nil && !num.Const.IsZero() && !add(0, num.Const) {
		return nil, false
	}
	for t := num.Head; t != nil; t = t.Next {
		if !add(t.Exp, t.Coeff) {
			return nil, false
		}
	}
	if len(out) == 0 {
		return nil, false
	}
	return out, true
}

// polyOverFieldExponents lists the exponents carrying a nonzero coefficient.
func polyOverFieldExponents(p *PolyOverField) []int {
	var out []int
	if p == nil {
		return nil
	}
	if p.Const != nil && !p.Const.IsZero() {
		out = append(out, 0)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			out = append(out, t.Exp)
		}
	}
	return out
}
