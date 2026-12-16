package polynomial

import (
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Decided Risch-DE certificate for exp-of-exp towers (Ferratica-mz37d).
//
// The pre-exact classifiers tryClassifyExpOfExpNonElementary and
// tryClassifyAffineTimesExpOfAffineExpNonElementary (integrate_string_exp_hyperbolic_patterns.go)
// match c*exp(exp(a*x+b)) and c*exp((a*x+b)*exp(m*x+n)) with a numeric c only, so
// exp(exp(x))+x, a*exp(exp(x))+x (params a) or exp(exp(x))*x came back Undecided. The class below
// contains both shapes and is decided by the same argument as power_tower_rde.go, with a
// hyperexponential θ in place of the primitive.
//
// The class. K = Q(c_1, ..., c_s), the DECLARED parameters (Q without parameters), k0 = K(x).
// θ = exp(u) with u ∈ k0 nonconstant; every inner exponential exp(w_j) of the integrand has
// w_j = n_j·u with n_j ∈ Z (so it is θ^n_j exactly, branch-free). t = exp(η) with
// η = h·θ^d, h ∈ k0*, d ∈ Z \ {0}; every outer exponential exp(E_j) has E_j = m_j·η with m_j ∈ Z
// (so it is t^m_j). The integrand is p = Σ_i a_i t^i ∈ k0(θ)[t, 1/t] with a_i ∈ k0 for every
// i ≠ 0, a_i ≠ 0 for some i ≠ 0, and a_0 ∈ k0(θ) arbitrary. All of this is decided exactly by
// building p with θ and t as indeterminates.
//
// Proof that ∫ p dx is not elementary. Every theorem used is stated for an arbitrary differential
// field of characteristic 0, so the argument holds over K and over C (generic parameters):
//
//  1. For every integer n ≠ 0, n·u' is not Dw/w for any w ∈ k0*. Over K̄, w = κ ∏ (x - α_j)^(m_j)
//     gives Dw/w = Σ m_j/(x - α_j), whose residue at α_j is m_j, while n·u' is the derivative of
//     n·u, whose residues all vanish. So every m_j = 0, Dw/w = 0, and n·u' ≠ 0 (u nonconstant).
//     Hence Dθ/θ = u' is not a logarithmic derivative of a k0-radical and, by Bronstein
//     Thm 5.1.2 (p.130), θ is a monomial over k0 with Const(k0(θ)) = K and S^irr = {θ}: every
//     monic irreducible p ≠ θ of k0[θ] is normal.
//  2. Dη = s·θ^d with s = h' + d·u'·h, and s ≠ 0: otherwise Dh/h = -d·u', against step 1. For a
//     normal monic p of θ-degree e, Dp = e·u'·p + r with deg r < e, and r ≠ 0 (else p | Dp).
//     So for w = w0·θ^m·∏ p_j^(m_j) ∈ k0(θ)*, Dw/w = (Dw0/w0 + m·u' + Σ m_j e_j u') + Σ m_j r_j/p_j:
//     an element of k0 plus partial fractions at normal p_j that vanish only when every
//     m_j = 0. n·s·θ^d (n ≠ 0) has no partial fraction at a normal p and is not in k0 (d ≠ 0),
//     so it is never Dw/w. By Thm 5.1.2, t is a monomial over k = k0(θ), Const(k(t)) = K and
//     k⟨t⟩ = k[t, 1/t] contains p.
//  3. By Thm 5.9.1 and its proof (pp.160-161, eqs. 5.16-5.17), if ∫p is elementary over k(t)
//     then Dv + i·s·θ^d·v = a_i has a solution v ∈ k for EVERY i ≠ 0; a_0 is unconstrained.
//  4. For an i ≠ 0 with a_i ≠ 0 (a_i ∈ k0) there is no solution. f = i·s·θ^d has no pole at a
//     normal p, so it is weakly normalized (Def 6.1.1, p.181) and, by Lemma 6.1.1 (p.182), a
//     normal p with ν_p(v) < 0 would give ν_p(Dv + f·v) = ν_p(v) - 1 < 0 ≤ ν_p(a_i). So
//     v = Σ_{j=r..R} v_j θ^j ∈ k0[θ, 1/θ] with v_r, v_R ≠ 0 (v = 0 gives 0 ≠ a_i). Since
//     D(v_j θ^j) = (v_j' + j·u'·v_j)θ^j,
//        Dv + f·v = Σ_j (v_j' + j·u'·v_j)·θ^j + i·s·Σ_j v_j·θ^(j+d),
//     and a_i has only the θ^0 term. If d > 0, the θ^(R+d) term i·s·v_R ≠ 0 is the top one, so
//     R = -d < 0 and the bottom θ^r term (r ≤ R < 0) is v_r' + r·u'·v_r, which must vanish: then
//     Dv_r/v_r = -r·u' with -r ≠ 0, against step 1. If d < 0, the θ^(r+d) term i·s·v_r ≠ 0 is
//     the bottom one, so r = -d > 0 and the top θ^R term (R ≥ r > 0) is v_R' + R·u'·v_R = 0:
//     Dv_R/v_R = -R·u', against step 1. Either way there is no solution.
//
// The coefficient condition is sharp: exp(x)*exp(exp(x)) = (exp(exp(x)))' has a_1 = θ ∉ k0,
// and it is elementary. Integer powers of exp are branch-free, so no branch enters. Parameters
// make the verdict the GENERIC one (it holds where h, u stay nonconstant/nonzero as required and
// the chosen a_i stays nonzero); only DECLARED parameters are constants of K.
//
// This runs AFTER every route has failed (integrateExprPipeline): ∫exp(exp(x)) = Ei(exp(x)) and
// ∫(exp(exp(x)) + exp(x)) = Ei(exp(x)) + exp(x) are special-function answers worth more than the
// verdict, and the step only upgrades an Undecided outcome to a proof.

const expOfExpTowerRDEMethod = "exp-of-exp-tower-hyperexponential-rde"

// expOfExpTowerVerdict records the decided certificate.
type expOfExpTowerVerdict struct {
	Inner     string // u, θ = exp(u)
	Outer     string // η = h·θ^d, t = exp(η)
	Degree    int    // d
	Index     int    // an i ≠ 0 with a_i ≠ 0 in p = Σ a_i t^i
	ThetaInA0 bool   // a_0 ∈ k0(θ) \ k0
	Params    []string
}

// Reason is the certificate text.
func (v expOfExpTowerVerdict) Reason() string {
	field := "Q(x)"
	if len(v.Params) > 0 {
		field = "K(x), K=Q(" + strings.Join(v.Params, ",") + ")"
	}
	i := strconv.Itoa(v.Index)
	d := strconv.Itoa(v.Degree)
	coeffs := "a_i in " + field
	if v.ThetaInA0 {
		coeffs += " for i!=0 and a_0 in " + field + "(theta) (Thm 5.9.1 puts no condition on a_0)"
	}
	text := "with theta=exp(" + v.Inner + ") (n*u' is never a logarithmic derivative in " + field + " since its residues vanish, so theta is a " +
		"hyperexponential monomial with S^irr={theta}, Bronstein Thm 5.1.2 p.130) and t=exp(" + v.Outer + ")=exp(h*theta^" + d +
		"): Dt/t=(h'+" + d + "*u'*h)*theta^" + d + " with h'+" + d + "*u'*h!=0, so t is a hyperexponential monomial over " + field +
		"(theta) (Thm 5.1.2); the integrand is sum_i a_i*t^i with " + coeffs + " and a_" + i + "!=0, and by Thm 5.9.1 " +
		"(eqs. 5.16-5.17, pp.160-161) its integral is elementary only if Dv+" + i + "*(Dt/t)v=a_" + i + " has a solution v in " + field +
		"(theta); decided: no solution, since v has no pole at a normal irreducible (Lemma 6.1.1 p.182), so v=sum_j v_j*theta^j is a " +
		"Laurent polynomial, and the extreme theta-power the equation leaves forces v_j'+j*u'*v_j=0 with j!=0, i.e. a logarithmic " +
		"derivative equal to -j*u'"
	if len(v.Params) > 0 {
		text += "; the parameters are transcendental constants here (generic values): the verdict holds at every value where u and h " +
			"stay nonconstant and nonzero and a_" + i + " stays nonzero"
	}
	return text
}

// decideExpOfExpTowerNonElementary returns (verdict, true) only when expr is in the class above;
// then ∫expr dx is PROVED non-elementary. Any other input returns ok=false, which claims nothing.
func decideExpOfExpTowerNonElementary(expr ast.Expr, variable string, params []string) (expOfExpTowerVerdict, bool) {
	if expr == nil || variable == "" || astNodeCount(expr) > powerTowerRDEMaxNodes {
		return expOfExpTowerVerdict{}, false
	}
	constants := decidedVerdictConstantSymbols(params, variable)
	calls := map[string]ast.Expr{}
	collectExponentialCalls(expr, constants, calls)
	keys := make([]string, 0, len(calls))
	for k := range calls {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	// Inner exponentials: exp(w) with w ∈ K(x) nonconstant.
	var innerKeys []string
	var innerArgs []*RationalFunc
	for _, k := range keys {
		arg, _ := exponentialCallArgument(calls[k], constants)
		w, ok := buildKXRational(arg, variable, constants, nil)
		if !ok {
			continue
		}
		if !rationalFuncProvablyDependsOn(w, variable) {
			return expOfExpTowerVerdict{}, false
		}
		innerKeys = append(innerKeys, k)
		innerArgs = append(innerArgs, w)
	}
	if len(innerKeys) == 0 {
		return expOfExpTowerVerdict{}, false
	}
	u, innerPowers, ok := commonIntegerMultipleBase(innerArgs)
	if !ok {
		return expOfExpTowerVerdict{}, false
	}
	taken := map[string]bool{}
	theta := freshIndeterminateNameAvoiding(expr, "zqtheta", taken)
	tower := freshIndeterminateNameAvoiding(expr, "zqtower", taken)
	thetaRF := NewRationalFunc(NewPolyVar(theta), newPolyOneDetached())
	atoms := map[string]*RationalFunc{}
	for j, k := range innerKeys {
		value, ok := integerPowerRF(thetaRF, innerPowers[j])
		if !ok {
			return expOfExpTowerVerdict{}, false
		}
		atoms[k] = value
	}

	// Outer exponentials: exp(E) with E ∈ K(x)(θ) \ K(x) a monomial h·θ^d, d ≠ 0.
	var outerKeys []string
	var outerArgs []*RationalFunc
	degree := 0
	for _, k := range keys {
		if atoms[k] != nil {
			continue
		}
		arg, _ := exponentialCallArgument(calls[k], constants)
		e, ok := buildKXRationalWithAtomValues(arg, variable, constants, atoms, nil)
		if !ok {
			continue
		}
		coeffs, ok := laurentCoefficientsInIndeterminate(e, theta)
		if !ok || len(coeffs) != 1 {
			continue
		}
		for d := range coeffs {
			if d == 0 || (degree != 0 && d != degree) {
				return expOfExpTowerVerdict{}, false
			}
			degree = d
		}
		outerKeys = append(outerKeys, k)
		outerArgs = append(outerArgs, e)
	}
	if len(outerKeys) == 0 {
		return expOfExpTowerVerdict{}, false
	}
	eta, outerPowers, ok := commonIntegerMultipleBase(outerArgs)
	if !ok {
		return expOfExpTowerVerdict{}, false
	}
	towerRF := NewRationalFunc(NewPolyVar(tower), newPolyOneDetached())
	for j, k := range outerKeys {
		value, ok := integerPowerRF(towerRF, outerPowers[j])
		if !ok {
			return expOfExpTowerVerdict{}, false
		}
		atoms[k] = value
	}

	// θ and t are algebraically independent over C(x) (steps 1-2), so a formally nonzero divisor
	// is actually nonzero and the formal p is the integrand.
	p, ok := buildKXRationalWithAtomValues(expr, variable, constants, atoms, nil)
	if !ok {
		return expOfExpTowerVerdict{}, false
	}
	coeffs, ok := laurentCoefficientsInIndeterminate(p, tower)
	if !ok {
		return expOfExpTowerVerdict{}, false
	}
	thetaInA0 := false
	index, found := 0, false
	for e, a := range coeffs {
		if e == 0 {
			thetaInA0 = rationalFuncContainsVar(a, theta)
			continue
		}
		if rationalFuncContainsVar(a, theta) {
			return expOfExpTowerVerdict{}, false
		}
		if !found || absInt(e) < absInt(index) || (absInt(e) == absInt(index) && e > index) {
			index, found = e, true
		}
	}
	if !found {
		return expOfExpTowerVerdict{}, false
	}
	return expOfExpTowerVerdict{
		Inner:     u.String(),
		Outer:     strings.ReplaceAll(eta.String(), theta, "exp("+u.String()+")"),
		Degree:    degree,
		Index:     index,
		ThetaInA0: thetaInA0,
		Params:    constantSymbolsOccurring(expr, constants),
	}, true
}

// collectExponentialCalls records every exponential subexpression of expr (exp(arg), or e^arg
// when e is not a declared parameter), at every depth, keyed by formatted text.
func collectExponentialCalls(expr ast.Expr, constants map[string]bool, out map[string]ast.Expr) {
	if expr == nil {
		return
	}
	if _, ok := exponentialCallArgument(expr, constants); ok {
		out[formatExpr(expr)] = expr
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n != nil {
			collectExponentialCalls(n.Expr, constants, out)
		}
	case *ast.BinaryExpr:
		if n != nil {
			collectExponentialCalls(n.Left, constants, out)
			collectExponentialCalls(n.Right, constants, out)
		}
	case *ast.CallExpr:
		if n != nil {
			for _, a := range n.Args {
				collectExponentialCalls(a, constants, out)
			}
		}
	}
}

// exponentialCallArgument returns g for exp(g), and for e^g when the symbol e is Euler's number
// (not a declared parameter) and g is not a literal integer (e^2 is a constant power, not an
// atom the builder looks up).
func exponentialCallArgument(expr ast.Expr, constants map[string]bool) (ast.Expr, bool) {
	if call, ok := isUnaryCallNamed(expr, "exp"); ok {
		return call.Args[0], true
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil && b.Op == ast.BinaryPow && isEulerSymbolExpr(b.Left) && !constants["e"] {
		if r, isLiteral := extractSimpleRationalLiteral(b.Right); isLiteral && r != nil && r.IsInt() {
			return nil, false
		}
		return b.Right, true
	}
	return nil, false
}

// commonIntegerMultipleBase returns w and integers n_j with ws[j] = n_j·w when every ratio
// ws[j]/ws[0] is a rational number (decided exactly); ok=false otherwise. w = ws[0]/L with L the
// lcm of the ratios' denominators.
func commonIntegerMultipleBase(ws []*RationalFunc) (*RationalFunc, []int, bool) {
	if len(ws) == 0 || ws[0] == nil || ws[0].IsZero() {
		return nil, nil, false
	}
	ratios := make([]*big.Rat, len(ws))
	lcm := big.NewInt(1)
	for j, w := range ws {
		if w == nil || w.IsZero() {
			return nil, nil, false
		}
		q, err := w.DivSafe(ws[0])
		if err != nil || q == nil {
			return nil, nil, false
		}
		r, ok := rationalFuncAsRat(q.Simplify())
		if !ok || r.Sign() == 0 {
			return nil, nil, false
		}
		ratios[j] = r
		g := new(big.Int).GCD(nil, nil, lcm, r.Denom())
		lcm.Mul(lcm, new(big.Int).Quo(r.Denom(), g))
	}
	base, err := ws[0].DivSafe(NewRationalConst(new(big.Rat).SetInt(lcm)))
	if err != nil || base == nil {
		return nil, nil, false
	}
	powers := make([]int, len(ws))
	for j, r := range ratios {
		n := new(big.Rat).Mul(r, new(big.Rat).SetInt(lcm))
		if !n.IsInt() || !n.Num().IsInt64() || absInt64(n.Num().Int64()) > powerTowerRDEMaxIntPower {
			return nil, nil, false
		}
		powers[j] = int(n.Num().Int64())
	}
	return base.Simplify(), powers, true
}

// integerPowerRF returns base^n for a nonzero base and an integer n (negative: the inverse).
func integerPowerRF(base *RationalFunc, n int) (*RationalFunc, bool) {
	out := NewRationalOne()
	for k := 0; k < absInt(n); k++ {
		out = out.Mul(base)
	}
	if n < 0 {
		inv, err := out.InvSafe()
		if err != nil || inv == nil {
			return nil, false
		}
		out = inv
	}
	return out, true
}

// expOfExpTowerVerdictOutcome is a post-failure step of integrateExprPipeline: when no route
// found an antiderivative and the outcome is not already a proof, it returns the decided verdict
// for expr (as given, or its service normalization).
func expOfExpTowerVerdictOutcome(expr, variable string, opts *IntegrateOptions, failed *IntegrationOutcome) (*IntegrationOutcome, bool) {
	if !outcomeHasNoAntiderivative(failed) || outcomeProvesNonElementary(failed) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil {
		params = opts.Params
	}
	verdict, ok := decideExpOfExpTowerNonElementary(parsed, variable, params)
	if !ok {
		verdict, ok = decideExpOfExpTowerNonElementary(normalizeIntegrationServiceAST(cloneExprAST(parsed), variable), variable, params)
	}
	if !ok {
		return nil, false
	}
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: "Non-elementary integral",
		Certificate: &IntegrationCertificate{
			Engine:   "service-postcore-verdict",
			Method:   expOfExpTowerRDEMethod,
			Verified: false,
			Reason:   verdict.Reason(),
		},
		Status:    IntegrationStatusNonElementary,
		Semantics: IntegrationSemanticProvedNonElementary,
	}, true
}
