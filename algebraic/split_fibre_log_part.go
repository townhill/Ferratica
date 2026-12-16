package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/polynomial"
)

// Split normal fibres over a non-constant lower field (bead Ferratica-qoixu).
//
// SETTING. The algebraic core runs Trager's algorithm on E = k(t)[y]/(F) with t the base
// variable. Trager's residue polynomial R(z) = Res_t(Norm(A − z·D'), d) (Ch.5 §5.2, printed
// p.275) is built for the derivation d/dt over a field k of CONSTANTS. When k itself carries a
// non-trivial derivation — t = log(x) over k = Q(x) with Dt = 1/x, the minimal polynomial
// y² − t − x² containing x — neither hypothesis holds: R(z) comes out with coefficients in Q(x)
// that are not residues of anything, the log part declines ("parameter-dependent coefficients"),
// and the integrand reads Undecided although it is elementary:
//
//	∫ (1 − 2 log x)/(log x · sqrt(x² + log x)) dx = log((y − x)/(y + x)),  y = sqrt(x² + log x).
//
// THE CONSTRUCTION. Let t be a monomial over k (Dt ∈ k[t]) and F ∈ k[t][y] monic in y. Take a
// linear p = t − a, a ∈ k, dividing the denominator of the Hermite remainder h.
//
//  1. p is NORMAL (Bronstein 2005, Def 3.4.2): gcd(p, Dp) = 1, i.e. Dp(a) = (Dt)(a) − Da ≠ 0
//     (Bronstein Thm 3.4.2: p is normal iff Dα ≠ H_t(α) at its roots).
//  2. The fibre F(a, y) ∈ k[y] is SQUAREFREE and SPLITS into distinct linear factors y − β_i,
//     β_i ∈ k. Then p does not divide disc_y(F), so {1, y, …, y^(n−1)} is an integral basis
//     locally at p, every place P_i over p is unramified with residue field k, p is a local
//     parameter at P_i and y ≡ β_i there. Since F_y(a, β_i) ≠ 0, Dy = −F^D(y)/F_y(y) is regular
//     at P_i, so D maps the valuation ring O_{P_i} into itself.
//  3. With those two facts the proof of Bronstein Thm 4.4.2(i) and Cor 4.4.2(iii) goes through
//     verbatim at each P_i: for g ∈ E* with ord_{P_i}(g) = m, write g = p^m u with u a unit at
//     P_i; then Dg/g = m·Dp/p + Du/u and Du/u ∈ O_{P_i}, so the residue of Dg/g at P_i in the sense
//     of Def 4.4.1, π(p·f/Dp), is the integer m. For the Hermite remainder h (simple poles) the
//     residue at P_i is therefore
//
//     ρ_i = (p·h/Dp)(t = a, y = β_i) = Σ_j (p·c_j)(a)·β_i^j / Dp(a),  h = Σ_j c_j y^j,
//
//     and if h = Σ_l γ_l·Dg_l/g_l + Dv with v regular at P_i, then ρ_i = Σ_l γ_l·ord_{P_i}(g_l).
//  4. When every ρ_i is a constant (Dρ_i = 0), the candidate log part is Σ_i ρ_i·log(y − β_i):
//     y − β_i vanishes simply at P_i (p is a local parameter there and the other branches have
//     y − β_i ≡ β_j − β_i ≠ 0). In the example p = t, Dp = 1/x, p·h = (1 − 2t)/y and β = ±x, so
//     ρ = x/β = ±1 and the candidate is log(y − x) − log(y + x); (y − x)(y + x) = t, so the two
//     factors separate the branches and have no other zero at finite t.
//  5. The candidate is accepted ONLY when h − Σ_i ρ_i·D(y − β_i)/(y − β_i) = 0 holds EXACTLY in E,
//     with the full derivation acting on the coefficients in k (certifyLogPartDerivative, the
//     same exact gate every log-part route passes). A failed identity is a decline.
//
// STATUS: A VERIFIED CONSTRUCTION, NOT A DECISION PROCEDURE. The general integration algorithm for
// such mixed towers is Bronstein, "Integration of elementary functions", J. Symbolic Computation 9
// (1990) 117–173, doi:10.1016/S0747-7171(08)80027-2
// (pdf/Bronstein_Integration_of_Elementary_Functions_JSC_1990.pdf), which this route does not
// implement. Nothing this route computes is ever turned into a negative verdict: it returns
// exactly-verified log terms or declines, and a decline leaves the caller's own decline (its
// error, and therefore its Undecided outcome) unchanged.
//
// CLAUDE.md §7 (partial implementation, documented). What is incomplete, and what the correct
// version does:
//   - Only quadratic minimal polynomials: the fibre roots β_i come from an exact square root of
//     the discriminant in k. Degree ≥ 3 needs the roots in k of F(a, y), i.e. multivariate
//     factorization over k, which the repo does not have for three or more variables.
//   - Only linear pole factors p = t − a, found among the squarefree factors of degree ≤ 2 of the
//     coordinate denominators (quadratic formula, exact square root in k). Irreducible pole
//     factors of higher degree have places with residue fields k[t]/(p) ≠ k; their fibres are not
//     used, so an integrand with residues there fails the final identity and declines.
//   - The log argument of each branch is y − β_i. When y − β_i has zeros at other finite fibres
//     (deg_t F(t, β_i) > 1) the candidate carries spurious residues and fails the identity; the
//     correct version builds a generator of the residue divisor (Trager Ch.6 / Bronstein 1990).
//   - Residues must be constants; nonconstant residues decline (by step 3 they would preclude an
//     elementary integral of this shape, but that is not certified here).
//   - Ramified fibres (F(a, y) not squarefree) and special fibres (Dp(a) = 0) are skipped; any
//     residue they carry is absent from the candidate and the identity rejects it.
//   - A nonzero difference h − Σ ρ_i·dlog(y − β_i) is not handed on as a partial decomposition.

// splitFibreMaxPoleDegree bounds the t-degree of a coordinate denominator this route analyses. It
// is a cost guard (CLAUDE.md §7), never a verdict: beyond it the route declines, and the
// caller's own decline stands.
const splitFibreMaxPoleDegree = 16

// splitFibreBranch is one place P over a split normal fibre: t = a, y ≡ beta, D-residue rho.
type splitFibreBranch struct {
	a    *polynomial.RationalFunc
	beta *polynomial.RationalFunc
	rho  *polynomial.RationalFunc
}

// splitFibreProblem carries the data of one attempt, all of it read off the core's own inputs.
type splitFibreProblem struct {
	h     *AlgebraicFunction
	ext   *AlgebraicExtension
	D     *polynomial.DiffOperator
	t     string
	y     string
	dt    *polynomial.RationalFunc   // D(t) ∈ k[t]
	fCoef []*polynomial.RationalFunc // F = y² + fCoef[1]·y + fCoef[0], coefficients in k[t]
	hCoef []*polynomial.RationalFunc // h = hCoef[0] + hCoef[1]·y
}

// trySplitFibreLogPart is the route's entry point. A non-nil proof is the capability
// certifyLogPartDerivative minted for the returned terms, i.e. Σ terms differentiates exactly to
// h; otherwise why explains the decline. applicable is false when the lower field has no
// non-trivial derivation, i.e. when the integrand is in Trager's own setting and the route has
// nothing to add (callers then stay silent about it).
func trySplitFibreLogPart(h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (terms []LogTerm, proof *verifiedLogPart, applicable bool, why string) {
	prob, applicable, why := newSplitFibreProblem(h, basis, D, field)
	if prob == nil {
		return nil, nil, applicable, why
	}
	branches, why := prob.branches()
	if why != "" {
		return nil, nil, true, why
	}
	terms = prob.logTerms(branches)
	if len(terms) == 0 {
		return nil, nil, true, "no split normal fibre carries a nonzero residue"
	}
	proof, verified, mismatch, err := certifyLogPartDerivative(h, terms, basis, D, field)
	if err != nil {
		return nil, nil, true, fmt.Sprintf("exact verification failed to run: %v", err)
	}
	if !verified {
		if mismatch {
			return nil, nil, true, "the candidate Σ ρ_i·log(y − β_i) does not differentiate to the remainder (exact check)"
		}
		return nil, nil, true, "the candidate could not be differentiated exactly"
	}
	return terms, proof, true, ""
}

// newSplitFibreProblem checks the route's preconditions. A nil problem is a decline.
func newSplitFibreProblem(h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*splitFibreProblem, bool, string) {
	if h == nil || h.Rep == nil || h.Rep.IsZero() || basis == nil || basis.Extension == nil ||
		basis.Extension.MinimalPoly == nil || D == nil || D.VarDeriv == nil {
		return nil, false, "missing input"
	}
	ext := basis.Extension
	t, y := ext.BaseVar, ext.ExtVar
	if t == "" || y == "" || h.Extension == nil || h.Extension.ExtVar != y {
		return nil, false, "missing input"
	}
	dt, ok := D.VarDeriv[t]
	if !ok || dt == nil || dt.IsZero() {
		return nil, false, "the base variable has no derivative"
	}
	dt = dt.Simplify()
	F := ext.MinimalPoly
	if F.Var != y || F.Degree() != 2 || !F.LeadingCoeff().Simplify().IsOne() {
		return nil, false, "the minimal polynomial is not a monic quadratic in the extension variable"
	}
	if h.Rep.Var != "" && h.Rep.Var != y {
		return nil, false, "the remainder is not a polynomial in the extension variable"
	}
	fCoef := coeffsFromPoly(F, 3)
	hCoef := coeffsFromPoly(h.Rep, 2)

	// The lower field k: every variable of the coefficients other than t and y, closed under D.
	inputs := []*polynomial.RationalFunc{dt, fCoef[0], fCoef[1], hCoef[0], hCoef[1]}
	kVars, closed := splitFibreLowerFieldVars(inputs, t, y, D)
	if !closed {
		return nil, false, "the derivation of the lower field leaves the field"
	}
	nonTrivial := false
	for _, v := range kVars {
		if splitFibreVarIsNonConstant(D, v) {
			nonTrivial = true
		}
	}
	if !nonTrivial {
		// k is a field of constants: Trager's residue polynomial is the right tool, and the core
		// already ran it. Nothing to add.
		return nil, false, "the lower field has a trivial derivation"
	}
	// k must be purely transcendental over the constants, so that exact arithmetic on its
	// rational functions decides equality (no relation to reduce modulo).
	for _, v := range kVars {
		if field != nil && baseVarIsAlgebraicGenerator(field, v) {
			return nil, false, fmt.Sprintf("the lower field contains the algebraic generator %s", v)
		}
	}
	if field != nil && field.HasAlgebraicConstants() {
		return nil, true, "the constant field carries algebraic constants"
	}
	// t must be a monomial over k (Dt ∈ k[t]) and F must have coefficients in k[t].
	for _, c := range []*polynomial.RationalFunc{dt, fCoef[0], fCoef[1]} {
		if rationalFuncDenominatorHasVar(c, t) {
			return nil, true, "D(t) or a coefficient of the minimal polynomial is not polynomial in t"
		}
	}
	return &splitFibreProblem{h: h, ext: ext, D: D, t: t, y: y, dt: dt, fCoef: fCoef, hCoef: hCoef}, true, ""
}

// splitFibreVarIsNonConstant reports D(v) ≠ 0 for a variable of the lower field.
func splitFibreVarIsNonConstant(D *polynomial.DiffOperator, v string) bool {
	if D.ConstantVars != nil && D.ConstantVars[v] {
		return false
	}
	d, ok := D.VarDeriv[v]
	return ok && d != nil && !d.IsZero()
}

// splitFibreLowerFieldVars collects the variables of the inputs other than t and y, closed under
// the derivatives of those variables. closed is false when a derivative of a lower variable
// involves t or y, i.e. k is not a differential subfield.
func splitFibreLowerFieldVars(inputs []*polynomial.RationalFunc, t, y string, D *polynomial.DiffOperator) ([]string, bool) {
	seen := map[string]bool{}
	var queue []string
	add := func(r *polynomial.RationalFunc) {
		if r == nil {
			return
		}
		vars := map[string]bool{}
		polyMVVariablesInto(r.Num, vars)
		polyMVVariablesInto(r.Den, vars)
		for v := range vars {
			if v == t || v == y || seen[v] {
				continue
			}
			seen[v] = true
			queue = append(queue, v)
		}
	}
	for _, r := range inputs {
		add(r)
	}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		d, ok := D.VarDeriv[v]
		if !ok || d == nil {
			continue
		}
		if rationalFuncHasVar(d, t) || rationalFuncHasVar(d, y) {
			return nil, false
		}
		add(d)
	}
	out := make([]string, 0, len(seen))
	for v := range seen {
		out = append(out, v)
	}
	sort.Strings(out)
	return out, true
}

func rationalFuncHasVar(r *polynomial.RationalFunc, v string) bool {
	if r == nil {
		return false
	}
	vars := map[string]bool{}
	polyMVVariablesInto(r.Num, vars)
	polyMVVariablesInto(r.Den, vars)
	return vars[v]
}

func rationalFuncDenominatorHasVar(r *polynomial.RationalFunc, v string) bool {
	if r == nil || r.Den == nil {
		return false
	}
	r = r.Simplify()
	vars := map[string]bool{}
	polyMVVariablesInto(r.Den, vars)
	return vars[v]
}

// branches walks the linear pole fibres of h and returns the split normal branches with their
// residues. A non-empty why is a decline.
func (s *splitFibreProblem) branches() ([]splitFibreBranch, string) {
	roots, why := s.poleFibres()
	if why != "" {
		return nil, why
	}
	var out []splitFibreBranch
	for _, a := range roots {
		bs, why := s.fibreBranches(a)
		if why != "" {
			return nil, why
		}
		out = append(out, bs...)
	}
	return out, ""
}

// poleFibres returns the distinct a ∈ k with t − a dividing a coordinate denominator of h, found
// among its squarefree factors of t-degree at most 2.
func (s *splitFibreProblem) poleFibres() ([]*polynomial.RationalFunc, string) {
	var roots []*polynomial.RationalFunc
	addRoot := func(a *polynomial.RationalFunc) {
		for _, r := range roots {
			if r.Sub(a).IsZero() {
				return
			}
		}
		roots = append(roots, a)
	}
	for _, c := range s.hCoef {
		if c == nil || c.IsZero() || c.Den == nil {
			continue
		}
		den, err := polynomial.PolyMVToPolyOverFieldByVar(c.Den, s.t)
		if err != nil {
			return nil, fmt.Sprintf("denominator not readable as a polynomial in %s: %v", s.t, err)
		}
		deg := den.Degree()
		if deg < 1 {
			continue
		}
		if deg > splitFibreMaxPoleDegree {
			return nil, fmt.Sprintf("pole denominator of degree %d in %s exceeds the cost guard %d", deg, s.t, splitFibreMaxPoleDegree)
		}
		factors := []*polynomial.PolyOverField{den}
		if deg > 2 {
			sq, err := polynomial.Squarefree(den)
			if err != nil {
				return nil, fmt.Sprintf("squarefree factorization of the pole denominator failed: %v", err)
			}
			factors = sq[1:]
		}
		for _, f := range factors {
			if f == nil || f.Degree() < 1 || f.Degree() > 2 {
				continue
			}
			for _, a := range linearRootsInK(coeffsFromPoly(f, f.Degree()+1)) {
				addRoot(a)
			}
		}
	}
	return roots, ""
}

// linearRootsInK returns the distinct roots in k of c[0] + c[1]·t (+ c[2]·t²): the quadratic
// formula with an exact square root of the discriminant in k, nothing when that is not a square.
func linearRootsInK(c []*polynomial.RationalFunc) []*polynomial.RationalFunc {
	switch len(c) {
	case 2:
		if c[1] == nil || c[1].IsZero() {
			return nil
		}
		return []*polynomial.RationalFunc{c[0].Neg().Div(c[1]).Simplify()}
	case 3:
		if c[2] == nil || c[2].IsZero() {
			return linearRootsInK(c[:2])
		}
		roots, ok := quadraticRootsInK(c[2], c[1], c[0])
		if !ok {
			return nil
		}
		return roots
	}
	return nil
}

// quadraticRootsInK returns the distinct roots in k of A·u² + B·u + C (A ≠ 0), or ok = false when
// the discriminant is not a square in k.
func quadraticRootsInK(A, B, C *polynomial.RationalFunc) ([]*polynomial.RationalFunc, bool) {
	four := polynomial.NewRationalConst(big.NewRat(4, 1))
	disc := B.Mul(B).Sub(four.Mul(A).Mul(C)).Simplify()
	twoA := polynomial.NewRationalConst(big.NewRat(2, 1)).Mul(A)
	if disc.IsZero() {
		return []*polynomial.RationalFunc{B.Neg().Div(twoA).Simplify()}, true
	}
	s, ok := sqrtInLowerField(disc)
	if !ok {
		return nil, false
	}
	return []*polynomial.RationalFunc{
		B.Neg().Add(s).Div(twoA).Simplify(),
		B.Neg().Sub(s).Div(twoA).Simplify(),
	}, true
}

// sqrtInLowerField returns s ∈ k with s² = r, using sqrt(N/D) = sqrt(N·D)/D and the exact
// multivariate square root over Q. The result is checked by squaring.
func sqrtInLowerField(r *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if r == nil {
		return nil, false
	}
	r = r.Simplify()
	if r.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	root, ok, err := polynomial.SqrtPolyMVExact(r.Num.Mul(r.Den))
	if err != nil || !ok || root == nil {
		return nil, false
	}
	s := polynomial.NewRationalFunc(root, r.Den).Simplify()
	if !s.Mul(s).Sub(r).IsZero() {
		return nil, false
	}
	return s, true
}

// fibreBranches analyses the fibre over p = t − a. It returns the split branches with their
// residues, nothing for a fibre the construction skips (special, ramified, or carrying no
// residue), and a decline when h has a pole there the construction cannot match.
func (s *splitFibreProblem) fibreBranches(a *polynomial.RationalFunc) ([]splitFibreBranch, string) {
	// e_j = (p·c_j)(a): the polar coefficients of h along p. A pole of order ≥ 2 violates the
	// Hermite precondition and is declined.
	e := make([]*polynomial.RationalFunc, len(s.hCoef))
	hasPole := false
	for j, c := range s.hCoef {
		v, why := s.polarCoefficient(c, a)
		if why != "" {
			return nil, why
		}
		e[j] = v
		if !v.IsZero() {
			hasPole = true
		}
	}
	if !hasPole {
		return nil, ""
	}
	// Normality: Dp(a) = (Dt)(a) − Da ≠ 0 (Bronstein Def 3.4.2, Thm 3.4.2).
	dtAtA, err := evalRationalAtVar(s.dt, s.t, a)
	if err != nil {
		return nil, fmt.Sprintf("D(t) has a pole at the fibre: %v", err)
	}
	dp := dtAtA.Sub(s.D.DerivRationalFunc(a)).Simplify()
	if dp.IsZero() {
		return nil, "" // special fibre: not a log place of this construction
	}
	// The fibre F(a, y) = y² + b·y + c.
	b, err := evalRationalAtVar(s.fCoef[1], s.t, a)
	if err != nil {
		return nil, fmt.Sprintf("minimal polynomial not defined at the fibre: %v", err)
	}
	c0, err := evalRationalAtVar(s.fCoef[0], s.t, a)
	if err != nil {
		return nil, fmt.Sprintf("minimal polynomial not defined at the fibre: %v", err)
	}
	one := polynomial.NewRationalOne()
	four := polynomial.NewRationalConst(big.NewRat(4, 1))
	if b.Mul(b).Sub(four.Mul(c0)).Simplify().IsZero() {
		return nil, "" // ramified fibre: skipped, the final identity decides
	}
	betas, split := quadraticRootsInK(one, b, c0)
	if !split {
		// Non-split unramified fibre: e(y) = e_0 + e_1·y is nonzero modulo the irreducible F(a, y),
		// so h has a nonzero residue at a place whose residue field is not k, which no factor
		// y − β with β ∈ k can produce.
		return nil, "a non-split normal fibre carries a nonzero residue"
	}
	out := make([]splitFibreBranch, 0, len(betas))
	for _, beta := range betas {
		val := e[0]
		if len(e) > 1 {
			val = val.Add(e[1].Mul(beta))
		}
		rho := val.Div(dp).Simplify()
		if rho.IsZero() {
			continue
		}
		if !s.D.DerivRationalFunc(rho).Simplify().IsZero() {
			return nil, fmt.Sprintf("nonconstant residue %s at the branch y = %s over %s = %s", rho, beta, s.t, a)
		}
		out = append(out, splitFibreBranch{a: a, beta: beta, rho: rho})
	}
	return out, ""
}

// polarCoefficient returns (p·c)(a) for p = t − a: zero when c is regular at a, the value of
// p·c when c has a simple pole there, and a decline for a pole of higher order. It works on the
// numerator and the denominator separately so it never depends on a gcd having been cancelled.
func (s *splitFibreProblem) polarCoefficient(c, a *polynomial.RationalFunc) (*polynomial.RationalFunc, string) {
	zero := polynomial.NewRationalZero()
	if c == nil || c.IsZero() {
		return zero, ""
	}
	num, err := polynomial.PolyMVToPolyOverFieldByVar(c.Num, s.t)
	if err != nil {
		return nil, fmt.Sprintf("numerator not readable in %s: %v", s.t, err)
	}
	den, err := polynomial.PolyMVToPolyOverFieldByVar(c.Den, s.t)
	if err != nil {
		return nil, fmt.Sprintf("denominator not readable in %s: %v", s.t, err)
	}
	nOrd, nv := divideOutLinearFactor(coeffsFromPoly(num, num.Degree()+1), a)
	dOrd, dv := divideOutLinearFactor(coeffsFromPoly(den, den.Degree()+1), a)
	if dv == nil {
		return nil, "zero denominator"
	}
	switch ord := nOrd - dOrd; {
	case nv == nil || ord >= 0:
		return zero, ""
	case ord == -1:
		return nv.Div(dv).Simplify(), ""
	default:
		return nil, fmt.Sprintf("pole of order %d at %s = %s (the Hermite remainder must have simple poles)", -ord, s.t, a)
	}
}

// divideOutLinearFactor divides the polynomial Σ c_i·t^i by (t − a) as often as it divides
// exactly (synthetic division), returning the multiplicity m of t − a and the value at a of the
// cofactor Σ c_i·t^i / (t − a)^m, which is nonzero. A zero polynomial returns a nil value.
func divideOutLinearFactor(c []*polynomial.RationalFunc, a *polynomial.RationalFunc) (int, *polynomial.RationalFunc) {
	cur := trimRationalCoeffs(c)
	if len(cur) == 0 {
		return 0, nil
	}
	ord := 0
	for {
		q, r := syntheticDivide(cur, a)
		if !r.IsZero() {
			return ord, r
		}
		cur = trimRationalCoeffs(q)
		ord++
		if len(cur) == 0 {
			// Unreachable for a nonzero polynomial (each division lowers the degree by one and a
			// nonzero constant is never divisible), kept as a guard.
			return ord, nil
		}
	}
}

// syntheticDivide returns q and r with Σ c_i·t^i = (t − a)·q(t) + r.
func syntheticDivide(c []*polynomial.RationalFunc, a *polynomial.RationalFunc) ([]*polynomial.RationalFunc, *polynomial.RationalFunc) {
	n := len(c)
	if n == 0 {
		return nil, polynomial.NewRationalZero()
	}
	q := make([]*polynomial.RationalFunc, n-1)
	acc := c[n-1]
	for i := n - 2; i >= 0; i-- {
		q[i] = acc
		acc = c[i].Add(acc.Mul(a)).Simplify()
	}
	return q, acc
}

func trimRationalCoeffs(c []*polynomial.RationalFunc) []*polynomial.RationalFunc {
	n := len(c)
	for n > 0 && (c[n-1] == nil || c[n-1].IsZero()) {
		n--
	}
	out := make([]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		if c[i] == nil {
			out[i] = polynomial.NewRationalZero()
		} else {
			out[i] = c[i]
		}
	}
	return out
}

// evalRationalAtVar evaluates r at v = a, numerator and denominator separately; a vanishing
// denominator is an error.
func evalRationalAtVar(r *polynomial.RationalFunc, v string, a *polynomial.RationalFunc) (*polynomial.RationalFunc, error) {
	if r == nil || r.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	num, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, v)
	if err != nil {
		return nil, err
	}
	den, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, v)
	if err != nil {
		return nil, err
	}
	_, nv := syntheticDivide(trimRationalCoeffs(coeffsFromPoly(num, num.Degree()+1)), a)
	_, dv := syntheticDivide(trimRationalCoeffs(coeffsFromPoly(den, den.Degree()+1)), a)
	if dv.IsZero() {
		return nil, fmt.Errorf("pole at %s = %s", v, a)
	}
	return nv.Div(dv).Simplify(), nil
}

// logTerms turns the branches into ρ_i·log(y − β_i).
func (s *splitFibreProblem) logTerms(branches []splitFibreBranch) []LogTerm {
	terms := make([]LogTerm, 0, len(branches))
	yPoly := polynomial.NewPolyOverFieldMonomial(s.y, polynomial.NewRationalOne(), 1)
	for _, br := range branches {
		arg := yPoly.Add(polynomial.NewPolyOverFieldConst(br.beta.Neg()))
		terms = append(terms, LogTerm{Coeff: br.rho, Argument: NewAlgebraicFunction(arg, s.ext)})
	}
	return terms
}

// describeSplitFibreTerms renders the accepted terms for the trace.
func describeSplitFibreTerms(terms []LogTerm) string {
	parts := make([]string, 0, len(terms))
	for _, lt := range terms {
		if lt.Coeff == nil || lt.Argument == nil || lt.Argument.Rep == nil {
			continue
		}
		parts = append(parts, fmt.Sprintf("(%s)*log(%s)", lt.Coeff, compactAlgebraicTraceFormula(lt.Argument.Rep.String())))
	}
	return strings.Join(parts, " + ")
}

// certifySplitFibreResult sets VerifiedExactly (exported to the polynomial layer as
// CertifiedInFunctionField) on an elementary result whose log part has the shape this route emits,
// for an integrand in the route's setting, when THIS result is verified exactly against THIS f.
//
// WHY. The service skips its own string verification of an algebraic-core answer over a minimal
// polynomial ("algebraic extension requires reduction by minimal polynomial") and reports it
// unverified unless the core exports its exact check. Without the flag, the route's verified
// answer would read "unverified", and on an integrand another route used to answer with a verified
// primitive (the uncombined dlog sum, answered by the parallel Risch candidates before) the core's
// new success would replace a verified answer by an unverified one.
//
// SCOPE (CLAUDE.md §7 guardrail, following certifyParametricConicResult): only integrands over a
// lower field with a non-trivial derivation (newSplitFibreProblem's setting) and only results whose
// every log term is c·log(y − β) with c a constant and β in the lower field. Nothing is certified
// when the check declines. The general rule — the service trusting every exactly verified core
// result — is not adopted here, for the reasons recorded at certifyParametricConicResult.
func certifySplitFibreResult(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, res *IntegrationResult) {
	if res == nil || !res.IsElementary || res.VerifiedExactly || len(res.LogTerms) == 0 ||
		len(res.ArctanTerms) > 0 || basis == nil || basis.Extension == nil || f == nil {
		return
	}
	prob, _, _ := newSplitFibreProblem(f, basis, D, field)
	if prob == nil {
		return
	}
	for _, lt := range res.LogTerms {
		if !prob.isBranchLogTerm(lt) {
			return
		}
	}
	if res.verifiedInCore || verifyIntegrationResultExactly(f, res, basis, D, field) {
		res.VerifiedExactly = true
	}
}

// isBranchLogTerm reports whether lt is c·log(y − β) with c a constant (Dc = 0) and β free of t
// and y: the shape logTerms emits. The same term written as a root sum over a LINEAR polynomial,
// Σ_{z − c = 0} z·log(y − β), is read the same way (branchLogTermParts): it is how Trager's
// rational-root log part emits a constant residue c once R(z) is computed correctly over a lower
// field with a non-trivial derivation, and it is the identical function.
func (s *splitFibreProblem) isBranchLogTerm(lt LogTerm) bool {
	coeff, rep, ok := branchLogTermParts(lt)
	if !ok {
		return false
	}
	if !s.D.DerivRationalFunc(coeff).Simplify().IsZero() {
		return false
	}
	if rep.Var != s.y || rep.Degree() != 1 || !rep.LeadingCoeff().Simplify().IsOne() {
		return false
	}
	beta := rep.Const
	return beta == nil || (!rationalFuncHasVar(beta, s.t) && !rationalFuncHasVar(beta, s.y))
}

// branchLogTermParts returns the coefficient c and the argument v of a term that denotes c·log(v):
// either the plain term (Coeff, Argument), or a root sum Σ_{α·z + β = 0} z·log(v(z)) over a LINEAR
// CoeffPoly with no RootCoeffPoly, whose one root z0 = −β/α is free of z and is substituted into
// the argument. The sum over the roots of a linear polynomial has exactly one term, so both read
// the same function. ok = false for every other shape (an arctangent, a display-only flag, a root
// sum of degree ≥ 2, a root that still mentions z, a failed substitution).
func branchLogTermParts(lt LogTerm) (*polynomial.RationalFunc, *polynomial.PolyOverField, bool) {
	if lt.IsArctan || lt.IsArcsin || len(lt.VerifyAs) > 0 || lt.RootCoeffPoly != nil ||
		lt.ExplicitQuadratic || lt.ExplicitRootPair || lt.BaseFieldArgument {
		return nil, nil, false
	}
	if lt.CoeffPoly == nil {
		if lt.AlgArgument != nil || lt.Coeff == nil || lt.Coeff.IsZero() || lt.Argument == nil || lt.Argument.Rep == nil {
			return nil, nil, false
		}
		return lt.Coeff, lt.Argument.Rep, true
	}
	cp, arg := lt.CoeffPoly, lt.AlgArgument
	if cp.Degree() != 1 || cp.Var == "" || arg == nil || arg.IsZero() || arg.Var == cp.Var {
		return nil, nil, false
	}
	lead := cp.LeadingCoeff()
	if lead == nil || lead.IsZero() {
		return nil, nil, false
	}
	z0 := polynomial.NewRationalZero()
	if cp.Const != nil {
		z0 = cp.Const.Neg().Div(lead).Simplify()
	}
	if z0.IsZero() || rationalFuncHasVar(z0, cp.Var) {
		return nil, nil, false
	}
	atRoot := map[string]*polynomial.RationalFunc{cp.Var: z0}
	rep := polynomial.NewPolyOverFieldZero()
	if arg.Const != nil && !arg.Const.IsZero() {
		c, err := substituteRationalWithMap(arg.Const, atRoot)
		if err != nil || c == nil {
			return nil, nil, false
		}
		rep = rep.Add(polynomial.NewPolyOverFieldConst(c.Simplify()))
	}
	for t := arg.Head; t != nil; t = t.Next {
		c, err := substituteRationalWithMap(t.Coeff, atRoot)
		if err != nil || c == nil {
			return nil, nil, false
		}
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial(arg.Var, c.Simplify(), t.Exp))
	}
	if rep.IsZero() {
		return nil, nil, false
	}
	return z0, rep, true
}
