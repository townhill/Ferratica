package algebraic

import (
	"errors"
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// The algebraic part of the logarithmic case by the global approach: equation (E₃) of
// M. Bronstein, "Integration of elementary functions", J. Symbolic Computation 9 (1990) 117–173
// (pdf/Bronstein_Integration_of_Elementary_Functions_JSC_1990.pdf, PDF page N = journal page
// 116+N). Page numbers below are journal pages.
//
// SETTING (p.130). k is a differential field of characteristic 0 with x' = 1, θ is a logarithmic
// monomial over k (θ' = η'/η, η ∈ k), and K = k(θ, y) with y^n = a, a ∈ k[θ], so y is integral
// over k[θ]. The integral basis of K over k[θ] is Trager's radical basis (p.128, Trager 1984 p.30)
//
//	w_i = y^(i−1)/d_i,  d_i = Π_P P^⌊(i−1)·v_P(a)/n⌋,  i = 1..n,
//
// read off the squarefree factorization of a in θ over k (the formula of
// fastIntegralBasisSimpleRadical). w_1 = 1. Its derivatives are w_i' = (M_ii/E)·w_i with
// M_ij = 0 for i ≠ j and M_11 = 0 (Prop 1.19, p.131; p.146): M_ii/E = (i−1)/n·a'/a − d_i'/d_i.
//
// THE PROBLEM (E₃), p.142. Given a normal f ∈ C̄k(θ, y), find v ∈ k(θ, y), v_j ∈ C̄k and
// constants d_j with f = v' + Σ d_j·v_j'/v_j. By Prop 2.14 (p.143) a solution has
// v = Σ B_i w_i with B_i ∈ k[θ]. Writing f = Σ A_i w_i / U with U squarefree (Prop 1.18, p.131)
// and equating the coefficients of the w_i gives (S_log) and, for a radical, the decoupled
// system (S_log2) of p.146:
//
//	A_1/U = B_1' + Σ d_j v_j'/v_j,
//	A_i/U = B_i' + (M_ii/E)·B_i,   i = 2..n.
//
// Prop 2.15 (p.146): (E₃) has a solution iff (S_log2) has one with B_i ∈ k[θ], v_j ∈ C̄k,
// d_j ∈ C̄, and then v = Σ B_i w_i. The paper multiplies the A_i and U by E/(E, U) when E ∤ U;
// that changes no quotient A_i/U, so this file works with the quotients themselves.
//
// HOW EACH EQUATION IS SOLVED, with the transcendental machinery of package polynomial:
//   - i = 1. θ is primitive, so B_1 ∈ k[θ] gives B_1' ∈ k[θ] (Lemma 1.2) and v_j'/v_j ∈ C̄k: the
//     right side lies in C̄k[θ], whose intersection with k(θ) is k[θ]. If A_1/U ∉ k[θ] there is NO
//     solution (proved). Otherwise B_1 + Σ d_j log v_j is ∫(A_1/U), the integral of a polynomial in
//     a primitive monomial: polynomial.IntegratePrimitiveWithField, Bronstein's IntegratePrimitive
//     (Symbolic Integration I, 2nd ed., §5.8, box p.160, with IntegratePrimitivePolynomial and the
//     limited integration (5.13), p.158). Its q ∈ k[θ] and the rational part of the residual's
//     integral in k form B_1; the residual's logarithms are the d_j log v_j, v_j ∈ C̄k. A DECIDED
//     negative of that call (a certificate or a stated reason: Theorem 5.8.1, p.158, or the
//     subfield's own proof, p.136) proves that ∫(A_1/U) is not elementary over k(θ), and a solution
//     of the first equation would be an elementary integral: NO solution (proved). An unlabelled
//     negative or an error is a decline.
//   - i ≥ 2. A Risch differential equation B' + (M_ii/E)·B = A_i/U over k(θ):
//     polynomial.RischDEGeneral (the Chapter 6 driver, Symbolic Integration I p.181), whose
//     HasSolution = false is returned only when the driver PROVED there is no solution in k(θ),
//     hence none in k[θ]; an error (ErrRischDEUndecided) is a decline. A solution in k(θ) is
//     UNIQUE (see the precondition below), so a solution that is not in k[θ] proves that no
//     polynomial one exists.
//
// PRECONDITION, checked and not assumed: a has a squarefree layer A_m (in θ over k) of positive
// degree with gcd(m, n) = 1. Then
//
//	(a) y^n − a is irreducible over C̄k(θ) (Capelli, Lang, Algebra, Ch. VI §9 Thm 9.1, p.297: a is
//	    not a p-th power for any prime p | n, nor in −4F^4 when 4 | n, since p ∤ m);
//	(b) the places over A_m are totally ramified, while an algebraic constant-field extension is
//	    unramified (Stichtenoth, GTM 254, Thm 3.6.3, p.114), so k is algebraically closed in K: the
//	    regularity Bronstein assumes on p.128;
//	(c) for 2 ≤ i ≤ n, B' + (M_ii/E)·B = 0 has no nonzero solution in k(θ). Such a B gives
//	    (B·w_i)' = 0, so B·w_i = κ is a constant, κ^n = a^(i−1)·(B/d_i)^n is a constant of k(θ),
//	    i.e. lies in C, and v_P(a^(i−1)) = (i−1)·m ≡ 0 (mod n) at every P | A_m, impossible for
//	    0 < i−1 < n. Two solutions of the inhomogeneous equation therefore coincide.
//
// A radical failing the test is declined, never decided (CLAUDE.md §7: the test is sufficient, not
// necessary; the general case needs Const(K) and the homogeneous solutions decided by other means).
//
// OUTCOMES. Solved carries the B_i, the log terms (d_j, v_j), v = Σ B_i w_i, and an exact
// self-check: f − v' − Σ d_j v_j'/v_j = 0 in K by exact differentiation with the full derivation,
// reduced modulo the minimal polynomial (verifyIntegrationResultExactly). A candidate failing it is
// a decline. NoSolution carries the equation, the reason and the theorem, and is returned only when a
// sub-step PROVES it, the integrand is normal (Prop 2.15 rests on Prop 2.14, which needs a normal f),
// and the arithmetic of k(θ) is canonical (no algebraic constants and no algebraic generator below θ,
// where a representative can hide a zero). Everything else is Declined with a reason.
//
// CLAUDE.md §7 (scope, documented): only θ = log(η) (ExtensionLog) directly below y; only simple
// radicals y^n = a with a ∈ k[θ]; only fields whose k(θ) part is given (field non-nil). Not wired
// into the integration pipeline.

// GlobalAlgebraicPartStatus is the outcome of SolveLogarithmicGlobalAlgebraicPart.
type GlobalAlgebraicPartStatus int

const (
	// GlobalAlgebraicPartDeclined: nothing was decided. Reason says why.
	GlobalAlgebraicPartDeclined GlobalAlgebraicPartStatus = iota
	// GlobalAlgebraicPartSolved: (E₃) solved, and the solution checked exactly.
	GlobalAlgebraicPartSolved
	// GlobalAlgebraicPartNoSolution: (E₃) PROVED to have no solution. Equation, Reason and Theorem
	// carry the proof.
	GlobalAlgebraicPartNoSolution
)

func (s GlobalAlgebraicPartStatus) String() string {
	switch s {
	case GlobalAlgebraicPartSolved:
		return "solved"
	case GlobalAlgebraicPartNoSolution:
		return "no solution"
	default:
		return "declined"
	}
}

// GlobalAlgebraicPartResult is the typed outcome of SolveLogarithmicGlobalAlgebraicPart. Index i of
// the slices is the basis element w_(i+1) of the paper.
type GlobalAlgebraicPartResult struct {
	Status GlobalAlgebraicPartStatus

	// Basis is w_i = y^(i−1)/d_i (set whenever the setting was accepted).
	Basis *IntegralBasis
	// Coefficients are the quotients A_i/U ∈ k(θ) of f = Σ (A_i/U)·w_i.
	Coefficients []*polynomial.RationalFunc
	// LogDerivatives are the quotients M_ii/E = w_i'/w_i ∈ k(θ).
	LogDerivatives []*polynomial.RationalFunc

	// Solved: B_i ∈ k[θ], v = Σ B_i w_i, and the logarithmic terms Σ d_j log v_j with v_j ∈ C̄k.
	// A plain LogTerm has Coeff = d_j and Argument = v_j (constant in y); a root-sum LogTerm
	// (CoeffPoly set) is Σ_{CoeffPoly(z)=0} z·log(Argument(z)). ArctanTerms are real forms of
	// conjugate logarithm pairs, c·arctan(u) = (c/(2i))·log((1+iu)/(1−iu)) with u ∈ k.
	B           []*polynomial.RationalFunc
	V           *AlgebraicFunction
	LogTerms    []LogTerm
	ArctanTerms []*polynomial.RealLogTerm
	// Result is the same solution as an IntegrationResult with VerifiedExactly set.
	Result *IntegrationResult

	// NoSolution: the equation (1-based, as in (S_log2)) proved unsolvable, why, and the theorem.
	Equation int
	Reason   string
	Theorem  string
}

const globalAlgebraicPartTheorem = "Bronstein 1990, Prop 2.15 and (S_log2), p.146 (with Prop 2.14, p.143)"

// SolveLogarithmicGlobalAlgebraicPart solves (E₃), f = v' + Σ d_j v_j'/v_j, for a normal f in
// K = k(θ, y), y^n = a ∈ k[θ], θ = log(η) a monomial over k, by the global approach of Bronstein
// 1990 (Prop 2.15, p.146). f.Extension must be y^n − a over the base variable θ. D is the full
// derivation of k(θ) (θ and the generators of k), used for the exact self-check. field describes
// the tower: θ is its top extension (an ExtensionLog), or the extension directly below a top
// ExtensionAlgebraic for y. See the file comment for the three outcomes.
func SolveLogarithmicGlobalAlgebraicPart(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *GlobalAlgebraicPartResult {
	prob, why := newGlobalAlgebraicPartProblem(f, D, field)
	if prob == nil {
		return &GlobalAlgebraicPartResult{Status: GlobalAlgebraicPartDeclined, Reason: why}
	}
	return prob.solve()
}

// globalAlgebraicPartProblem carries one attempt, every field read off the caller's inputs.
type globalAlgebraicPartProblem struct {
	f      *AlgebraicFunction
	ext    *AlgebraicExtension
	D      *polynomial.DiffOperator      // full derivation, for the exact self-check
	field  *polynomial.DifferentialField // caller's field, for the self-check's zero tests
	kField *polynomial.DifferentialField // k(θ)
	kD     *polynomial.DiffOperator      // derivation of k(θ) for the polynomial package
	theta  string
	n      int
	// monomial is the kind of θ the caller asked for: ExtensionLog for (S_log2), ExtensionExp for
	// the exponential case (mixed_exponential_special_poles.go), which shares the radical basis.
	monomial polynomial.ExtensionType

	basis     *IntegralBasis
	radicand  *polynomial.PolyOverField  // a ∈ k[θ]
	dI        []*polynomial.RationalFunc // d_i
	dDeg      []int                      // deg_θ d_i
	coeffs    []*polynomial.RationalFunc // A_i/U
	logDerivs []*polynomial.RationalFunc // M_ii/E
	normal    bool
	// proofBlock is empty when a proved negative may be returned, else the reason it may not.
	proofBlock string
}

func newGlobalAlgebraicPartProblem(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*globalAlgebraicPartProblem, string) {
	return newRadicalMonomialProblem(f, D, field, polynomial.ExtensionLog)
}

// newRadicalMonomialProblem reads the radical setting y^n = a ∈ k[θ] for a monomial θ of the given
// kind: k(θ), the derivation, Trager's radical basis with its diagonal derivative matrix, and the
// coefficients of f in that basis.
func newRadicalMonomialProblem(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField,
	monomial polynomial.ExtensionType) (*globalAlgebraicPartProblem, string) {
	if f == nil || f.Rep == nil || f.Extension == nil || f.Extension.MinimalPoly == nil || D == nil || D.VarDeriv == nil {
		return nil, "missing input"
	}
	p := &globalAlgebraicPartProblem{f: f, ext: f.Extension, D: D, field: field, theta: f.Extension.BaseVar, monomial: monomial}
	if p.theta == "" || p.ext.ExtVar == "" || (f.Rep.Var != "" && f.Rep.Var != p.ext.ExtVar) {
		return nil, "the integrand is not a polynomial in the extension variable over the base variable"
	}
	steps := []func() string{p.setLowerField, p.setDerivation, p.setRadicalBasis, p.setCoefficients, p.setLogDerivatives}
	for _, step := range steps {
		if why := step(); why != "" {
			return nil, why
		}
	}
	p.normal = p.isNormal()
	return p, ""
}

// setLowerField finds k(θ) in the caller's field: θ = ext.BaseVar must be an ExtensionLog, either
// on top or directly below a top ExtensionAlgebraic for y.
func (p *globalAlgebraicPartProblem) setLowerField() string {
	if p.field == nil {
		return "no differential field describes k(θ)"
	}
	kf := p.field
	top := kf.GetTopExtension()
	if top != nil && top.Type == polynomial.ExtensionAlgebraic {
		if top.Var != p.ext.ExtVar {
			return fmt.Sprintf("the field's algebraic generator %s is not the integrand's %s", top.Var, p.ext.ExtVar)
		}
		kf = kf.GetSubField()
		top = kf.GetTopExtension()
	}
	if top == nil || top.Var != p.theta {
		return fmt.Sprintf("%s is not the top generator of the field below %s", p.theta, p.ext.ExtVar)
	}
	if top.Type != p.monomial {
		if p.monomial == polynomial.ExtensionExp {
			return fmt.Sprintf("%s is not an exponential (the exponential case of Bronstein 1990 needs θ = exp(η))", p.theta)
		}
		return fmt.Sprintf("%s is not a logarithm (the logarithmic case of Bronstein 1990 needs θ = log(η))", p.theta)
	}
	p.kField = kf
	switch {
	case p.field.HasAlgebraicConstants():
		p.proofBlock = "the constant field has algebraic constants, so its zero tests on representatives are not decisions"
	case fieldHasAlgebraicGeneratorBelow(kf):
		p.proofBlock = "k has an algebraic generator, so its zero tests on representatives are not decisions"
	}
	return ""
}

func fieldHasAlgebraicGeneratorBelow(kf *polynomial.DifferentialField) bool {
	for i := 0; i+1 < len(kf.Extensions); i++ {
		if kf.Extensions[i] != nil && kf.Extensions[i].Type == polynomial.ExtensionAlgebraic {
			return true
		}
	}
	return false
}

// setDerivation checks that D and the field's derivation agree on k(θ), and builds the derivation
// handed to the polynomial package (the field's, with D's declared constants).
func (p *globalAlgebraicPartProblem) setDerivation() string {
	fieldD := p.kField.DerivOp
	if fieldD == nil {
		return "the field has no derivation"
	}
	derivOf := func(op *polynomial.DiffOperator, v string) *polynomial.RationalFunc {
		if d, ok := op.VarDeriv[v]; ok && d != nil {
			return d
		}
		return polynomial.NewRationalZero()
	}
	vars := map[string]bool{}
	for v := range fieldD.VarDeriv {
		vars[v] = true
	}
	for v := range p.D.VarDeriv {
		if v != p.ext.ExtVar {
			vars[v] = true
		}
	}
	for v := range vars {
		if !derivOf(fieldD, v).Sub(derivOf(p.D, v)).Simplify().IsZero() {
			return fmt.Sprintf("D(%s) differs between the derivation and the field", v)
		}
	}
	p.kD = fieldD.Clone()
	for v, isConst := range p.D.ConstantVars {
		if p.kD.ConstantVars == nil {
			p.kD.ConstantVars = map[string]bool{}
		}
		p.kD.ConstantVars[v] = isConst
	}
	return ""
}

// setRadicalBasis reads y^n = a off the minimal polynomial, checks a ∈ k[θ] and the precondition,
// and builds Trager's radical basis w_i = y^(i−1)/d_i (p.128).
func (p *globalAlgebraicPartProblem) setRadicalBasis() string {
	F := p.ext.MinimalPoly
	n := F.Degree()
	if F.Var != p.ext.ExtVar || n < 2 || F.Head == nil || F.Head.Exp != n || F.Head.Next != nil ||
		F.Head.Coeff == nil || !F.Head.Coeff.Simplify().IsOne() || F.Const == nil || F.Const.IsZero() {
		return "the minimal polynomial is not y^n − a"
	}
	a := F.Const.Neg().Simplify()
	if polyMVContainsVar(a.Num, p.ext.ExtVar) || polyMVContainsVar(a.Den, p.ext.ExtVar) {
		return "the radicand involves the extension variable"
	}
	aPoly, isPoly, err := globalPartPolynomialInMonomial(a, p.theta)
	if err != nil {
		return fmt.Sprintf("the radicand could not be read in k[%s]: %v", p.theta, err)
	}
	if !isPoly {
		return fmt.Sprintf("y is not integral over k[%s] (the radicand has a denominator in %s; p.130)", p.theta, p.theta)
	}
	layers, err := polynomial.Squarefree(aPoly)
	if err != nil {
		return fmt.Sprintf("squarefree factorization of the radicand failed: %v", err)
	}
	if !radicandHasCoprimeLayer(layers, n) {
		return fmt.Sprintf("no squarefree layer of the radicand has multiplicity prime to %d, so irreducibility, regularity and the uniqueness of the radical equations are not certified (CLAUDE.md §7)", n)
	}
	p.n = n
	p.radicand = aPoly
	return p.buildRadicalBasis(layers)
}

// radicandHasCoprimeLayer reports a layer A_m of positive θ-degree with gcd(m, n) = 1.
func radicandHasCoprimeLayer(layers []*polynomial.PolyOverField, n int) bool {
	for m := 1; m < len(layers); m++ {
		if layers[m] != nil && layers[m].Degree() > 0 && new(big.Int).GCD(nil, nil, big.NewInt(int64(m)), big.NewInt(int64(n))).Int64() == 1 {
			return true
		}
	}
	return false
}

func (p *globalAlgebraicPartProblem) buildRadicalBasis(layers []*polynomial.PolyOverField) string {
	one := polynomial.NewRationalOne()
	p.dI = make([]*polynomial.RationalFunc, p.n)
	p.dDeg = make([]int, p.n)
	elems := make([]*AlgebraicFunction, p.n)
	for i := 0; i < p.n; i++ {
		di := polynomial.NewPolyOverFieldConst(one)
		for m := 1; m < len(layers); m++ {
			if e := (i * m) / p.n; e > 0 && layers[m] != nil && layers[m].Degree() > 0 {
				di = di.Mul(polynomial.PolyPow(layers[m], e))
			}
		}
		diRF, err := polyOverFieldToRationalFuncExact(di)
		if err != nil || diRF == nil || diRF.IsZero() {
			return "the basis denominator d_i could not be formed"
		}
		p.dI[i] = diRF.Simplify()
		p.dDeg[i] = di.Degree()
		yPow := polynomial.NewPolyOverFieldMonomial(p.ext.ExtVar, p.dI[i].Inv(), i)
		if i == 0 {
			yPow = polynomial.NewPolyOverFieldConst(p.dI[i].Inv())
		}
		elems[i] = NewAlgebraicFunction(yPow, p.ext)
	}
	p.basis = &IntegralBasis{Elements: elems, Extension: p.ext, Degree: p.n}
	return ""
}

// setCoefficients writes f = Σ (A_i/U)·w_i: with f = Σ f_j y^j, A_(j+1)/U = f_j·d_(j+1).
func (p *globalAlgebraicPartProblem) setCoefficients() string {
	coeffs, why := p.components(p.f)
	p.coeffs = coeffs
	return why
}

// components returns the coefficients of g in the radical basis: g = Σ c_i·w_i.
func (p *globalAlgebraicPartProblem) components(g *AlgebraicFunction) ([]*polynomial.RationalFunc, string) {
	if g == nil || g.Rep == nil || (g.Rep.Var != "" && g.Rep.Var != p.ext.ExtVar) {
		return nil, "the function is not a polynomial in the extension variable"
	}
	fj := coeffsFromPoly(g.Rep, p.n)
	coeffs := make([]*polynomial.RationalFunc, p.n)
	for j := 0; j < p.n; j++ {
		c := fj[j]
		if polyMVContainsVar(c.Num, p.ext.ExtVar) || polyMVContainsVar(c.Den, p.ext.ExtVar) {
			return nil, "a coefficient of the integrand involves the extension variable"
		}
		coeffs[j] = c.Mul(p.dI[j]).Simplify()
	}
	return coeffs, ""
}

// setLogDerivatives computes M_ii/E = w_i'/w_i from the exact derivative D(w_i) in K, and checks
// that it is diagonal (M_ij = 0 for i ≠ j, M_11 = 0; p.146).
func (p *globalAlgebraicPartProblem) setLogDerivatives() string {
	p.logDerivs = make([]*polynomial.RationalFunc, p.n)
	p.logDerivs[0] = polynomial.NewRationalZero()
	for i := 1; i < p.n; i++ {
		dw, err := p.basis.Elements[i].Deriv(p.D)
		if err != nil || dw == nil {
			return fmt.Sprintf("D(w_%d) could not be computed", i+1)
		}
		coeffs := coeffsFromPoly(dw.Rep, p.n)
		for j, c := range coeffs {
			if j != i && !c.Simplify().IsZero() {
				return fmt.Sprintf("D(w_%d) is not a multiple of w_%d (M_ij ≠ 0)", i+1, i+1)
			}
		}
		p.logDerivs[i] = coeffs[i].Mul(p.dI[i]).Simplify()
	}
	return ""
}

// isNormal is Prop 1.18 (p.131): f is normal iff its canonical denominator U is squarefree, i.e.
// iff every coefficient A_i/U has a squarefree denominator in θ over k (U is their lcm).
func (p *globalAlgebraicPartProblem) isNormal() bool {
	return p.componentsNormal(p.coeffs)
}

// componentsNormal is isNormal for the given basis coefficients.
func (p *globalAlgebraicPartProblem) componentsNormal(coeffs []*polynomial.RationalFunc) bool {
	for _, c := range coeffs {
		den, err := polynomial.PolyMVToPolyOverFieldSafe(c.Den, p.theta)
		if err != nil || den == nil {
			return false
		}
		if den.Degree() <= 1 {
			continue
		}
		layers, err := polynomial.Squarefree(den)
		if err != nil {
			return false
		}
		for m := 2; m < len(layers); m++ {
			if layers[m] != nil && layers[m].Degree() > 0 {
				return false
			}
		}
	}
	return true
}

// globalPartPolynomialInMonomial returns r as an element of k[θ] when it is one: the numerator is
// divided by the denominator in k[θ] (Euclidean division over the field k) and the remainder must
// vanish. isPoly = false is exact: r ∉ k[θ].
func globalPartPolynomialInMonomial(r *polynomial.RationalFunc, theta string) (*polynomial.PolyOverField, bool, error) {
	if r == nil || r.IsZero() {
		return polynomial.NewPolyOverFieldZero(), true, nil
	}
	num, err := polynomial.PolyMVToPolyOverFieldSafe(r.Num, theta)
	if err != nil {
		return nil, false, err
	}
	den, err := polynomial.PolyMVToPolyOverFieldSafe(r.Den, theta)
	if err != nil {
		return nil, false, err
	}
	if den == nil || den.IsZero() {
		return nil, false, errors.New("zero denominator")
	}
	q, rem, err := polynomial.PolyDivide(num, den)
	if err != nil {
		return nil, false, err
	}
	if !polyOverFieldVanishes(rem) {
		return nil, false, nil
	}
	return q, true, nil
}

func polyOverFieldVanishes(p *polynomial.PolyOverField) bool {
	if p == nil {
		return true
	}
	if p.Const != nil && !p.Const.Simplify().IsZero() {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.Simplify().IsZero() {
			return false
		}
	}
	return true
}

// globalEquationOutcome is the verdict on one equation of (S_log2).
type globalEquationOutcome struct {
	b       *polynomial.RationalFunc // B_i ∈ k[θ] when solved
	logs    []LogTerm                // the d_j log v_j (first equation only)
	arctans []*polynomial.RealLogTerm
	solved  bool
	proved  bool   // no solution, proved
	reason  string // why (proof or decline)
	theorem string // the theorem behind a proof
}

func (p *globalAlgebraicPartProblem) solve() *GlobalAlgebraicPartResult {
	base := &GlobalAlgebraicPartResult{Basis: p.basis, Coefficients: p.coeffs, LogDerivatives: p.logDerivs}
	if !p.normal {
		base.Status, base.Reason = GlobalAlgebraicPartDeclined,
			"the integrand is not normal: its canonical denominator is not squarefree (Prop 1.18, p.131); Prop 2.15 needs a normal integrand (run Hermite reduction first)"
		return base
	}
	outcomes := make([]globalEquationOutcome, p.n)
	firstDecline := -1
	// The equations are independent: one proved unsolvable equation proves (S_log2) unsolvable,
	// even when another one was declined.
	for i := 0; i < p.n; i++ {
		if i == 0 {
			outcomes[i] = p.solvePrimitiveEquation()
		} else {
			outcomes[i] = p.solveRadicalEquation(i)
		}
		if outcomes[i].proved {
			return p.noSolution(base, i, outcomes[i])
		}
		if !outcomes[i].solved && firstDecline < 0 {
			firstDecline = i
		}
	}
	if firstDecline >= 0 {
		base.Status = GlobalAlgebraicPartDeclined
		base.Reason = fmt.Sprintf("equation %d of (S_log2): %s", firstDecline+1, outcomes[firstDecline].reason)
		return base
	}
	return p.assemble(base, outcomes)
}

// noSolution returns a proved negative, or a decline when proofs are blocked for this field.
func (p *globalAlgebraicPartProblem) noSolution(base *GlobalAlgebraicPartResult, i int, o globalEquationOutcome) *GlobalAlgebraicPartResult {
	if p.proofBlock != "" {
		base.Status = GlobalAlgebraicPartDeclined
		base.Reason = fmt.Sprintf("equation %d of (S_log2) looked unsolvable (%s), but %s", i+1, o.reason, p.proofBlock)
		return base
	}
	base.Status = GlobalAlgebraicPartNoSolution
	base.Equation = i + 1
	base.Reason = o.reason
	base.Theorem = o.theorem + "; hence (E₃) has no solution by " + globalAlgebraicPartTheorem
	return base
}

// solvePrimitiveEquation is the first equation of (S_log2): A_1/U = B_1' + Σ d_j v_j'/v_j.
func (p *globalAlgebraicPartProblem) solvePrimitiveEquation() globalEquationOutcome {
	c := p.coeffs[0]
	poly, isPoly, err := globalPartPolynomialInMonomial(c, p.theta)
	if err != nil {
		return globalEquationOutcome{reason: fmt.Sprintf("A_1/U could not be read in k[%s]: %v", p.theta, err)}
	}
	if !isPoly {
		return globalEquationOutcome{proved: true,
			reason:  fmt.Sprintf("A_1/U = %v is not in k[%s], while B_1' + Σ d_j v_j'/v_j lies in C̄k[%s] for B_1 ∈ k[%s] and v_j ∈ C̄k", c, p.theta, p.theta, p.theta),
			theorem: "Bronstein 1990, Lemma 1.2 (θ primitive: B' ∈ k[θ] for B ∈ k[θ]), and k(θ) ∩ C̄k[θ] = k[θ]"}
	}
	if polyOverFieldVanishes(poly) {
		return globalEquationOutcome{solved: true, b: polynomial.NewRationalZero()}
	}
	res, err := polynomial.IntegratePrimitiveWithField(poly, polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), p.kD, p.kField)
	if err != nil || res == nil {
		return globalEquationOutcome{reason: fmt.Sprintf("IntegratePrimitive did not decide ∫A_1/U: %v", errOrNilGlobal(err))}
	}
	if !res.Elementary {
		return primitiveNegative(res)
	}
	return p.primitiveSolution(res)
}

// primitiveNegative classifies IntegratePrimitive's negative: a proof only with a certificate or a
// stated reason (its decided negatives), otherwise a decline.
func primitiveNegative(res *polynomial.IntegratePrimitiveResult) globalEquationOutcome {
	proof := res.NonElementaryReason
	if proof == "" && res.Certificate != nil {
		proof = res.Certificate.String()
	}
	if proof == "" {
		return globalEquationOutcome{reason: "IntegratePrimitive returned a negative without a proof"}
	}
	return globalEquationOutcome{proved: true,
		reason:  "∫A_1/U is not elementary over k(θ), while a solution (B_1, d_j, v_j) would be an elementary integral: " + proof,
		theorem: "Bronstein, Symbolic Integration I, §5.8 (IntegratePrimitive, p.160; Thm 5.8.1, p.158)"}
}

// primitiveSolution reads B_1 and the d_j log v_j off IntegratePrimitive's elementary result.
func (p *globalAlgebraicPartProblem) primitiveSolution(res *polynomial.IntegratePrimitiveResult) globalEquationOutcome {
	if len(res.LogParts) > 0 {
		return globalEquationOutcome{reason: "IntegratePrimitive returned logarithms in θ for a polynomial integrand"}
	}
	g, err := polyOverFieldFracToRationalFuncExact(res.GNum, res.GDen)
	if err != nil || g == nil {
		return globalEquationOutcome{reason: "the polynomial part of ∫A_1/U could not be converted"}
	}
	gPoly, isPoly, err := globalPartPolynomialInMonomial(g.Simplify(), p.theta)
	if err != nil || !isPoly {
		return globalEquationOutcome{reason: "the polynomial part of ∫A_1/U is not in k[θ]"}
	}
	b1, err := polyOverFieldToRationalFuncExact(gPoly)
	if err != nil {
		return globalEquationOutcome{reason: "B_1 could not be converted"}
	}
	out := globalEquationOutcome{solved: true, b: b1.Simplify()}
	if res.BaseResult == nil {
		return out
	}
	conv, why := baseFieldResultOnExtension(res.BaseResult, p.ext, "residual")
	if conv == nil {
		return globalEquationOutcome{reason: why}
	}
	if rp := conv.RationalPart; rp != nil && rp.Rep != nil && !rp.Rep.IsZero() {
		if rp.Rep.Head != nil || rp.Rep.Const == nil {
			return globalEquationOutcome{reason: "the residual's rational part is not in k"}
		}
		out.b = out.b.Add(rp.Rep.Const).Simplify()
	}
	for _, lt := range conv.LogTerms {
		if !p.argumentInLowerField(lt.Argument) {
			return globalEquationOutcome{reason: "a logarithm of the residual's integral is not in C̄k"}
		}
	}
	for _, at := range conv.ArctanTerms {
		if at.Arg == nil || polyMVContainsVar(at.Arg.Num, p.theta) || polyMVContainsVar(at.Arg.Den, p.theta) {
			return globalEquationOutcome{reason: "an arctangent of the residual's integral is not over k"}
		}
	}
	out.logs, out.arctans = conv.LogTerms, conv.ArctanTerms
	return out
}

// argumentInLowerField reports v ∈ C̄k: constant in y and free of θ.
func (p *globalAlgebraicPartProblem) argumentInLowerField(v *AlgebraicFunction) bool {
	if v == nil || v.Rep == nil || v.Rep.Head != nil || v.Rep.Const == nil {
		return false
	}
	r := v.Rep.Const
	return !polyMVContainsVar(r.Num, p.theta) && !polyMVContainsVar(r.Den, p.theta)
}

// solveRadicalEquation is equation i+1 ≥ 2 of (S_log2): A_i/U = B_i' + (M_ii/E)·B_i.
func (p *globalAlgebraicPartProblem) solveRadicalEquation(i int) globalEquationOutcome {
	c, g := p.coeffs[i], p.logDerivs[i]
	if c.IsZero() {
		// The unique solution in k(θ) is 0 (precondition (c)).
		return globalEquationOutcome{solved: true, b: polynomial.NewRationalZero()}
	}
	res, err := polynomial.RischDEGeneral(g, c, p.kD, p.kField, p.theta)
	if err != nil || res == nil {
		return globalEquationOutcome{reason: fmt.Sprintf("RischDEGeneral did not decide B' + (%v)B = %v: %v", g, c, errOrNilGlobal(err))}
	}
	if !res.HasSolution {
		return globalEquationOutcome{proved: true,
			reason:  fmt.Sprintf("B' + (%v)·B = %v has no solution in k(%s), hence none in k[%s]", g, c, p.theta, p.theta),
			theorem: "Bronstein, Symbolic Integration I, Ch.6 (RischDE driver, p.181), decided by polynomial.RischDEGeneral"}
	}
	y := res.Y
	if y == nil {
		y = polynomial.NewRationalZero()
	}
	residual := p.kD.DerivRationalFunc(y).Add(g.Mul(y)).Sub(c).Simplify()
	if !residual.IsZero() && !polynomial.IsZeroInField(residual, p.kField) {
		return globalEquationOutcome{reason: "RischDEGeneral's solution does not satisfy the equation"}
	}
	poly, isPoly, err := globalPartPolynomialInMonomial(y.Simplify(), p.theta)
	if err != nil {
		return globalEquationOutcome{reason: fmt.Sprintf("the solution could not be read in k[%s]: %v", p.theta, err)}
	}
	if !isPoly {
		return globalEquationOutcome{proved: true,
			reason:  fmt.Sprintf("the unique solution %v of B' + (%v)·B = %v in k(%s) is not in k[%s]", y, g, c, p.theta, p.theta),
			theorem: "uniqueness: the homogeneous equation has no nonzero solution in k(θ) (precondition (c), radicand multiplicity prime to n)"}
	}
	b, err := polyOverFieldToRationalFuncExact(poly)
	if err != nil {
		return globalEquationOutcome{reason: "B_i could not be converted"}
	}
	return globalEquationOutcome{solved: true, b: b.Simplify()}
}

// assemble forms v = Σ B_i w_i and the result, and accepts it only after the exact self-check
// f − v' − Σ d_j v_j'/v_j = 0 in K.
func (p *globalAlgebraicPartProblem) assemble(base *GlobalAlgebraicPartResult, outcomes []globalEquationOutcome) *GlobalAlgebraicPartResult {
	v := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), p.ext)
	bs := make([]*polynomial.RationalFunc, p.n)
	for i, o := range outcomes {
		bs[i] = o.b
		if !o.b.IsZero() {
			v = v.Add(p.basis.Elements[i].Scale(o.b))
		}
	}
	logs, arctans := outcomes[0].logs, outcomes[0].arctans
	res := &IntegrationResult{RationalPart: v, LogTerms: logs, ArctanTerms: arctans, IsElementary: true}
	if !verifyIntegrationResultExactly(p.f, res, p.basis, p.D, p.field) {
		base.Status = GlobalAlgebraicPartDeclined
		base.Reason = "the assembled solution failed the exact self-check f − v' − Σ d_j v_j'/v_j = 0"
		return base
	}
	res.VerifiedExactly = true
	base.Status = GlobalAlgebraicPartSolved
	base.B, base.V, base.LogTerms, base.ArctanTerms, base.Result = bs, v, logs, arctans, res
	return base
}

func errOrNilGlobal(err error) error {
	if err == nil {
		return errors.New("no result")
	}
	return err
}
