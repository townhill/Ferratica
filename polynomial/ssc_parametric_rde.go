package polynomial

import (
	"fmt"
	"strings"
)

// Theorem A.1(b) of Singer-Saunders-Caviness, p. 986, as section 7 consumes it.
//
// Source images: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_20.png (journal p. 985) for the
// call site and _Page_21.png (p. 986) for the theorem.
//
//	(b) Let f, g_i, i = 1, ..., m be elements of F. Then one can find, in a finite number of
//	steps h_1, ..., h_r in F and a set L of linear equations in m + r variables with
//	coefficients in K, such that y' + fy = sum_{i=1}^m c_i g_i holds for y in F and c_i in K
//	if and only if y = sum_{i=1}^r y_i h_i where y_i are elements of K and
//	c_1, ..., c_m, y_1, ..., y_r satisfy L.
//
// WHERE SECTION 7 USES IT (p. 985). After expanding gamma in powers of the top monomial theta
// and equating coefficients, each nonzero power j yields
//
//	B_j' + j u' B_j = A_j - sum_i d_i C_ij
//
// with the B_j in the field and the d_i undetermined constants. The paper: "This can be done
// using [RISC69, Main Theorem, part (b)]. Note that a solution is uniquely determined if it
// exists." That uniqueness is why section 7 needs only a PARTICULAR solution, not the full
// linear system -- ParametricRischDEParticular below -- while ParametricRischDESystem returns
// the (h_i, L) pair that Theorem A.1(b) actually states.
//
// IMPLEMENTATION NOTE. The chain is Bronstein's section 7.1 end to end: normal part (p. 219),
// special part (pp. 220-222, sscParamRdeSpecialDenomExp), gcd normalization, LinearConstraints
// and ConstantSystem (pp. 222-226), degree bound (pp. 227-229), and the ParSPDE loop down to
// deg a = 0 (pp. 230-231) before ParamPolyRischDE. The polynomial half lives in
// ssc_param_poly_reduce.go.
//
// Two repository pieces are deliberately NOT used, because they are stricter or looser than the
// book: ParamRdeNormalDenominator insists that b and the G_i come out polynomial, which fails
// exactly when a special denominator is present (only its factor computation is shared); and
// ParamRdeBoundDegreeProper settles undecidable cancellation cases with a GUESSED bound. The
// bound here decides the cancellation test exactly over Q(x) (sscLogDerivativeShift) and refuses
// otherwise.
//
// History: the first version searched k[t] only, skipped the special step, the gcd step and the
// linear constraints, and refused every deg a > 0 case after one ParSPDE. It reported "no
// solution" for equations whose only solutions carry negative powers of t, a false negative in
// the erf decision (Ferratica-wflm.13).

// ParametricRischDESystem is the (h_i, L) pair of Theorem A.1(b): a basis for the solution
// space together with the linear constraints tying the parameters to the basis coefficients.
type ParametricRischDESystem struct {
	// Basis are the h_1, ..., h_r of Theorem A.1(b), elements of the field.
	Basis []*RationalFunc

	// Constraints is the system L. A tuple (c_1, ..., c_m, y_1, ..., y_r) satisfies L exactly
	// when it is in the kernel of this matrix, and then y = sum_i y_i h_i solves the equation.
	// A nil matrix means there are no constraints beyond the basis itself.
	Constraints *RFMatrix

	// NumParameters is m, the number of c_i.
	NumParameters int
}

// ErrParametricRischDEUnsupported reports a shape of the parametric Risch differential equation
// that this assembly does not yet reduce.
//
// DOCUMENTED INCOMPLETENESS (CLAUDE.md section 7). It is returned instead of "no solution" so a
// caller can never read an unreduced case as a proof that no solution exists. Section 7 would
// then report erf-non-elementary on a case it never decided.
type ErrParametricRischDEUnsupported struct {
	Stage  string
	Detail string
}

func (e *ErrParametricRischDEUnsupported) Error() string {
	return fmt.Sprintf(
		"parametric Risch DE: %s is not reduced by this assembly (%s); "+
			"this is an incompleteness, not a proof that no solution exists", e.Stage, e.Detail)
}

// ParametricRischDESystem solves, in the sense of Theorem A.1(b),
//
//	Dy + f*y = sum_{i=1}^m c_i g_i
//
// for y in k(t) and constants c_i, returning a basis for the solution space and the constraints.
//
// A non-parametric right-hand side is folded in by the caller as an extra g_i whose c_i is then
// pinned to 1; ParametricRischDEParticular does exactly that.
func ParametricRischDESystemFor(
	f *RationalFunc,
	gList []*RationalFunc,
	D *DiffOperator,
	fieldVar string,
	field *DifferentialField,
) (*ParametricRischDESystem, error) {
	if D == nil {
		return nil, fmt.Errorf("ParametricRischDESystemFor: nil derivation")
	}
	if fieldVar == "" {
		return nil, fmt.Errorf("ParametricRischDESystemFor: empty field variable")
	}
	if f == nil {
		f = rationalZero
	}
	if len(gList) == 0 {
		return nil, fmt.Errorf("ParametricRischDESystemFor: no right-hand side terms")
	}

	// The chain below is Bronstein's section 7.1 in order, read off Bronstein/Chapter 7,
	// printed pp. 218-229: weak-normalization precondition -> normal part of the denominator
	// (p. 219) -> special part (pp. 220-222) -> gcd(a, b) = 1 (p. 222) -> linear constraints on
	// the constants (p. 223) reduced to constant coefficients (ConstantSystem, p. 225) -> degree
	// bound (pp. 227-229) -> the polynomial parametric equation.
	//
	// An earlier version skipped the special part, the gcd step and the linear constraints. It
	// therefore searched only k[t] where Bronstein's contract is k<t> -- which for hyperexponential
	// t is k[t, 1/t] -- and reported "no solution" for equations whose only solutions carry a
	// negative power of t. That produced a false negative in the erf decision procedure
	// (Ferratica-wflm.13).

	// Step 0: ParamRdeNormalDenominator presupposes f weakly normalized (Theorem 6.1.1): no normal
	// SIMPLE pole of f with a positive-integer residue. Weak normalization is not implemented here,
	// so any simple normal pole is refused. The erf decision procedure always passes f = j*u', a
	// derivative, and a derivative of a rational function has no simple poles at all.
	simplePole, err := sscHasSimpleNormalPole(f, D, fieldVar)
	if err != nil {
		return nil, &ErrParametricRischDEUnsupported{Stage: "weak normalization", Detail: err.Error()}
	}
	if simplePole {
		return nil, &ErrParametricRischDEUnsupported{
			Stage:  "weak normalization",
			Detail: "f has a simple normal pole, and weak normalization is not implemented"}
	}

	// Step 1: normal part of the denominator, with the output TYPES the book states on p. 219:
	// a, h in k[t], b in k<t>, G_i in k(t). The repository's ParamRdeNormalDenominator insists
	// that b and the G_i be polynomials, which is stricter than the contract and fails exactly
	// when a special denominator is present; the factor computation is shared with it.
	dN, hN, err := paramRdeNormalDenominatorFactors(f, rationalZero, gList, D, fieldVar)
	if err != nil {
		return nil, &ErrParametricRischDEUnsupported{Stage: "normal denominator", Detail: err.Error()}
	}
	a := normalizePolyOverFieldInput(dN.Mul(hN))
	if a.IsZero() {
		return nil, &ErrParametricRischDEUnsupported{Stage: "normal denominator", Detail: "a is zero"}
	}
	DhN, err := D.DerivPolyOverField(hN)
	if err != nil {
		return nil, &ErrParametricRischDEUnsupported{Stage: "normal denominator", Detail: err.Error()}
	}
	dNRF, err := polyOverFieldToRF(dN)
	if err != nil {
		return nil, err
	}
	hNRF, err := polyOverFieldToRF(hN)
	if err != nil {
		return nil, err
	}
	DhNRF, err := polyOverFieldToRF(DhN)
	if err != nil {
		return nil, err
	}
	bNormal := dNRF.Mul(hNRF).Mul(f).Sub(dNRF.Mul(DhNRF)).Simplify()
	gScale := dNRF.Mul(hNRF).Mul(hNRF).Simplify()
	gNormal := make([]*RationalFunc, len(gList))
	for i, gi := range gList {
		if gi == nil {
			gi = rationalZero
		}
		gNormal[i] = gScale.Mul(gi).Simplify()
	}

	// Step 2: special part of the denominator (pp. 220-222).
	kind, eta := sscMonomialKind(D, fieldVar)
	var aBar, bBar, hS *PolyOverField
	var gBar []*RationalFunc
	switch kind {
	case sscMonomialPrimitive:
		// "If Dt in k, then every squarefree polynomial is normal, so k<t> = k[t]" (p. 220).
		aBar = a
		bBar, err = rationalToPolyOverFieldExact(bNormal, fieldVar)
		if err != nil {
			return nil, &ErrParametricRischDEUnsupported{
				Stage:  "special denominator",
				Detail: fmt.Sprintf("b = %s should lie in k[t] for a primitive t", bNormal.String())}
		}
		gBar = gNormal
		hS = NewPolyOverFieldConst(rationalOne)
	case sscMonomialHyperexponential:
		aBar, bBar, gBar, hS, err = sscParamRdeSpecialDenomExp(a, bNormal, gNormal, eta, D, fieldVar)
		if err != nil {
			return nil, err
		}
	default:
		return nil, &ErrParametricRischDEUnsupported{
			Stage:  "special denominator",
			Detail: fmt.Sprintf("%s is neither primitive nor hyperexponential", fieldVar)}
	}

	// Steps 3-6: gcd normalization, linear constraints, degree bound, the parametric SPDE loop and
	// the polynomial parametric equation (pp. 222-233), on r in k[t].
	poly, err := sscSolvePolynomialParamRDE(aBar, bBar, gBar, D, fieldVar, kind, eta, field)
	if err != nil {
		return nil, err
	}

	// Step 7: map back. y = r / (h_normal * h_special), since q = y*h_normal (p. 219) and
	// r = q*h_special (p. 221).
	hSRF, err := polyOverFieldToRF(hS)
	if err != nil {
		return nil, err
	}
	backScale := hNRF.Mul(hSRF).Simplify()
	basis := make([]*RationalFunc, 0, len(poly.basis))
	for _, h := range poly.basis {
		hRF, err := polyOverFieldToRF(h)
		if err != nil {
			return nil, fmt.Errorf("ParametricRischDESystemFor: embedding a basis element: %w", err)
		}
		basis = append(basis, hRF.Div(backScale).Simplify())
	}

	return &ParametricRischDESystem{
		Basis:         basis,
		Constraints:   poly.constraints,
		NumParameters: len(gList),
	}, nil
}

// polyOverFieldAsConstant reports whether p is a degree-zero polynomial and returns its
// coefficient, which is an element of the coefficient field (not necessarily a rational number).
func polyOverFieldAsConstant(p *PolyOverField) (*RationalFunc, bool) {
	p = normalizePolyOverFieldInput(p)
	if p.Degree() > 0 {
		return nil, false
	}
	c := coeffAtPolyOverField(p, 0)
	if c == nil {
		return rationalZero, true
	}
	return c.Simplify(), true
}

// dividePolyOverFieldByRF divides every coefficient of p by the field element c.
func dividePolyOverFieldByRF(p *PolyOverField, c *RationalFunc, fieldVar string) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if c == nil || c.IsZero() {
		return nil, fmt.Errorf("dividePolyOverFieldByRF: division by zero")
	}
	if c.IsOne() {
		return p, nil
	}
	out := NewPolyOverFieldZero()
	for i := 0; i <= p.Degree(); i++ {
		coeff := coeffAtPolyOverField(p, i)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(fieldVar, coeff.Div(c).Simplify(), i))
	}
	return out, nil
}

// ParametricRischDEParticular decides the equation section 7 actually poses (p. 985),
//
//	B' + f*B = A - sum_i d_i C_i,
//
// returning one solution: the element B and the constants d_i. The paper notes that "a solution
// is uniquely determined if it exists", which is why a particular solution is enough here and
// the full linear system of Theorem A.1(b) is not needed at the call site.
//
// The fixed right-hand side A is folded in as an extra parameter pinned to 1, which is the same
// device the repository's own RischDEParametric uses.
func ParametricRischDEParticular(
	f, A *RationalFunc,
	C []*RationalFunc,
	D *DiffOperator,
	fieldVar string,
	field *DifferentialField,
) (B *RationalFunc, d []*RationalFunc, ok bool, err error) {
	if A == nil {
		A = rationalZero
	}
	gList := make([]*RationalFunc, 0, len(C)+1)
	gList = append(gList, A)
	for _, c := range C {
		if c == nil {
			c = rationalZero
		}
		gList = append(gList, rationalZero.Sub(c).Simplify())
	}

	sys, err := ParametricRischDESystemFor(f, gList, D, fieldVar, field)
	if err != nil {
		return nil, nil, false, err
	}
	// An empty basis is NOT "no solution": it means y = 0 is the only candidate, and y = 0 still
	// solves the equation whenever A = sum d_i C_i. Only the constraints can say which.
	if sys == nil || sys.Constraints == nil {
		return nil, nil, false, &ErrParametricRischDEUnsupported{
			Stage: "particular solution", Detail: "no constraint system was returned"}
	}

	m := sys.NumParameters
	r := len(sys.Basis)
	if sys.Constraints.Cols != m+r {
		return nil, nil, false, fmt.Errorf(
			"ParametricRischDEParticular: constraint matrix has %d columns, want m+r = %d",
			sys.Constraints.Cols, m+r)
	}

	// With no constraint rows every (c, y) solves the equation, including c_0 = 1: the d_i are
	// then not determined, which cannot happen for a well-posed instance.
	if sys.Constraints.Rows == 0 {
		return nil, nil, false, &ErrParametricRischDEUnsupported{
			Stage:  "particular solution",
			Detail: "the basis carries no constraints, so the parameters are not determined"}
	}

	// Solve L * (c_0, ..., c_{m-1}, y_1, ..., y_r)^T = 0 with c_0 pinned to 1. Moving the pinned
	// column to the right-hand side turns it into an ordinary inhomogeneous system in the
	// remaining m + r - 1 unknowns.
	rows := sys.Constraints.Rows
	var sol []*RationalFunc
	if m+r-1 == 0 {
		// Nothing left to solve for: the system is consistent iff every pinned entry is zero.
		for i := 0; i < rows; i++ {
			if !sys.Constraints.Get(i, 0).Simplify().IsZero() {
				return nil, nil, false, nil
			}
		}
	} else {
		aug := NewRFMatrix(rows, m+r) // (m+r-1) unknowns plus one right-hand side column
		for i := 0; i < rows; i++ {
			for j := 1; j < m+r; j++ {
				aug.Set(i, j-1, sys.Constraints.Get(i, j))
			}
			aug.Set(i, m+r-1, rationalZero.Sub(sys.Constraints.Get(i, 0)).Simplify())
		}
		var solveErr error
		sol, solveErr = SolveLinearSystemAugmented(aug)
		if solveErr != nil {
			if strings.Contains(solveErr.Error(), "inconsistent") {
				// A proven negative: no constants satisfy the constraints with c_0 = 1.
				return nil, nil, false, nil
			}
			return nil, nil, false, fmt.Errorf("ParametricRischDEParticular: %w", solveErr)
		}
		if len(sol) != m+r-1 {
			return nil, nil, false, fmt.Errorf(
				"ParametricRischDEParticular: solution has %d entries, want %d", len(sol), m+r-1)
		}
	}

	d = make([]*RationalFunc, len(C))
	for i := range C {
		v := sol[i]
		if v == nil {
			v = rationalZero
		}
		if !v.Simplify().IsConstant() {
			return nil, nil, false, &ErrParametricRischDEUnsupported{
				Stage:  "particular solution",
				Detail: fmt.Sprintf("parameter d_%d came out as %s, which is not a constant", i+1, v.String())}
		}
		d[i] = v.Simplify()
	}

	B = rationalZero
	for j := 0; j < r; j++ {
		coeff := sol[m-1+j]
		if coeff == nil || coeff.IsZero() {
			continue
		}
		B = B.Add(sys.Basis[j].Mul(coeff))
	}
	B = B.Simplify()

	// Verify rather than trust: B' + f*B must equal A - sum d_i C_i exactly.
	lhs := D.DerivRationalFunc(B).Add(f.Mul(B)).Simplify()
	rhs := A
	for i, c := range C {
		if c == nil || d[i] == nil || d[i].IsZero() {
			continue
		}
		rhs = rhs.Sub(c.Mul(d[i]))
	}
	if !lhs.Sub(rhs.Simplify()).Simplify().IsZero() {
		// Every kernel vector of L yields a solution (Theorem A.1(b)), so a failed check is an
		// internal inconsistency, never evidence that no solution exists.
		return nil, nil, false, fmt.Errorf(
			"ParametricRischDEParticular: the solution read off the constraints does not verify")
	}
	return B, d, true, nil
}
