package polynomial

import "fmt"

// The basis split of a Risch differential equation over a radical of index n >= 3, with its
// certificate for a DECIDED negative (Ferratica-3txny; PART3_INVESTIGATION.md §6.1 and
// Stage 2). The index-2 case is rischDEQuadratic with rde_quadratic_split_certificate.go.
//
// THE SPLIT. Let theta^n = Z with Z in k0, and f in k0. Then Dtheta/theta = DZ/(n*Z) is in k0 and
// D(c*theta^i) = (Dc + i*(DZ/(n*Z))*c)*theta^i for c in k0, so for y = sum_i c_i*theta^i and
// g = sum_i g_i*theta^i (i < n, c_i and g_i in k0)
//
//	Dy + f*y - g = sum_i (Dc_i + (f + i*DZ/(n*Z))*c_i - g_i)*theta^i.
//
// Solutions c_i of the n component equations therefore always give a solution y. When
// 1, theta, ..., theta^(n-1) is a k0-basis of k0(theta), the converse holds too: the equation has
// a solution in k0(theta) iff every component has one in k0, and a PROVED negative of one
// component is a proved negative in k0(theta). Bronstein, Symbolic Integration I, p.214, has no
// algorithm for a Risch equation over a general nonconstant algebraic extension; this is only the
// radical case with f free of theta.
//
// HOW EACH HYPOTHESIS IS CHECKED.
//   - The component negative is a proof: the component result carries its own certificate.
//   - theta is the radical the split assumes: the minimal polynomial is theta^n - Z (monic, no
//     other terms) and the field's Dtheta equals (DZ/(n*Z))*theta.
//   - 1, ..., theta^(n-1) is a k0-basis, i.e. X^n - Z is irreducible over k0. Capelli's theorem
//     (Lang, Algebra, Ch. VI §9 Thm 9.1, p.297): X^n - Z is irreducible over a field k if Z is no
//     p-th power in k for every prime p | n and Z is not in -4*k^4 when 4 | n. Both are proved by
//     a discrete valuation nu of k0, trivial on the constants, with p not dividing nu(Z): a p-th
//     power has nu divisible by p, and for p = 2 an odd nu(Z) also excludes -4*w^4, whose nu is
//     4*nu(w). As in the quadratic certificate, k0 must be a purely transcendental tower of Log,
//     Exp and Tan monomials with no algebraic constants; with t its top generator and k1 the field
//     below, k0 = k1(t), and the valuations used are
//       - the order at infinity in t, deg_t(den Z) - deg_t(num Z) (Bronstein Def. 4.3.1 and
//         Thm 4.3.1(iii), p.115);
//       - the order at an irreducible factor q of positive degree in t: write Z = S/Den^n with
//         S = Num*Den^(n-1). If the DECIDED squarefree decomposition S = prod f_j^j has an f_j of
//         positive degree in t, each irreducible factor q of f_j in k1[t] divides S exactly j
//         times (Gauss's lemma, as in radicandHasOddFactorInX), so nu_q(Z) = j - n*nu_q(Den) is
//         congruent to j modulo every p | n.
//
// SCOPE (CLAUDE.md §7, Ferratica-3txny): a pure binomial theta^n - Z, f free of theta, and
// irreducibility certified by one of the two valuations for EVERY prime dividing n. When no such
// valuation is found the negative stays uncertified (and RischDEGeneral reports it undecided);
// the correct version would decide p-th powers in k0 completely.

const radicalSplitNoSolutionStep = "RischDE over a radical of index n (basis split)"

// radicalSplitShape reads theta^n - Z from minPoly. ok is false for any other shape.
func radicalSplitShape(minPoly *PolyOverField, theta string) (n int, Z *RationalFunc, ok bool) {
	mp := normalizePolyOverFieldInput(minPoly)
	if mp == nil || mp.IsZero() || mp.Const == nil || mp.Const.IsZero() {
		return 0, nil, false
	}
	n = mp.Degree()
	if n < 2 {
		return 0, nil, false
	}
	for t := mp.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp != n || !t.Coeff.Sub(rationalOne).Simplify().IsZero() {
			return 0, nil, false
		}
	}
	Z = mp.Const.Neg().Simplify()
	if rationalFuncDependsOnVar(Z, theta) {
		return 0, nil, false
	}
	return n, Z, true
}

// radicalLogDerivative returns DZ/(n*Z) and whether the field's own Dtheta equals it times theta.
func radicalLogDerivative(field *DifferentialField, D *DiffOperator, theta string, Z *RationalFunc, n int) (*RationalFunc, bool) {
	dTheta := D.VarDeriv[theta]
	if dTheta == nil {
		return nil, false
	}
	eta := D.DerivRationalFunc(Z).Div(Z.Mul(NewRationalFuncFromInt(n))).Simplify()
	thetaVar := NewRationalFunc(NewPolyVar(theta), polyOne)
	diff := dTheta.Sub(eta.Mul(thetaVar)).Simplify()
	if !diff.IsZero() && !IsZeroInField(diff, field) {
		return nil, false
	}
	return eta, true
}

// rischDERadicalSplit solves Dy + f*y = g over k0(theta), theta^n = Z, n >= 3, f in k0, by the
// basis split. handled is false when the equation is not of that shape, and the caller keeps its
// previous behaviour. An error from a component (including "undecided") is returned as is.
func rischDERadicalSplit(f, g, minPoly *PolyOverField, fieldVar string, D *DiffOperator, field *DifferentialField) (res *RischDEResult, handled bool, err error) {
	n, Z, ok := radicalSplitShape(minPoly, fieldVar)
	if !ok || n < 3 || field.GetTopVariable() != fieldVar {
		return nil, false, nil
	}
	if f.Degree() > 0 || g.Degree() >= n {
		return nil, false, nil
	}
	f0, err := extractCoefficient(f, fieldVar, 0)
	if err != nil || f0 == nil || rationalFuncDependsOnVar(f0, fieldVar) {
		return nil, false, nil
	}
	comps := make([]*RationalFunc, n)
	for i := 0; i < n; i++ {
		gi, err := extractCoefficient(g, fieldVar, i)
		if err != nil || gi == nil || rationalFuncDependsOnVar(gi, fieldVar) {
			return nil, false, nil
		}
		comps[i] = gi
	}
	eta, ok := radicalLogDerivative(field, D, fieldVar, Z, n)
	if !ok {
		return nil, false, nil
	}
	subField := field.GetSubField()
	baseVar := field.BaseVar
	if subField != nil && len(subField.Extensions) > 0 {
		baseVar = subField.GetTopVariable()
	}
	y := NewPolyOverFieldZero()
	for i, gi := range comps {
		if gi.IsZero() {
			continue // c_i = 0
		}
		fi := f0.Add(NewRationalFuncFromInt(i).Mul(eta)).Simplify()
		ci, err := RischDEGeneral(fi, gi, D, subField, baseVar)
		if err != nil {
			return nil, true, fmt.Errorf("rischDERadicalSplit: coefficient of %s^%d: %w", fieldVar, i, err)
		}
		if ci == nil || !ci.HasSolution || ci.Y == nil {
			return &RischDEResult{HasSolution: false,
				Certificate: radicalSplitNoSolution(field, D, minPoly, fieldVar, Z, n, i, fi, gi, ci)}, true, nil
		}
		if i == 0 {
			y = y.Add(NewPolyOverFieldConst(ci.Y))
		} else {
			y = y.Add(NewPolyOverFieldMonomial(fieldVar, ci.Y, i))
		}
	}
	return &RischDEResult{Y: y, HasSolution: true}, true, nil
}

// radicalSplitNoSolution returns the certificate that Dy + f*y = g has no solution in k0(theta),
// given that the component Dc + fi*c = gi of theta^i was proved to have none in k0. It returns
// nil, and the negative stays uncertified, unless the component result carries a certificate and
// 1, ..., theta^(n-1) is a certified k0-basis.
func radicalSplitNoSolution(field *DifferentialField, D *DiffOperator, minPoly *PolyOverField, theta string, Z *RationalFunc, n, i int, fi, gi *RationalFunc, component *RischDEResultRational) *NoSolutionCertificate {
	if component == nil || component.HasSolution || component.Certificate == nil {
		return nil
	}
	if !radicalBasisCertified(field, D, minPoly, theta) {
		return nil
	}
	cert := newNoSolution(radicalSplitNoSolutionStep,
		"D(c*theta^i) = (Dc + i*(DZ/(n*Z))*c)*theta^i on the k0-basis 1, ..., theta^(n-1); X^n - Z is irreducible over k0 by Capelli (Lang, Algebra, VI §9 Thm 9.1, p.297), each prime p | n having a valuation of k0 with p not dividing nu(Z)",
		"%s^%d = %s; the coefficient of %s^%d forces Dc + (%s)c = %s, which has no solution in k0",
		theta, n, certValue(Z), theta, i, certValue(fi), certValue(gi))
	return withInner(cert, component.Certificate)
}

// radicalBasisCertified reports, as a proof, that theta (the top generator of field) satisfies
// theta^n = Z with X^n - Z irreducible over the field k0 below it and Dtheta/theta = DZ/(n*Z).
// A false result proves nothing.
func radicalBasisCertified(field *DifferentialField, D *DiffOperator, minPoly *PolyOverField, theta string) bool {
	if field == nil || D == nil || theta == "" || field.GetTopVariable() != theta || field.HasAlgebraicConstants() {
		return false
	}
	if ext := field.GetExtension(theta); ext == nil || ext.Type != ExtensionAlgebraic {
		return false
	}
	n, Z, ok := radicalSplitShape(minPoly, theta)
	if !ok || Z.Num == nil || Z.Den == nil {
		return false
	}
	k0 := field.GetSubField()
	if k0 == nil {
		return false
	}
	for _, ext := range k0.Extensions {
		if ext == nil || (ext.Type != ExtensionLog && ext.Type != ExtensionExp && ext.Type != ExtensionTan) {
			return false
		}
	}
	top := k0.GetTopVariable()
	if top == "" {
		return false
	}
	if !radicandOrdersExcludePowers(Z, top, n) {
		return false
	}
	_, ok = radicalLogDerivative(field, D, theta, Z, n)
	return ok
}

// radicandOrdersExcludePowers reports, as a proof, that for every prime p | n some valuation of
// k1(top) trivial on k1 has an order at Z that p does not divide (see the file comment).
func radicandOrdersExcludePowers(Z *RationalFunc, top string, n int) bool {
	// polyMVDegreeIn is 0 for a nonzero polynomial free of top.
	orders := []int{polyMVDegreeIn(Z.Den, top) - polyMVDegreeIn(Z.Num, top)}
	if factors, decided, ok := squarefreeFactorsMVDecided(Z.Num.Mul(polyMVPow(Z.Den, n-1))); ok && decided {
		for j, f := range factors {
			if f != nil && polyMVDegreeIn(f, top) > 0 {
				orders = append(orders, j+1)
			}
		}
	}
	for _, p := range primeDivisors(n) {
		excluded := false
		for _, o := range orders {
			if o%p != 0 {
				excluded = true
				break
			}
		}
		if !excluded {
			return false
		}
	}
	return true
}
