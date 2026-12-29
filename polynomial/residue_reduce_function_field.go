package polynomial

import (
	"errors"
	"fmt"
)

// HermiteReduce and ResidueReduce (Bronstein, printed pp.139 and 153) over a coefficient field k with
// algebraic FUNCTION generators (s^2 = x^2+1), in exact arithmetic (function_field_arith.go).
//
// ResidueReduce reads the other generators of k as indeterminates, so for log(1 + s*exp(x)) it meets
// x^2 + 1 - s^2 as a nonzero element: a special factor looks normal and the residue criterion fails for
// an exact derivative (Ferratica-bst9g). Here the residues of h = a/d, d normal and squarefree,
// are the eigenvalues of multiplication by a/Dd in k[t]/(d) (r = resultant_t(a - z*Dd, d) is their
// characteristic polynomial up to a unit). Theorem 5.6.1 (p.149): h plus a reduced element has an
// elementary integral over k(t) only if they are all constant, that is, only if the squarefree part of
// that polynomial, made monic, has constant coefficients.
//
// The squarefree part of the characteristic polynomial is factored over Q, or over Q(parameters) when it has
// parameters (Ferratica-zm7jq), and each factor q gives the sum of alpha*log(gcd(a - alpha*Dd, d))
// over its roots.
//
// CLAUDE.md §7 override: algebraic constants in that polynomial are declined, and so are constants that may
// be dependent (log 2 and log 4), whose polynomials cannot be tested for zero as if they were independent.

// functionResidues is the exact reduction of h: h = D(gNum/gDen) + num/den, den normal and
// squarefree, and parts with Dg2 - num/den in k[t] when elementary.
type functionResidues struct {
	gNum, gDen *PolyOverField
	num, den   *PolyOverField
	parts      []LogPart
	elementary bool
	cert       *NoSolutionCertificate
	k          *algebraicFieldArith
}

// rationalPart is num/den (the caller's Hermite part, computed with the generators as free symbols) plus
// gNum/gDen, in lowest terms over k: left unreduced it swells the answer beyond what can be certified.
func (r *functionResidues) rationalPart(num, den *PolyOverField, t string) (*PolyOverField, *PolyOverField) {
	if len(r.k.relations) == 0 && r.gNum.IsZero() {
		return num, den
	}
	sumNum, sumDen := num.Mul(r.gDen).Add(r.gNum.Mul(den)), den.Mul(r.gDen)
	sum, err := polyOverFieldFracToRationalFuncMultivariate(sumNum, sumDen)
	if err != nil {
		return sumNum, sumDen
	}
	n, d, err := r.k.lowestTerms(sum, t)
	if err != nil {
		return sumNum, sumDen // the same element of k(t)
	}
	return n, d
}

// functionResidueReduce decides the residue criterion for the proper fraction num/den. nil is a
// decline: no function generator is involved, or a step was not decided.
func functionResidueReduce(num, den *PolyOverField, D *DiffOperator, field *DifferentialField, t string) *functionResidues {
	if D == nil || field == nil || num == nil || den == nil {
		return nil
	}
	k, err := functionFieldArith(D, field, t, append(polyCoefficients(num), polyCoefficients(den)...)...)
	if err != nil || k == nil {
		return nil
	}
	out, err := k.residueReduce(num, den, D, field, t)
	if err != nil {
		return nil
	}
	out.k = k
	if !out.elementary && !RadicalTowerIsCertifiedField(field) {
		out.cert = nil // the relations are not proved to define a field
	}
	return out
}

func (k *algebraicFieldArith) residueReduce(num, den *PolyOverField, D *DiffOperator, field *DifferentialField, t string) (*functionResidues, error) {
	n, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		return nil, err
	}
	a, d, err := k.lowestTerms(n, t)
	if err != nil {
		return nil, err
	}
	one := NewPolyOverFieldConst(rationalOne)
	out := &functionResidues{gNum: NewPolyOverFieldZero(), gDen: one, num: a, den: d, elementary: true}
	if a.IsZero() {
		return out, nil
	}
	if a.Degree() >= d.Degree() {
		return nil, errors.New("the fraction is not proper")
	}
	if _, special, err := k.splitFactor(d, D.DerivPolyOverField); err != nil {
		return nil, err
	} else if special.Degree() > 0 {
		return nil, errors.New("the denominator has a special factor")
	}
	if err := k.hermite(out, D); err != nil {
		return nil, err
	}
	a, d = out.num, out.den
	if a.IsZero() {
		return out, nil
	}
	dd, err := D.DerivPolyOverField(d)
	if err != nil {
		return nil, err
	}
	if dd, err = k.canonPoly(dd); err != nil {
		return nil, err
	}
	r, err := k.solveCongruence(dd, a, d)
	if err != nil {
		return nil, err
	}
	z := generateUniqueVarName(num, den, "z")
	char, err := k.characteristicPolynomial(r, d, z)
	if err != nil {
		return nil, err
	}
	dChar, err := char.Differentiate()
	if err != nil {
		return nil, err
	}
	repeated, err := k.gcd(char, dChar)
	if err != nil {
		return nil, err
	}
	if char, err = k.divideExact(char, repeated); err != nil {
		return nil, err
	}
	if char, err = k.monic(char); err != nil {
		return nil, err
	}
	for _, c := range polyCoefficients(char) {
		dc, err := k.canon(D.DerivRationalFunc(c))
		if err != nil {
			return nil, err
		}
		if !dc.IsZero() {
			out.elementary = false
			out.cert = newNoSolution("ResidueReduce (Bronstein p.153), exact over the coefficient field", "Theorem 5.6.1(ii), p.149 (proof pp.149-151)",
				"the residues are the roots of %v, which has the nonconstant coefficient %v, so f + h has no elementary integral over k(t) for any reduced h", char, c)
			return out, nil
		}
	}
	factors, err := factorResiduePolynomial(char, field)
	if err != nil {
		return nil, err
	}
	degree := 0
	for _, q := range factors {
		if q == nil || q.Degree() < 1 {
			continue
		}
		part, err := k.residueLogPart(a, d, dd, q, z)
		if err != nil {
			return nil, err
		}
		degree += q.Degree() * part.ArgPoly.Degree()
		out.parts = append(out.parts, part)
	}
	if degree != d.Degree() {
		return nil, errors.New("the log arguments do not account for every pole")
	}
	return out, nil
}

// factorResiduePolynomial returns the irreducible factors of the monic squarefree polynomial char, whose
// coefficients are constants of field.
func factorResiduePolynomial(char *PolyOverField, field *DifferentialField) ([]*PolyOverField, error) {
	if char.Degree() == 1 && fieldParametersOnly(field, polyCoefficients(char)) {
		return []*PolyOverField{char}, nil
	}
	parameters := false
	for _, c := range polyCoefficients(char) {
		parameters = parameters || len(rdeSortedVariables(c)) > 0
	}
	if !parameters {
		return FactorUnivariateQ(char)
	}
	if !fieldParametersOnly(field, polyCoefficients(char)) {
		return nil, fmt.Errorf("the residue polynomial %v has a constant that is not a free parameter", char)
	}
	factors := factorMonicOverRationalFunctions(char)
	if factors == nil {
		return nil, fmt.Errorf("the residue polynomial %v was not factored", char)
	}
	return factors, nil
}

// fieldParametersOnly reports whether the symbols of cs are constants of field that are indeterminates at
// their values: no generator of the tower, no algebraic constant.
func fieldParametersOnly(field *DifferentialField, cs []*RationalFunc) bool {
	var names []string
	for _, c := range cs {
		for _, v := range rdeSortedVariables(c) {
			if v == field.BaseVar || field.GetExtension(v) != nil || field.GetAlgebraicConstant(v) != nil {
				return false
			}
			names = append(names, v)
		}
	}
	return field.FreeParameters.IndeterminatesAtTheirValues(names)
}

// residueLogPart is the sum over the roots alpha of q of alpha*log(gcd(a - alpha*Dd, d)).
func (k *algebraicFieldArith) residueLogPart(a, d, dd, q *PolyOverField, z string) (LogPart, error) {
	q, err := k.monic(q)
	if err != nil {
		return LogPart{}, err
	}
	over, alpha := k, NewRationalFunc(NewPolyVar(z), polyOne)
	if q.Degree() == 1 {
		alpha = q.Const.Neg()
	} else {
		over = &algebraicFieldArith{relations: append([]towerRelation{{z, q}}, k.relations...)}
	}
	arg, err := over.gcd(a.Sub(dd.Mul(NewPolyOverFieldConst(alpha))), d)
	if err != nil {
		return LogPart{}, err
	}
	if arg.Degree() < 1 {
		return LogPart{}, errors.New("a residue has no pole")
	}
	return LogPart{CoeffPoly: q, ArgPoly: arg}, nil
}

// hermite is HermiteReduce for a normal denominator (Mack's variant, Bronstein p.144; p.44 for the
// base case) on out.num/out.den.
func (k *algebraicFieldArith) hermite(out *functionResidues, D *DiffOperator) error {
	a := out.num
	prime, err := out.den.Differentiate()
	if err != nil {
		return err
	}
	minus, err := k.gcd(out.den, prime)
	if err != nil {
		return err
	}
	star, err := k.divideExact(out.den, minus)
	if err != nil {
		return err
	}
	g := rationalZero
	for minus.Degree() > 0 {
		dMinusDt, err := minus.Differentiate()
		if err != nil {
			return err
		}
		next, err := k.gcd(minus, dMinusDt)
		if err != nil {
			return err
		}
		minusStar, err := k.divideExact(minus, next)
		if err != nil {
			return err
		}
		dMinus, err := D.DerivPolyOverField(minus)
		if err != nil {
			return err
		}
		e, err := k.divideExact(star.Mul(dMinus).Neg(), minus)
		if err != nil {
			return err
		}
		b, err := k.solveCongruence(e, a, minusStar) // e*b + minusStar*c = a
		if err != nil {
			return err
		}
		c, err := k.divideExact(a.Sub(e.Mul(b)), minusStar)
		if err != nil {
			return err
		}
		db, err := D.DerivPolyOverField(b)
		if err != nil {
			return err
		}
		cofactor, err := k.divideExact(star, minusStar)
		if err != nil {
			return err
		}
		if a, err = k.canonPoly(c.Sub(db.Mul(cofactor))); err != nil {
			return err
		}
		term, err := polyOverFieldFracToRationalFuncMultivariate(b, minus)
		if err != nil {
			return err
		}
		g = g.Add(term)
		minus = next
	}
	if g.IsZero() {
		return nil
	}
	h, err := polyOverFieldFracToRationalFuncMultivariate(a, star)
	if err != nil {
		return err
	}
	if out.num, out.den, err = k.lowestTerms(h, star.Var); err != nil {
		return err
	}
	if !out.num.IsZero() && out.num.Degree() >= out.den.Degree() {
		return errors.New("the reduced fraction is not proper")
	}
	out.gNum, out.gDen, err = k.lowestTerms(g, star.Var)
	return err
}

// characteristicPolynomial is that of multiplication by r in k[t]/(d), d monic and squarefree, by
// Newton's identities. Trace(v) is the coefficient of t^(n-1) in v*d' mod d (Lagrange interpolation).
func (k *algebraicFieldArith) characteristicPolynomial(r, d *PolyOverField, z string) (*PolyOverField, error) {
	n := d.Degree()
	v, err := d.Differentiate()
	if err != nil {
		return nil, err
	}
	traces := make([]*RationalFunc, n+1)
	coeffs := make([]*RationalFunc, n+1) // of z^(n-i)
	coeffs[0] = rationalOne
	out := NewPolyOverFieldMonomial(z, rationalOne, n)
	for i := 1; i <= n; i++ {
		if _, v, err = k.divide(v.Mul(r), d); err != nil {
			return nil, err
		}
		if traces[i] = getCoeffAtDegree(v, n-1); traces[i] == nil {
			traces[i] = rationalZero
		}
		sum := rationalZero
		for j := 1; j <= i; j++ {
			sum = sum.Add(traces[j].Mul(coeffs[i-j]))
		}
		if coeffs[i], err = k.canon(sum.Div(NewRationalFuncFromInt(-i))); err != nil {
			return nil, err
		}
		if i == n {
			out = out.Add(NewPolyOverFieldConst(coeffs[i]))
		} else if !coeffs[i].IsZero() {
			out = out.Add(NewPolyOverFieldMonomial(z, coeffs[i], n-i))
		}
	}
	return out, nil
}

// polynomialInFunctionField returns num/den as an element of k[t] when it is one modulo the function
// generators' relations.
func polynomialInFunctionField(num, den *PolyOverField, D *DiffOperator, field *DifferentialField, t string) (*PolyOverField, bool) {
	k, err := functionFieldArith(D, field, t, append(polyCoefficients(num), polyCoefficients(den)...)...)
	if err != nil || k == nil {
		return nil, false
	}
	q, r, err := k.divide(num, den)
	return q, err == nil && r.IsZero()
}
