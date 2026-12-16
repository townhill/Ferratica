package polynomial

import (
	"errors"
	"fmt"
	"sort"
)

// splitByParameterContent writes a polynomial over K = Q(params), up to a factor in K, as a product of pairwise coprime
// polynomials: one for each set of parameters that occurs as the set of parameters of some of its irreducible factors.
//
// For a parameter p, F = cont(F)*pp(F) over F's coefficients with respect to p (Brown 1971 Sec 2.4 p.482). An irreducible
// factor free of p divides the content and one that contains p divides the primitive part, so the two have no common
// factor in Q[params, t], nor (Gauss) in K[t]. Only gcds are needed; a factorization over Q(params) is not.
func splitByParameterContent(f *PolyOverField, variable string) ([]*PolyOverField, bool) {
	f = normalizePolyOverFieldInput(f)
	if _, denominators := clearPolyDenominators(f); denominators != nil && !denominators.IsOne() {
		f = makeIntegralPoly(f, denominators)
	}
	whole, ok := polyOverFieldToPolyMVIfPolynomial(f)
	if !ok || whole == nil || whole.IsZero() {
		return nil, false
	}
	names := collectPolyVariables(whole)
	sort.Strings(names)
	parts := []*PolyMV{whole}
	for _, name := range names {
		if name == variable {
			continue
		}
		next := make([]*PolyMV, 0, len(parts)+1)
		for _, part := range parts {
			content := polyMVContentInVar(part, name)
			rest, err := PolyMVExactDiv(part, content)
			if err != nil || rest == nil || polyMVDegreeInVar(content, variable) <= 0 || polyMVDegreeInVar(rest, variable) <= 0 {
				next = append(next, part)
				continue
			}
			next = append(next, content, rest)
		}
		parts = next
	}
	if len(parts) < 2 {
		return nil, false
	}
	out := make([]*PolyOverField, 0, len(parts))
	for _, part := range parts {
		p, err := PolyMVToPolyOverFieldSafe(part, variable)
		if err != nil {
			return nil, false
		}
		out = append(out, p)
	}
	return out, true
}

// maxParameterSplitTerms is the coefficient-weight budget of the partial fraction in logPartByParameterContentSplit. Five
// linear factors, or four Weierstrass images of a+b*sin(x), need at most 1000 terms and 0.2 s. Three quartics over nine
// parameters exceed 5000 as well, after four minutes instead of 0.1 s.
const maxParameterSplitTerms = 1000

// logPartByParameterContentSplit is the logarithmic part of A/D, D squarefree and deg(A) < deg(D), as the sum over the
// parts of splitByParameterContent(D): the partial fraction with respect to a coprime factorization (Bronstein Sec 1.3
// pp.14-15), and then the log part of each summand (splitSummandLogPart). It serves after the elimination for the whole
// D has exceeded its coefficient-work budget: three poles with parameters of their own give a resultant and an inverse
// modulo D over Q(six parameters), one pole at a time is immediate. Every symbol of A and D must be a declared free
// parameter: factors that are coprime with a generator, or with a constant the builder named, as an indeterminate need
// not be coprime modulo its relations (x-log(2) and 2*x-log(4)).
func logPartByParameterContentSplit(num, den *PolyOverField, field *DifferentialField, tracer Tracer) ([]LogPart, error) {
	if field == nil {
		return nil, errors.New("parameter content split: no field")
	}
	for name := range collectVariables(num, den) {
		if name != field.BaseVar && !field.FreeParameters.IsDeclared(name) {
			return nil, fmt.Errorf("parameter content split: the coefficient field is not Q(params): %s", name)
		}
	}
	parts, ok := splitByParameterContent(den, field.BaseVar)
	if !ok {
		return nil, errors.New("parameter content split: one part")
	}
	product := NewPolyOverFieldConst(rationalOne)
	for _, part := range parts {
		product = product.Mul(part)
	}
	unit, rem, err := PolyDivide(den, product)
	if err != nil {
		return nil, fmt.Errorf("parameter content split: %w", err)
	}
	if !rem.IsZero() || unit.Degree() != 0 || unit.Const == nil || unit.Const.IsZero() {
		return nil, errors.New("parameter content split: the parts do not multiply to the denominator")
	}
	if num.Degree() >= den.Degree() {
		return nil, errors.New("parameter content split: the fraction is not proper")
	}
	numerators, err := coprimePartialFractionBudgeted(num.Mul(NewPolyOverFieldConst(unit.Const.Inv())), parts, maxParameterSplitTerms)
	if err != nil {
		return nil, fmt.Errorf("parameter content split: %w", err)
	}
	var logs []LogPart
	for i, numerator := range numerators {
		if numerator.IsZero() {
			continue
		}
		piece, err := splitSummandLogPart(numerator, parts[i], field, tracer)
		if err != nil {
			return nil, fmt.Errorf("parameter content split: %w", err)
		}
		logs = append(logs, piece...)
	}
	return logs, nil
}

// splitSummandLogPart is the logarithmic part of one summand A_i/D_i of logPartByParameterContentSplit: ResidueReduce,
// and when its elimination exceeds the coefficient-work budget, the squarefree pole-root sum of Bronstein Thm 2.7.1
// (pp.54-55) with i = 1, H = A_i*(D_i')^(-1) mod D_i, for this summand alone. D_i divides the squarefree D, so it is
// squarefree, and deg(A_i) < deg(D_i); rationalLogPartByPoleRoots certifies both identities it relies on.
//
// The base case tries the same construction for the whole D only after this split has failed (integrate.go), so without
// it a summand over the budget sent the WHOLE denominator to the pole-root sum. There the extended Euclid of D' and D
// runs at the full degree of D, and over Q(params) its remainders swell at every step: on the Euler image of RUBI
// 1.2.2.4's x^6/((d+e*x^2)^(3/2)*(a+b*x^2+c*x^4)), D = u*(u+d)*Q(u) of degree 6 over Q(a,b,c,d,e), the fifth division
// alone took 110 s, where the quartic summand Q takes about 4 s for the whole sum (Ferratica-mfwd5).
func splitSummandLogPart(num, den *PolyOverField, field *DifferentialField, tracer Tracer) ([]LogPart, error) {
	piece, elementary, err := ResidueReduceWithField(num, den, field.DerivOp, field, tracer)
	if err == nil {
		if !elementary {
			return nil, errors.New("a summand has no logarithmic part")
		}
		return piece, nil
	}
	if !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		return nil, fmt.Errorf("a summand is undecided: %w", err)
	}
	poleParts, poleErr := rationalLogPartByPoleRoots(num, den, field)
	if poleErr != nil {
		return nil, fmt.Errorf("a summand is undecided: %w; %w", err, poleErr)
	}
	if tracer != nil {
		tracer.AddStep("Pole-root Logarithms for a Summand", "Coefficient-work budget exceeded in the residue elimination of one summand of the partial fraction; using the exact squarefree pole-root sum for that summand (Bronstein Theorem 2.7.1, pp.54-55).", "Certified H*D_i' = A_i modulo D_i.")
	}
	return poleParts, nil
}

// coprimePartialFractionBudgeted returns a_i with num/(d_1*...*d_n) = sum a_i/d_i and deg(a_i) < deg(d_i), for pairwise
// coprime d_i and deg(num) < deg(d_1*...*d_n) (Bronstein Sec 1.3 pp.14-15): a_i = num*(prod_(j != i) d_j)^(-1) mod d_i.
//
// CLAUDE.md section 7 override (Ferratica-qxosg): the modular inverse and the products have a coefficient-weight
// budget, and past it the result is errPolynomialCoefficientWorkBudget ("not handled", never a verdict): without it the
// inverse for three quartics over nine parameters did not return in five minutes. The correct version has no cap.
func coprimePartialFractionBudgeted(num *PolyOverField, parts []*PolyOverField, weightLimit int) ([]*PolyOverField, error) {
	productModulo := func(a, b, modulus *PolyOverField) (*PolyOverField, error) {
		// The bound of polyXGCDWeightBudgeted: a product's weight is far below the product of the weights.
		if estimate := polyOverFieldCoefficientWeight(a, weightLimit) * polyOverFieldCoefficientWeight(b, weightLimit); estimate > 100*weightLimit {
			return nil, fmt.Errorf("partial fraction: product weight estimate exceeds %d: %w", 100*weightLimit, errPolynomialCoefficientWorkBudget)
		}
		return polyReduceMod(a.Mul(b), modulus)
	}
	out := make([]*PolyOverField, len(parts))
	for i, part := range parts {
		cofactor := NewPolyOverFieldConst(rationalOne)
		for j, other := range parts {
			if j == i {
				continue
			}
			reduced, err := polyReduceMod(other, part)
			if err != nil {
				return nil, err
			}
			if cofactor, err = productModulo(cofactor, reduced, part); err != nil {
				return nil, err
			}
		}
		inverse, err := polyModInverseWeightBudgeted(cofactor, part, weightLimit)
		if err != nil {
			return nil, err
		}
		reduced, err := polyReduceMod(num, part)
		if err != nil {
			return nil, err
		}
		if out[i], err = productModulo(reduced, inverse, part); err != nil {
			return nil, err
		}
	}
	return out, nil
}
