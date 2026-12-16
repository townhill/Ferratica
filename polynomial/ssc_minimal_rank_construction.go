package polynomial

import (
	"fmt"
	"math/big"
)

// The minimal-rank construction of Singer-Saunders-Caviness Proposition 5.3, stated on p. 980
// and proved across pp. 980-981.
//
// Source images: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_15.png (journal p. 980) and
// _Page_16.png (journal p. 981).
//
//	PROPOSITION 5.3. Let C be a computable field and F a purely exponential extension of C(x).
//	We can construct an algebraic extension Fbar of F such that Fbar is a purely exponential
//	extension of C(x) and such that Fbar is of minimal rank over C(x).
//
//	Proof. ... For each i, we check if there exist n_ij, not all zero such that
//	sum_{j=1}^{m_i} n_ij u_ij in F_{i-2}. If, for some i, such a set of n_ij exists, say with
//	n_i1 != 0, let
//
//	    theta = prod_{j=1}^{m_i} theta_ij^{n_ij / n_i1}.
//
//	Let
//	    Fbar_j = F_j                for j < i-1,
//	    Fbar_{i-1} = F_{i-1}(theta),
//	    Fbar_i = Fbar_{i-1}(theta_i2^{1/n_i1}, ..., theta_im_i^{1/n_i1}),
//	    Fbar_j = F_j . Fbar_i       for j > i.
//
//	We then have that Fbar_r is a purely exponential extension of k, algebraic over F and of
//	smaller rank than F over k. We claim that if we continue this process, it will end after at
//	most N^2 steps where N = tr.deg_k F. This is because each time we repeat this process we
//	decrease one of the integers in (m_r, ..., m_1) by one and increase its neighbor to the
//	right by one.
//
// WHY THE NEW GENERATOR LANDS ONE LEVEL DOWN. theta = exp(w) with
//
//	w = (1/n_i1) * sum_j n_ij u_ij,
//
// and the whole point of the violation is that sum_j n_ij u_ij lies in F_{i-2}. So theta's
// operand lies in F_{i-2} and theta belongs at level i-1: that is the "increase its neighbor to
// the right by one" half of the rank step. The other half is that theta_i1 is no longer needed
// as a generator, because from n_i1 * w = n_i1 * u_i1 + sum_{j>1} n_ij u_ij,
//
//	u_i1 = w - (1/n_i1) sum_{j>1} n_ij u_ij,   so   theta_i1 = theta * prod_{j>1} s_j^{-n_ij}
//
// where s_j = theta_ij^{1/n_i1} = exp(u_ij / n_i1). Level i therefore keeps only the m_i - 1
// generators s_2, ..., s_m_i, and the rank drops.
//
// Everything is concrete in the exponential representation: an n-th root of exp(u) is exp(u/n),
// so no algebraic extension has to be manufactured even though Proposition 5.3 describes Fbar as
// an algebraic extension of F.

// MinimalRankTower is the result of repairing a tower to minimal rank.
type MinimalRankTower struct {
	// Source is the original field F.
	Source *DifferentialField
	// Result is Fbar, of minimal rank over C(x).
	Result *DifferentialField
	// Tower is the rank decomposition of Result.
	Tower *PurelyExponentialTower
	// Steps is how many Proposition 5.3 repairs were applied. Zero means F was already minimal.
	Steps int
	// Substitution maps each generator of F to its expression over Result's generators.
	Substitution map[string]*RationalFunc
}

// Transport rewrites an element of F over Fbar's generators. The value is unchanged; only the
// generators it is written over differ.
func (m *MinimalRankTower) Transport(r *RationalFunc) (*RationalFunc, error) {
	if m == nil {
		return nil, fmt.Errorf("Transport: nil minimal rank tower")
	}
	if r == nil {
		return nil, fmt.Errorf("Transport: nil element")
	}
	out := r
	for _, ext := range m.Source.Extensions {
		if !rationalFuncDependsOnVar(out, ext.Var) {
			continue
		}
		img, ok := m.Substitution[ext.Var]
		if !ok {
			return nil, fmt.Errorf("Transport: generator %q has no image in the repaired field", ext.Var)
		}
		out = substituteVarInRationalFunc(out, ext.Var, img)
		if out == nil {
			return nil, fmt.Errorf("Transport: substitution of %q failed", ext.Var)
		}
	}
	return out.Simplify(), nil
}

// MakeMinimalRank applies Proposition 5.3 until the tower is of minimal rank over C(x).
//
// F must be a purely exponential extension of C(x). The loop is bounded by the paper's own N^2
// with N = tr.deg_k F; exceeding it is an internal error, not a budget, and fails loudly rather
// than returning a tower that was never repaired.
func MakeMinimalRank(field *DifferentialField) (*MinimalRankTower, error) {
	tower, err := AnalyzePurelyExponentialTower(field)
	if err != nil {
		return nil, err
	}

	out := &MinimalRankTower{
		Source:       field,
		Result:       field,
		Tower:        tower,
		Substitution: make(map[string]*RationalFunc, len(field.Extensions)),
	}
	for _, ext := range field.Extensions {
		out.Substitution[ext.Var] = NewRationalFunc(NewPolyVar(ext.Var), polyOne).Simplify()
	}

	n := tower.TranscendenceDegree()
	maxSteps := n * n
	if maxSteps < 1 {
		maxSteps = 1
	}

	for step := 0; ; step++ {
		violation, err := out.Tower.CheckMinimalRank()
		if err != nil {
			return nil, err
		}
		if violation == nil {
			return out, nil
		}
		if step >= maxSteps {
			return nil, fmt.Errorf(
				"MakeMinimalRank: still not of minimal rank after %d repairs, but Proposition 5.3 "+
					"bounds the process by N^2 = %d with N = tr.deg = %d (violation: %s)",
				step, maxSteps, n, violation.String())
		}

		before := out.Tower.Rank()
		repaired, subst, err := applyProp53Repair(out.Tower, violation)
		if err != nil {
			return nil, err
		}
		newTower, err := AnalyzePurelyExponentialTower(repaired)
		if err != nil {
			return nil, fmt.Errorf("MakeMinimalRank: repaired field is not purely exponential: %w", err)
		}
		after := newTower.Rank()
		if CompareRankTuples(after, before) >= 0 {
			return nil, fmt.Errorf(
				"MakeMinimalRank: repair at level %d did not decrease the rank (%v -> %v); "+
					"Proposition 5.3 requires a strict decrease", violation.Level, before, after)
		}

		// Compose the substitutions so Transport maps all the way back to the original field.
		for oldVar, img := range out.Substitution {
			rewritten := img
			for from, to := range subst {
				if !rationalFuncDependsOnVar(rewritten, from) {
					continue
				}
				rewritten = substituteVarInRationalFunc(rewritten, from, to)
				if rewritten == nil {
					return nil, fmt.Errorf("MakeMinimalRank: composing substitution for %q failed", oldVar)
				}
			}
			out.Substitution[oldVar] = rewritten.Simplify()
		}

		out.Result = repaired
		out.Tower = newTower
		out.Steps = step + 1
	}
}

// applyProp53Repair performs one repair step and returns the new field together with the
// substitution taking the OLD generators to expressions over the new ones.
func applyProp53Repair(tower *PurelyExponentialTower, v *MinimalRankViolation) (*DifferentialField, map[string]*RationalFunc, error) {
	i := v.Level
	gens := v.Generators

	// "say with n_i1 != 0": choose the pivot as the first nonzero coefficient.
	pivot := -1
	for j, c := range v.Witness {
		if c != nil && c.Sign() != 0 {
			pivot = j
			break
		}
	}
	if pivot < 0 {
		return nil, nil, fmt.Errorf("applyProp53Repair: witness at level %d is zero", i)
	}
	nPivot := new(big.Rat).SetInt(v.Witness[pivot])

	// w = (1/n_i1) * sum_j n_ij u_ij, which lies in F_{i-2}.
	combo, err := tower.combineOperands(gens, v.Witness)
	if err != nil {
		return nil, nil, err
	}
	w := combo.Mul(NewRationalConst(new(big.Rat).Inv(nPivot))).Simplify()
	if !tower.InSubfield(w, i-2) {
		return nil, nil, fmt.Errorf(
			"applyProp53Repair: internal: w = %s is not in F_%d, so the witness is not a (5.1) relation",
			w.String(), i-2)
	}

	levelISet := make(map[string]bool, len(gens))
	for _, g := range gens {
		levelISet[g.Var] = true
	}

	used := map[string]bool{tower.BaseVar: true}
	for _, ext := range tower.Field.Extensions {
		used[ext.Var] = true
	}

	out := NewDifferentialField(tower.BaseVar)
	out.ConstField = tower.Field.ConstField
	subst := make(map[string]*RationalFunc, len(tower.Field.Extensions))

	addExp := func(operand *RationalFunc, basedOn string) (string, error) {
		name := freshRepairName(used, basedOn)
		used[name] = true
		if err := out.AddExpExtension(operand.Simplify(), name); err != nil {
			return "", fmt.Errorf("adjoining exp(%s): %w", operand.Simplify().String(), err)
		}
		return name, nil
	}

	// Rewrite an operand of the OLD field into the new generators.
	rewrite := func(r *RationalFunc) (*RationalFunc, error) {
		outR := r
		for from, to := range subst {
			if !rationalFuncDependsOnVar(outR, from) {
				continue
			}
			outR = substituteVarInRationalFunc(outR, from, to)
			if outR == nil {
				return nil, fmt.Errorf("applyProp53Repair: substitution of %q failed", from)
			}
		}
		return outR.Simplify(), nil
	}

	placedLevelI := false
	for _, ext := range tower.Field.Extensions {
		if levelISet[ext.Var] {
			if placedLevelI {
				continue // all level-i generators are handled together, below
			}
			placedLevelI = true

			// theta = exp(w), the new level-(i-1) generator. Its operand lies in F_{i-2}, whose
			// generators are all already present.
			wNew, err := rewrite(w)
			if err != nil {
				return nil, nil, err
			}
			thetaName, err := addExp(wNew, "theta")
			if err != nil {
				return nil, nil, fmt.Errorf("applyProp53Repair at level %d: %w", i, err)
			}
			theta := NewRationalFunc(NewPolyVar(thetaName), polyOne).Simplify()

			// s_j = theta_ij^{1/n_i1} = exp(u_ij / n_i1) for every j other than the pivot.
			roots := make(map[int]*RationalFunc, len(gens))
			for j, g := range gens {
				if j == pivot {
					continue
				}
				opNew, err := rewrite(g.Operand)
				if err != nil {
					return nil, nil, err
				}
				rootOperand := opNew.Mul(NewRationalConst(new(big.Rat).Inv(nPivot))).Simplify()
				name, err := addExp(rootOperand, g.Var)
				if err != nil {
					return nil, nil, fmt.Errorf("applyProp53Repair at level %d: %w", i, err)
				}
				roots[j] = NewRationalFunc(NewPolyVar(name), polyOne).Simplify()
			}

			// theta_ij = s_j^{n_i1} for j != pivot.
			nInt := v.Witness[pivot]
			for j, g := range gens {
				if j == pivot {
					continue
				}
				subst[g.Var] = powRationalFuncInt(roots[j], nInt)
			}
			// theta_i1 = theta * prod_{j != pivot} s_j^{-n_ij}.
			pivotImage := theta
			for j, g := range gens {
				if j == pivot {
					continue
				}
				_ = g
				neg := new(big.Int).Neg(v.Witness[j])
				pivotImage = pivotImage.Mul(powRationalFuncInt(roots[j], neg))
			}
			subst[gens[pivot].Var] = pivotImage.Simplify()
			continue
		}

		// Any other generator keeps its meaning; only its operand is rewritten.
		opNew, err := rewrite(ext.Operand)
		if err != nil {
			return nil, nil, err
		}
		name, err := addExp(opNew, ext.Var)
		if err != nil {
			return nil, nil, fmt.Errorf("applyProp53Repair carrying %q: %w", ext.Var, err)
		}
		subst[ext.Var] = NewRationalFunc(NewPolyVar(name), polyOne).Simplify()
	}

	// Verify the substitution is faithful: each old generator's image must satisfy the same
	// defining differential equation, image' = (rewritten operand)' * image.
	if err := verifyRepairSubstitution(tower, out, subst); err != nil {
		return nil, nil, err
	}
	return out, subst, nil
}

// powRationalFuncInt raises r to an integer power, positive or negative.
func powRationalFuncInt(r *RationalFunc, e *big.Int) *RationalFunc {
	if e == nil || e.Sign() == 0 {
		return NewRationalOne()
	}
	n := int(new(big.Int).Abs(e).Int64())
	out := NewRationalOne()
	for k := 0; k < n; k++ {
		out = out.Mul(r)
	}
	if e.Sign() < 0 {
		out = NewRationalOne().Div(out)
	}
	return out.Simplify()
}

// verifyRepairSubstitution checks that every old generator's image obeys the differential
// equation that defined it: for theta = exp(u), the image I must satisfy I' = u'(image) * I,
// where u' is computed after rewriting u over the new generators.
//
// This is the check that the repaired field really is the same field written differently. Without
// it a sign or exponent slip in the theta_i1 reconstruction would silently produce a tower that
// means something else.
func verifyRepairSubstitution(tower *PurelyExponentialTower, out *DifferentialField, subst map[string]*RationalFunc) error {
	for _, ext := range tower.Field.Extensions {
		img, ok := subst[ext.Var]
		if !ok {
			return fmt.Errorf("verifyRepairSubstitution: generator %q has no image", ext.Var)
		}
		operand := ext.Operand
		for from, to := range subst {
			if !rationalFuncDependsOnVar(operand, from) {
				continue
			}
			operand = substituteVarInRationalFunc(operand, from, to)
			if operand == nil {
				return fmt.Errorf("verifyRepairSubstitution: rewriting the operand of %q failed", ext.Var)
			}
		}
		lhs := out.DerivOp.DerivRationalFunc(img).Simplify()
		rhs := out.DerivOp.DerivRationalFunc(operand.Simplify()).Mul(img).Simplify()
		if !lhs.Sub(rhs).Simplify().IsZero() {
			return fmt.Errorf(
				"verifyRepairSubstitution: image of %q is %s, but its derivative %s does not match "+
					"u'*image = %s", ext.Var, img.String(), lhs.String(), rhs.String())
		}
	}
	return nil
}

// freshRepairName picks an unused generator name for the repaired tower.
func freshRepairName(used map[string]bool, basedOn string) string {
	for i := 1; ; i++ {
		candidate := fmt.Sprintf("mr%d_%s", i, basedOn)
		if !used[candidate] {
			return candidate
		}
	}
}
