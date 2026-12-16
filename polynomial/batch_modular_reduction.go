package polynomial

import (
	"errors"
	"fmt"
)

// FastSimultaneousReductionWithPrecomputation implements MCA Algorithm 10.14.
// It assumes the subproduct tree for moduli is already available.
func FastSimultaneousReductionWithPrecomputation(moduli []*PolyOverField, f *PolyOverField, tree *craSubproductNode) ([]*PolyOverField, error) {
	if len(moduli) == 0 {
		return nil, errors.New("fast simultaneous reduction: empty modulus set")
	}
	if tree == nil {
		return nil, errors.New("fast simultaneous reduction: nil subproduct tree")
	}
	normModuli, varName, err := normalizeCRTModuli(moduli)
	if err != nil {
		return nil, err
	}
	if tree.start != 0 || tree.end != len(normModuli) {
		return nil, fmt.Errorf("fast simultaneous reduction: tree size mismatch")
	}

	fNorm := normalizePolyOverFieldInput(f)
	if varName != "" {
		if _, err := resolveFieldVarErr(fNorm, NewPolyOverFieldVar(varName)); err != nil {
			return nil, fmt.Errorf("fast simultaneous reduction: variable mismatch: %w", err)
		}
	}
	_, fNorm, err = PolyDivide(fNorm, tree.product)
	if err != nil {
		return nil, err
	}

	out := make([]*PolyOverField, len(normModuli))
	var rec func(node *craSubproductNode, poly *PolyOverField) error
	rec = func(node *craSubproductNode, poly *PolyOverField) error {
		if node == nil {
			return nil
		}
		if node.end-node.start == 1 {
			idx := node.start
			_, rem, err := PolyDivide(poly, normModuli[idx])
			if err != nil {
				return err
			}
			out[idx] = rem
			return nil
		}
		leftRem, rightRem, err := splitRemForCRANode(poly, node)
		if err != nil {
			return err
		}
		if err := rec(node.left, leftRem); err != nil {
			return err
		}
		return rec(node.right, rightRem)
	}

	if err := rec(tree, fNorm); err != nil {
		return nil, err
	}
	return out, nil
}

// FastSimultaneousModularReduction implements MCA Algorithm 10.16.
func FastSimultaneousModularReduction(moduli []*PolyOverField, f *PolyOverField) ([]*PolyOverField, error) {
	normModuli, _, err := normalizeCRTModuli(moduli)
	if err != nil {
		return nil, err
	}
	tree, err := buildCRASubproductTree(normModuli)
	if err != nil {
		return nil, err
	}
	return FastSimultaneousReductionWithPrecomputation(normModuli, f, tree)
}

// SimultaneousInverseComputation implements MCA Algorithm 10.18.
// It returns s_i such that s_i*(m/m_i) ≡ 1 mod m_i for every i.
func SimultaneousInverseComputation(moduli []*PolyOverField) ([]*PolyOverField, error) {
	normModuli, _, err := normalizeCRTModuli(moduli)
	if err != nil {
		return nil, err
	}
	tree, err := buildCRASubproductTree(normModuli)
	if err != nil {
		return nil, err
	}
	m := tree.product
	if m == nil || m.IsZero() {
		return nil, fmt.Errorf("simultaneous inverse: zero product polynomial")
	}

	squared := make([]*PolyOverField, len(normModuli))
	for i := range normModuli {
		squared[i] = normModuli[i].Mul(normModuli[i])
	}

	remSquared, err := FastSimultaneousModularReduction(squared, m)
	if err != nil {
		return nil, err
	}
	if len(remSquared) != len(normModuli) {
		return nil, fmt.Errorf("simultaneous inverse: reduction result size mismatch")
	}

	inv := make([]*PolyOverField, len(normModuli))
	for i := range normModuli {
		qi, rem, err := PolyDivide(remSquared[i], normModuli[i])
		if err != nil {
			return nil, err
		}
		if rem != nil && !rem.IsZero() {
			return nil, fmt.Errorf("simultaneous inverse: non-exact division in step 2 at index %d", i)
		}
		_, qiMod, err := PolyDivide(qi, normModuli[i])
		if err != nil {
			return nil, err
		}
		inv[i], err = modularInversePoly(qiMod, normModuli[i])
		if err != nil {
			return nil, fmt.Errorf("simultaneous inverse: inverse failed at index %d: %w", i, err)
		}
	}
	return inv, nil
}

func normalizeCRTModuli(moduli []*PolyOverField) ([]*PolyOverField, string, error) {
	if len(moduli) == 0 {
		return nil, "", errors.New("CRT: empty modulus set")
	}
	norm := make([]*PolyOverField, len(moduli))
	varName := ""
	for i := range moduli {
		if moduli[i] == nil || moduli[i].IsZero() || moduli[i].Degree() <= 0 {
			return nil, "", fmt.Errorf("CRT: invalid modulus at index %d", i)
		}
		norm[i] = normalizePolyOverFieldInput(moduli[i])
		if varName == "" && norm[i].Var != "" {
			varName = norm[i].Var
		}
		if varName != "" {
			if _, err := resolveFieldVarErr(norm[i], NewPolyOverFieldVar(varName)); err != nil {
				return nil, "", fmt.Errorf("CRT: modulus variable mismatch at index %d: %w", i, err)
			}
		}
	}
	return norm, varName, nil
}

func splitRemForCRANode(poly *PolyOverField, node *craSubproductNode) (*PolyOverField, *PolyOverField, error) {
	if node == nil || node.left == nil || node.right == nil {
		return nil, nil, fmt.Errorf("split rem: invalid node")
	}
	_, leftRem, err := PolyDivide(poly, node.left.product)
	if err != nil {
		return nil, nil, err
	}
	_, rightRem, err := PolyDivide(poly, node.right.product)
	if err != nil {
		return nil, nil, err
	}
	return leftRem, rightRem, nil
}
