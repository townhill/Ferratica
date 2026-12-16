package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

type craSubproductNode struct {
	start   int
	end     int
	product *PolyOverField
	left    *craSubproductNode
	right   *craSubproductNode
}

// FastChineseRemainderPolyOverField solves the polynomial CRT problem using a
// subproduct-tree pipeline (MCA Algorithm 10.22 style).
//
// Input moduli must be pairwise coprime and all in the same polynomial variable.
func FastChineseRemainderPolyOverField(moduli, residues []*PolyOverField) (*PolyOverField, error) {
	if len(moduli) == 0 || len(moduli) != len(residues) {
		return nil, errors.New("fast CRT: mismatched moduli and residues")
	}

	normModuli, varName, err := normalizeCRTModuli(moduli)
	if err != nil {
		return nil, err
	}
	n := len(normModuli)
	normResidues := make([]*PolyOverField, n)
	for i := 0; i < n; i++ {
		if residues[i] == nil {
			normResidues[i] = NewPolyOverFieldZero()
		} else {
			normResidues[i] = normalizePolyOverFieldInput(residues[i])
		}

		if varName != "" {
			if _, err := resolveFieldVarErr(normResidues[i], NewPolyOverFieldVar(varName)); err != nil {
				return nil, fmt.Errorf("fast CRT: residue variable mismatch at index %d: %w", i, err)
			}
		}
	}

	for i := 0; i < n; i++ {
		_, rem, err := PolyDivide(normResidues[i], normModuli[i])
		if err != nil {
			return nil, err
		}
		normResidues[i] = rem
	}

	root, err := buildCRASubproductTree(normModuli)
	if err != nil {
		return nil, err
	}

	invSet, err := SimultaneousInverseComputation(normModuli)
	if err != nil {
		return nil, fmt.Errorf("fast CRT: simultaneous inverse computation failed: %w", err)
	}
	if len(invSet) != n {
		return nil, fmt.Errorf("fast CRT: simultaneous inverse result size mismatch")
	}

	// Up/down tree pass to compute cofactors M / m_i.
	cofactors := make([]*PolyOverField, n)
	computeCRACofactors(root, NewPolyOverFieldConst(rationalOne), cofactors)
	for i := range cofactors {
		if cofactors[i] == nil {
			return nil, fmt.Errorf("fast CRT: missing cofactor for modulus %d", i)
		}
	}

	// Compute c_i = residue_i * s_i mod m_i, where s_i*(M/m_i) ≡ 1 (mod m_i).
	scaledResidues := make([]*PolyOverField, n)
	for i := 0; i < n; i++ {
		scaled := normResidues[i].Mul(invSet[i])
		_, rem, remErr := PolyDivide(scaled, normModuli[i])
		if remErr != nil {
			return nil, remErr
		}
		scaledResidues[i] = rem
	}

	// Clear coefficient denominators before the tree recombination.
	//
	// The scaled residues carry rational-function coefficients, inherited from the modular
	// inverses in invSet, and those denominators generally DIFFER between residues. The tree
	// step below is left*M_R + right*M_L, so each level adds two operands whose coefficient
	// denominators are unequal; denseRationalAdd then cross-multiplies, producing
	// (n_1*d_2 + n_2*d_1)/(d_1*d_2) and SQUARING the denominator. Over the levels of the
	// subproduct tree that is exponential: measured at 15,431-bit coefficients on
	// x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)), from only 129 cross-multiplying additions averaging
	// 1,434 bits of growth each, while the 2,611 shared-denominator additions grew by 0.2 bits.
	//
	// Scaling every residue by one common denominator D makes all coefficients polynomial, so
	// every addition in the tree takes the shared-denominator branch. D is a unit of the
	// coefficient field, and both the linear combination and PolyDivide are linear over that
	// field, so the combination and remainder simply scale by D and dividing it out at the end
	// is exact. This changes association and normalization order only — not the value.
	commonDen := craCommonCoefficientDenominator(scaledResidues)
	if commonDen != nil {
		scaleUp := NewRationalFunc(commonDen, NewPolyConst(big.NewRat(1, 1)))
		cleared := make([]*PolyOverField, len(scaledResidues))
		for i, r := range scaledResidues {
			cleared[i] = scalePolyOverField(r, scaleUp)
		}
		scaledResidues = cleared
	}

	// Algorithm 10.20-style linear combination on the tree.
	combined, err := linearCombinationCRT(root, scaledResidues)
	if err != nil {
		return nil, err
	}
	_, result, err := PolyDivide(combined, root.product)
	if err != nil {
		return nil, err
	}
	if commonDen != nil {
		result = scalePolyOverField(result, NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), commonDen))
	}

	// Reconstruction invariants: result must satisfy every congruence.
	for i := 0; i < n; i++ {
		_, rem, divErr := PolyDivide(result, normModuli[i])
		if divErr != nil {
			return nil, divErr
		}
		if !rem.Sub(normResidues[i]).IsZero() {
			return nil, fmt.Errorf("fast CRT: reconstruction invariant failed at index %d", i)
		}
	}
	return result, nil
}

func buildCRASubproductTree(moduli []*PolyOverField) (*craSubproductNode, error) {
	if len(moduli) == 0 {
		return nil, errors.New("fast CRT: empty modulus set")
	}
	var build func(start, end int) (*craSubproductNode, error)
	build = func(start, end int) (*craSubproductNode, error) {
		if end-start == 1 {
			return &craSubproductNode{
				start:   start,
				end:     end,
				product: moduli[start],
			}, nil
		}
		mid := start + (end-start)/2
		left, err := build(start, mid)
		if err != nil {
			return nil, err
		}
		right, err := build(mid, end)
		if err != nil {
			return nil, err
		}
		return &craSubproductNode{
			start:   start,
			end:     end,
			left:    left,
			right:   right,
			product: left.product.Mul(right.product),
		}, nil
	}
	return build(0, len(moduli))
}

func computeCRACofactors(node *craSubproductNode, acc *PolyOverField, out []*PolyOverField) {
	if node == nil {
		return
	}
	if node.end-node.start == 1 {
		out[node.start] = acc
		return
	}
	leftAcc := acc.Mul(node.right.product)
	rightAcc := acc.Mul(node.left.product)
	computeCRACofactors(node.left, leftAcc, out)
	computeCRACofactors(node.right, rightAcc, out)
}

// craCommonCoefficientDenominator returns a polynomial divisible by every coefficient
// denominator appearing in residues, or nil when they are all constant (nothing to clear).
//
// Distinct denominators are multiplied together; structurally equal ones are counted once,
// which is what keeps D small in practice because the residues overwhelmingly share
// denominators. This is a common denominator, not necessarily the least one — sufficient for
// exactness, and deliberately avoiding a GCD/LCM computation here, since GCD cost on these
// coefficients is the very thing being avoided.
func craCommonCoefficientDenominator(residues []*PolyOverField) *PolyMV {
	seen := make(map[string]bool)
	var product *PolyMV
	consider := func(c *RationalFunc) {
		if c == nil || c.Den == nil || c.Den.IsConstant() {
			return
		}
		key := c.Den.String()
		if seen[key] {
			return
		}
		seen[key] = true
		if product == nil {
			product = c.Den
			return
		}
		product = product.Mul(c.Den)
	}
	for _, r := range residues {
		if r == nil {
			continue
		}
		consider(r.Const)
		for t := r.Head; t != nil; t = t.Next {
			consider(t.Coeff)
		}
	}
	return product
}

func linearCombinationCRT(node *craSubproductNode, scaledResidues []*PolyOverField) (*PolyOverField, error) {
	if node == nil {
		return nil, errors.New("fast CRT: nil node in linear combination")
	}
	if node.end-node.start == 1 {
		return scaledResidues[node.start], nil
	}
	left, err := linearCombinationCRT(node.left, scaledResidues)
	if err != nil {
		return nil, err
	}
	right, err := linearCombinationCRT(node.right, scaledResidues)
	if err != nil {
		return nil, err
	}
	return left.Mul(node.right.product).Add(right.Mul(node.left.product)), nil
}
