package polynomial

import (
	"fmt"
	"math/big"
)

// The field F* of Singer-Saunders-Caviness Proposition 5.4, p. 981.
//
// Source image: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_16.png = journal p. 981.
//
//	PROPOSITION 5.4. Let C be an algebraically closed field and F a purely exponential extension
//	of C(x), where x' = 1 and c' = 0 for all c in C. One can construct a purely exponential
//	extension F* of C(x), containing F, which has the following property:
//
//	  (5.2)  If u and v satisfy v' = u'v and u and v are algebraic over F with v^2 in F, then
//	         u and v are in F*.
//
//	Proof. Let F = C(x, theta_1, ..., theta_n) where theta_i' = u_i' theta_i with u_i in
//	C(x, theta_1, ..., theta_{i-1}) and let F* = C(x, theta_1^{1/2}, ..., theta_n^{1/2}).
//
// WHY THIS STAGE EXISTS. Theorem 4.1 (p. 977) guarantees only that u and v are ALGEBRAIC over F,
// not that they lie in F. Example 1.2 (p. 969) is the paper's own demonstration:
//
//	int exp(-exp x + x/2) dx = sqrt(pi) * erf(exp(x/2)),   and exp(x/2) is not in F.
//
// F* is what brings such a witness into a concrete, computable field. In the exponential
// representation the construction is immediate: theta = exp(u) has theta^{1/2} = exp(u/2), so
// F* is obtained by HALVING every generator's operand. F* is then again purely exponential over
// C(x), as Proposition 5.4 requires, and each old generator reappears as the square of a new one.
//
// The generators of F* are algebraically independent over C(x): the theta_i are, and adjoining
// a square root of each neither raises nor lowers the transcendence degree.

// SquareRootTower is the embedding F -> F* of Proposition 5.4.
type SquareRootTower struct {
	// Source is the original field F.
	Source *DifferentialField

	// Star is F* = C(x, theta_1^{1/2}, ..., theta_n^{1/2}).
	Star *DifferentialField

	// Root maps each generator theta_k of F to the name of its square root generator in F*.
	Root map[string]string

	// Image maps each generator theta_k of F to its image in F*, namely (theta_k^{1/2})^2.
	Image map[string]*RationalFunc
}

// AdjoinSquareRootsOfGenerators constructs F* from F per Proposition 5.4.
//
// F must be a purely exponential extension of C(x); otherwise the construction does not apply
// and an *ErrNotPurelyExponential is returned.
func AdjoinSquareRootsOfGenerators(field *DifferentialField) (*SquareRootTower, error) {
	if _, err := AnalyzePurelyExponentialTower(field); err != nil {
		return nil, err
	}

	star := NewDifferentialField(field.BaseVar)
	star.ConstField = field.ConstField

	used := map[string]bool{field.BaseVar: true}
	for _, ext := range field.Extensions {
		used[ext.Var] = true
	}

	out := &SquareRootTower{
		Source: field,
		Star:   star,
		Root:   make(map[string]string, len(field.Extensions)),
		Image:  make(map[string]*RationalFunc, len(field.Extensions)),
	}

	half := NewRationalConst(big.NewRat(1, 2))

	// field.Extensions is ordered innermost first, so by the time a generator is reached every
	// generator its operand can mention already has an image.
	for idx, ext := range field.Extensions {
		operand := ext.Operand
		for _, prev := range field.Extensions[:idx] {
			img, ok := out.Image[prev.Var]
			if !ok {
				return nil, fmt.Errorf(
					"AdjoinSquareRootsOfGenerators: generator %q has no image while rewriting %q",
					prev.Var, ext.Var)
			}
			if !rationalFuncDependsOnVar(operand, prev.Var) {
				continue
			}
			operand = substituteVarInRationalFunc(operand, prev.Var, img)
			if operand == nil {
				return nil, fmt.Errorf(
					"AdjoinSquareRootsOfGenerators: substitution of %q into the operand of %q failed",
					prev.Var, ext.Var)
			}
		}

		// theta = exp(w)  =>  theta^{1/2} = exp(w/2).
		halved := operand.Mul(half).Simplify()

		name := freshGeneratorName(used, ext.Var)
		used[name] = true
		if err := star.AddExpExtension(halved, name); err != nil {
			return nil, fmt.Errorf(
				"AdjoinSquareRootsOfGenerators: adjoining exp(%s) as the square root of %q: %w",
				halved.String(), ext.Var, err)
		}

		root := NewRationalFunc(NewPolyVar(name), polyOne).Simplify()
		out.Root[ext.Var] = name
		out.Image[ext.Var] = root.Mul(root).Simplify()
	}

	return out, nil
}

// freshGeneratorName picks a name not already in use. The "sq" prefix keeps F*'s generators
// visually distinct from the builder's t1, t2, ... so that a transported element is never
// mistaken for one over the original field.
func freshGeneratorName(used map[string]bool, basedOn string) string {
	for i := 1; ; i++ {
		candidate := fmt.Sprintf("sq%d_%s", i, basedOn)
		if !used[candidate] {
			return candidate
		}
	}
}

// Transport maps an element of F to its image in F*, replacing every generator theta_k by
// (theta_k^{1/2})^2. The result is equal to the input as a function; it is merely written over
// F*'s generators.
func (s *SquareRootTower) Transport(r *RationalFunc) (*RationalFunc, error) {
	if s == nil {
		return nil, fmt.Errorf("Transport: nil square root tower")
	}
	if r == nil {
		return nil, fmt.Errorf("Transport: nil element")
	}
	out := r
	for _, ext := range s.Source.Extensions {
		if !rationalFuncDependsOnVar(out, ext.Var) {
			continue
		}
		img, ok := s.Image[ext.Var]
		if !ok {
			return nil, fmt.Errorf("Transport: generator %q has no image in F*", ext.Var)
		}
		out = substituteVarInRationalFunc(out, ext.Var, img)
		if out == nil {
			return nil, fmt.Errorf("Transport: substitution of %q failed", ext.Var)
		}
	}
	return out.Simplify(), nil
}

// SquareRootOf returns the generator theta^{1/2} of F* as an element, for a generator theta of F.
func (s *SquareRootTower) SquareRootOf(theta string) (*RationalFunc, bool) {
	if s == nil {
		return nil, false
	}
	name, ok := s.Root[theta]
	if !ok {
		return nil, false
	}
	return NewRationalFunc(NewPolyVar(name), polyOne).Simplify(), true
}

// VerifyTransportCommutesWithDerivation checks that transporting an element into F* and then
// differentiating there gives the same result as differentiating in F and then transporting.
//
// That identity is the whole content of "F* contains F": if it failed, elements of F would mean
// something different once rewritten, and every later stage would be reasoning about the wrong
// function. It is cheap, so the construction is checked rather than assumed.
func (s *SquareRootTower) VerifyTransportCommutesWithDerivation(r *RationalFunc) error {
	if s == nil || s.Source == nil || s.Star == nil {
		return fmt.Errorf("VerifyTransportCommutesWithDerivation: incomplete square root tower")
	}
	if s.Source.DerivOp == nil || s.Star.DerivOp == nil {
		return fmt.Errorf("VerifyTransportCommutesWithDerivation: missing derivation operator")
	}
	transported, err := s.Transport(r)
	if err != nil {
		return err
	}
	lhs := s.Star.DerivOp.DerivRationalFunc(transported).Simplify()

	derivInSource := s.Source.DerivOp.DerivRationalFunc(r).Simplify()
	rhs, err := s.Transport(derivInSource)
	if err != nil {
		return err
	}
	if !lhs.Sub(rhs).Simplify().IsZero() {
		return fmt.Errorf(
			"VerifyTransportCommutesWithDerivation: D(transport(%s)) = %s but transport(D(%s)) = %s",
			r.String(), lhs.String(), r.String(), rhs.String())
	}
	return nil
}
