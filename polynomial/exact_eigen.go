package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// Eigenvectors over K = Q(parameters) and its algebraic extensions (exact_linalg.go).
//
// The characteristic polynomial is factored over Q into irreducible factors in the parameters
// and the eigenvalue unknown x. A factor of positive degree in x that is irreducible in
// Q[parameters][x] is irreducible in K[x] (Gauss's lemma), so L = K[x]/(f) is a field, and the
// null space of A - x*I computed over L is the eigenspace of every root of f at once: each root
// is the image of x under an embedding of L. The roots themselves are written by the equation
// solver (SolveEquationString), which either lists all deg(f) of them in closed form or declines.

// ExactEigenspace is one eigenvalue with its algebraic multiplicity and a basis of its eigenspace;
// the geometric multiplicity is len(Basis).
type ExactEigenspace struct {
	Eigenvalue   string
	Multiplicity int
	Basis        [][]string
}

// ExactEigen lists every distinct eigenvalue. It is valid wherever Conditions hold.
type ExactEigen struct {
	Spaces     []ExactEigenspace
	Conditions []string
}

// exCoefficientsIn returns the coefficients of p as a polynomial in the generator gi, lowest
// degree first.
func exCoefficientsIn(p *spPoly, gi int) []*spPoly {
	var out []*spPoly
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		d := 0
		var ri, re []int
		for j := range idx {
			if idx[j] == gi {
				d = exp[j]
			} else {
				ri, re = append(ri, idx[j]), append(re, exp[j])
			}
		}
		for len(out) <= d {
			q := spZero()
			q.den.Set(p.den)
			out = append(out, q)
		}
		out[d].terms[spKey(ri, re)] = new(big.Int).Set(c)
	}
	for _, q := range out {
		q.normalize()
	}
	return out
}

func (c *exCtx) toK(p *spPoly) *RationalFunc {
	return NewRationalFunc(spToPolyMV(p, c.g), NewPolyConst(big.NewRat(1, 1)))
}

// freshName returns a symbol name that the input does not use.
func (c *exCtx) freshName(base string) string {
	name := base
	for {
		if _, used := c.g.index[name]; !used {
			return name
		}
		name += "Z"
	}
}

// exMonicFactor is an irreducible factor of a polynomial over K, made monic.
type exMonicFactor struct {
	lower []*RationalFunc // coefficients below the leading 1, lowest degree first
	mult  int
	text  string // the primitive factor, printed in the unknown
}

// factorOverK factors sum_k coef[k]*x^k over K into monic irreducible factors, sorted by
// degree and, among linear factors with a rational root, by the root. Each leading coefficient
// divided out is recorded. The elements of candidates are tried as roots first and divided out
// exactly, with their multiplicity: the diagonal of a triangular matrix is its spectrum, and a
// root found this way spares the factorizer a polynomial in many symbols, on which it is slow.
// A candidate that is not a root costs one evaluation and changes nothing.
func (c *exCtx) factorOverK(coef []*RationalFunc, unknown string, candidates ...*RationalFunc) ([]exMonicFactor, error) {
	x, err := c.parse(unknown)
	if err != nil {
		return nil, err
	}
	gi := c.g.index[unknown]
	var out []exMonicFactor
	rest := append([]*RationalFunc(nil), coef...)
	for _, r := range candidates {
		mult := 0
		for len(rest) > 1 {
			// Synthetic division by x - r: quotient q and remainder rest(r).
			q := make([]*RationalFunc, len(rest)-1)
			carry := exZero
			for k := len(rest) - 1; k >= 1; k-- {
				carry = rest[k].Add(carry.Mul(r))
				q[k-1] = carry
			}
			if !rest[0].Add(carry.Mul(r)).IsZero() {
				break
			}
			rest, mult = q, mult+1
		}
		if mult > 0 {
			out = append(out, exMonicFactor{lower: []*RationalFunc{r.Neg()}, mult: mult, text: unknown + " - (" + c.format(r) + ")"})
		}
	}
	var factors []spPolyFactor
	if len(rest) > 1 {
		sum, power := exZero, exOne
		for _, ck := range rest {
			sum = sum.Add(ck.Mul(power))
			power = power.Mul(x)
		}
		num, err := spFromPolyMV(sum.Num, c.g)
		if err != nil {
			return nil, err
		}
		irreducible, budget := len(rest) == 3 && irreducibleQuadratic(num, gi), exRootFactorBudget
		if irreducible && c.otherOrderFirst && nonlinearInManySymbols(num) {
			return nil, &factorOverKDeclined{len(rest) - 1, errors.New("the unknowns are eliminated in another order first")}
		}
		if irreducible && c.quadraticsByProof {
			factors = []spPolyFactor{{poly: num, mult: 1}}
		} else {
			if irreducible {
				budget = exProvedFactorBudget
			}
			if factors, err = exFactorize(num, c.g, budget); err != nil {
				return nil, &factorOverKDeclined{len(rest) - 1, err}
			}
		}
	}
	for _, f := range factors {
		cs := exCoefficientsIn(f.poly, gi)
		d := len(cs) - 1
		if d < 1 {
			continue // a unit of K
		}
		lcInv := c.inv(c.toK(cs[d]))
		mf := exMonicFactor{mult: f.mult, lower: make([]*RationalFunc, d)}
		for j := 0; j < d; j++ {
			mf.lower[j] = c.toK(cs[j]).Mul(lcInv)
		}
		mf.text, _ = f.poly.format(c.g)
		out = append(out, mf)
	}
	sort.SliceStable(out, func(a, b int) bool {
		fa, fb := out[a], out[b]
		if len(fa.lower) != len(fb.lower) {
			return len(fa.lower) < len(fb.lower)
		}
		if len(fa.lower) == 1 && fa.lower[0].IsConstant() && fb.lower[0].IsConstant() {
			// The roots are -lower[0]: ascending roots are descending lower[0].
			return exConstant(fa.lower[0]).Cmp(exConstant(fb.lower[0])) > 0
		}
		return fa.text < fb.text
	})
	return out, nil
}

func exConstant(r *RationalFunc) *big.Rat {
	if r.IsZero() {
		return new(big.Rat)
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const)
}

// evalMonic evaluates x^d + sum lower[j]*x^j at an element of the tower.
func (t *exTower) evalMonic(lower []*RationalFunc, at exElem) exElem {
	acc := t.fromK(exOne)
	for j := len(lower) - 1; j >= 0; j-- {
		acc = t.add(t.mul(acc, at), t.fromK(lower[j]), 1)
	}
	return acc
}

// MatrixEigenvectorsExact returns, for every distinct eigenvalue, its algebraic multiplicity and
// a basis of its eigenspace. Every basis vector is checked by (A - eigenvalue*I)*v = 0 in exact
// arithmetic. With parameters, the conditions also keep the eigenvalues distinct: the
// discriminant of each factor of the characteristic polynomial and the resultant of each pair of
// factors must not vanish, since otherwise the multiplicities change. An eigenvalue with no
// closed form declines the whole problem: a partial list is never returned.
func MatrixEigenvectorsExact(matrixRaw string) (*ExactEigen, error) {
	c := newExCtx()
	A, err := exParseMatrix(c, matrixRaw)
	if exNotRational(err) {
		f, A, _, err := readFunctions(matrixRaw, "")
		if err != nil {
			return nil, err
		}
		return f.eigenvectors(A)
	}
	if err != nil {
		return nil, err
	}
	if err := exNeedSquare(A, "eigenvectors"); err != nil {
		return nil, err
	}
	n := len(A)
	unknown := c.freshName("eigenvalueUnknown")
	coef := exCharpolyCoefficients(A)
	diagonal := make([]*RationalFunc, len(A))
	for i := range A {
		diagonal[i] = A[i][i]
	}
	factors, err := c.factorOverK(coef, unknown, diagonal...)
	if err != nil {
		return nil, err
	}
	total := 0
	for _, f := range factors {
		total += len(f.lower) * f.mult
	}
	if total != n {
		return nil, fmt.Errorf("the factors of the characteristic polynomial have total degree %d, not %d", total, n)
	}
	base := &exTower{c: c}
	res := &ExactEigen{}
	for fi, f := range factors {
		d := len(f.lower)
		lower := make([]exElem, d)
		for j := range lower {
			lower[j] = base.fromK(f.lower[j])
		}
		t := base.extend(lower)
		lam := t.gen(0)
		B := t.lift(A)
		for i := 0; i < n; i++ {
			B[i][i] = t.add(B[i][i], lam, -1)
		}
		basis, _, err := t.nullspace(B)
		if err != nil {
			return nil, err
		}
		if len(basis) == 0 || len(basis) > f.mult {
			return nil, fmt.Errorf("an eigenspace of dimension %d for an eigenvalue of multiplicity %d", len(basis), f.mult)
		}
		if c.hasParameters() {
			// Distinct roots: f'(x) is a unit modulo f exactly when the discriminant is nonzero,
			// and g(x) is one exactly when the resultant of f and g is.
			if d > 1 {
				deriv := t.fromK(NewRationalConst(big.NewRat(int64(d), 1)))
				for j := d - 1; j >= 1; j-- {
					deriv = t.add(t.mul(deriv, lam), t.fromK(f.lower[j].Mul(NewRationalConst(big.NewRat(int64(j), 1)))), 1)
				}
				if _, err := t.inv(deriv); err != nil {
					return nil, err
				}
			}
			for _, other := range factors[fi+1:] {
				if _, err := t.inv(t.evalMonic(other.lower, lam)); err != nil {
					return nil, err
				}
			}
		}
		if d == 1 {
			res.Spaces = append(res.Spaces, ExactEigenspace{Eigenvalue: c.format(lam[0]), Multiplicity: f.mult, Basis: t.formatVectors(basis, nil)})
			continue
		}
		shown := strings.ReplaceAll(f.text, unknown, "x")
		roots, err := solveEquationRoots(f.text, unknown)
		if err != nil {
			return nil, fmt.Errorf("the eigenvalues that are roots of %s have no exact expression here (%v)", shown, err)
		}
		if len(roots.Solutions) != d || len(roots.Parameters) > 0 {
			return nil, fmt.Errorf("the solver listed %d of the %d eigenvalues that are roots of %s", len(roots.Solutions), d, shown)
		}
		for _, r := range roots.Solutions {
			vectors := t.formatVectors(basis, []string{r})
			for _, v := range vectors {
				for i := 0; i < n; i++ {
					row := "-(" + r + ")*(" + v[i] + ")"
					for j := 0; j < n; j++ {
						row += " + (" + c.format(A[i][j]) + ")*(" + v[j] + ")"
					}
					if !c.numericallyZero(row) {
						return nil, fmt.Errorf("an eigenvector for the eigenvalue %s failed the numeric check of its printed form", r)
					}
				}
			}
			res.Spaces = append(res.Spaces, ExactEigenspace{Eigenvalue: r, Multiplicity: f.mult, Basis: vectors})
		}
	}
	res.Conditions = c.conditions()
	return res, nil
}

// irreducibleQuadratic reports a proof that p, of degree 2 in the generator gi, has no root in the field of
// its other generators. The discriminant would be the square of a rational function then, and its value at
// integers the square of a rational number.
func irreducibleQuadratic(p *spPoly, gi int) bool {
	parts, degree := spCoefficientsIn(p, gi)
	if degree != 2 {
		return false
	}
	for start := int64(2); start < 6; start++ {
		at := func(c *spPoly) *big.Rat {
			sum := new(big.Rat)
			if c == nil {
				return sum
			}
			for k, n := range c.terms {
				term := new(big.Int).Set(n)
				idx, exp := spKeyPairs(k)
				for j, g := range idx {
					value := big.NewInt(start + int64(g*g)%23)
					term.Mul(term, value.Exp(value, big.NewInt(int64(exp[j])), nil))
				}
				sum.Add(sum, new(big.Rat).SetFrac(term, c.den))
			}
			return sum
		}
		a, b, c := at(parts[2]), at(parts[1]), at(parts[0])
		discriminant := new(big.Rat).Mul(b, b)
		discriminant.Sub(discriminant, a.Mul(a, c).Mul(a, big.NewRat(4, 1)))
		if discriminant.Sign() == 0 {
			continue
		}
		if _, square := exactSqrtRat(discriminant); !square {
			return true
		}
	}
	return false
}
