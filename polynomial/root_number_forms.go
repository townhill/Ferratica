package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// Algebraic numbers RootOf(P, k) in the parts of the engine that decide signs: the normal form of definite_form.go, the interval
// evaluator of constant_enclosure.go, and the critical points.

// algebraicConstantSign is the sign of an algebraic number that is written as one, decided in its number field: 0 exactly when the number
// is 0. real is false for a number that is not real, whose sign is not given. ok is false when nothing is decided.
func algebraicConstantSign(e ast.Expr) (sign int, real, ok bool) {
	k, v, err := algebraicConstantField(e)
	if err != nil {
		return 0, false, false
	}
	if len(v) == 0 {
		return 0, true, true
	}
	err = ballDecide(func(c ball.Ctx) {
		z := k.branchValue(c, v)
		if !z.IsReal() {
			if z.Im.HasZero() {
				ball.Fail(ball.Precision, "whether a number is real is not decided")
			}
			sign, real = 0, false
			return
		}
		s, known := z.Re.Sign()
		if !known {
			ball.Fail(ball.Precision, "the sign of a number is not decided")
		}
		sign, real = s, true
	})
	return sign, real, err == nil
}

// rootNumberForm is an algebraic number in the normal form.
func (v *dfEnv) rootNumberForm(e ast.Expr) *dfForm {
	r, err := readRootNumber(e)
	if err != nil {
		v.fail(err.Error())
	}
	written := r.expr("x")
	if !ast.IsRootNumber(written) {
		return v.fromAST(written)
	}
	c := written.(*ast.CallExpr)
	args := make([]*dfForm, len(c.Args))
	for i, a := range c.Args {
		args[i] = v.fromAST(a)
	}
	return dfAtomForm(newDfAtom(dfCall, c.Callee.Name, nil, args...), dfOneRat)
}

func (a *dfAtom) isRootNumber() bool {
	return a.kind == dfCall && strings.HasPrefix(a.name, ast.RootOfHead+":")
}

// rootNumber is the number of an atom made by rootNumberForm.
func (a *dfAtom) rootNumber() (rootNumber, bool) {
	if !a.isRootNumber() {
		return rootNumber{}, false
	}
	args := make([]ast.Expr, len(a.args))
	for i, u := range a.args {
		q, ok := u.rat()
		if !ok {
			return rootNumber{}, false
		}
		args[i] = ast.NewNumberLiteral(q)
	}
	r, err := readRootNumber(ast.NewCall(a.name, args...))
	return r, err == nil
}

// isRealRootNumber reports a real algebraic number.
func (a *dfAtom) isRealRootNumber() bool {
	r, ok := a.rootNumber()
	return ok && r.isReal()
}

func (u *dfForm) holdsRootNumber() bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.isRootNumber() {
				return true
			}
			for _, a := range f.a.args {
				if a.holdsRootNumber() {
					return true
				}
			}
		}
	}
	return false
}

// rootNumberZeros are the real zeros of an irreducible polynomial, in increasing order.
func (v *dfEnv) rootNumberZeros(p []*big.Rat) ([]*dfForm, bool) {
	roots, err := rootsInOrder(p)
	if err != nil {
		return nil, false
	}
	var out []*dfForm
	for _, r := range roots {
		if r.isReal() {
			out = append(out, v.rootNumberForm(r.expr("x")))
		}
	}
	return out, true
}

// rootNumberIv encloses a real algebraic number.
func (c *ivCtx) rootNumberIv(e ast.Expr) fiv {
	r, err := readRootNumber(e)
	if err != nil || !r.isReal() {
		c.fail("an algebraic number that is not real, or not known")
	}
	var out fiv
	done := false
	stopped := ball.Catch(func() {
		lo, hi, ok := r.at(ball.NewCtx(c.p+32, rootWork)).Re.Ends()
		if ok {
			out, done = fiv{lo, hi}, true
		}
	})
	if stopped != nil || !done {
		c.fail("an algebraic number is not enclosed")
	}
	return out
}
