package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// Elliptic integrals in the forms of definite integrals: the amplitudes arcsin and arccos, a parameter
// m > 1, and the zero at the lower bound. The second argument is the parameter m, as in EllipticF(phi, m).

// sineOfAmplitude is sin(phi) with sin(arcsin(u)) = u and sin(arccos(u)) = sqrt(1 - u^2), identities of the
// principal values.
func (v *dfEnv) sineOfAmplitude(phi *dfForm) *dfForm {
	if a, ok := phi.atom(); ok && a.kind == dfCall {
		switch a.name {
		case "arcsin":
			return a.args[0]
		case "arccos":
			return v.pow(v.sub(dfOneForm, v.powInt(a.args[0], 2)), dfHalfRat)
		}
	}
	return v.trig("sin", phi)
}

// reciprocalModulus writes an elliptic integral of a constant parameter m > 1 with the parameter 1/m: with
// sin(b) = sqrt(m)*sin(phi), for 0 <= phi <= pi/2 and m*sin(phi)^2 <= 1,
//
//	F(phi | m) = F(b | 1/m)/sqrt(m),
//	E(phi | m) = sqrt(m)*(E(b | 1/m) - (1 - 1/m)*F(b | 1/m)),
//
// NIST Handbook 19.7.4 in the parameter.
func (v *dfEnv) reciprocalModulus(name string, phi, m *dfForm) (*dfForm, bool) {
	q, ok := m.rat()
	if !ok || q.Cmp(dfOneRat) <= 0 || !phi.isConstant() || !v.isReal(phi) || v.sign(phi) <= 0 {
		return nil, false
	}
	if gap := v.sub(v.scale(dfPiForm, dfHalfRat), phi); !gap.isZero() && v.sign(gap) <= 0 {
		return nil, false
	}
	root := v.pow(m, dfHalfRat)
	t := v.mul2(root, v.sineOfAmplitude(phi))
	if gap := v.sub(dfOneForm, t); !gap.isZero() && v.sign(gap) <= 0 {
		return nil, false
	}
	b, inverse := v.call("arcsin", []*dfForm{t}), dfRatForm(new(big.Rat).Inv(q))
	first := v.call(dfEllipticF, []*dfForm{b, inverse})
	if name == dfEllipticF {
		return v.div(first, root), true
	}
	second := v.call(dfEllipticE, []*dfForm{b, inverse})
	return v.mul2(root, v.sub(second, v.mul2(v.sub(dfOneForm, inverse), first))), true
}

// dropZeroAmplitudes replaces the elliptic integrals of amplitude 0, which are 0, in a sum.
func dropZeroAmplitudes(e ast.Expr) (ast.Expr, bool) {
	changed := false
	out := mapExprAST(e, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || c.Callee == nil {
			return n
		}
		place := map[string]int{"ellipticf": 0, "elliptice": 0, "ellipticpi": 1}
		at, ok := place[ast.FunctionKey(c.Callee.Name, len(c.Args))]
		if !ok || len(c.Args) <= at || !isZeroBound(ast.Format(c.Args[at])) {
			return n
		}
		changed = true
		return ast.NewNumberLiteral(new(big.Rat))
	})
	if !changed {
		return e, false
	}
	// The zeros leave the sums and products around them.
	zero := func(u ast.Expr) bool { q, ok := asRatDefinite(u); return ok && q.Sign() == 0 }
	return mapExprAST(out, func(n ast.Expr) ast.Expr {
		switch t := n.(type) {
		case *ast.UnaryExpr:
			if zero(t.Expr) {
				return t.Expr
			}
		case *ast.BinaryExpr:
			left, right := zero(t.Left), zero(t.Right)
			switch {
			case t.Op == ast.BinaryAdd && left:
				return t.Right
			case t.Op == ast.BinaryAdd && right, t.Op == ast.BinarySub && right, t.Op == ast.BinaryMul && left:
				return t.Left
			case t.Op == ast.BinarySub && left:
				return negateExpr(t.Right)
			case t.Op == ast.BinaryMul && right:
				return t.Right
			case t.Op == ast.BinaryDiv && left && !right:
				return t.Left
			}
		}
		return n
	}), true
}
