// Pi pole handling: square roots in K and the quadratic extension K(sqrt(disc)).

package polynomial

import (
	"math/big"
)

func ellipticSqrtInK(d *RationalFunc) (*RationalFunc, bool) {
	if d.IsZero() {
		return d, true
	}
	if d.Num.Var == "" && d.Den.Var == "" && d.Num.Const != nil && d.Den.Const != nil {
		rn, okN := ratSqrtIfPerfectSquare(d.Num.Const)
		rd, okD := ratSqrtIfPerfectSquare(d.Den.Const)
		if okN && okD && rd.Sign() != 0 {
			return NewRationalConst(new(big.Rat).Quo(rn, rd)), true
		}
		return nil, false
	}
	var name string
	for _, v := range RationalFuncVariableNames(d) {
		name = v
		break
	}
	r, ok, err := tryPerfectSquareSqrtInField(d, name)
	if err != nil || !ok || r == nil {
		return nil, false
	}
	return r, true
}

// qext is u + v s with s^2 = disc, an element of the quadratic extension K(s).
type qext struct{ u, v *RationalFunc }

func (q qext) mul(cx *ekCtx, o qext, disc *RationalFunc) qext {
	return qext{
		ekAdd(cx, ekMul(cx, q.u, o.u), ekMul(cx, ekMul(cx, q.v, o.v), disc)),
		ekAdd(cx, ekMul(cx, q.u, o.v), ekMul(cx, q.v, o.u)),
	}
}

func (q qext) add(cx *ekCtx, o qext) qext { return qext{ekAdd(cx, q.u, o.u), ekAdd(cx, q.v, o.v)} }

func (q qext) inv(cx *ekCtx, disc *RationalFunc) (qext, error) {
	norm := ekSub(cx, ekMul(cx, q.u, q.u), ekMul(cx, ekMul(cx, q.v, q.v), disc))
	n, err := ekInv(cx, norm)
	if err != nil {
		return qext{}, err
	}
	return qext{ekMul(cx, q.u, n), ekMul(cx, ekNeg(q.v), n)}, nil
}

// quadPiTerms splits (A + B w)/F, F = w^2 + f1 w + f0, over K(s), s^2 = f1^2 - 4 f0, into the two terms
// c_pm/(1 - nu_pm w): w_pm = (-f1 +- s)/2, r_pm = (A + B w_pm)/(w_pm - w_mp), nu_pm = 1/w_pm and
// c_pm = -r_pm/w_pm (c/(1 - nu w) = -c w0/(w - w0)). Returned as (nu, c) pairs of K(s).
func quadPiTerms(cx *ekCtx, t ellipticQuadTerm) (disc *RationalFunc, nus, cs [2]qext, err error) {
	f1, f0 := t.F[1], t.F[0]
	disc = ekSub(cx, ekMul(cx, f1, f1), ekMul(cx, ekConst(4), f0))
	half := ekMustInv(cx, ekConst(2))
	zero := ekConst(0)
	for i, sg := range []int64{1, -1} {
		wp := qext{ekMul(cx, ekNeg(f1), half), ekMul(cx, ekConst(sg), half)}
		sDen := qext{zero, ekConst(sg)} // w_pm - w_mp = +-s
		num := qext{ekAdd(cx, t.A, ekMul(cx, t.B, wp.u)), ekMul(cx, t.B, wp.v)}
		sInv, err := sDen.inv(cx, disc)
		if err != nil {
			return nil, nus, cs, err
		}
		r := num.mul(cx, sInv, disc)
		wInv, err := wp.inv(cx, disc)
		if err != nil {
			return nil, nus, cs, err
		}
		nus[i] = wInv
		c := r.mul(cx, wInv, disc)
		cs[i] = qext{ekNeg(c.u), ekNeg(c.v)}
	}
	return disc, nus, cs, nil
}
