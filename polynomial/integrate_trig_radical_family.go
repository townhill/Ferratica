package polynomial

// The closed family of trigonometric half-integer powers used by integrate_trig_radical_by_parts.go.
//
// A main atom M and its companion N (sin/cos, cos/sin, csc/cot, sec/tan of one argument u, du/dx = f) span,
// over K = Q(parameters), the functions
//        F = sum_q alpha_q M^q + sum_q beta_q N M^q,     q in 1/2 + Z.
// With M' = tM N (tM = +1 sin, -1 cos for the "sine type" where M' = +-N, N' = -+M, N^2 = 1 - M^2) the
// derivatives stay in the family (all identities exact for the principal powers: M^(q-1) = M^q / M):
//   sine type, s = +1 for sin, -1 for cos:
//        (M^q)'      = q s N M^(q-1)               (N M^q)' = q s M^(q-1) - (q+1) s M^(q+1)
//   cosecant type, t = -1 for csc, +1 for sec (M' = t N M, N' = t M^2, N^2 = M^2 - 1):
//        (M^q)'      = q t N M^q                   (N M^q)' = t (q+1) M^(q+2) - q t M^q
// Hence an N M^q is elementary-integrable in closed form (a power of M), and a pure power M^q reduces,
// modulo derivatives of N M^p, to the two representatives M^(1/2) and M^(-1/2) (the E and F integrals
// of NIST Handbook 19.2.4, 19.2.5 for M = sin): the reduction below is the exact recurrence, never an
// approximation. Whatever remains after the reduction is the NON-elementary part.

import (
	"math/big"

	"ferratica/ast"
)

type trbpType struct {
	main, comp string
	sine       bool // sine type (otherwise cosecant type)
	sign       int  // s (sine type) or t (cosecant type)
}

var trbpTypes = map[string]trbpType{
	"sin": {"sin", "cos", true, 1},
	"cos": {"cos", "sin", true, -1},
	"csc": {"csc", "cot", false, -1},
	"sec": {"sec", "tan", false, 1},
}

// trbpFn is a function of the family: coefficients by exponent key (the rational's text).
type trbpFn struct {
	alpha map[string]*RationalFunc // M^q
	beta  map[string]*RationalFunc // N M^q
	qs    map[string]*big.Rat
}

func newTrbpFn() *trbpFn {
	return &trbpFn{map[string]*RationalFunc{}, map[string]*RationalFunc{}, map[string]*big.Rat{}}
}

func (f *trbpFn) add(cx *ekCtx, m map[string]*RationalFunc, q *big.Rat, c *RationalFunc) {
	key := q.RatString()
	f.qs[key] = new(big.Rat).Set(q)
	if prev, ok := m[key]; ok {
		m[key] = ekAdd(cx, prev, c)
	} else {
		m[key] = c
	}
}

func (f *trbpFn) addAlpha(cx *ekCtx, q *big.Rat, c *RationalFunc) { f.add(cx, f.alpha, q, c) }
func (f *trbpFn) addBeta(cx *ekCtx, q *big.Rat, c *RationalFunc)  { f.add(cx, f.beta, q, c) }

// scaled returns c*f.
func (f *trbpFn) scaled(cx *ekCtx, c *RationalFunc) *trbpFn {
	out := newTrbpFn()
	for k, v := range f.alpha {
		out.addAlpha(cx, f.qs[k], ekMul(cx, c, v))
	}
	for k, v := range f.beta {
		out.addBeta(cx, f.qs[k], ekMul(cx, c, v))
	}
	return out
}

// plus returns f + g.
func (f *trbpFn) plus(cx *ekCtx, g *trbpFn) *trbpFn {
	out := f.scaled(cx, ekConst(1))
	for k, v := range g.alpha {
		out.addAlpha(cx, g.qs[k], v)
	}
	for k, v := range g.beta {
		out.addBeta(cx, g.qs[k], v)
	}
	return out
}

func trbpRat(n, d int64) *big.Rat { return big.NewRat(n, d) }

func trbpRK(r *big.Rat) *RationalFunc { return NewRationalConst(r) }

// betaAntiderivative: int beta N M^q du = beta M^(q+1)/((q+1) s) (sine type), beta M^q/(q t) (cosecant type).
func (ty trbpType) betaAntiderivative(q *big.Rat) (shift *big.Rat, div *big.Rat, ok bool) {
	if ty.sine {
		shift = new(big.Rat).Add(q, trbpRat(1, 1))
		div = new(big.Rat).Mul(shift, trbpRat(int64(ty.sign), 1))
	} else {
		shift = new(big.Rat).Set(q)
		div = new(big.Rat).Mul(q, trbpRat(int64(ty.sign), 1))
	}
	return shift, div, div.Sign() != 0
}

// relation returns (lower exponent l, shift s, a, b) with (N M^(l+s))' = a M^l + b M^(l+2).
func (ty trbpType) relation(l *big.Rat) (shift, a, b *big.Rat) {
	one := trbpRat(1, 1)
	sg := trbpRat(int64(ty.sign), 1)
	if ty.sine {
		// (N M^(l+1))' = (l+1) s M^l - (l+2) s M^(l+2)
		a = new(big.Rat).Mul(new(big.Rat).Add(l, one), sg)
		b = new(big.Rat).Neg(new(big.Rat).Mul(new(big.Rat).Add(l, trbpRat(2, 1)), sg))
		return one, a, b
	}
	// (N M^l)' = -l t M^l + t (l+1) M^(l+2)
	a = new(big.Rat).Neg(new(big.Rat).Mul(l, sg))
	b = new(big.Rat).Mul(new(big.Rat).Add(l, one), sg)
	return trbpRat(0, 1), a, b
}

// integrate returns an antiderivative in u of f: the elementary part G (in the family) and the leftover
// coefficients of M^(1/2) and M^(-1/2) (the non-elementary part). ok is false on a q outside 1/2 + Z or
// on a division by zero (a logarithm).
func (ty trbpType) integrate(cx *ekCtx, f *trbpFn) (g *trbpFn, left *trbpFn, ok bool) {
	g, left = newTrbpFn(), newTrbpFn()
	for k, c := range f.beta {
		shift, div, okB := ty.betaAntiderivative(f.qs[k])
		if !okB {
			return nil, nil, false
		}
		g.addAlpha(cx, shift, ekMul(cx, c, trbpRK(new(big.Rat).Inv(div))))
	}
	work := map[string]*RationalFunc{}
	qs := map[string]*big.Rat{}
	for k, c := range f.alpha {
		work[k], qs[k] = c, f.qs[k]
	}
	half, mhalf := trbpRat(1, 2), trbpRat(-1, 2)
	for {
		var pick *big.Rat
		for k, c := range work {
			q := qs[k]
			if c.IsZero() || q.Cmp(half) == 0 || q.Cmp(mhalf) == 0 {
				continue
			}
			if q.Denom().Cmp(big.NewInt(2)) != 0 {
				return nil, nil, false // only q in 1/2 + Z
			}
			if pick == nil || (pick.Sign() > 0 && q.Cmp(pick) > 0) || (pick.Sign() < 0 && (q.Sign() > 0 || q.Cmp(pick) < 0)) {
				pick = q
			}
		}
		if pick == nil {
			break
		}
		key := pick.RatString()
		c := work[key]
		var l *big.Rat
		high := pick.Sign() > 0
		if high {
			l = new(big.Rat).Sub(pick, trbpRat(2, 1))
		} else {
			l = new(big.Rat).Set(pick)
		}
		shift, a, b := ty.relation(l)
		pivot := b
		if !high {
			pivot = a
		}
		if pivot.Sign() == 0 {
			return nil, nil, false
		}
		lam := ekMul(cx, c, trbpRK(new(big.Rat).Inv(pivot)))
		g.addBeta(cx, new(big.Rat).Add(l, shift), lam)
		sub := func(q *big.Rat, coef *big.Rat) {
			k2 := q.RatString()
			qs[k2] = new(big.Rat).Set(q)
			term := ekMul(cx, lam, trbpRK(coef))
			if prev, has := work[k2]; has {
				work[k2] = ekSub(cx, prev, term)
			} else {
				work[k2] = ekNeg(term)
			}
		}
		sub(l, a)
		sub(new(big.Rat).Add(l, trbpRat(2, 1)), b)
		work[key] = ekConst(0) // exactly cancelled by construction (sub(l, a) or sub(l+2, b) hits key)
	}
	for k, c := range work {
		if !c.IsZero() {
			left.addAlpha(cx, qs[k], c)
		}
	}
	return g, left, true
}

// trbpFnToAST writes the family function with the atoms as given by the user (mainAST, compAST).
func trbpFnToAST(f *trbpFn, mainAST, compAST ast.Expr) (ast.Expr, error) {
	var out ast.Expr = sfbpZero()
	emit := func(m map[string]*RationalFunc, withN bool) error {
		for k, c := range m {
			if c.IsZero() {
				continue
			}
			ca, err := ekToAST(c)
			if err != nil {
				return err
			}
			var pw ast.Expr = ast.NewPower(cloneExprAST(mainAST), sfbpRat(f.qs[k]))
			if withN {
				pw = ast.NewMul(cloneExprAST(compAST), pw)
			}
			out = ast.NewAdd(out, ast.NewMul(ca, pw))
		}
		return nil
	}
	if err := emit(f.alpha, false); err != nil {
		return nil, err
	}
	if err := emit(f.beta, true); err != nil {
		return nil, err
	}
	return out, nil
}
