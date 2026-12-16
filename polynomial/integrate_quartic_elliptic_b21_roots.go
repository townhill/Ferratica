package polynomial

// Roots of a rational quartic as elements of a tower of algebraic constants (integrate_quartic_elliptic_b21_tower.go),
// for the quartic elliptic route. Every root is verified EXACTLY: B(root) = 0 is evaluated in the tower and the four
// roots are pairwise distinct there, so a wrong formula is rejected before it is used (the finished answer is in any
// case certified against the integrand).
//
//   - an irreducible quadratic c2 x^2 + c1 x + c0: one generator s, s^2 = c1^2 - 4 c0 c2, roots (-c1 +- s)/(2 c2)
//     (the quadratic formula);
//   - an irreducible quartic with a rational shift to the form y^4 + p y^2 + q y + r (y = x + c3/(4 c4)):
//     q = 0: y^2 = (-p +- s)/2 with s^2 = p^2 - 4 r (biquadratic), the four roots +-t1, +-t2 with t1^2 = (-p+s)/2,
//     t2^2 = (-p-s)/2, or t2 = rho/t1 when r = rho^2;
//     q != 0: FERRARI. For every z, (y^2 + p/2 + z)^2 = 2 z y^2 - q y + (z^2 + p z + p^2/4 - r); the right side is a
//     perfect square exactly when z is a root of the resolvent cubic 8 z^3 + 8 p z^2 + (2 p^2 - 8 r) z - q^2 = 0, and
//     then it equals 2 z (y - q/(4 z))^2, so y^2 + p/2 + z = +- sigma (y - q/(4 z)) with sigma^2 = 2 z. Solving the two
//     quadratics: y = (sigma +- d1)/2 and y = (-sigma +- d2)/2 with d1^2 = -2z - 2p - sigma q/z and
//     d2^2 = -2z - 2p + sigma q/z. Needs a ROOT z OF THE RESOLVENT IN Q (the quartic has a Galois group inside D4,
//     as the RUBI rows 1/(8+8x-x^3+8x^4)^(1/2) do); the general case needs Cardano's cube root for z and is not
//     built here (the generators would be of degree 3 over Q(sigma...), supported by the tower but not wired).

import (
	"fmt"
	"math/big"

	"ferratica/ast"
)

// qtBuilder collects generators, their radical expressions and the K elements built from them.
type qtBuilder struct {
	cx     *ekCtx
	tw     *ekTower
	rename map[string]ast.Expr
	order  []string
	// classes are the independent square classes of the rational radicands so far (integrate_quartic_elliptic_b21_sqrtclass.go).
	classes []qtClass
}

func newQtBuilder(cx *ekCtx) *qtBuilder {
	tw := &ekTower{}
	cx.tower = tw
	return &qtBuilder{cx: cx, tw: tw, rename: map[string]ast.Expr{}}
}

func qtRat(r *big.Rat) *RationalFunc { return NewRationalConst(new(big.Rat).Set(r)) }

// expand substitutes the radical expression of every generator so far.
func (b *qtBuilder) expand(e ast.Expr) ast.Expr {
	for i := len(b.order) - 1; i >= 0; i-- {
		e = substituteSymbolAST(e, b.order[i], cloneExprAST(b.rename[b.order[i]]))
	}
	return e
}

// sqrtGen adds g with g^2 = d and returns g as an element of K.
func (b *qtBuilder) sqrtGen(d *RationalFunc) (*RationalFunc, error) {
	de, err := ekToAST(d)
	if err != nil {
		return nil, err
	}
	name := fmt.Sprintf("qeG%d", len(b.order)+1)
	g := b.tw.addGenerator(name, []*RationalFunc{ekNeg(d), ekConst(0), ekConst(1)})
	b.rename[name] = ast.NewCall("sqrt", b.expand(de))
	b.order = append(b.order, name)
	return g, nil
}

func (b *qtBuilder) add(x, y *RationalFunc) *RationalFunc { return ekAdd(b.cx, x, y) }
func (b *qtBuilder) sub(x, y *RationalFunc) *RationalFunc { return ekSub(b.cx, x, y) }
func (b *qtBuilder) mul(x, y *RationalFunc) *RationalFunc { return ekMul(b.cx, x, y) }
func (b *qtBuilder) div(x, y *RationalFunc) *RationalFunc {
	return ekMul(b.cx, x, ekMustInv(b.cx, y))
}

// quadraticRoots adds the generator of the irreducible quadratic and returns its two roots.
func (b *qtBuilder) quadraticRoots(c []*big.Rat) ([]*RationalFunc, error) {
	disc := new(big.Rat).Sub(new(big.Rat).Mul(c[1], c[1]), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(c[0], c[2])))
	s, err := b.sqrtOfRational(disc)
	if err != nil {
		return nil, err
	}
	twoA := qtRat(new(big.Rat).Mul(big.NewRat(2, 1), c[2]))
	mb := qtRat(new(big.Rat).Neg(c[1]))
	return []*RationalFunc{b.div(b.add(mb, s), twoA), b.div(b.sub(mb, s), twoA)}, nil
}

// quarticRoots adds generators for an irreducible quartic (coefficients ascending) and returns its four roots.
func (b *qtBuilder) quarticRoots(c []*big.Rat) ([]*RationalFunc, error) {
	q4 := func(a, d *big.Rat) *big.Rat { return new(big.Rat).Quo(a, d) }
	mul := func(a, d *big.Rat) *big.Rat { return new(big.Rat).Mul(a, d) }
	sub := func(a, d *big.Rat) *big.Rat { return new(big.Rat).Sub(a, d) }
	add := func(a, d *big.Rat) *big.Rat { return new(big.Rat).Add(a, d) }
	n := func(i int64) *big.Rat { return big.NewRat(i, 1) }
	// monic: x^4 + b3 x^3 + b2 x^2 + b1 x + b0; x = y + h with h = -b3/4.
	b3, b2, b1, b0 := q4(c[3], c[4]), q4(c[2], c[4]), q4(c[1], c[4]), q4(c[0], c[4])
	h := q4(new(big.Rat).Neg(b3), n(4))
	// y^4 + p y^2 + q y + r (standard depressed quartic).
	b3s := mul(b3, b3)
	p := sub(b2, mul(big.NewRat(3, 8), b3s))
	q := add(sub(b1, mul(q4(mul(b3, b2), n(2)), n(1))), mul(big.NewRat(1, 8), mul(b3s, b3)))
	r := add(sub(b0, mul(q4(mul(b3, b1), n(4)), n(1))), sub(mul(big.NewRat(1, 16), mul(b3s, b2)), mul(big.NewRat(3, 256), mul(b3s, b3s))))
	ys, err := b.depressedRoots(p, q, r)
	if err != nil {
		return nil, err
	}
	hk := qtRat(h)
	for i := range ys {
		ys[i] = b.add(ys[i], hk)
	}
	return ys, nil
}

// depressedRoots: the four roots of y^4 + p y^2 + q y + r (see the file comment).
func (b *qtBuilder) depressedRoots(p, q, r *big.Rat) ([]*RationalFunc, error) {
	pk := qtRat(p)
	half := qtRat(big.NewRat(1, 2))
	if q.Sign() == 0 {
		disc := new(big.Rat).Sub(new(big.Rat).Mul(p, p), new(big.Rat).Mul(big.NewRat(4, 1), r))
		s, err := b.sqrtOfRational(disc)
		if err != nil {
			return nil, err
		}
		mp := ekNeg(pk)
		t1, err := b.sqrtGen(b.mul(b.add(mp, s), half))
		if err != nil {
			return nil, err
		}
		var t2 *RationalFunc
		if rho, ok := qtRatSqrt(r); ok {
			t2 = b.div(qtRat(rho), t1)
		} else if t2, err = b.sqrtGen(b.mul(b.sub(mp, s), half)); err != nil {
			return nil, err
		}
		return []*RationalFunc{t1, ekNeg(t1), t2, ekNeg(t2)}, nil
	}
	z0, ok := qtResolventRoot(p, q, r)
	if !ok {
		return nil, errEllipticDecline
	}
	zk := qtRat(z0)
	sigma, err := b.sqrtOfRational(new(big.Rat).Mul(big.NewRat(2, 1), z0))
	if err != nil {
		return nil, err
	}
	// d^2 = -2 z - 2 p -+ sigma q / z
	base := b.sub(b.mul(qtRat(big.NewRat(-2, 1)), zk), b.mul(qtRat(big.NewRat(2, 1)), pk))
	sq := b.div(b.mul(sigma, qtRat(q)), zk)
	d1, err := b.sqrtGen(b.sub(base, sq))
	if err != nil {
		return nil, err
	}
	d2, err := b.sqrtGen(b.add(base, sq))
	if err != nil {
		return nil, err
	}
	return []*RationalFunc{
		b.mul(b.add(sigma, d1), half), b.mul(b.sub(sigma, d1), half),
		b.mul(b.add(ekNeg(sigma), d2), half), b.mul(b.sub(ekNeg(sigma), d2), half),
	}, nil
}

// qtRatSqrt returns rho with rho^2 = r (r > 0 a square of a rational).
func qtRatSqrt(r *big.Rat) (*big.Rat, bool) {
	if r.Sign() <= 0 {
		return nil, false
	}
	n, d := new(big.Int).Sqrt(r.Num()), new(big.Int).Sqrt(r.Denom())
	if new(big.Int).Mul(n, n).Cmp(r.Num()) != 0 || new(big.Int).Mul(d, d).Cmp(r.Denom()) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(n, d), true
}

// qtResolventRoot finds a rational root z of 8 z^3 + 8 p z^2 + (2 p^2 - 8 r) z - q^2 (rational root theorem on the
// integer-scaled cubic; the divisor sets are small for the quartics of interest and capped).
func qtResolventRoot(p, q, r *big.Rat) (*big.Rat, bool) {
	coeffs := []*big.Rat{
		new(big.Rat).Neg(new(big.Rat).Mul(q, q)),
		new(big.Rat).Sub(new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(p, p)), new(big.Rat).Mul(big.NewRat(8, 1), r)),
		new(big.Rat).Mul(big.NewRat(8, 1), p),
		big.NewRat(8, 1),
	}
	return qtRationalRoot(coeffs)
}

// qtRationalRoot returns a nonzero rational root of the cubic (ascending coefficients) via FactorUnivariateQ.
func qtRationalRoot(coeffs []*big.Rat) (*big.Rat, bool) {
	var poly = NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c.Sign() != 0 {
			poly = poly.Add(NewPolyOverFieldMonomial("x", NewRationalConst(c), k))
		}
	}
	factors, err := FactorUnivariateQ(poly)
	if err != nil {
		return nil, false
	}
	for _, f := range factors {
		fc, ok := qeCoeffsOf(f)
		if ok && len(fc) == 2 {
			root := new(big.Rat).Quo(new(big.Rat).Neg(fc[0]), fc[1])
			if root.Sign() != 0 {
				return root, true
			}
		}
	}
	return nil, false
}

// qeTowerRoots factors the rational polynomial B (degree 4, ascending coefficients) over Q and returns the leading
// coefficient and all four roots as elements of the tower, with the radical expression of each generator. ok is false
// when a factor has degree 3, or an irreducible quartic outside the cases above, or a root fails the exact check.
func qeTowerRoots(cx *ekCtx, coeffs []*big.Rat) (lc *RationalFunc, roots []*RationalFunc, rename map[string]ast.Expr, ok bool) {
	if len(coeffs) != 5 {
		return nil, nil, nil, false
	}
	var p = NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c.Sign() != 0 {
			p = p.Add(NewPolyOverFieldMonomial("x", NewRationalConst(c), k))
		}
	}
	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, nil, nil, false
	}
	b := newQtBuilder(cx)
	for _, f := range factors {
		fc, okC := qeCoeffsOf(f)
		if !okC {
			return nil, nil, nil, false
		}
		var rs []*RationalFunc
		var err error
		switch len(fc) - 1 {
		case 0:
			continue
		case 1:
			rs = []*RationalFunc{qtRat(new(big.Rat).Quo(new(big.Rat).Neg(fc[0]), fc[1]))}
		case 2:
			rs, err = b.quadraticRoots(fc)
		case 4:
			rs, err = b.quarticRoots(fc)
		default:
			return nil, nil, nil, false
		}
		if err != nil {
			return nil, nil, nil, false
		}
		roots = append(roots, rs...)
	}
	if len(roots) != 4 || !qtVerifyRoots(cx, coeffs, roots) {
		return nil, nil, nil, false
	}
	return qtRat(coeffs[4]), roots, b.rename, true
}

// qtVerifyRoots checks B(root) = 0 for every root and root_i != root_j, exactly in the tower.
func qtVerifyRoots(cx *ekCtx, coeffs []*big.Rat, roots []*RationalFunc) bool {
	ks := make([]*RationalFunc, len(coeffs))
	for i, c := range coeffs {
		ks[i] = qtRat(c)
	}
	return qtVerifyRootsK(cx, ks, roots)
}

func qtVerifyRootsK(cx *ekCtx, coeffs []*RationalFunc, roots []*RationalFunc) bool {
	for _, r := range roots {
		acc := ekConst(0)
		for k := len(coeffs) - 1; k >= 0; k-- {
			acc = ekAdd(cx, ekMul(cx, acc, r), coeffs[k])
		}
		if !acc.IsZero() {
			return false
		}
	}
	for i := range roots {
		for j := i + 1; j < len(roots); j++ {
			if ekSub(cx, roots[i], roots[j]).IsZero() {
				return false
			}
		}
	}
	return true
}
