package polynomial

// Explicit radical roots of a rational quartic, for the quartic elliptic route (integrate_quartic_elliptic_b20.go).
//
// The quartic B(x) is factored over Q (FactorUnivariateQ); each irreducible factor of degree 1, 2 or 3 gets an
// explicit root expression: a rational number, the quadratic formula, or Cardano's formula
// (Lang, Algebra, VI Sect. 2 is not needed: the formula is verified instead). Every root expression is verified
// NUMERICALLY as a root of B with the complex evaluator before it is used, so a wrong branch of a cube root can never
// reach an answer. Cardano (depressed cubic t^3 + p t + q, x = t - b/3): u^3 = -q/2 + s, s^2 = q^2/4 + p^3/27,
// v = -p/(3u), and the three roots are omega^k u + omega^(-k) v with omega = (-1 + sqrt(-3))/2 (principal
// complex powers; the casus irreducibilis needs complex cube roots, which cdEval has).

import (
	"fmt"
	"math/big"
	"math/cmplx"

	"ferratica/ast"
)

// qeRoot is one root of the quartic: rat is set for a rational root, otherwise text is the radical expression.
type qeRoot struct {
	rat  *big.Rat
	text string
	val  complex128
}

func qeRatText(r *big.Rat) string {
	if r.IsInt() {
		return fmt.Sprintf("(%s)", r.Num().String())
	}
	return fmt.Sprintf("((%s)/(%s))", r.Num().String(), r.Denom().String())
}

// qeEvalComplex evaluates a variable-free expression text at no variable.
func qeEvalComplex(text string) (complex128, bool) {
	e, err := parseStandaloneExpr(text)
	if err != nil || e == nil {
		return 0, false
	}
	v, err := cdEval(e, "qe_none", map[string]complex128{})
	if err != nil {
		return 0, false
	}
	return v.v, true
}

func qePolyAt(coeffs []*big.Rat, x complex128) complex128 {
	var acc complex128
	for k := len(coeffs) - 1; k >= 0; k-- {
		f, _ := coeffs[k].Float64()
		acc = acc*x + complex(f, 0)
	}
	return acc
}

// qeRootsOfFactor returns verified radical roots of an irreducible rational polynomial of degree 1, 2 or 3
// (coefficients lowest first).
func qeRootsOfFactor(c []*big.Rat) ([]qeRoot, bool) {
	var texts []string
	switch len(c) - 1 {
	case 1:
		r := new(big.Rat).Quo(new(big.Rat).Neg(c[0]), c[1])
		return []qeRoot{{rat: r, text: qeRatText(r), val: complex(ratFloat(r), 0)}}, true
	case 2:
		a, b, cc := qeRatText(c[2]), qeRatText(c[1]), qeRatText(c[0])
		d := fmt.Sprintf("sqrt(%s^2-4*%s*%s)", b, a, cc)
		texts = []string{fmt.Sprintf("(-%s+%s)/(2*%s)", b, d, a), fmt.Sprintf("(-%s-%s)/(2*%s)", b, d, a)}
	case 3:
		texts = qeCardanoTexts(c)
	default:
		return nil, false
	}
	var out []qeRoot
	for _, t := range texts {
		v, ok := qeEvalComplex(t)
		if !ok || !qeIsRoot(c, v) {
			return nil, false
		}
		out = append(out, qeRoot{text: "(" + t + ")", val: v})
	}
	return out, len(out) > 0
}

func ratFloat(r *big.Rat) float64 { f, _ := r.Float64(); return f }

func qeIsRoot(c []*big.Rat, x complex128) bool {
	scale := 1.0
	for k, ck := range c {
		scale += cmplx.Abs(complex(ratFloat(ck), 0)) * cmplx.Abs(cmplx.Pow(x, complex(float64(k), 0)))
	}
	return cmplx.Abs(qePolyAt(c, x)) <= 1e-9*scale
}

// qeCardanoTexts returns the three Cardano root expressions of c3 x^3 + c2 x^2 + c1 x + c0.
func qeCardanoTexts(c []*big.Rat) []string {
	q := func(a, b *big.Rat) *big.Rat { return new(big.Rat).Quo(a, b) }
	b, cc, d := q(c[2], c[3]), q(c[1], c[3]), q(c[0], c[3])
	three, nine, twentyseven := big.NewRat(3, 1), big.NewRat(9, 1), big.NewRat(27, 1)
	mul := func(a, b *big.Rat) *big.Rat { return new(big.Rat).Mul(a, b) }
	p := new(big.Rat).Sub(cc, q(mul(b, b), three))
	qq := new(big.Rat).Add(new(big.Rat).Sub(q(mul(big.NewRat(2, 1), mul(b, mul(b, b))), twentyseven), q(mul(b, cc), three)), d)
	_ = nine
	pt, qt, bt := qeRatText(p), qeRatText(qq), qeRatText(q(b, three))
	s := fmt.Sprintf("sqrt(%s^2/4+%s^3/27)", qt, pt)
	var out []string
	for _, sign := range []string{"+", "-"} {
		u := fmt.Sprintf("(-%s/2%s%s)^(1/3)", qt, sign, s)
		if uv, ok := qeEvalComplex(u); !ok || cmplx.Abs(uv) < 1e-12 {
			continue
		}
		v := fmt.Sprintf("(-%s/(3*%s))", pt, u)
		om := "((-1+sqrt(-3))/2)"
		omi := "((-1-sqrt(-3))/2)"
		out = []string{
			fmt.Sprintf("%s+%s-%s", u, v, bt),
			fmt.Sprintf("%s*%s+%s*%s-%s", om, u, omi, v, bt),
			fmt.Sprintf("%s*%s+%s*%s-%s", omi, u, om, v, bt),
		}
		break
	}
	return out
}

// qeFactorRoots factors the rational polynomial (coefficients lowest first, degree 3 or 4) and returns the
// leading coefficient and all its roots with explicit expressions; ok=false when a factor of degree >= 4 is
// irreducible, a root is repeated, or an expression does not verify.
func qeFactorRoots(coeffs []*big.Rat) (lc *big.Rat, roots []qeRoot, ok bool) {
	n := len(coeffs) - 1
	if n < 3 || n > 4 {
		return nil, nil, false
	}
	var p *PolyOverField = NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c.Sign() != 0 {
			p = p.Add(NewPolyOverFieldMonomial("x", NewRationalConst(c), k))
		}
	}
	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, nil, false
	}
	lc = coeffs[n]
	for _, f := range factors {
		fc, okC := qeCoeffsOf(f)
		if !okC || len(fc)-1 < 1 {
			if okC && len(fc) == 1 {
				continue // constant content
			}
			return nil, nil, false
		}
		rs, okR := qeRootsOfFactor(fc)
		if !okR {
			return nil, nil, false
		}
		roots = append(roots, rs...)
	}
	if len(roots) != n {
		return nil, nil, false
	}
	for i := range roots {
		if !qeIsRoot(coeffs, roots[i].val) {
			return nil, nil, false
		}
		for j := i + 1; j < len(roots); j++ {
			if cmplx.Abs(roots[i].val-roots[j].val) < 1e-9 {
				return nil, nil, false
			}
		}
	}
	return lc, roots, true
}

// qeCoeffsOf reads the rational coefficients (lowest first) of a univariate polynomial over Q.
func qeCoeffsOf(f *PolyOverField) ([]*big.Rat, bool) {
	f = normalizePolyOverFieldInput(f)
	if f == nil || f.IsZero() {
		return nil, false
	}
	deg := f.Degree()
	out := make([]*big.Rat, deg+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	read := func(r *RationalFunc) (*big.Rat, bool) { return ratValueIfConstant(r) }
	if v, ok := read(f.Const); ok {
		out[0] = v
	} else if f.Const != nil && !f.Const.IsZero() {
		return nil, false
	}
	for t := f.Head; t != nil; t = t.Next {
		v, ok := read(t.Coeff)
		if !ok || t.Exp > deg {
			return nil, false
		}
		out[t.Exp] = v
	}
	return out, true
}

var _ = ast.NewInteger
