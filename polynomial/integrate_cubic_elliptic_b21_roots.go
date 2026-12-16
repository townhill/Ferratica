package polynomial

// Explicit roots of the radicand of a CUBIC elliptic integral (RUBI batch 21), for integrate_cubic_elliptic_b21.go.
//
// The radicand B is the product of the half-integer-power bases of the integrand, each a polynomial of degree 1, 2
// or 3 over K = Q(params, constants). Every base gets its roots as K elements or as stand-in symbols with an
// explicit radical expression: a linear base -c0/c1 (an element of K), a quadratic the quadratic formula, a
// binomial alpha + beta x^3 the cube roots r, w r, w^2 r of -alpha/beta (w = (-1 + sqrt(-3))/2), and a base with
// rational coefficients its irreducible factors over Q (qeRootsOfFactor: rational, quadratic formula, Cardano).
// Every expression is verified numerically as a root of its base at parameter samples before it is used, so no
// branch of a radical can reach an answer unchecked. CLAUDE.md section 7: the stand-ins of the roots of one base
// are independent indeterminates (their algebraic relations are unused); the formulas are rational in them and
// specialise to the true roots wherever no denominator vanishes, and the certificate refutes any failure.

import (
	"fmt"
	"math/big"
	"math/cmplx"

	"ferratica/ast"
)

// ceRoot is one root: k is its element of K (a stand-in symbol for a radical root) and expr its expression.
type ceRoot struct {
	k    *RationalFunc
	expr ast.Expr
}

// ceBase is one polynomial base of a half-integer power, its coefficients lowest first.
type ceBase struct {
	ast   ast.Expr
	coef  []*RationalFunc
	roots []ceRoot
}

func (b *ceBase) leading() *RationalFunc { return b.coef[len(b.coef)-1] }

// ceStandIn returns a fresh K symbol bound to expr in rename.
func ceStandIn(rename map[string]ast.Expr, prefix string, expr ast.Expr) *RationalFunc {
	name := fmt.Sprintf("%s%d", prefix, len(rename)+1)
	rename[name] = expr
	return NewRationalFunc(NewPolyVar(name), newPolyOneDetached())
}

// ceRationalCoefs reads the coefficients as rationals, ok=false when one is not a rational constant.
func ceRationalCoefs(coef []*RationalFunc) ([]*big.Rat, bool) {
	out := make([]*big.Rat, len(coef))
	for i, c := range coef {
		r, ok := ratValueIfConstant(c)
		if !ok {
			return nil, false
		}
		out[i] = r
	}
	return out, true
}

// ceFactorRootsRat returns the roots of a rational polynomial of degree 1..3 (distinct roots, verified).
func ceFactorRootsRat(coeffs []*big.Rat) ([]qeRoot, bool) {
	n := len(coeffs) - 1
	if n < 1 || n > 3 {
		return nil, false
	}
	if n == 3 {
		_, roots, ok := qeFactorRoots(coeffs)
		return roots, ok
	}
	p := NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c.Sign() != 0 {
			p = p.Add(NewPolyOverFieldMonomial("x", NewRationalConst(c), k))
		}
	}
	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, false
	}
	var roots []qeRoot
	for _, f := range factors {
		fc, ok := qeCoeffsOf(f)
		if !ok {
			return nil, false
		}
		if len(fc) == 1 {
			continue
		}
		rs, ok := qeRootsOfFactor(fc)
		if !ok {
			return nil, false
		}
		roots = append(roots, rs...)
	}
	return roots, len(roots) == n
}

// ceRootsRational is the rational-coefficient case of ceFillRoots.
func ceRootsRational(cx *ekCtx, b *ceBase, rat []*big.Rat, rename map[string]ast.Expr) bool {
	rs, ok := ceFactorRootsRat(rat)
	if !ok {
		return false
	}
	for _, r := range rs {
		e, err := parseStandaloneExpr(r.text)
		if err != nil || e == nil {
			return false
		}
		if r.rat != nil {
			b.roots = append(b.roots, ceRoot{k: NewRationalConst(new(big.Rat).Set(r.rat)), expr: e})
			continue
		}
		b.roots = append(b.roots, ceRoot{k: ceStandIn(rename, "ceR", e), expr: e})
	}
	return true
}

// ceFillRoots computes the roots of one base; false declines.
func ceFillRoots(cx *ekCtx, b *ceBase, rename map[string]ast.Expr) bool {
	deg := len(b.coef) - 1
	if rat, ok := ceRationalCoefs(b.coef); ok && deg >= 2 {
		return ceRootsRational(cx, b, rat, rename)
	}
	switch deg {
	case 1:
		inv, err := ekInv(cx, b.coef[1])
		if err != nil {
			return false
		}
		k := ekNeg(ekMul(cx, b.coef[0], inv))
		e, err := ekToAST(k)
		if err != nil {
			return false
		}
		b.roots = []ceRoot{{k: k, expr: e}}
		return true
	case 2:
		return ceQuadraticRoots(cx, b, rename)
	case 3:
		return ceBinomialRoots(cx, b, rename)
	}
	return false
}

func ceQuadraticRoots(cx *ekCtx, b *ceBase, rename map[string]ast.Expr) bool {
	c, bb, a := b.coef[0], b.coef[1], b.coef[2]
	disc := ekSub(cx, ekMul(cx, bb, bb), ekMul(cx, ekConst(4), ekMul(cx, a, c)))
	var asts [3]ast.Expr
	for i, k := range []*RationalFunc{a, bb, disc} {
		e, err := ekToAST(k)
		if err != nil {
			return false
		}
		asts[i] = e
	}
	sq := ast.NewCall("sqrt", asts[2])
	two := ast.NewInteger(big.NewInt(2))
	for _, sign := range []bool{true, false} {
		num := ast.Expr(ast.NewSub(sfbpZero(), cloneExprAST(mustAST(ekToAST(bb)))))
		if sign {
			num = ast.NewAdd(num, cloneExprAST(sq))
		} else {
			num = ast.NewSub(num, cloneExprAST(sq))
		}
		e := ast.NewDiv(num, ast.NewMul(cloneExprAST(two), cloneExprAST(asts[0])))
		b.roots = append(b.roots, ceRoot{k: ceStandIn(rename, "ceR", e), expr: e})
	}
	return true
}

func mustAST(e ast.Expr, err error) ast.Expr {
	if err != nil {
		panic(errEllipticDecline)
	}
	return e
}

// ceBinomialRoots: alpha + beta x^3, roots r, w r, w^2 r with r^3 = -alpha/beta.
func ceBinomialRoots(cx *ekCtx, b *ceBase, rename map[string]ast.Expr) bool {
	if !b.coef[1].IsZero() || !b.coef[2].IsZero() {
		return false
	}
	inv, err := ekInv(cx, b.coef[3])
	if err != nil {
		return false
	}
	q := ekNeg(ekMul(cx, b.coef[0], inv))
	qa, err := ekToAST(q)
	if err != nil {
		return false
	}
	omega, err := parseStandaloneExpr("((-1+sqrt(-3))/2)")
	if err != nil {
		return false
	}
	r := ast.Expr(ast.NewPower(qa, ast.NewDiv(sfbpOne(), ast.NewInteger(big.NewInt(3)))))
	for k := 0; k < 3; k++ {
		e := cloneExprAST(r)
		for j := 0; j < k; j++ {
			e = ast.NewMul(cloneExprAST(omega), e)
		}
		b.roots = append(b.roots, ceRoot{k: ceStandIn(rename, "ceR", e), expr: e})
	}
	return true
}

// ceSampleEnvs are parameter samples (positive, mixed sign, fractional) at which root expressions are verified.
func ceSampleEnvs(names []string) []map[string]complex128 {
	vals := [][]float64{{1.37, 0.83, 2.11, 0.59, 1.73, 0.91, 1.29, 2.47}, {-1.21, 1.67, -0.73, 2.29, -1.43, 0.61, 1.11, -2.03}}
	var out []map[string]complex128
	for _, v := range vals {
		env := map[string]complex128{}
		for i, n := range names {
			env[n] = complex(v[i%len(v)]*(1+0.07*float64(i/len(v))), 0)
		}
		out = append(out, env)
	}
	return out
}

// ceVerifyRoots checks numerically that every root expression is a root of its base and that all roots are distinct.
func ceVerifyRoots(bases []*ceBase, variable string, names []string, constants map[string]ast.Expr) bool {
	var all []complex128
	for _, env0 := range ceSampleEnvs(names) {
		env := map[string]complex128{}
		for k, v := range env0 {
			env[k] = v
		}
		for n, e := range constants {
			v, err := cdEval(e, variable, env)
			if err != nil {
				return false
			}
			env[n] = v.v
		}
		all = all[:0]
		for _, b := range bases {
			for _, r := range b.roots {
				rv, err := cdEval(r.expr, variable, env)
				if err != nil {
					return false
				}
				bv, err := cdEval(b.ast, variable, withVar(env, variable, rv.v))
				if err != nil {
					return false
				}
				mag := 1 + cmplx.Abs(rv.v)*cmplx.Abs(rv.v)*cmplx.Abs(rv.v)
				if cmplx.Abs(bv.v) > 1e-8*mag*ceScale(env) {
					return false
				}
				all = append(all, rv.v)
			}
		}
		for i := range all {
			for j := i + 1; j < len(all); j++ {
				if cmplx.Abs(all[i]-all[j]) < 1e-7 {
					return false
				}
			}
		}
	}
	return true
}

func withVar(env map[string]complex128, name string, v complex128) map[string]complex128 {
	out := make(map[string]complex128, len(env)+1)
	for k, x := range env {
		out[k] = x
	}
	out[name] = v
	return out
}

// ceScale is a magnitude scale of the sample values, so the root test is relative.
func ceScale(env map[string]complex128) float64 {
	s := 1.0
	for _, v := range env {
		s += cmplx.Abs(v) * cmplx.Abs(v) * cmplx.Abs(v)
	}
	return s
}
