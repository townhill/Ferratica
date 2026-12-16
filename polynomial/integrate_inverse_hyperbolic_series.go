package polynomial

// Termwise integration of asinh / acosh against a power-like factor, in generalized hypergeometric functions
// (RUBI 7.1, 7.2 "Special" tables, batch 25; b25i):
//
//	x^m*asinh(a*x)^2,   (d*x)^m*(a+b*acosh(c*x))^2,   (c*e+d*e*x)^m*(a+b*asinh(c+d*x))^2,
//	x^m*(d+c^2*d*x^2)^(k/2)*(a+b*asinh(c*x)),   (f*x)^m*(d1+c*d1*x)^(k/2)*(d2-c*d2*x)^(k/2)*(a+b*acosh(c*x)),
//	x^m*(a+b*asinh(c*x))/sqrt(d+c^2*d*x^2).
//
// SHAPE. The integrand is G * P * Rad * Q(A): G free of x, P a product of powers of affine forms that are
// multiples of w = x - x0 (x0 the zero of the atom's argument L = lambda*w), so P'/P = sigma/w exactly,
// Rad a product of powers of other bases (read as a locally constant unit times (1 + eps*L^2)^kappa,
// eps = +1 for asinh, -1 for acosh), and Q a polynomial of degree <= 2 in the atom A = asinh(L) or acosh(L).
//
// IDENTITIES, u = L, all on principal branches (NIST Handbook 15.4, DLMF 4.38 / 4.23, Euler's 15.8.1):
//
//	asinh(u) = u*2F1(1/2, 1/2; 3/2; -u^2)           asin(u) = u*2F1(1/2, 1/2; 3/2; u^2)
//	asinh(u)^2 = u^2*3F2(1, 1, 1; 3/2, 2; -u^2)     asin(u)^2 = u^2*3F2(1, 1, 1; 3/2, 2; u^2)
//	2F1(1/2, 1/2; 3/2; z) = (1-z)^(1/2) * 2F1(1, 1; 3/2; z)
//	acosh(u) = U*(pi/2 - asin(u)),  U = sqrt(u-1)/sqrt(1-u) = -+i locally constant (checked numerically in the tests).
//
// asin(u) and asinh(u) have their cuts exactly where the 2F1 argument u^2 resp. -u^2 meets [1, inf), so each
// identity holds on the whole cut plane (both sides analytic there, equal near 0). acosh(u)^2 =
// -(pi/2 - asin(u))^2 needs no U.
//
// TERMWISE RULE. P*w^s has the antiderivative P*w^(s+1)/(sigma+s+1) (P' = sigma*P/w), so for u = L = lambda*w
//
//	int P*u^s*pFq(a; b; z*u^2) dw = P*w*u^s/(sigma+s+1) * (p+1)F(q+1)(a, (sigma+s+1)/2; b, (sigma+s+3)/2; z*u^2).
//
// A factor (1 + eps*u^2)^kappa times asinh (or asin) with kappa + 1/2 = N a nonnegative integer is a polynomial
// of degree N in u^2 times u*2F1(1, 1; 3/2; eps' u^2) (Euler above); with no atom it is 1F0(-kappa; ; -eps*u^2).
//
// ACCEPTANCE. The classification (is this base a multiple of w? is Rad a unit times (1+eps*L^2)^kappa?) is
// numeric at two parameter samples, as in integrate_sfh_termwise.go: a wrong one produces an answer the
// certificate refutes, never a verdict. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL
// integrand decides, and a decline is "not handled". The p = q+1 functions outside the unit disc are
// evaluated by the principal-branch continuation of special_function_pfq_continuation.go.

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// ihsAtomKind reads asinh / acosh calls.
func ihsAtomKind(c *ast.CallExpr) (string, bool) {
	if c == nil || c.Callee == nil || len(c.Args) != 1 {
		return "", false
	}
	switch strings.ToLower(strings.TrimSpace(c.Callee.Name)) {
	case "asinh", "arcsinh":
		return "asinh", true
	case "acosh", "arccosh":
		return "acosh", true
	case "atanh", "arctanh":
		return "atanh", true
	}
	return "", false
}

// ihsEngine carries one term's classification.
type ihsEngine struct {
	variable string
	params   []string
	eval     *sfhEngine
	tidy     *sfbpEngine
	kind     string
	arg      ast.Expr // L
	slope    ast.Expr
	offset   ast.Expr
	w        ast.Expr
	atomKey  string
	// mono: the argument is coef*x^nExp (w = x, zero root); otherwise it is affine (nExp = 1).
	mono bool
	nExp sfhLin
	// what the terms were: a radical factor, the largest atom power, a non-integer exponent of P.
	hasRad, squared, fractional bool
}

// ihsCollectAtoms returns the kinds and argument keys of the atoms, false for a nested atom.
func ihsCollectAtoms(e ast.Expr, variable string) (kinds map[string]bool, args map[string]ast.Expr, ok bool) {
	kinds, args, ok = map[string]bool{}, map[string]ast.Expr{}, true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if kind, isAtom := ihsAtomKind(v); isAtom && containsVariable(v.Args[0], variable) {
				kinds[kind] = true
				args[sfbpKey(v.Args[0])] = v.Args[0]
				if len(ihsAtomCalls(v.Args[0])) > 0 {
					ok = false
				}
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return kinds, args, ok
}

// ihsAtomCalls lists the asinh/acosh calls of e.
func ihsAtomCalls(e ast.Expr) []*ast.CallExpr {
	var out []*ast.CallExpr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if _, isAtom := ihsAtomKind(v); isAtom {
				out = append(out, v)
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// ihsFactor is one multiplicative factor, in the numerator or the denominator.
type ihsFactor struct {
	e   ast.Expr
	den bool
}

func ihsFactors(e ast.Expr, den bool, negate *bool, out *[]ihsFactor) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			ihsFactors(n.Left, den, negate, out)
			ihsFactors(n.Right, den, negate, out)
			return
		case ast.BinaryDiv:
			ihsFactors(n.Left, den, negate, out)
			ihsFactors(n.Right, !den, negate, out)
			return
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			*negate = !*negate
			ihsFactors(n.Expr, den, negate, out)
			return
		}
	}
	*out = append(*out, ihsFactor{e, den})
}

// ihsPoly is a polynomial in the atom of degree <= 2 with x-free coefficients (nil = 0).
type ihsPoly [3]ast.Expr

func ihsAddCoef(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil:
		return b
	case b == nil:
		return a
	}
	return ast.NewAdd(a, b)
}

func ihsMulCoef(a, b ast.Expr) ast.Expr {
	if a == nil || b == nil {
		return nil
	}
	return ast.NewMul(a, b)
}

func ihsPolyMul(p, q ihsPoly) (ihsPoly, bool) {
	var out ihsPoly
	for i := range p {
		for j := range q {
			if p[i] == nil || q[j] == nil {
				continue
			}
			if i+j > 2 {
				return out, false
			}
			out[i+j] = ihsAddCoef(out[i+j], ast.NewMul(p[i], q[j]))
		}
	}
	return out, true
}

// ihsPolyOf reads e as a polynomial in the atom A (the call with the argument key atomKey).
func (s *ihsEngine) polyOf(e ast.Expr) (ihsPoly, bool) {
	var zero ihsPoly
	if !containsVariable(e, s.variable) {
		return ihsPoly{e}, true
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		if kind, ok := ihsAtomKind(n); ok && kind == s.kind && sfbpKey(n.Args[0]) == s.atomKey {
			return ihsPoly{nil, sfbpOne()}, true
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			p, ok := s.polyOf(n.Expr)
			for i := range p {
				if p[i] != nil {
					p[i] = sfbpNegate(p[i])
				}
			}
			return p, ok
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, okL := s.polyOf(n.Left)
			r, okR := s.polyOf(n.Right)
			if !okL || !okR {
				return zero, false
			}
			for i := range r {
				if r[i] != nil && n.Op == ast.BinarySub {
					r[i] = sfbpNegate(r[i])
				}
				l[i] = ihsAddCoef(l[i], r[i])
			}
			return l, true
		case ast.BinaryMul:
			l, okL := s.polyOf(n.Left)
			r, okR := s.polyOf(n.Right)
			if !okL || !okR {
				return zero, false
			}
			return ihsPolyMul(l, r)
		case ast.BinaryDiv:
			if containsVariable(n.Right, s.variable) {
				return zero, false
			}
			l, ok := s.polyOf(n.Left)
			for i := range l {
				if l[i] != nil {
					l[i] = ast.NewDiv(l[i], cloneExprAST(n.Right))
				}
			}
			return l, ok
		case ast.BinaryPow:
			k, isNum := evalNumericRationalConstant(n.Right)
			if !isNum || !k.IsInt() || k.Sign() < 0 || k.Cmp(big.NewRat(2, 1)) > 0 {
				return zero, false
			}
			base, ok := s.polyOf(n.Left)
			if !ok {
				return zero, false
			}
			out := ihsPoly{sfbpOne()}
			for i := int64(0); i < k.Num().Int64(); i++ {
				out, ok = ihsPolyMul(out, base)
				if !ok {
					return zero, false
				}
			}
			return out, true
		}
	}
	return zero, false
}

// affineMultipleOfW reports base = alpha + beta*x with a root at the zero of L, numerically at the samples.
func (s *ihsEngine) affineMultipleOfW(base ast.Expr) bool {
	for k := range s.eval.samples {
		x0, ok := s.root(k)
		if !ok {
			return false
		}
		pts := []complex128{0.3, 0.7, 1.1}
		var v [3]complex128
		for i, p := range pts {
			value, okV := s.eval.at(base, p, k)
			if !okV {
				return false
			}
			v[i] = value
		}
		scale := 1e-9 * (1 + cmplx.Abs(v[0]) + cmplx.Abs(v[1]) + cmplx.Abs(v[2]))
		if cmplx.Abs(v[2]-2*v[1]+v[0]) > scale {
			return false
		}
		at0, okR := s.eval.at(base, x0, k)
		if !okR || cmplx.Abs(at0) > scale {
			return false
		}
		if cmplx.Abs(v[1]-v[0]) < 1e-12 {
			return false
		}
	}
	return true
}

// root is the zero of L at sample k.
func (s *ihsEngine) root(k int) (complex128, bool) {
	if s.mono {
		return 0, true
	}
	slope, ok1 := s.eval.at(s.slope, 0, k)
	offset, ok2 := s.eval.at(s.offset, 0, k)
	if !ok1 || !ok2 || cmplx.Abs(slope) < 1e-12 {
		return 0, false
	}
	return -offset / slope, true
}

// unitRoot is +1 for a base that is linear with its zero at u = 1 (1-u, acosh only), -1 for u = -1, else 0.
func (s *ihsEngine) unitRoot(base ast.Expr) int {
	if s.kind != "acosh" || s.mono && !(s.nExp.numeric() && s.nExp.rat.Cmp(big.NewRat(1, 1)) == 0) {
		return 0
	}
	for _, target := range []float64{1, -1} {
		ok := true
		for k := range s.eval.samples {
			slope, ok1 := s.eval.at(s.slope, 0, k)
			offset := complex128(0)
			if !s.mono {
				var ok2 bool
				if offset, ok2 = s.eval.at(s.offset, 0, k); !ok2 {
					return 0
				}
			} else if slope, ok1 = s.monoSlope(k); !ok1 {
				return 0
			}
			if !ok1 || cmplx.Abs(slope) < 1e-12 {
				return 0
			}
			x0 := (complex(target, 0) - offset) / slope
			scale := 1e-9
			v0, okA := s.eval.at(base, x0, k)
			v1, okB := s.eval.at(base, x0+0.37, k)
			v2, okC := s.eval.at(base, x0+0.74, k)
			if !okA || !okB || !okC || cmplx.Abs(v0) > scale*(1+cmplx.Abs(v1)) || cmplx.Abs(v2-2*v1+v0) > scale*(1+cmplx.Abs(v1)) {
				ok = false
				break
			}
		}
		if ok {
			if target > 0 {
				return 1
			}
			return -1
		}
	}
	return 0
}

// monoSlope is the coefficient of x in an argument coef*x (n = 1), numerically.
func (s *ihsEngine) monoSlope(k int) (complex128, bool) {
	v, ok := s.eval.at(s.arg, 1, k)
	return v, ok
}

// ihsTermAnswer integrates one product term.
func (s *ihsEngine) termAnswer(term ast.Expr) (ast.Expr, bool) {
	var factors []ihsFactor
	negate := false
	ihsFactors(term, false, &negate, &factors)
	var g, powerNum, powerDen, radNum, radDen []ast.Expr
	sigma := sfhLinInt(0)
	kappa := sfhLinInt(0)
	plusExp, minusExp := sfhLinInt(0), sfhLinInt(0)
	q := ihsPoly{sfbpOne()}
	for _, f := range factors {
		switch {
		case !containsVariable(f.e, s.variable):
			if f.den {
				g = append(g, ast.NewDiv(sfbpOne(), f.e))
			} else {
				g = append(g, f.e)
			}
		case len(ihsAtomCalls(f.e)) > 0:
			if f.den {
				return nil, false
			}
			p, ok := s.polyOf(f.e)
			if !ok {
				return nil, false
			}
			if q, ok = ihsPolyMul(q, p); !ok {
				return nil, false
			}
		default:
			base, expo := f.e, ast.Expr(sfbpOne())
			switch n := f.e.(type) {
			case *ast.BinaryExpr:
				if n.Op == ast.BinaryPow {
					if containsVariable(n.Right, s.variable) {
						return nil, false
					}
					base, expo = n.Left, n.Right
				}
			case *ast.CallExpr:
				if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
					base, expo = n.Args[0], sfbpRat(big.NewRat(1, 2))
				}
			}
			lin := sfhLinOf(expo)
			if f.den {
				lin = lin.scale(big.NewRat(-1, 1))
			}
			if s.affineMultipleOfW(base) {
				sigma = sigma.add(lin)
				if f.den {
					powerDen = append(powerDen, f.e)
				} else {
					powerNum = append(powerNum, f.e)
				}
			} else {
				if !lin.numeric() {
					return nil, false
				}
				// A linear factor 1+u or 1-u counts half toward (1-u^2): both sides must carry the same exponent.
				switch s.unitRoot(base) {
				case +1:
					plusExp = plusExp.add(lin)
				case -1:
					minusExp = minusExp.add(lin)
				default:
					kappa = kappa.add(lin)
				}
				if f.den {
					radDen = append(radDen, f.e)
				} else {
					radNum = append(radNum, f.e)
				}
			}
		}
	}
	if negate {
		g = append(g, sfbpNegate(sfbpOne()))
	}
	if plusExp.rat.Cmp(minusExp.rat) != 0 {
		return nil, false
	}
	kappa = kappa.add(plusExp)
	s.hasRad = s.hasRad || len(radNum)+len(radDen) > 0
	s.squared = s.squared || q[2] != nil
	s.fractional = s.fractional || !sigma.numeric() || !sigma.rat.IsInt()
	sigmaExpr := sigma.expr()
	// Rad as a unit times (1 + eps*L^2)^kappa.
	var unit ast.Expr
	if len(radNum)+len(radDen) > 0 {
		eps := int64(1)
		if s.kind == "acosh" {
			eps = -1
		}
		base := ast.Expr(ast.NewAdd(sfbpOne(), ast.NewPower(cloneExprAST(s.arg), sfbpRat(big.NewRat(2, 1)))))
		if eps < 0 {
			base = ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(s.arg), sfbpRat(big.NewRat(2, 1))))
		}
		kappaPower := ast.NewPower(base, sfbpRat(kappa.rat))
		rad := ihsProduct(radNum, radDen)
		if !s.modulusConstant(ast.NewDiv(cloneExprAST(rad), kappaPower)) {
			return nil, false
		}
		unit = ast.NewDiv(rad, kappaPower)
	}
	power := ihsProduct(powerNum, powerDen)
	var sum ast.Expr
	for j := 0; j < 3; j++ {
		if q[j] == nil {
			continue
		}
		blocks, ok := s.blocks(j, kappa.rat)
		if !ok {
			return nil, false
		}
		for _, b := range blocks {
			piece, okB := s.blockIntegral(b, sigma)
			if !okB {
				return nil, false
			}
			sum = ihsAddCoef(sum, ast.NewMul(cloneExprAST(q[j]), piece))
		}
	}
	if sum == nil {
		return nil, false
	}
	_ = sigmaExpr
	parts := []ast.Expr{}
	parts = append(parts, g...)
	if unit != nil {
		parts = append(parts, unit)
	}
	if power != nil {
		parts = append(parts, power)
	}
	parts = append(parts, cloneExprAST(s.w), sum)
	return sfhMulAll(parts...), true
}

func ihsProduct(num, den []ast.Expr) ast.Expr {
	var out ast.Expr
	for _, f := range num {
		out = sfhMulAll(out, f)
	}
	for _, f := range den {
		if out == nil {
			out = sfbpOne()
		}
		out = ast.NewDiv(out, f)
	}
	return out
}

// modulusConstant checks |e| is the same at four points of the variable, at every sample.
func (s *ihsEngine) modulusConstant(e ast.Expr) bool {
	pts := []complex128{0.21 + 0.05i, -0.34 + 0.1i, 0.4 - 0.2i, 0.15 + 0.3i}
	for k := range s.eval.samples {
		var first float64
		for i, p := range pts {
			v, ok := s.eval.at(e, p, k)
			if !ok || cmplx.Abs(v) == 0 {
				return false
			}
			if i == 0 {
				first = cmplx.Abs(v)
			} else if abs := cmplx.Abs(v); abs < first*(1-1e-9) || abs > first*(1+1e-9) {
				return false
			}
		}
	}
	return true
}

// ihsBlock is coef * u^s * pFq(a; b; zeta*u^2) of the atom's argument u (series=false: coef alone, s = 0).
type ihsBlock struct {
	coef   ast.Expr
	s      int64
	a, b   []*big.Rat
	zeta   int
	series bool
}

func ihsRatList(v ...int64) []*big.Rat {
	out := make([]*big.Rat, 0, len(v)/2)
	for i := 0; i+1 < len(v); i += 2 {
		out = append(out, big.NewRat(v[i], v[i+1]))
	}
	return out
}

// blocks writes (1 + eps*u^2)^kappa * A^j as a sum of blocks (see the file comment).
func (s *ihsEngine) blocks(j int, kappa *big.Rat) ([]ihsBlock, bool) {
	zeta, unitSign := -1, int64(1) // asinh: (1+u^2) = 1 - (-u^2)
	if s.kind == "acosh" || s.kind == "atanh" {
		zeta, unitSign = 1, -1
	}
	rootsHalf := ihsRatList(1, 2, 1, 2)
	twoF1Half := ihsBlock{coef: sfbpOne(), s: 1, a: rootsHalf, b: ihsRatList(3, 2), zeta: zeta, series: true}
	oneF0 := ihsBlock{coef: sfbpOne(), s: 0, a: []*big.Rat{new(big.Rat).Neg(kappa)}, zeta: zeta, series: true}
	if kappa.Sign() == 0 {
		oneF0 = ihsBlock{coef: sfbpOne()}
	}
	switch s.kind {
	case "atanh":
		// atanh(u) = u*2F1(1/2, 1; 3/2; u^2) (DLMF 4.37.? / NIST 15.4.?; cut u^2 in [1, inf) = atanh's).
		switch j {
		case 0:
			return []ihsBlock{oneF0}, true
		case 1:
			if kappa.Sign() != 0 {
				return nil, false
			}
			return []ihsBlock{{coef: sfbpOne(), s: 1, a: ihsRatList(1, 2, 1, 1), b: ihsRatList(3, 2), zeta: 1, series: true}}, true
		}
	case "asinh":
		switch j {
		case 0:
			return []ihsBlock{oneF0}, true
		case 1:
			if kappa.Sign() == 0 {
				return []ihsBlock{twoF1Half}, true
			}
			return s.eulerBlocks(kappa, zeta, unitSign, sfbpOne())
		case 2:
			if kappa.Sign() != 0 {
				return nil, false
			}
			return []ihsBlock{{coef: sfbpOne(), s: 2, a: ihsRatList(1, 1, 1, 1, 1, 1), b: ihsRatList(3, 2, 2, 1), zeta: zeta, series: true}}, true
		}
	case "acosh":
		unitExpr := ast.NewDiv(
			ast.NewCall("sqrt", ast.NewAdd(sfbpNegate(sfbpOne()), cloneExprAST(s.arg))),
			ast.NewCall("sqrt", ast.NewSub(sfbpOne(), cloneExprAST(s.arg))))
		piHalf := ast.NewDiv(ast.NewVar("pi"), sfbpRat(big.NewRat(2, 1)))
		switch j {
		case 0:
			return []ihsBlock{oneF0}, true
		case 1:
			head := oneF0
			head.coef = ast.NewMul(cloneExprAST(unitExpr), piHalf)
			if kappa.Sign() == 0 {
				tail := twoF1Half
				tail.coef = sfbpNegate(cloneExprAST(unitExpr))
				return []ihsBlock{head, tail}, true
			}
			tail, ok := s.eulerBlocks(kappa, zeta, unitSign, sfbpNegate(cloneExprAST(unitExpr)))
			if !ok {
				return nil, false
			}
			return append([]ihsBlock{head}, tail...), true
		case 2:
			if kappa.Sign() != 0 {
				return nil, false
			}
			sq := ast.NewPower(ast.NewVar("pi"), sfbpRat(big.NewRat(2, 1)))
			return []ihsBlock{
				{coef: sfbpNegate(ast.NewDiv(sq, sfbpRat(big.NewRat(4, 1))))},
				{coef: ast.NewVar("pi"), s: 1, a: rootsHalf, b: ihsRatList(3, 2), zeta: zeta, series: true},
				{coef: sfbpNegate(sfbpOne()), s: 2, a: ihsRatList(1, 1, 1, 1, 1, 1), b: ihsRatList(3, 2, 2, 1), zeta: zeta, series: true},
			}, true
		}
	}
	return nil, false
}

// eulerBlocks is coef * u*(1 + eps*u^2)^N * 2F1(1, 1; 3/2; zeta*u^2) for kappa = N - 1/2, N >= 0: the
// binomial expansion of (1 + eps*u^2)^N in blocks.
func (s *ihsEngine) eulerBlocks(kappa *big.Rat, zeta int, unitSign int64, coef ast.Expr) ([]ihsBlock, bool) {
	n := new(big.Rat).Add(kappa, big.NewRat(1, 2))
	if n.IsInt() && n.Sign() < 0 && n.Num().Int64() >= -2 {
		return s.negativeEulerBlocks(-n.Num().Int64(), zeta, coef), true
	}
	if !n.IsInt() || n.Sign() < 0 || n.Num().Int64() > 12 {
		return nil, false
	}
	var out []ihsBlock
	for i := int64(0); i <= n.Num().Int64(); i++ {
		c := new(big.Int).Binomial(n.Num().Int64(), i)
		r := new(big.Rat).SetInt(c)
		if unitSign < 0 && i%2 == 1 {
			r.Neg(r)
		}
		out = append(out, ihsBlock{
			coef: ast.NewMul(sfbpRat(r), cloneExprAST(coef)), s: 2*i + 1,
			a: ihsRatList(1, 1, 1, 1), b: ihsRatList(3, 2), zeta: zeta, series: true,
		})
	}
	return out, true
}

// negativeEulerBlocks is coef * u*(1-w)^(-N) * 2F1(1, 1; 3/2; w), w = zeta*u^2, for N = 1, 2 (kappa = -1/2 - N):
// the Taylor coefficients of the product are partial sums of the terms t_n = (1)_n/(3/2)_n, which Gosper's
// algorithm sums in closed form (sum_{k<=n} t_k = (2n+2)*t_n - 1; sum_{j<=n}(2j+2)*t_j = (4/3)(n+1)(n+2)*t_n - 2/3),
// giving, with (n+1) t_n <-> 2F1(1, 2; 3/2; w) and (n+1)(n+2) t_n <-> 2*2F1(1, 3; 3/2; w),
//
//	(1-w)^(-1)*2F1(1,1;3/2;w) = 2*2F1(1,2;3/2;w) - (1-w)^(-1)
//	(1-w)^(-2)*2F1(1,1;3/2;w) = (8/3)*2F1(1,3;3/2;w) - (2/3)*(1-w)^(-1) - (1-w)^(-2)
//
// (both checked termwise in the tests of this file).
func (s *ihsEngine) negativeEulerBlocks(n int64, zeta int, coef ast.Expr) []ihsBlock {
	scaled := func(r *big.Rat) ast.Expr { return ast.NewMul(sfbpRat(r), cloneExprAST(coef)) }
	oneF0 := func(i int64, r *big.Rat) ihsBlock {
		return ihsBlock{coef: scaled(r), s: 1, a: ihsRatList(i, 1), zeta: zeta, series: true}
	}
	if n == 1 {
		return []ihsBlock{
			{coef: scaled(big.NewRat(2, 1)), s: 1, a: ihsRatList(1, 1, 2, 1), b: ihsRatList(3, 2), zeta: zeta, series: true},
			oneF0(1, big.NewRat(-1, 1)),
		}
	}
	return []ihsBlock{
		{coef: scaled(big.NewRat(8, 3)), s: 1, a: ihsRatList(1, 1, 3, 1), b: ihsRatList(3, 2), zeta: zeta, series: true},
		oneF0(1, big.NewRat(-2, 3)),
		oneF0(2, big.NewRat(-1, 1)),
	}
}

// blockIntegral is coef*u^s*x/shift * pFq(a, c; b, c+1; zeta*u^2) with shift = sigma + n*s + 1, c = shift/(2n)
// (u = L, w = x - x0; for an affine L, n = 1 and the factor x is w). The block term u^s*z^k carries the
// exponent n*(s+2k) of the variable, so P*w^(n(s+2k)) integrates to P*w^(...+1)/(shift + 2nk).
func (s *ihsEngine) blockIntegral(b ihsBlock, sigma sfhLin) (ast.Expr, bool) {
	shift := sigma.add(s.nExp.scale(big.NewRat(b.s, 1))).add(sfhLinInt(1))
	if shift.numeric() && shift.rat.Sign() == 0 {
		if b.series {
			return nil, false
		}
		// A constant block against P with P*w locally constant: int P dw = P*w*log(w).
		return ast.NewMul(cloneExprAST(b.coef), ast.NewLog(cloneExprAST(s.w))), true
	}
	denominator := shift.expr()
	if !b.series {
		return ast.NewDiv(cloneExprAST(b.coef), denominator), true
	}
	var c, c1 ast.Expr
	if s.nExp.numeric() {
		half := new(big.Rat).Quo(big.NewRat(1, 2), s.nExp.rat)
		cl := shift.scale(half)
		c1l := cl.add(sfhLinInt(1))
		if cl.numeric() {
			if cl.rat.IsInt() && cl.rat.Sign() <= 0 || c1l.rat.IsInt() && c1l.rat.Sign() <= 0 {
				return nil, false
			}
		}
		c, c1 = cl.expr(), c1l.expr()
	} else {
		c = ast.NewDiv(shift.expr(), ast.NewMul(sfbpRat(big.NewRat(2, 1)), s.nExp.expr()))
		c1 = ast.NewAdd(cloneExprAST(c), sfbpOne())
	}
	a := make([]ast.Expr, 0, len(b.a)+1)
	for _, r := range b.a {
		a = append(a, sfbpRat(r))
	}
	a = append(a, c)
	lower := make([]ast.Expr, 0, len(b.b)+1)
	for _, r := range b.b {
		lower = append(lower, sfbpRat(r))
	}
	lower = append(lower, c1)
	z := ast.Expr(ast.NewPower(cloneExprAST(s.arg), sfbpRat(big.NewRat(2, 1))))
	if b.zeta < 0 {
		z = sfbpNegate(z)
	}
	piece := ast.Expr(sfhPFQ(a, lower, z))
	if b.s > 0 {
		piece = ast.NewMul(ast.NewPower(cloneExprAST(s.arg), sfbpRat(big.NewRat(b.s, 1))), piece)
	}
	return ast.NewDiv(ast.NewMul(cloneExprAST(b.coef), piece), denominator), true
}

// ihsMonomialArg reads e as coef*x^n with coef free of x and n an x-free exponent (n = 1 for x itself).
func ihsMonomialArg(e ast.Expr, variable string) (n sfhLin, ok bool) {
	var factors []ihsFactor
	negate := false
	ihsFactors(e, false, &negate, &factors)
	found := false
	n = sfhLinInt(1)
	for _, f := range factors {
		if !containsVariable(f.e, variable) {
			continue
		}
		if f.den || found {
			return n, false
		}
		switch v := f.e.(type) {
		case *ast.Symbol:
			if v.Name != variable {
				return n, false
			}
		case *ast.BinaryExpr:
			base, isSym := v.Left.(*ast.Symbol)
			if v.Op != ast.BinaryPow || !isSym || base.Name != variable || containsVariable(v.Right, variable) {
				return n, false
			}
			n = sfhLinOf(v.Right)
		default:
			return n, false
		}
		found = true
	}
	return n, found
}

// ihsTerms splits a top-level sum.
func ihsTerms(e ast.Expr) []ast.Expr {
	if n, ok := e.(*ast.BinaryExpr); ok && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
		out := ihsTerms(n.Left)
		for _, t := range ihsTerms(n.Right) {
			if n.Op == ast.BinarySub {
				t = sfbpNegate(t)
			}
			out = append(out, t)
		}
		return out
	}
	return []ast.Expr{e}
}

// inverseHyperbolicSeriesAnswer is the candidate text.
func inverseHyperbolicSeriesAnswer(expr ast.Expr, variable string, params []string, preCore bool) (string, bool) {
	kinds, args, ok := ihsCollectAtoms(expr, variable)
	if !ok || len(kinds) != 1 || len(args) != 1 {
		return "", false
	}
	engine := &ihsEngine{variable: variable, params: params}
	for k := range kinds {
		engine.kind = k
	}
	for key, a := range args {
		engine.atomKey, engine.arg = key, a
	}
	engine.tidy = &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	du, okD := sfbpParse(computeDerivative(engine.arg, variable))
	if !okD {
		return "", false
	}
	engine.slope = engine.tidy.tidy(du)
	engine.nExp = sfhLinInt(1)
	engine.w = ast.NewVar(variable)
	if containsVariable(engine.slope, variable) || sfbpIsZero(engine.slope) {
		n, okM := ihsMonomialArg(engine.arg, variable)
		if !okM || (n.numeric() && n.rat.Sign() == 0) {
			return "", false
		}
		engine.mono, engine.nExp = true, n
	} else {
		engine.offset = engine.tidy.tidy(substituteSymbolAST(cloneExprAST(engine.arg), variable, sfbpZero()))
		if !sfbpIsZero(engine.offset) {
			engine.w = engine.tidy.tidy(ast.NewAdd(ast.NewVar(variable), ast.NewDiv(cloneExprAST(engine.offset), cloneExprAST(engine.slope))))
		}
	}
	engine.eval = &sfhEngine{variable: variable, samples: sfhSamples(collectFreeParams(expr, variable))}
	var total ast.Expr
	for _, term := range ihsTerms(expr) {
		answer, okT := engine.termAnswer(term)
		if !okT {
			return "", false
		}
		total = ihsAddCoef(total, answer)
	}
	if total == nil {
		return "", false
	}
	// Before the exact core only the shapes no earlier route answers: a SQUARE of the atom beside a NON-INTEGER power
	// of the affine form, with no radical factor. An integer power beside the square is elementary (x^k*asinh(x)^2,
	// int asinh(x)^2 = x*asinh(x)^2 - 2*sqrt(1+x^2)*asinh(x) + 2*x) and a single atom beside a non-integer power has
	// its 2F1 / F1 routes after the core: both keep their route and form.
	if preCore && (engine.hasRad || !(engine.squared && engine.fractional)) {
		return "", false
	}
	return sfbpKey(sfhFold(total)), true
}

func inverseHyperbolicSeriesRun(parsed ast.Expr, variable string, params []string, preCore bool) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "inverse-hyperbolic-series panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return inverseHyperbolicSeriesAnswer(parsed, variable, params, preCore)
}

// inverseHyperbolicSeriesFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseHyperbolicSeriesFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return inverseHyperbolicSeriesOutcome(expr, variable, failed, opts, user, false)
}

// inverseHyperbolicSeriesPreCoreOutcome is the same route before the exact core, for the narrow shapes of
// inverseHyperbolicSeriesAnswer(..., preCore): the core's algebraic tower grinds for minutes on
// (c*e+d*e*x)^(5/2)*(a+b*asinh(c+d*x))^2 and its relatives.
func inverseHyperbolicSeriesPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return inverseHyperbolicSeriesOutcome(expr, variable, nil, opts, user, true)
}

func inverseHyperbolicSeriesOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, preCore bool) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(ihsAtomCalls(parsed)) == 0 {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := inverseHyperbolicSeriesRun(parsed, variable, params, preCore)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-hyperbolic-series not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "Termwise integration of the hypergeometric series of asinh / asin (NIST Handbook 15.4, DLMF 4.38) against a power of an affine form, " +
		"acosh through U*(pi/2 - asin) with U = sqrt(u-1)/sqrt(1-u) locally constant; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-hyperbolic-series", "Inverse Hyperbolic Series Integration", reason), true
}
