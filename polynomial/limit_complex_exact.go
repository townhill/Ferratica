package polynomial

// Exact readings of the complex constants the limit engine compares and prints
// (Ferratica-skroc, PR #292 review).
//
// Nothing here rests on a floating-point value, and nothing on the exact complex evaluator
// (evalStandaloneComplexConstExpr): that evaluator picks the branch of a principal square root with
// realExprSign, an 80-digit evaluation and not a proof, so two constants that are exactly equal
// can come out different (PR #292: sqrt(-1+i*(sqrt(1+q)-1-q/10)) and
// sqrt(-1+i*(q/(sqrt(1+q)+1)-q/10)) with q = 10^-200). The readings are:
//
//   - limitGaussianCollapse: the exact value re + im*i when the constant is built from rationals,
//     i, + - * /, integer powers and square roots whose arguments are themselves exact Gaussian
//     rationals with a rational principal root (limitExactGaussianSqrt: |g| and both halves of
//     |g| +- Re g are rational squares). The branch of sqrt(g) is decided by the exact sign of Im g.
//   - limitPhaseForm: rho*exp(r*i*pi) with rho and r rational. Two phases are equal exactly when
//     the moduli are equal and r1 - r2 is an even integer (exp(i*pi*d) = 1 iff d in 2Z). A phase is
//     a Gaussian rational only for 2r an integer (Niven's theorem: cos(r*pi) and sin(r*pi) are both
//     rational only for r in Z/2), so any other phase differs from every Gaussian rational.
//   - limitRealImagSplit: the real and imaginary parts of a constant written without any branch
//     choice: sums, products, quotients, integer powers, and real functions of REAL arguments
//     (sqrt, log, sin, ... of an argument whose imaginary part is the exact rational 0), and
//     exp(x + i*y) = exp(x)*(cos y + i*sin y). The parts are handed to the rigorous enclosures of
//     constant_enclosure.go, which refuse a radical or a logarithm of a non-positive number.
//   - limitFormalEqual: equality as formal Gaussian rational functions in pi, e and the free
//     parameters (the Q(i)[t] model of limit_cut_model.go), which implies numeric equality.

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

const (
	// limitExactMaxPower bounds an integer exponent of the exact readings.
	limitExactMaxPower = 64
	// limitSplitMaxPower bounds an integer exponent of the real/imaginary split.
	limitSplitMaxPower = 32
)

// limitRatSqrt is the nonnegative rational square root of q >= 0 when q is a rational square.
func limitRatSqrt(q *big.Rat) (*big.Rat, bool) {
	if q.Sign() < 0 {
		return nil, false
	}
	num := new(big.Int).Sqrt(q.Num())
	den := new(big.Int).Sqrt(q.Denom())
	if new(big.Int).Mul(num, num).Cmp(q.Num()) != 0 || new(big.Int).Mul(den, den).Cmp(q.Denom()) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(num, den), true
}

// limitExactGaussianSqrt is the principal square root (Re >= 0; +i*sqrt(-a) for a negative real a,
// the cut being closed on top) of the Gaussian rational a + b*i, when it is a Gaussian rational.
func limitExactGaussianSqrt(a, b *big.Rat) (re, im *big.Rat, ok bool) {
	zero := new(big.Rat)
	if b.Sign() == 0 {
		if a.Sign() >= 0 {
			s, ok := limitRatSqrt(a)
			return s, zero, ok
		}
		s, ok := limitRatSqrt(new(big.Rat).Neg(a))
		return zero, s, ok
	}
	norm := new(big.Rat).Add(new(big.Rat).Mul(a, a), new(big.Rat).Mul(b, b))
	m, ok := limitRatSqrt(norm)
	if !ok {
		return nil, nil, false
	}
	half := big.NewRat(1, 2)
	x, okX := limitRatSqrt(new(big.Rat).Mul(half, new(big.Rat).Add(m, a)))
	y, okY := limitRatSqrt(new(big.Rat).Mul(half, new(big.Rat).Sub(m, a)))
	if !okX || !okY {
		return nil, nil, false
	}
	if b.Sign() < 0 {
		y = new(big.Rat).Neg(y)
	}
	// (x + i*y)^2 = a + b*i, checked exactly.
	re2 := new(big.Rat).Sub(new(big.Rat).Mul(x, x), new(big.Rat).Mul(y, y))
	im2 := new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(x, y))
	if re2.Cmp(a) != 0 || im2.Cmp(b) != 0 {
		return nil, nil, false
	}
	return x, y, true
}

// limitGaussianCollapse is the exact value of a constant expression that is a Gaussian rational.
func limitGaussianCollapse(expr ast.Expr) (re, im *big.Rat, ok bool) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, nil, false
		}
		return new(big.Rat).Set(n.Value), new(big.Rat), true
	case *ast.ComplexLiteral:
		if n == nil || n.Real == nil || n.Imag == nil || n.Real.IsInf() || n.Imag.IsInf() {
			return nil, nil, false
		}
		r, _ := n.Real.Rat(nil)
		i, _ := n.Imag.Rat(nil)
		if r == nil || i == nil {
			return nil, nil, false
		}
		return r, i, true
	case *ast.Symbol:
		if n != nil && isImaginaryUnitSymbolName(n.Name) {
			return new(big.Rat), big.NewRat(1, 1), true
		}
	case *ast.UnaryExpr:
		if n == nil {
			return nil, nil, false
		}
		a, b, ok := limitGaussianCollapse(n.Expr)
		if !ok {
			return nil, nil, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return a.Neg(a), b.Neg(b), true
		case ast.UnaryPlus:
			return a, b, true
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, nil, false
		}
		return limitGaussianCollapseBinary(n)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 || !strings.EqualFold(n.Callee.Name, "sqrt") {
			return nil, nil, false
		}
		a, b, ok := limitGaussianCollapse(n.Args[0])
		if !ok {
			return nil, nil, false
		}
		return limitExactGaussianSqrt(a, b)
	}
	return nil, nil, false
}

func limitGaussianInverse(a, b *big.Rat) (re, im *big.Rat, ok bool) {
	norm := new(big.Rat).Add(new(big.Rat).Mul(a, a), new(big.Rat).Mul(b, b))
	if norm.Sign() == 0 {
		return nil, nil, false
	}
	return new(big.Rat).Quo(a, norm), new(big.Rat).Quo(new(big.Rat).Neg(b), norm), true
}

func limitGaussianMul(a, b, c, d *big.Rat) (re, im *big.Rat) {
	return new(big.Rat).Sub(new(big.Rat).Mul(a, c), new(big.Rat).Mul(b, d)),
		new(big.Rat).Add(new(big.Rat).Mul(a, d), new(big.Rat).Mul(b, c))
}

func limitGaussianCollapseBinary(n *ast.BinaryExpr) (re, im *big.Rat, ok bool) {
	if n.Op == ast.BinaryPow {
		k, isConst := evalNumericRationalConstant(n.Right)
		if !isConst || k == nil {
			return nil, nil, false
		}
		a, b, okBase := limitGaussianCollapse(n.Left)
		if !okBase {
			return nil, nil, false
		}
		if k.Cmp(big.NewRat(1, 2)) == 0 {
			return limitExactGaussianSqrt(a, b)
		}
		if !k.IsInt() || !k.Num().IsInt64() {
			return nil, nil, false
		}
		e := k.Num().Int64()
		if e > limitExactMaxPower || e < -limitExactMaxPower {
			return nil, nil, false
		}
		if e < 0 {
			var okInv bool
			if a, b, okInv = limitGaussianInverse(a, b); !okInv {
				return nil, nil, false
			}
			e = -e
		}
		rr, ri := big.NewRat(1, 1), new(big.Rat)
		for i := int64(0); i < e; i++ {
			rr, ri = limitGaussianMul(rr, ri, a, b)
		}
		return rr, ri, true
	}
	a, b, okA := limitGaussianCollapse(n.Left)
	c, d, okB := limitGaussianCollapse(n.Right)
	if !okA || !okB {
		return nil, nil, false
	}
	switch n.Op {
	case ast.BinaryAdd:
		return a.Add(a, c), b.Add(b, d), true
	case ast.BinarySub:
		return a.Sub(a, c), b.Sub(b, d), true
	case ast.BinaryMul:
		r, i := limitGaussianMul(a, b, c, d)
		return r, i, true
	case ast.BinaryDiv:
		ic, id, okInv := limitGaussianInverse(c, d)
		if !okInv {
			return nil, nil, false
		}
		r, i := limitGaussianMul(a, b, ic, id)
		return r, i, true
	}
	return nil, nil, false
}

// limitFormatGaussian prints the exact Gaussian rational re + im*i in the output style.
func limitFormatGaussian(re, im *big.Rat) string {
	imag := ast.Expr(ast.NewVariable("i"))
	absIm := new(big.Rat).Abs(im)
	if absIm.Cmp(big.NewRat(1, 1)) != 0 {
		imag = ast.NewMul(ast.NewNumberLiteral(absIm), imag)
	}
	switch {
	case im.Sign() == 0:
		return formatExpr(ast.NewNumberLiteral(re))
	case re.Sign() == 0 && im.Sign() > 0:
		return formatExpr(imag)
	case re.Sign() == 0:
		return "-" + formatExpr(imag)
	case im.Sign() > 0:
		return formatExpr(ast.NewAdd(ast.NewNumberLiteral(re), imag))
	}
	return formatExpr(ast.NewSub(ast.NewNumberLiteral(re), imag))
}

// --- phases exp(r*i*pi) ----------------------------------------------------------------------

type limitPhaseAcc struct {
	coef       *big.Rat // rational coefficient
	nI, nPi    int      // occurrences of i and pi
	r          *big.Rat // sum of the phases of the exp factors
	expFactors int
}

// limitImagPiMultiple reads arg as r*i*pi with r rational, requiring exactly one i and one pi.
func limitImagPiMultiple(arg ast.Expr) (*big.Rat, bool) {
	acc, ok := limitPhaseWalk(arg, false)
	if !ok || acc.nI != 1 || acc.nPi != 1 || acc.expFactors != 0 {
		return nil, false
	}
	return acc.coef, true
}

// limitPhaseWalk accumulates the rational coefficient, the occurrences of i and pi, and (with
// allowExp) the phases of exp(r*i*pi) factors of a product or quotient.
func limitPhaseWalk(e ast.Expr, allowExp bool) (limitPhaseAcc, bool) {
	one := func() limitPhaseAcc { return limitPhaseAcc{coef: big.NewRat(1, 1), r: new(big.Rat)} }
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return limitPhaseAcc{}, false
		}
		acc := one()
		acc.coef = new(big.Rat).Set(n.Value)
		return acc, true
	case *ast.ComplexLiteral:
		// An imaginary coefficient: 0 + b*i.
		if n == nil || n.Real == nil || n.Imag == nil || n.Real.Sign() != 0 || n.Imag.IsInf() {
			return limitPhaseAcc{}, false
		}
		b, _ := n.Imag.Rat(nil)
		if b == nil {
			return limitPhaseAcc{}, false
		}
		acc := one()
		acc.coef, acc.nI = b, 1
		return acc, true
	case *ast.Symbol:
		if n == nil {
			return limitPhaseAcc{}, false
		}
		acc := one()
		switch {
		case isImaginaryUnitSymbolName(n.Name):
			acc.nI = 1
		case n.Name == "pi":
			acc.nPi = 1
		default:
			return limitPhaseAcc{}, false
		}
		return acc, true
	case *ast.UnaryExpr:
		if n == nil {
			return limitPhaseAcc{}, false
		}
		acc, ok := limitPhaseWalk(n.Expr, allowExp)
		if !ok {
			return limitPhaseAcc{}, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			acc.coef = new(big.Rat).Neg(acc.coef)
			return acc, true
		case ast.UnaryPlus:
			return acc, true
		}
	case *ast.BinaryExpr:
		if n == nil || (n.Op != ast.BinaryMul && n.Op != ast.BinaryDiv) {
			return limitPhaseAcc{}, false
		}
		l, okL := limitPhaseWalk(n.Left, allowExp)
		r, okR := limitPhaseWalk(n.Right, allowExp)
		if !okL || !okR {
			return limitPhaseAcc{}, false
		}
		out := limitPhaseAcc{nI: l.nI, nPi: l.nPi, r: new(big.Rat).Set(l.r), expFactors: l.expFactors}
		if n.Op == ast.BinaryMul {
			out.coef = new(big.Rat).Mul(l.coef, r.coef)
			out.nI += r.nI
			out.nPi += r.nPi
			out.r.Add(out.r, r.r)
			out.expFactors += r.expFactors
			return out, true
		}
		// A quotient only by a nonzero rational: the denominator carries no i, pi or exp.
		if r.coef.Sign() == 0 || r.nI != 0 || r.nPi != 0 || r.expFactors != 0 {
			return limitPhaseAcc{}, false
		}
		out.coef = new(big.Rat).Quo(l.coef, r.coef)
		return out, true
	case *ast.CallExpr:
		if !allowExp || n == nil || n.Callee == nil || len(n.Args) != 1 || !strings.EqualFold(n.Callee.Name, "exp") {
			return limitPhaseAcc{}, false
		}
		phase, ok := limitImagPiMultiple(n.Args[0])
		if !ok {
			return limitPhaseAcc{}, false
		}
		acc := one()
		acc.r, acc.expFactors = phase, 1
		return acc, true
	}
	return limitPhaseAcc{}, false
}

// limitPhaseForm reads e as rho*exp(r*i*pi), rho > 0 and r rational (a negative coefficient adds 1
// to r): a product and quotient of rational numbers and exactly one exp(r*i*pi).
func limitPhaseForm(e ast.Expr) (rho, r *big.Rat, ok bool) {
	acc, ok := limitPhaseWalk(e, true)
	if !ok || acc.expFactors != 1 || acc.nI != 0 || acc.nPi != 0 || acc.coef.Sign() == 0 {
		return nil, nil, false
	}
	rho = new(big.Rat).Abs(acc.coef)
	r = new(big.Rat).Set(acc.r)
	if acc.coef.Sign() < 0 {
		r.Add(r, big.NewRat(1, 1))
	}
	return rho, r, true
}

// limitPhasesCompare compares rho1*exp(r1*i*pi) with rho2*exp(r2*i*pi) exactly.
func limitPhasesCompare(rho1, r1, rho2, r2 *big.Rat) limitComplexCompare {
	if rho1.Cmp(rho2) != 0 {
		return limitComplexDiffer
	}
	d := new(big.Rat).Quo(new(big.Rat).Sub(r1, r2), big.NewRat(2, 1))
	if d.IsInt() {
		return limitComplexEqual
	}
	return limitComplexDiffer
}

// limitPhaseVsGaussian compares rho*exp(r*i*pi) with the Gaussian rational a + b*i exactly.
func limitPhaseVsGaussian(rho, r, a, b *big.Rat) limitComplexCompare {
	// Moduli first: |g|^2 = rho^2.
	norm := new(big.Rat).Add(new(big.Rat).Mul(a, a), new(big.Rat).Mul(b, b))
	if norm.Cmp(new(big.Rat).Mul(rho, rho)) != 0 {
		return limitComplexDiffer
	}
	twoR := new(big.Rat).Mul(r, big.NewRat(2, 1))
	if !twoR.IsInt() {
		// exp(r*i*pi) is not a Gaussian rational (Niven), and g/rho is one.
		return limitComplexDiffer
	}
	// exp(r*i*pi) with 2r = k an integer: i^k.
	k := new(big.Int).Mod(twoR.Num(), big.NewInt(4)).Int64()
	var wantRe, wantIm int64
	switch k {
	case 0:
		wantRe = 1
	case 1:
		wantIm = 1
	case 2:
		wantRe = -1
	default:
		wantIm = -1
	}
	if a.Cmp(new(big.Rat).Mul(rho, big.NewRat(wantRe, 1))) == 0 && b.Cmp(new(big.Rat).Mul(rho, big.NewRat(wantIm, 1))) == 0 {
		return limitComplexEqual
	}
	return limitComplexDiffer
}

// --- formal equality ---------------------------------------------------------------------------

// limitFormalEqual reports whether a and b are equal as Gaussian rational functions of pi, e and
// the free parameters (cutConv without a variable): equal formally, hence equal in value.
func limitFormalEqual(a, b ast.Expr) bool {
	conv := &cutConv{}
	ra := conv.conv(a)
	rb := conv.conv(b)
	if conv.failed {
		return false
	}
	// N_a/D_a = N_b/D_b  <=>  N_a*D_b - N_b*D_a = 0, given D_a, D_b nonzero.
	if len(ra.d) == 0 || len(rb.d) == 0 {
		return false
	}
	diff := cutPAdd(cutPMul(ra.n, rb.d), cutPNeg(cutPMul(rb.n, ra.d)))
	return len(diff) == 0
}
