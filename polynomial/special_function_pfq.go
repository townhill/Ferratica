package polynomial

// The generalized hypergeometric function pFq (RUBI batch 26, family B), spelled
//
//	HypergeometricPFQ([a1, ..., ap], [b1, ..., bq], z)      (also hypergeometric([a...], [b...], z))
//
// with the parser's list literals (ast.ListHead). NIST Handbook 16.2.1:
//
//	pFq(a; b; z) = sum_{n>=0} (a1)_n ... (ap)_n / ((b1)_n ... (bq)_n) * z^n / n!
//
// and 16.3.1: D pFq(a; b; z) = (a1...ap)/(b1...bq) * pFq(a+1; b+1; z).
//
// EVALUATION. For p <= q the series is entire (16.2(ii)), but its terms grow to about
// exp((q-p+1)*|z|^(1/(q-p+1))) before they decay, so in float64 the sum loses every digit to cancellation
// at moderate |z| on the anti-Stokes side (1F1(1; 3/2; -30) is 0.017 from terms of size 1e11). The series
// is therefore summed in big.Float complex arithmetic at a precision chosen from that growth bound, and
// the result is RETURNED only when the largest term over the sum is covered by the working precision with
// 60 bits to spare; otherwise the precision is doubled, and past pfqMaxPrecision the evaluator declines.
// For p = q+1 the series converges only in |z| < 1 (16.2(iii)): it is summed for |z| <= pfqUnitRadius, the
// case p = 2, q = 1 with real parameters is passed to cmplxHyp2F1 (DLMF 15.2, the principal branch), and
// anything else is declined; p > q+1 diverges unless it terminates and is declined unless it does.
// A decline is "not evaluable", never a value.
//
// Also here: E_nu(z) of a non-integer real order, E_nu(z) = z^(nu-1)*Gamma(1-nu, z) (NIST 8.19.1) with the
// principal power, D E_nu = -E_(nu-1) (8.19.13); and Euler's constant (NIST 5.2.3).

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// eulerGammaConstant is Euler's constant gamma (NIST Handbook 5.2.3).
const eulerGammaConstant = 0.57721566490153286060651209008240243104215933593992

const (
	pfqMaxPrecision = 1 << 14 // bits
	pfqMaxTerms     = 60000
	pfqUnitRadius   = 0.9 // |z| bound of the direct series when p = q+1
)

// isEulerGammaName reports the spelling of Euler's constant.
func isEulerGammaName(name string) bool {
	return strings.EqualFold(name, "EulerGamma")
}

// bigC is a complex number in big.Float parts.
type bigC struct{ re, im *big.Float }

func newBigC(prec uint, v complex128) bigC {
	return bigC{new(big.Float).SetPrec(prec).SetFloat64(real(v)), new(big.Float).SetPrec(prec).SetFloat64(imag(v))}
}

func (a bigC) add(b bigC) bigC {
	return bigC{new(big.Float).Add(a.re, b.re), new(big.Float).Add(a.im, b.im)}
}

func (a bigC) mul(b bigC) bigC {
	rr := new(big.Float).Mul(a.re, b.re)
	ii := new(big.Float).Mul(a.im, b.im)
	ri := new(big.Float).Mul(a.re, b.im)
	ir := new(big.Float).Mul(a.im, b.re)
	return bigC{rr.Sub(rr, ii), ri.Add(ri, ir)}
}

// div is a/b; ok is false at b = 0.
func (a bigC) div(b bigC) (bigC, bool) {
	den := new(big.Float).Mul(b.re, b.re)
	den.Add(den, new(big.Float).Mul(b.im, b.im))
	if den.Sign() == 0 {
		return bigC{}, false
	}
	num := a.mul(bigC{b.re, new(big.Float).Neg(b.im)})
	return bigC{num.re.Quo(num.re, den), num.im.Quo(num.im, den)}, true
}

func (a bigC) isZero() bool { return a.re.Sign() == 0 && a.im.Sign() == 0 }

// log2Abs is log2 of |re|+|im| to within one, and -Inf at zero.
func (a bigC) log2Abs() float64 {
	best := math.Inf(-1)
	for _, part := range []*big.Float{a.re, a.im} {
		if part.Sign() != 0 {
			best = math.Max(best, float64(part.MantExp(nil)))
		}
	}
	return best
}

func (a bigC) complex128() complex128 {
	re, _ := a.re.Float64()
	im, _ := a.im.Float64()
	return complex(re, im)
}

// pfqTerminates reports a numerator parameter at 0, -1, -2, ... (a polynomial).
func pfqTerminates(a []complex128) bool {
	for _, v := range a {
		if _, isInt := pfqIsNonPositiveInteger(v); isInt {
			return true
		}
	}
	return false
}

// pfqIsNonPositiveInteger reports a parameter at 0, -1, -2, ....
func pfqIsNonPositiveInteger(v complex128) (int, bool) {
	if imag(v) != 0 || real(v) > 0 || real(v) != math.Round(real(v)) {
		return 0, false
	}
	return int(-real(v)), true
}

// pfqSeries sums the series at one precision. sum is the value, lost the bits of cancellation
// (log2 of the largest term over the sum), ok=false when a denominator vanishes or the series does not end.
func pfqSeries(a, b []complex128, z complex128, prec uint) (sum bigC, lost float64, ok bool) {
	one := newBigC(prec, 1)
	zb := newBigC(prec, z)
	as := make([]bigC, len(a))
	bs := make([]bigC, len(b))
	for i, v := range a {
		as[i] = newBigC(prec, v)
	}
	for j, v := range b {
		bs[j] = newBigC(prec, v)
	}
	sum = newBigC(prec, 1)
	term := newBigC(prec, 1)
	largest := 0.0
	nBig := newBigC(prec, 0)
	settle := 64
	for _, v := range append(append([]complex128(nil), a...), b...) {
		settle += int(4 * math.Min(cmplx.Abs(v), 1e4))
	}
	for n := 0; n < pfqMaxTerms; n++ {
		num := zb
		for i := range as {
			num = num.mul(as[i].add(nBig))
		}
		nBig = nBig.add(one)
		den := nBig
		for j := range bs {
			den = den.mul(bs[j].add(nBig.add(newBigC(prec, -1))))
		}
		ratio, okD := num.div(den)
		if !okD {
			return bigC{}, 0, false
		}
		term = term.mul(ratio)
		if term.isZero() {
			return sum, largest - sum.log2Abs(), true
		}
		sum = sum.add(term)
		size := term.log2Abs()
		largest = math.Max(largest, size)
		// p <= q: past the largest term, with the ratio below 1/2, the tail is below the last term.
		// p = q+1 (|z| <= pfqUnitRadius): the ratio tends to |z| from the settled index on, and the tail
		// is below ten terms.
		if size < sum.log2Abs()-float64(prec)+4 && (ratio.log2Abs() < -2 || (len(a) > len(b) && n > settle)) {
			return sum, largest - sum.log2Abs(), true
		}
	}
	return bigC{}, 0, false
}

// cmplxHypergeometricPFQ is pFq(a; b; z); ok=false is a decline (see the file comment).
func cmplxHypergeometricPFQ(a, b []complex128, z complex128) (complex128, bool) {
	if cmplx.IsNaN(z) || cmplx.IsInf(z) {
		return 0, false
	}
	if order, shifted := kummerShiftedOrder(a, b); shifted && kummerShiftedLargeArgument(z) {
		// M(a, a+1, z) through the incomplete gamma function (special_function_kummer_shifted.go).
		if v, ok := cmplxKummerShiftedLarge(order, z); ok {
			return v, true
		}
		if cmplx.Abs(z) > cmplxGammaFarMaxAbs {
			return 0, false // CLAUDE.md section 7 cost guard, see special_function_kummer_shifted.go
		}
	}
	terminates := -1
	for _, v := range a {
		if v == 0 {
			return 1, true
		}
		if k, isInt := pfqIsNonPositiveInteger(v); isInt && (terminates < 0 || k < terminates) {
			terminates = k
		}
	}
	for _, v := range b {
		// A lower parameter at -m: defined only when the series ends before the term m.
		if m, isInt := pfqIsNonPositiveInteger(v); isInt && (terminates < 0 || terminates > m-0) {
			return 0, false
		}
	}
	p, q := len(a), len(b)
	r := cmplx.Abs(z)
	growth := 0.0
	switch {
	case terminates >= 0:
		growth = float64(terminates) * math.Max(1, math.Log2(1+r))
	case p <= q:
		d := float64(q - p + 1)
		growth = 1.4427 * d * math.Pow(r, 1/d)
	case p == q+1:
		if r > pfqUnitRadius {
			if p == 2 {
				return pfq21Fallback(a, b, z)
			}
			return pfqContinue(a, b, z)
		}
		growth = 8
	default:
		return 0, false
	}
	if growth > float64(pfqMaxPrecision)/2 {
		return 0, false
	}
	for prec := uint(160 + 2*growth); prec <= pfqMaxPrecision; prec *= 2 {
		sum, lost, ok := pfqSeries(a, b, z, prec)
		if !ok {
			return 0, false
		}
		if sum.isZero() || lost > float64(prec)-60 {
			continue
		}
		return sum.complex128(), true
	}
	return 0, false
}

// pfq21Fallback is 2F1 outside the unit disc, on the principal branch: cmplxHyp2F1 for real parameters,
// the Taylor continuation of 15.10.1 for complex ones.
func pfq21Fallback(a, b []complex128, z complex128) (complex128, bool) {
	if len(a) != 2 || len(b) != 1 {
		// p = q+1 >= 3: the Taylor continuation of the ODE 16.8.3 along the ray (special_function_pfq_continuation.go).
		w, _, ok := cmplxPFQContinued(a, b, z)
		return w, ok
	}
	if imag(a[0]) != 0 || imag(a[1]) != 0 || imag(b[0]) != 0 {
		// Complex parameters: the continuation of special_function_hyp2f1_big.go.
		w, _, ok := cmplxHyp2F1ComplexParams(a[0], a[1], b[0], z)
		return w, ok
	}
	w, _, ok := cmplxHyp2F1(real(a[0]), real(a[1]), real(b[0]), z)
	return w, ok
}

// cmplxHypergeometricPFQDual is the value and the z-derivative (NIST 16.3.1).
func cmplxHypergeometricPFQDual(a, b []complex128, z complex128) (val, dz complex128, ok bool) {
	if len(a) >= 3 && len(a) == len(b)+1 && cmplx.Abs(z) > pfqUnitRadius && !pfqTerminates(a) {
		// The continuation carries the derivative in its state.
		return cmplxPFQContinued(a, b, z)
	}
	val, ok = cmplxHypergeometricPFQ(a, b, z)
	if !ok {
		return 0, 0, false
	}
	if order, shifted := kummerShiftedOrder(a, b); shifted && kummerShiftedLargeArgument(z) {
		// Kummer's rule instead of a second series at a large argument (special_function_kummer_shifted.go),
		// unless e^z - M cancels; then the series below.
		if dz, resolved := cmplxKummerShiftedDerivative(order, z, val); resolved {
			return val, dz, true
		}
	}
	factor := complex(1, 0)
	up := make([]complex128, len(a))
	for i, v := range a {
		factor *= v
		up[i] = v + 1
	}
	if factor == 0 {
		return val, 0, true
	}
	low := make([]complex128, len(b))
	for j, v := range b {
		factor /= v
		low[j] = v + 1
	}
	shifted, ok := cmplxHypergeometricPFQ(up, low, z)
	if !ok {
		return 0, 0, false
	}
	return val, factor * shifted, true
}

// pfqCallLists reads HypergeometricPFQ([a...], [b...], z) or hypergeometric([a...], [b...], z).
func pfqCallLists(n *ast.CallExpr) (a, b []ast.Expr, z ast.Expr, ok bool) {
	if n == nil || n.Callee == nil || len(n.Args) != 3 {
		return nil, nil, nil, false
	}
	switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
	case "hypergeometricpfq", "hypergeometric":
	default:
		return nil, nil, nil, false
	}
	la, okA := n.Args[0].(*ast.CallExpr)
	lb, okB := n.Args[1].(*ast.CallExpr)
	if !okA || !okB || !ast.IsListCall(la) || !ast.IsListCall(lb) {
		return nil, nil, nil, false
	}
	return la.Args, lb.Args, n.Args[2], true
}

// cdEvalHypergeometricPFQ evaluates the call; the parameters must be constants in the variable.
func cdEvalHypergeometricPFQ(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	aExprs, bExprs, zExpr, ok := pfqCallLists(n)
	if !ok {
		return cdual{}, cdUndefined{"HypergeometricPFQ needs two parameter lists and an argument"}
	}
	read := func(list []ast.Expr) ([]complex128, error) {
		out := make([]complex128, len(list))
		for i, e := range list {
			v, err := cdConstantComplex(e, variable, env)
			if err != nil {
				return nil, err
			}
			out[i] = v
		}
		return out, nil
	}
	a, err := read(aExprs)
	if err != nil {
		return cdual{}, err
	}
	b, err := read(bExprs)
	if err != nil {
		return cdual{}, err
	}
	z, err := cdEval(zExpr, variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, dz, okV := cmplxHypergeometricPFQDual(a, b, z.v)
	if !okV {
		return cdual{}, cdUndefined{"HypergeometricPFQ outside the evaluator's range"}
	}
	return cdual{val, dz * z.d}, nil
}

// cmplxExpIntERealOrder is E_nu(z) = z^(nu-1)*Gamma(1-nu, z) (NIST 8.19.1) for a non-integer real nu.
func cmplxExpIntERealOrder(nu float64, z complex128) (complex128, bool) {
	if cmplx.Abs(z) < 1e-13 {
		return 0, false
	}
	g, ok := cmplxGammaUpperAnyOrder(1-nu, z)
	if !ok {
		return 0, false
	}
	return cmplx.Pow(z, complex(nu-1, 0)) * g, true
}

// cdEvalExpIntEAnyOrder is cdEvalExpIntE extended to a non-integer real order.
func cdEvalExpIntEAnyOrder(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	nu, err := cdConstantRealOrder(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	if math.Abs(nu-math.Round(nu)) <= 1e-12 {
		return cdEvalExpIntE(n, variable, env)
	}
	z, err := cdEval(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, ok := cmplxExpIntERealOrder(nu, z.v)
	if !ok {
		return cdual{}, cdUndefined{"E_nu outside the evaluator's range"}
	}
	below, ok := cmplxExpIntERealOrder(nu-1, z.v)
	if !ok {
		return cdual{}, cdUndefined{"E_nu outside the evaluator's range"}
	}
	return cdual{val, -below * z.d}, nil
}

// cdEvalKummerM is Hypergeometric1F1(a, b, z) = M(a, b, z) (NIST 13.2.2), the spelling of the core's answers,
// through the 1F1 series above; D M = (a/b)*M(a+1, b+1, z) (13.3.15).
func cdEvalKummerM(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	a, err := cdConstantComplex(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	b, err := cdConstantComplex(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	z, err := cdEval(n.Args[2], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, dz, ok := cmplxHypergeometricPFQDual([]complex128{a}, []complex128{b}, z.v)
	if !ok {
		return cdual{}, cdUndefined{"Hypergeometric1F1 outside the evaluator's range"}
	}
	return cdual{val, dz * z.d}, nil
}
