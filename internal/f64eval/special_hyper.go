package f64eval

import (
	"math"
	"math/big"
)

// The hypergeometric functions. A nonpositive integer that parameters such as c - a stand for is
// recognized up to their rounding (nearInteger), since it makes a series terminate.

// hyperSeries is sum_k prod (upper)_k/prod (lower)_k z^k/k! (16.2.1) in double-double, of the terms up to
// k = last. Where a term overflows, or the terms cancel beyond what double-double carries (their rounding,
// k 2^-100 of their absolute sum, must stay below 1e-16 of the value), hyperSeriesBig sums them again. ok
// is false when the sum does not settle.
func hyperSeries(upper, lower []float64, z, last float64) (value float64, ok bool) {
	const maxTerms = 40000
	sum, term, absolute := dd{1, 0}, dd{1, 0}, 1.0
	k := 0.0
	for ; k < last; k++ {
		if k >= maxTerms {
			return 0, false
		}
		factor := dd{z, 0}
		for _, a := range upper {
			s, e := twoSum(a, k)
			factor = ddMul(factor, dd{s, e})
		}
		for _, b := range lower {
			s, e := twoSum(b, k)
			factor = ddDiv(factor, dd{s, e})
		}
		factor = ddDivD(factor, k+1)
		term = ddMul(term, factor)
		sum = ddAdd(sum, term)
		size := math.Abs(term.hi)
		absolute += size
		if absolute > 1e290 || math.IsNaN(absolute) {
			return hyperSeriesBig(upper, lower, z, last)
		}
		// The ratio of the terms tends monotonically to z or to 0 past the parameters, so that the tail is
		// about size q/(1 - q).
		if q := math.Abs(factor.hi); q < 1 && size*q < 1e-18*math.Abs(sum.hi)*(1-q) && k > parameterSize(upper, lower) {
			break
		}
		if size == 0 {
			break
		}
	}
	value = sum.value()
	if absolute*(k+1)*0x1p-100 <= 1e-16*math.Abs(value) {
		return value, true
	}
	return hyperSeriesBig(upper, lower, z, last)
}

// hyperSeriesBig is hyperSeries in big.Float, in a precision that covers the cancellation: the
// logarithms of the terms, summed in float64 first, give the bits that their sizes take, and the
// precision grows until 64 bits of the sum are left. It takes from 20 microseconds to a few
// milliseconds, by the number of terms.
func hyperSeriesBig(upper, lower []float64, z, last float64) (value float64, ok bool) {
	const maxTerms, maxPrec = 20000, 1 << 13
	size, largest, count := 0.0, 0.0, 0
	for k := 0.0; k < last; k++ {
		factor := z / (k + 1)
		for _, a := range upper {
			factor *= a + k
		}
		for _, b := range lower {
			factor /= b + k
		}
		if factor == 0 {
			break
		}
		size += math.Log2(math.Abs(factor))
		largest = math.Max(largest, size)
		if count++; count > maxTerms {
			return 0, false
		}
		// Terms below 2^-maxPrec of the largest would never count; the sum below stops earlier.
		if size < largest-maxPrec {
			break
		}
		if math.Abs(factor) < 0.5 && size < -2*largest-200 && k > parameterSize(upper, lower) {
			break
		}
	}
	for prec := uint(largest) + 192; prec <= maxPrec; prec *= 2 {
		number := func(v float64) *big.Float { return new(big.Float).SetPrec(prec).SetFloat64(v) }
		sum, term, argument := number(1), number(1), number(z)
		up, down, t := number(0), number(0), number(0)
		for i := range count {
			k := float64(i)
			up.Set(argument)
			down.SetFloat64(k + 1)
			for _, a := range upper {
				up.Mul(up, t.Add(t.SetFloat64(a), number(k)))
			}
			for _, b := range lower {
				down.Mul(down, t.Add(t.SetFloat64(b), number(k)))
			}
			term.Quo(term.Mul(term, up), down)
			sum.Add(sum, term)
			if term.Sign() == 0 || k > parameterSize(upper, lower) && up.MantExp(nil) < down.MantExp(nil) &&
				term.MantExp(nil) < sum.MantExp(nil)-64 {
				break
			}
		}
		if sum.Sign() != 0 && int(largest)-sum.MantExp(nil)+64+16 < int(prec) {
			value, _ = sum.Float64()
			return value, true
		}
	}
	return 0, false
}

func parameterSize(upper, lower []float64) float64 {
	m := 0.0
	for _, p := range upper {
		m = math.Max(m, -p)
	}
	for _, p := range lower {
		m = math.Max(m, -p)
	}
	return m
}

// terminates is the degree of the polynomial that the nonpositive integers among upper make of the
// series, or +Inf. valid is false when a lower parameter is a pole before the series ends.
func terminates(upper, lower []float64) (degree float64, valid bool) {
	degree = math.Inf(1)
	for _, a := range upper {
		if nonPositiveInteger(a) {
			degree = math.Min(degree, -a)
		}
	}
	for _, b := range lower {
		if nonPositiveInteger(b) && -b < degree {
			return degree, false
		}
	}
	return degree, true
}

func parameterDifference(a, b float64) float64 {
	d, _ := nearInteger(a-b, math.Abs(a)+math.Abs(b))
	return d
}

// gammaRatio is prod Gamma(upper)/prod Gamma(lower): 0 where a lower one is a pole.
func gammaRatio(upper, lower []float64) float64 {
	value, logarithm, large := 1.0, 0.0, false
	for _, x := range append(append([]float64{}, upper...), lower...) {
		large = large || math.Abs(x) > 50
	}
	for i, list := range [][]float64{upper, lower} {
		for _, x := range list {
			if i == 1 && nonPositiveInteger(x) {
				return 0
			}
			l, sign := 0.0, 1
			g := 1.0
			if large {
				l, sign = math.Lgamma(x)
				g = float64(sign)
			} else {
				g = realGamma(x)
			}
			if i == 0 {
				value *= g
				logarithm += l
			} else {
				value /= g
				logarithm -= l
			}
		}
	}
	if large {
		return value * math.Exp(logarithm)
	}
	return value
}

// kummerM is 1F1(a; b; z) = M(a, b, z). For |z| > 40 it is the asymptotic expansion (13.7.1), at -z through
// Kummer's transformation M(a, b, z) = e^z M(b-a, b, -z) (13.2.39) for z < 0, when kummerLarge reaches the
// full precision. For z < 0, 0 < b and a < b it is the series of that transformation, whose terms are
// positive. Else it is the power series.
func kummerM(args []float64, elsewhere evaluator) float64 {
	a, b, z := args[0], args[1], args[2]
	degree, valid := terminates([]float64{a}, []float64{b})
	if !valid {
		return math.NaN()
	}
	if math.IsInf(degree, 1) {
		d := parameterDifference(b, a)
		if nonPositiveInteger(d) && b > 0 {
			if v, ok := hyperSeries([]float64{d}, []float64{b}, -z, -d); ok {
				return expOver(z, v, 1)
			}
			return elsewhere(args)
		}
		if math.Abs(z) > 40 {
			if v, ok := kummerLarge(a, b, d, z); ok {
				return v
			}
		}
		if z < 0 && d > 0 && b > 0 {
			if v, ok := hyperSeries([]float64{d}, []float64{b}, -z, math.Inf(1)); ok {
				return expOver(z, v, 1)
			}
		}
	}
	if v, ok := hyperSeries([]float64{a}, []float64{b}, z, degree); ok {
		return v
	}
	return elsewhere(args)
}

// kummerLarge is Gamma(b)/Gamma(a) e^z z^(a-b) sum (1-a)_s (b-a)_s/(s! z^s) for z > 0, and
// Gamma(b)/Gamma(b-a) |z|^(-a) sum (a)_s (a-b+1)_s/(s! |z|^s) for z < 0. d is b - a.
func kummerLarge(a, b, d, z float64) (value float64, ok bool) {
	x := math.Abs(z)
	p, q, lead, other := 1-a, d, a, d
	if z < 0 {
		p, q, lead, other = a, 1-d, d, a
	}
	// What is left out, relative to what is kept: e^(-x) x^(b - 2 lead) Gamma(lead)/Gamma(other).
	if left := math.Exp(-x) * math.Pow(x, b-2*lead) * gammaRatio([]float64{lead}, []float64{other}); math.IsNaN(left) || math.Abs(left) > 1e-17 {
		return 0, false
	}
	sum, term := 1.0, 1.0
	for s := 0.0; ; s++ {
		next := term * (p + s) * (q + s) / ((s + 1) * x)
		if math.Abs(next) < 1e-17*math.Abs(sum) {
			break
		}
		if s > 200 || s > 5 && math.Abs(next) > math.Abs(term) || math.Abs(next) > 1 {
			return 0, false
		}
		term = next
		sum += term
	}
	scale := gammaRatio([]float64{b}, []float64{lead}) * sum
	if z < 0 {
		return scale * math.Pow(x, -a), true
	}
	return expOver(z, scale*math.Pow(x, -d), 1), true
}

// gauss2F1 is the principal 2F1(a, b; c; z).
//   - A polynomial, of a or b a nonpositive integer, is summed. When c - a or c - b is one, the value is
//     (1-z)^(c-a-b) times the polynomial 2F1(c-a, c-b; c; z) (15.8.1).
//   - Otherwise, for z > 1 the two sides of the cut differ by a nonzero imaginary multiple of a real
//     solution (15.2.3): the value is not real.
//   - z = 1: (15.4.20) for c > a + b.
//   - z < -1/2: (1-z)^(-a) 2F1(a, c-b; c; z/(z-1)) (15.8.1), of an argument in (1/3, 1).
//   - z > 3/4: (15.8.4) in 1 - z, or its limit (15.8.10) when c - a - b is an integer, unless c - a - b is
//     within 1/50 of one or the two terms cancel.
//   - The power series (15.2.1) for the rest, up to z = 0.998.
func gauss2F1(args []float64, elsewhere evaluator) float64 {
	if v, ok := gaussValue(args[0], args[1], args[2], args[3]); ok {
		return v
	}
	return elsewhere(args)
}

// incompleteBeta is the integral of t^(a-1) (1-t)^(b-1) from 0 to z, z^a/a 2F1(a, 1-b; a+1; z). For large
// parameters either factor may be out of the range of float64 where the integral is not (it is 1/1100 for
// a = 1100, b = -1100 and z = 1/2): elsewhere has the value when timesPow cannot give it.
func incompleteBeta(args []float64, elsewhere evaluator) float64 {
	a, b, z := args[0], args[1], args[2]
	if a == 0 { // 1/t is not integrable at 0
		return math.NaN()
	}
	v, ok := gaussValue(a, 1-b, a+1, z)
	if ok && math.IsNaN(v) { // no value, or none that is real
		return v
	}
	if ok {
		v, ok = timesPow(v/a, z, a)
	}
	if !ok {
		return elsewhere(args)
	}
	return v
}

// timesPow is v base^exponent, where the power by itself may overflow or underflow: base^(exponent/2) is
// then multiplied in twice, and since both products move the same way, nothing but the result leaves the
// range. ok is false where that is not enough, or where v is not a normal number, having lost its digits or
// its size already.
func timesPow(v, base, exponent float64) (value float64, ok bool) {
	normal := func(x float64) bool { x = math.Abs(x); return x >= 0x1p-1022 && x <= math.MaxFloat64 }
	power := realPow(base, exponent)
	switch {
	case base == 0 || math.IsNaN(power): // a zero or a pole, or not real
		return v * power, true
	case !normal(v):
		return 0, false
	case normal(power):
		return v * power, true
	}
	half := realPow(math.Abs(base), exponent/2)
	if !normal(half) {
		return 0, false
	}
	return math.Copysign(half, power) * v * half, true
}

func gaussValue(a, b, c, z float64) (value float64, ok bool) {
	degree, valid := terminates([]float64{a, b}, []float64{c})
	if !valid {
		return math.NaN(), true
	}
	if z == 0 {
		return 1, true
	}
	if !math.IsInf(degree, 1) {
		return hyperSeries([]float64{a, b}, []float64{c}, z, degree)
	}
	ca, cb, s := parameterDifference(c, a), parameterDifference(c, b), parameterDifference(c, a+b)
	if degree, _ := terminates([]float64{ca, cb}, nil); !math.IsInf(degree, 1) {
		if z == 1 {
			return math.NaN(), true
		}
		v, ok := hyperSeries([]float64{ca, cb}, []float64{c}, z, degree)
		if !ok {
			return 0, false
		}
		// Where the polynomial is out of range, the formulas below may not be; for z > 1 there is none.
		if v, ok = timesPow(v, 1-z, s); ok || z > 1 {
			return v, ok
		}
	}
	switch {
	case z > 1:
		return math.NaN(), true
	case z == 1:
		if s <= 0 {
			return math.NaN(), true
		}
		return gammaRatio([]float64{c, s}, []float64{ca, cb}), true
	case z < -0.5:
		w := z / (z - 1)
		if v, ok := gaussUnit(a, cb, c, w, 1/(1-z), parameterDifference(b, a)); ok {
			if v, ok = timesPow(v, 1-z, -a); ok {
				return v, true
			}
		}
		v, ok := gaussUnit(b, ca, c, w, 1/(1-z), parameterDifference(a, b))
		if !ok {
			return 0, false
		}
		return timesPow(v, 1-z, -b)
	}
	return gaussUnit(a, b, c, z, 1-z, s)
}

// gaussUnit is 2F1(a, b; c; z) for -1/2 <= z < 1, with rest = 1 - z and s = c - a - b.
func gaussUnit(a, b, c, z, rest, s float64) (value float64, ok bool) {
	if z > 0.75 && isInteger(s) && math.Abs(s) <= 100 {
		m := math.Abs(s)
		if s < 0 { // (15.8.12)
			a, b = a-m, b-m
		}
		if v, ok := gaussLogarithmic(a, b, c, int(m), rest); ok {
			if s < 0 {
				v *= math.Pow(rest, -m)
			}
			return v, true
		}
		if s < 0 {
			a, b = a+m, b+m
		}
	}
	if z > 0.75 && math.Abs(s-math.Round(s)) > 0.02 {
		ca, cb := parameterDifference(c, a), parameterDifference(c, b)
		first, ok1 := hyperSeries([]float64{a, b}, []float64{1 - s}, rest, math.Inf(1))
		second, ok2 := hyperSeries([]float64{ca, cb}, []float64{1 + s}, rest, math.Inf(1))
		if ok1 && ok2 {
			first *= gammaRatio([]float64{c, s}, []float64{ca, cb})
			second *= gammaRatio([]float64{c, -s}, []float64{a, b}) * math.Pow(rest, s)
			if value = first + second; math.Abs(value) > 0.01*math.Abs(first) {
				return value, true
			}
		}
	}
	if z > 0.998 {
		return 0, false
	}
	return hyperSeries([]float64{a, b}, []float64{c}, z, math.Inf(1))
}

// gaussLogarithmic is 2F1(a, b; c; z) for c = a + b + m with an integer m >= 0, and rest = 1 - z <= 1/4
// (15.8.10): Gamma(c) times
//
//	1/(Gamma(a+m) Gamma(b+m)) sum_(k<m) (a)_k (b)_k (m-k-1)!/k! (-rest)^k
//	- (-rest)^m/(Gamma(a) Gamma(b)) sum_k (a+m)_k (b+m)_k/(k! (k+m)!) rest^k
//	  (ln rest - psi(k+1) - psi(k+m+1) + psi(a+k+m) + psi(b+k+m)).
func gaussLogarithmic(a, b, c float64, m int, rest float64) (value float64, ok bool) {
	mm := float64(m)
	factorials := &tables().factorials
	first, absolute := 0.0, 0.0
	if m > 0 {
		term := factorials[m-1]
		for k := 0; k < m; k++ {
			first += term
			absolute += math.Abs(term)
			if k < m-1 {
				kk := float64(k)
				term *= -(a + kk) * (b + kk) * rest / ((kk + 1) * float64(m-k-1))
			}
		}
		scale := gammaRatio([]float64{c}, []float64{a + mm, b + mm})
		first *= scale
		absolute *= math.Abs(scale)
	}
	bracket := math.Log(rest) - realDigamma(1) - realDigamma(mm+1) + realDigamma(a+mm) + realDigamma(b+mm)
	second, absolute2, term := 0.0, 0.0, 1/factorials[m]
	for k := 0.0; ; k++ {
		if k > 2000 {
			return 0, false
		}
		second += term * bracket
		absolute2 += math.Abs(term) * (1 + math.Abs(bracket))
		if k > 3 && math.Abs(term*bracket) < 1e-18*math.Abs(second) {
			break
		}
		bracket += 1/(a+k+mm) + 1/(b+k+mm) - 1/(k+1) - 1/(k+mm+1)
		term *= (a + mm + k) * (b + mm + k) * rest / ((k + 1) * (k + mm + 1))
	}
	scale := -gammaRatio([]float64{c}, []float64{a, b}) * math.Pow(-rest, mm)
	value = first + scale*second
	absolute += math.Abs(scale) * absolute2
	return value, absolute < 100*math.Abs(value)
}

// generalizedPFQ is pFq for the p upper parameters, the q lower ones and the argument in args: the power
// series where it converges, for |z| < 0.998 when p = q + 1.
func generalizedPFQ(p int) func([]float64, evaluator) float64 {
	return func(args []float64, elsewhere evaluator) float64 {
		upper, lower, z := args[:p], args[p:len(args)-1], args[len(args)-1]
		degree, valid := terminates(upper, lower)
		if valid && (!math.IsInf(degree, 1) || p <= len(lower) || p == len(lower)+1 && math.Abs(z) < 0.998) {
			if v, ok := hyperSeries(upper, lower, z, degree); ok {
				return v
			}
		}
		return elsewhere(args)
	}
}

// appellF1 is F1(alpha; beta, beta'; gamma; X, Y) for gamma = alpha + 1, the case that evalf has, and for
// X, Y < 1. Sorted by the total degree, the double series (16.13.1) is sum_n (alpha)_n/(gamma)_n c_n with
// sum c_n u^n = (1-uX)^(-beta) (1-uY)^(-beta'). The logarithmic derivative of that product gives
//
//	(n+1) c_(n+1) = ((X+Y) n + beta X + beta' Y) c_n - X Y (n - 1 + beta + beta') c_(n-1),
//
// so that n terms take O(n) operations. The transformation (16.16.8),
// (1-X)^(-beta) (1-Y)^(-beta') F1(gamma-alpha; beta, beta'; gamma; X/(X-1), Y/(Y-1)), is used when it
// makes the arguments smaller. evalf's evaluator, thousands of times slower, has the rest: max(|X|, |Y|) > 0.998
// in both forms, or terms that cancel.
func appellF1(args []float64, elsewhere evaluator) float64 {
	alpha, beta, betaPrime, gamma, x, y := args[0], args[1], args[2], args[3], args[4], args[5]
	if math.Abs(alpha+1-gamma) > 1e-12*math.Max(1, math.Abs(gamma)) {
		return math.NaN()
	}
	// On the cut of a factor that is not a polynomial the value is not real.
	if x > 1 && !nonPositiveInteger(beta) || y > 1 && !nonPositiveInteger(betaPrime) {
		return math.NaN()
	}
	if x < 1 && y < 1 && alpha > 0 {
		tx, ty := x/(x-1), y/(y-1)
		direct, turned := math.Max(math.Abs(x), math.Abs(y)), math.Max(math.Abs(tx), math.Abs(ty))
		if direct <= turned && direct <= 0.998 {
			if v, ok := appellSeries(alpha, beta, betaPrime, gamma, x, y); ok {
				return v
			}
		}
		if turned <= 0.998 {
			if v, ok := appellSeries(1, beta, betaPrime, gamma, tx, ty); ok {
				return v * math.Pow(1-x, -beta) * math.Pow(1-y, -betaPrime)
			}
		}
	}
	return elsewhere(args)
}

func appellSeries(alpha, beta, betaPrime, gamma, x, y float64) (value float64, ok bool) {
	sum, absolute, weight := 1.0, 1.0, 1.0
	before, c := 0.0, 1.0
	r := math.Max(math.Abs(x), math.Abs(y))
	small := 0
	for n := 0.0; n < 60000; n++ {
		next := (((x+y)*n+beta*x+betaPrime*y)*c - x*y*(n-1+beta+betaPrime)*before) / (n + 1)
		before, c = c, next
		weight *= (alpha + n) / (gamma + n)
		term := weight * c
		sum += term
		absolute += math.Abs(term)
		// Three small terms in a row: a single one may be a zero of c_n.
		if math.Abs(term) < 1e-18*math.Abs(sum)*(1-r) {
			if small++; small == 3 {
				return sum, absolute < 20*math.Abs(sum)
			}
		} else {
			small = 0
		}
	}
	return 0, false
}
