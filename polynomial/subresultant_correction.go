package polynomial

import (
	"fmt"
)

// The defective-case correction of Bronstein's SubResultant algorithm (Symbolic Integration I,
// Ch. 1, p. 24): when the subresultant PRS R_0, ..., R_k drops from degree m > 1 to a nonzero
// constant R_k, the resultant is
//
//	s * c * R_k^m,   c = prod_{j=1}^{k-1} (beta_j / r_j^(1+delta_j))^deg(R_j) * r_j^(deg(R_{j-1}) - deg(R_{j+1}))
//
// with r_j = lc(R_j), s = prod (-1)^(deg(R_{j-1}) deg(R_j)) and, from Theorem 1.5.2's recursion
// (p. 23), beta_j = +- a product of powers of r_1, ..., r_{j-1}. So c is a signed Laurent monomial
// in the leading coefficients, and its exponents are known from the degrees alone.
//
// That matters because the factors cancel heavily. For the degrees 6, 4, 2, 0 of an even
// integrand the textbook loop multiplies out r_1^12 before dividing most of it away, while
// s*c*R_k^2 = (r_1*R_k/r_2)^2. Over Q(params) the intermediates reached 2,300 terms against 360
// in the result, and cancelling them by multivariate gcds was 97% of a 95 s integral
// (Ferratica-gfjwz). Here the exponents are added up first and the product is formed once.

// leadingCoeffMonomial is +-prod_j r_j^exponents[j] over the leading coefficients of a PRS.
// The methods return new values and never change their receiver.
type leadingCoeffMonomial struct {
	negative  bool
	exponents []int
}

func newLeadingCoeffMonomial(negative bool, size int) leadingCoeffMonomial {
	return leadingCoeffMonomial{negative: negative, exponents: make([]int, size)}
}

func (a leadingCoeffMonomial) mul(b leadingCoeffMonomial) leadingCoeffMonomial {
	out := newLeadingCoeffMonomial(a.negative != b.negative, len(a.exponents))
	for i := range out.exponents {
		out.exponents[i] = a.exponents[i] + b.exponents[i]
	}
	return out
}

func (a leadingCoeffMonomial) pow(n int) leadingCoeffMonomial {
	out := newLeadingCoeffMonomial(a.negative && n%2 != 0, len(a.exponents))
	for i := range out.exponents {
		out.exponents[i] = a.exponents[i] * n
	}
	return out
}

// subresultantCorrection is s*c of the SubResultant algorithm for one PRS, with the leading
// coefficients its monomial refers to.
type subresultantCorrection struct {
	monomial     leadingCoeffMonomial
	leadingCoeff []*RationalFunc
}

// subresultantCorrectionMonomial runs the gamma, delta, beta recursion of the SubResultant
// algorithm on exponents. prs is R_0, ..., R_k with R_k the last nonzero element and k >= 1.
func subresultantCorrectionMonomial(prs []*PolyOverField) (subresultantCorrection, error) {
	k := len(prs) - 1
	degree := make([]int, k+1)
	leading := make([]*RationalFunc, k+1)
	for j, r := range prs {
		r = normalizePolyOverFieldInput(r)
		degree[j] = r.Degree()
		if j == 0 || j == k {
			continue
		}
		leading[j] = r.LeadingCoeff()
		if leading[j] == nil || leading[j].IsZero() {
			return subresultantCorrection{}, fmt.Errorf("subresultant resultant: zero leading coefficient at PRS step %d", j)
		}
	}
	generator := func(j int, negative bool) leadingCoeffMonomial {
		g := newLeadingCoeffMonomial(negative, k+1)
		g.exponents[j] = 1
		return g
	}

	minusOne := newLeadingCoeffMonomial(true, k+1)
	correction := newLeadingCoeffMonomial(false, k+1)
	delta := degree[0] - degree[1]
	gamma := minusOne
	beta := minusOne.pow(delta + 1)
	for j := 1; j < k; j++ {
		correction = correction.
			mul(minusOne.pow(degree[j-1] * degree[j])).
			mul(beta.mul(generator(j, false).pow(-(1 + delta))).pow(degree[j])).
			mul(generator(j, false).pow(degree[j-1] - degree[j+1]))

		gamma = generator(j, true).pow(delta).mul(gamma.pow(1 - delta))
		delta = degree[j] - degree[j+1]
		beta = generator(j, true).mul(gamma.pow(delta))
	}
	return subresultantCorrection{monomial: correction, leadingCoeff: leading}, nil
}

// evaluateTimesPower returns s*c*rk^m, the resultant.
//
// Every exponent is divisible by g = gcd(m, exponents), so the value is (w)^g for the smaller
// product w = rk^(m/g) * prod r_j^(e_j/g), and only w has to be cancelled. The numerator factors
// are multiplied in before the denominator factors are divided out; w^g lies in the coefficient
// domain (Theorem 1.5.3), hence so does w when that domain is integrally closed.
func (c subresultantCorrection) evaluateTimesPower(rk *RationalFunc, m int, meter *correctionWorkMeter) (*RationalFunc, error) {
	g := m
	for _, e := range c.monomial.exponents {
		g = gcdInt(g, e)
	}
	w := meter.pow(rk, m/g)
	for j, e := range c.monomial.exponents {
		if e > 0 {
			w = meter.mul(w, meter.pow(c.leadingCoeff[j], e/g))
		}
	}
	for j, e := range c.monomial.exponents {
		if e < 0 {
			w = meter.div(w, meter.pow(c.leadingCoeff[j], -e/g))
		}
	}
	value := meter.pow(w, g)
	if meter.err != nil {
		return nil, meter.err
	}
	if c.monomial.negative {
		value = value.Neg()
	}
	return value, nil
}

// correctionWorkMeter performs the products of the subresultant correction, refusing any whose
// work estimate (the product of the two operands' coefficient term counts) exceeds stepWork,
// before it is formed; stepWork <= 0 refuses none. After the first refusal it records the error
// and stops multiplying; the caller checks err.
//
// Measured need (Ferratica-yp96g): x^14/((a+b*x^6)^2*sqrt(c+d*x^6)) over Q(a,b,c,d),
// eliminated against a+b*x^6 alone, has a PRS of degrees 22, 6, 4, 0 whose steps all stay far
// under the cap while a ~7,000-bit R_k is raised to the 4th power.
type correctionWorkMeter struct {
	stepWork int
	err      error
}

func (m *correctionWorkMeter) allow(a, b *RationalFunc) bool {
	if m.err != nil {
		return false
	}
	if m.stepWork <= 0 {
		return true
	}
	wa, wb := rationalFuncCoefficientWeight(a), rationalFuncCoefficientWeight(b)
	if wa > 0 && wb > 0 && wa > m.stepWork/wb {
		m.err = fmt.Errorf("%w: subresultant correction product of coefficient weights %d and %d exceeds budget %d",
			errPolynomialCoefficientWorkBudget, wa, wb, m.stepWork)
		return false
	}
	return true
}

func (m *correctionWorkMeter) mul(a, b *RationalFunc) *RationalFunc {
	if !m.allow(a, b) {
		return a
	}
	return a.Mul(b)
}

func (m *correctionWorkMeter) div(a, b *RationalFunc) *RationalFunc {
	if !m.allow(a, b) {
		return a
	}
	return a.Div(b)
}

// pow is powRationalFunc (the same binary powering, so the same products) with each product
// metered.
func (m *correctionWorkMeter) pow(r *RationalFunc, exp int) *RationalFunc {
	if exp <= 0 {
		return rationalOne
	}
	result := rationalOne
	base := r
	n := exp
	for n > 0 && m.err == nil {
		if n&1 == 1 {
			result = m.mul(result, base)
		}
		n >>= 1
		if n > 0 {
			base = m.mul(base, base)
		}
	}
	return result
}
