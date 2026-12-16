package polynomial

// Sine/cosine-integral and Fresnel-integral antiderivatives of trig integrands
// (Ferratica-mdz9k).
//
// The RUBI "sine/cosine times power" families whose antiderivative is NOT elementary
//
//	cos(a+b*x)/(c+d*x)^m,  (c+d*x)^(k+1/2)*sin(a+b*x),  cos(a+b*x^2)/x^3,  x^2*cos(a+b*x+c*x^2), ...
//
// are expressible in Si, Ci (integer powers of a linear argument) and the Fresnel integrals C, S
// (half-integer powers, quadratic arguments). This route builds those closed forms from a short list
// of exact identities, with no floating point anywhere, and ships an answer only after the
// branch-aware complex-AD certificate (verifyHypergeometricAnswerByComplexAD, which evaluates Ci and
// Si through cdEval) has differentiated it back to the integrand.
//
// THEOREMS (T in {cos, sin}; A, B, C constants free of x, B != 0, C != 0; u an expression in x)
//
//	(L1) INT cos(A+B u)/u du = cos(A) Ci(B u) - sin(A) Si(B u),
//	     INT sin(A+B u)/u du = sin(A) Ci(B u) + cos(A) Si(B u).
//	     Source: cos(A+Bu) = cos A cos Bu - sin A sin Bu, D Ci(Bu) = cos(Bu)/u and D Si(Bu) = sin(Bu)/u
//	     (NIST Handbook 6.2.9, 6.2.11; the repo's markdown copy is CAS New Math Sources/Advanced
//	     special-function universe/NIST/). Ci's principal log has only a locally constant branch jump,
//	     invisible to D.
//	(L2) m >= 2: INT T(A+Bu)/u^m du = -T(A+Bu)/((m-1) u^(m-1)) + (B/(m-1)) INT T'(A+Bu)/u^(m-1) du
//	     (integration by parts, cos' = -sin, sin' = cos); recurse to (L1).
//	(L3) k >= 0: INT u^k cos(A+Bu) du = u^k sin(A+Bu)/B - (k/B) INT u^(k-1) sin(A+Bu) du, and
//	     INT u^k sin(A+Bu) du = -u^k cos(A+Bu)/B + (k/B) INT u^(k-1) cos(A+Bu) du (by parts).
//	(L4) Half-integer powers, with s = sqrt(2/pi)*sqrt(B):
//	     INT cos(Bu)/sqrt(u) du = (2/s) FresnelC(s sqrt(u)),  INT sin(Bu)/sqrt(u) du = (2/s) FresnelS(s sqrt(u)).
//	     Source: D FresnelC(z) = cos(pi z^2/2) (DLMF 7.2.7, in pdf/DLMF_Ch07_...pdf); z^2 = s^2 u =
//	     (2B/pi) u holds on EVERY branch of sqrt(B) and sqrt(u), since only their squares enter, and
//	     the factor 2/s cancels the chain factor s/(2 sqrt u). With a phase A the cos/sin addition
//	     formulas combine C and S. The by-parts recursions of (L2), (L3) hold for every real
//	     exponent p, so p = k + 1/2 reduces to p = -1/2.
//	(L5) Quadratic argument, INT w^j T(A + C w^2) dw: odd j = 2i+1 by u = w^2 (exact) to (L3); even
//	     j >= 2 and negative even j by the two by-parts reductions below; j = 0 by Fresnel with
//	     s = sqrt(2/pi)*sqrt(C): INT cos(A+Cw^2) dw = cos(A) FresnelC(s w)/s - sin(A) FresnelS(s w)/s.
//	     INT w^(2i) cos(A+Cw^2) dw = w^(2i-1) sin(A+Cw^2)/(2C) - ((2i-1)/(2C)) INT w^(2i-2) sin(A+Cw^2) dw
//	     INT cos(A+Cw^2)/w^(2i) dw = -cos(A+Cw^2)/((2i-1) w^(2i-1)) - (2C/(2i-1)) INT sin(A+Cw^2)/w^(2i-2) dw
//	     and the sin mirrors (sign pattern checked by differentiation in the tests).
//	(L6) T(theta)^n for n <= 4 is linearised exactly (cos^2 = (1+cos 2theta)/2, cos^3 = (3cos theta +
//	     cos 3theta)/4, cos^4 = (3+4cos 2theta+cos 4theta)/8, sin^2 = (1-cos 2theta)/2, sin^3 =
//	     (3 sin theta - sin 3theta)/4, sin^4 = (3-4cos 2theta+cos 4theta)/8); the constant term
//	     integrates its plain power cofactor.
//
// FRONT ENDS (each substitution exact as stated; see the plan builders below)
//
//	F-lin      theta = a+b x,  cofactor (c0+d x)^q   u = c0+d x, dx = du/d, q integer or half-integer
//	F-pow      theta = a+b x^n, cofactor x^m          u = x^n when (m+1)/n is an integer; n = 2 (or
//	           n = -2 with w = 1/x) and even m: (L5) directly
//	F-root     theta = a+b x^(1/k), k in {2,3}, cofactor x^q: u = x^(1/k), x = u^k, dx = k u^(k-1) du,
//	           x^q = u^(kq) exactly because k*arg(u) lies in (-pi, pi]
//	F-cbrtlin  theta = a+b (c0+d x)^(1/3), cofactor 1/x or 1/x^2: u = (c0+d x)^(1/3), partial fractions over
//	           the three cube roots of c0 (complex shifts), then (L1)/(L2)
//	F-sqrtlin  theta = a+b sqrt(c0+d x), cofactor 1/x or 1/x^2: u = sqrt(c0+d x), partial fractions
//	           over the roots +-sqrt(c0), then (L1)/(L2) after the shift v = u -+ sqrt(c0)
//	F-quad     theta = a+b x+c x^2 (or (a+b x)^2), polynomial cofactor: w = x + b/(2c), (L5)
//
// SCOPE LIMITS. Nothing here proves non-elementarity: a shape outside the list is "not handled".
// There is no inner integration: every cofactor image is a monomial in the substitution variable, so
// the "inner evidence" is the exact identities above plus the complex-AD certificate, which is
// REQUIRED in every case (a candidate that does not certify is dropped).

import (
	"fmt"
	"math/big"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	sicfCos   = 0
	sicfSin   = 1
	sicfConst = 2

	// sicfMaxExponent bounds every integer or half-integer power the reductions walk down.
	sicfMaxExponent = 12
)

// ---------------------------------------------------------------------------------------------
// Coefficients: an exact rational times a product/quotient of opaque parameter factors.
// ---------------------------------------------------------------------------------------------

// sicfCoef is r * (product of mul) / (product of div). Every factor string is operand-safe: an
// identifier, a number, a call, or fully parenthesised. A sum of non-numeric coefficients becomes one
// parenthesised opaque factor. mul and div are kept sorted and cancel against each other, so b/d
// times d is b.
type sicfCoef struct {
	r        *big.Rat
	mul, div []string
}

var sicfSimpleIdent = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)

func sicfNum(r *big.Rat) sicfCoef { return sicfCoef{r: new(big.Rat).Set(r)} }
func sicfInt(n int64) sicfCoef    { return sicfCoef{r: big.NewRat(n, 1)} }

// sicfAtom wraps text that is already operand-safe (a call such as cos(a), an identifier).
func sicfAtom(s string) sicfCoef { return sicfCoef{r: big.NewRat(1, 1), mul: []string{s}} }

// sicfSym wraps arbitrary expression text free of the integration variable.
func sicfSym(s string) sicfCoef {
	if sicfSimpleIdent.MatchString(s) {
		return sicfAtom(s)
	}
	return sicfAtom("(" + s + ")")
}

func (c sicfCoef) isNum() bool  { return len(c.mul) == 0 && len(c.div) == 0 }
func (c sicfCoef) isZero() bool { return c.r.Sign() == 0 }
func (c sicfCoef) isOne() bool  { return c.isNum() && c.r.Cmp(big.NewRat(1, 1)) == 0 }
func (c sicfCoef) isMinusOne() bool {
	return c.isNum() && c.r.Cmp(big.NewRat(-1, 1)) == 0
}

// text is a product/quotient expression (only top-level * and /, a leading - allowed), safe as
// "text*atom" and as a function argument, but NOT as a divisor or summand without parentheses.
func (c sicfCoef) text() string {
	if c.isZero() {
		return "0"
	}
	num := new(big.Int).Abs(c.r.Num())
	den := c.r.Denom()
	var top, bottom []string
	if num.Cmp(big.NewInt(1)) != 0 || len(c.mul) == 0 {
		top = append(top, num.String())
	}
	top = append(top, c.mul...)
	if den.Cmp(big.NewInt(1)) != 0 {
		bottom = append(bottom, den.String())
	}
	bottom = append(bottom, c.div...)
	s := strings.Join(top, "*")
	switch len(bottom) {
	case 0:
	case 1:
		s += "/" + bottom[0]
	default:
		s += "/(" + strings.Join(bottom, "*") + ")"
	}
	if c.r.Sign() < 0 {
		s = "-" + s
	}
	return s
}

// raw is the text for use as a function argument.
func (c sicfCoef) raw() string { return c.text() }

// str is the text safe to use as an operand of * / ^ and as a summand.
func (c sicfCoef) str() string {
	if c.isNum() {
		if c.r.IsInt() && c.r.Sign() >= 0 {
			return c.r.Num().String()
		}
		return "(" + c.r.RatString() + ")"
	}
	if c.r.Cmp(big.NewRat(1, 1)) == 0 && len(c.mul) == 1 && len(c.div) == 0 {
		return c.mul[0]
	}
	return "(" + c.text() + ")"
}

func sicfCancel(c sicfCoef) sicfCoef {
	mul := append([]string(nil), c.mul...)
	div := append([]string(nil), c.div...)
	sort.Strings(mul)
	sort.Strings(div)
	var m2, d2 []string
	i, j := 0, 0
	for i < len(mul) && j < len(div) {
		switch {
		case mul[i] == div[j]:
			i++
			j++
		case mul[i] < div[j]:
			m2 = append(m2, mul[i])
			i++
		default:
			d2 = append(d2, div[j])
			j++
		}
	}
	m2 = append(m2, mul[i:]...)
	d2 = append(d2, div[j:]...)
	return sicfCoef{r: c.r, mul: m2, div: d2}
}

func sicfSameShape(a, b sicfCoef) bool {
	if len(a.mul) != len(b.mul) || len(a.div) != len(b.div) {
		return false
	}
	for i := range a.mul {
		if a.mul[i] != b.mul[i] {
			return false
		}
	}
	for i := range a.div {
		if a.div[i] != b.div[i] {
			return false
		}
	}
	return true
}

func sicfAdd(a, b sicfCoef) sicfCoef {
	switch {
	case a.isZero():
		return b
	case b.isZero():
		return a
	case a.isNum() && b.isNum():
		return sicfNum(new(big.Rat).Add(a.r, b.r))
	}
	a, b = sicfCancel(a), sicfCancel(b)
	if sicfSameShape(a, b) {
		sum := new(big.Rat).Add(a.r, b.r)
		if sum.Sign() == 0 {
			return sicfInt(0)
		}
		return sicfCoef{r: sum, mul: a.mul, div: a.div}
	}
	bt := b.text()
	if strings.HasPrefix(bt, "-") {
		return sicfAtom("(" + a.text() + bt + ")")
	}
	return sicfAtom("(" + a.text() + "+" + bt + ")")
}

func sicfNeg(a sicfCoef) sicfCoef {
	return sicfCoef{r: new(big.Rat).Neg(a.r), mul: a.mul, div: a.div}
}

func sicfSub(a, b sicfCoef) sicfCoef { return sicfAdd(a, sicfNeg(b)) }

func sicfMul(a, b sicfCoef) sicfCoef {
	r := new(big.Rat).Mul(a.r, b.r)
	if r.Sign() == 0 {
		return sicfInt(0)
	}
	return sicfCancel(sicfCoef{
		r:   r,
		mul: append(append([]string(nil), a.mul...), b.mul...),
		div: append(append([]string(nil), a.div...), b.div...),
	})
}

// sicfDiv divides; the caller guarantees b is nonzero.
func sicfDiv(a, b sicfCoef) sicfCoef {
	if a.isZero() {
		return sicfInt(0)
	}
	return sicfCancel(sicfCoef{
		r:   new(big.Rat).Quo(a.r, b.r),
		mul: append(append([]string(nil), a.mul...), b.div...),
		div: append(append([]string(nil), a.div...), b.mul...),
	})
}

func sicfMulRat(a sicfCoef, r *big.Rat) sicfCoef { return sicfMul(a, sicfNum(r)) }

// sicfNonzero is true when c is certainly not the zero element: a nonzero rational times parameter
// factors, none of which is a parenthesised sum that radicalStringIsZero proves zero.
func sicfNonzero(c sicfCoef) bool {
	if c.isZero() {
		return false
	}
	for _, f := range append(append([]string(nil), c.mul...), c.div...) {
		if strings.HasPrefix(f, "(") && radicalStringIsZero(f) {
			return false
		}
	}
	return true
}

func sicfConstOf(e ast.Expr) sicfCoef {
	if r, ok := evalNumericRationalConstant(e); ok {
		return sicfNum(r)
	}
	return sicfSym(formatExpr(e))
}

func sicfCosOf(a sicfCoef) sicfCoef {
	if a.isZero() {
		return sicfInt(1)
	}
	return sicfAtom("cos(" + a.raw() + ")")
}

func sicfSinOf(a sicfCoef) sicfCoef {
	if a.isZero() {
		return sicfInt(0)
	}
	return sicfAtom("sin(" + a.raw() + ")")
}

// ---------------------------------------------------------------------------------------------
// Sums of coefficient * atom.
// ---------------------------------------------------------------------------------------------

type sicfTerm struct {
	coef sicfCoef
	atom string // "" is the constant 1
}

type sicfSum struct{ terms []sicfTerm }

func (s *sicfSum) add(coef sicfCoef, atom string) {
	if coef.isZero() {
		return
	}
	for i := range s.terms {
		if s.terms[i].atom == atom {
			s.terms[i].coef = sicfAdd(s.terms[i].coef, coef)
			return
		}
	}
	s.terms = append(s.terms, sicfTerm{coef: coef, atom: atom})
}

func (s *sicfSum) addSum(scale sicfCoef, o sicfSum) {
	for _, t := range o.terms {
		s.add(sicfMul(scale, t.coef), t.atom)
	}
}

// render prints the sum as an explicitly parenthesised string ("0" when empty).
func (s sicfSum) render() string {
	var b strings.Builder
	first := true
	for _, t := range s.terms {
		if t.coef.isZero() {
			continue
		}
		c := t.coef
		neg := false
		if c.r.Sign() < 0 {
			neg = true
			c = sicfNeg(c)
		}
		var piece string
		switch {
		case t.atom == "":
			piece = c.text()
		case c.isOne():
			piece = t.atom
		default:
			piece = c.text() + "*" + t.atom
		}
		switch {
		case first && neg:
			b.WriteString("-")
		case !first && neg:
			b.WriteString(" - ")
		case !first:
			b.WriteString(" + ")
		}
		first = false
		b.WriteString(piece)
	}
	if first {
		return "0"
	}
	return "(" + b.String() + ")"
}

// ---------------------------------------------------------------------------------------------
// Text helpers.
// ---------------------------------------------------------------------------------------------

// sicfPowStr spells U^p for 2p an integer: integer powers as U^n, half-integer powers through the
// principal root, U^p = sqrt(U)^(2p) (valid on the principal branch). U must be atomic or fully
// parenthesised.
func sicfPowStr(U string, p *big.Rat) string {
	if p.IsInt() {
		n := p.Num().Int64()
		switch {
		case n == 0:
			return "1"
		case n == 1:
			return U
		case n > 0:
			return U + "^" + strconv.FormatInt(n, 10)
		default:
			return U + "^(" + strconv.FormatInt(n, 10) + ")"
		}
	}
	t := new(big.Rat).Mul(p, big.NewRat(2, 1)).Num().Int64()
	switch {
	case t == 1:
		return "sqrt(" + U + ")"
	case t > 0:
		return "sqrt(" + U + ")^" + strconv.FormatInt(t, 10)
	default:
		return "sqrt(" + U + ")^(" + strconv.FormatInt(t, 10) + ")"
	}
}

// sicfRatPowStr spells U^e for any rational e (a half-integer through sicfPowStr).
func sicfRatPowStr(U string, e *big.Rat) string {
	if new(big.Rat).Mul(e, big.NewRat(2, 1)).IsInt() {
		return sicfPowStr(U, e)
	}
	return U + "^(" + e.RatString() + ")"
}

// sicfMulStr spells B*U.
func sicfMulStr(B sicfCoef, U string) string {
	switch {
	case B.isOne():
		return U
	case B.isMinusOne():
		return "-" + U
	}
	return B.str() + "*" + U
}

// sicfPhaseArg spells A + B*U.
func sicfPhaseArg(A, B sicfCoef, U string) string {
	if A.isZero() {
		return sicfMulStr(B, U)
	}
	if B.isMinusOne() {
		return A.str() + "-" + U
	}
	return A.str() + "+" + sicfMulStr(B, U)
}

func sicfFn(kind int) string {
	if kind == sicfCos {
		return "cos"
	}
	return "sin"
}

// sicfFresnelScale spells s = sqrt(2/pi)*sqrt(B), the one fixed spelling used everywhere.
func sicfFresnelScale(B sicfCoef) string {
	if B.isOne() {
		return "sqrt(2/pi)"
	}
	return "(sqrt(2/pi)*sqrt(" + B.raw() + "))"
}

func sicfRatIsHalfInteger(p *big.Rat) bool {
	return new(big.Rat).Mul(p, big.NewRat(2, 1)).IsInt()
}

// sicfExponentOK bounds the rational exponents the plans accept: |q| <= sicfMaxExponent and a small
// denominator (integer and half-integer exponents go to Ci/Si/Fresnel, the rest to GammaInc).
func sicfExponentOK(q *big.Rat) bool {
	return sicfRatAbsAtMost(q, sicfMaxExponent) && q.Denom().IsInt64() && q.Denom().Int64() <= 12
}

func sicfRatAbsAtMost(p *big.Rat, bound int64) bool {
	abs := new(big.Rat).Abs(p)
	return abs.Cmp(big.NewRat(bound, 1)) <= 0
}

// ---------------------------------------------------------------------------------------------
// (L1)-(L4): INT u^p T(A + B u) du, p an integer or half-integer, B != 0.
// ---------------------------------------------------------------------------------------------

// sicfIntegrateU returns an antiderivative in u of u^p * T(A + B*u), where U is the text of u.
func sicfIntegrateU(kind int, A, B sicfCoef, p *big.Rat, U string) (sicfSum, bool) {
	if !sicfRatAbsAtMost(p, sicfMaxExponent) || !sicfNonzero(B) {
		return sicfSum{}, false
	}
	if !sicfRatIsHalfInteger(p) {
		return sicfIntegrateUGamma(kind, A, B, p, U)
	}
	var out sicfSum
	one := sicfInt(1)
	invB := sicfDiv(one, B)
	arg := sicfPhaseArg(A, B, U)
	minusOne := big.NewRat(-1, 1)
	minusHalf := big.NewRat(-1, 2)
	switch {
	case p.Sign() > 0:
		// INT u^p cos = u^p sin/B - (p/B) INT u^(p-1) sin ; INT u^p sin = -u^p cos/B + (p/B) INT u^(p-1) cos.
		sgn := sicfInt(1)
		if kind == sicfSin {
			sgn = sicfInt(-1)
		}
		partner := 1 - kind
		out.add(sicfMul(sgn, invB), sicfPowStr(U, p)+"*"+sicfFn(partner)+"("+arg+")")
		sub, ok := sicfIntegrateU(partner, A, B, new(big.Rat).Sub(p, big.NewRat(1, 1)), U)
		if !ok {
			return sicfSum{}, false
		}
		out.addSum(sicfNeg(sicfMul(sgn, sicfMul(sicfNum(p), invB))), sub)
		return out, true
	case p.Sign() == 0:
		if kind == sicfCos {
			out.add(invB, "sin("+arg+")")
		} else {
			out.add(sicfNeg(invB), "cos("+arg+")")
		}
		return out, true
	case p.Cmp(minusOne) == 0:
		cA, sA := sicfCosOf(A), sicfSinOf(A)
		ci := "Ci(" + sicfMulStr(B, U) + ")"
		si := "Si(" + sicfMulStr(B, U) + ")"
		if kind == sicfCos {
			out.add(cA, ci)
			out.add(sicfNeg(sA), si)
		} else {
			out.add(sA, ci)
			out.add(cA, si)
		}
		return out, true
	case p.Cmp(minusHalf) == 0:
		S := sicfFresnelScale(B)
		twoOverS := sicfAtom("(2/" + S + ")")
		cA, sA := sicfCosOf(A), sicfSinOf(A)
		fc := "FresnelC(" + S + "*sqrt(" + U + "))"
		fs := "FresnelS(" + S + "*sqrt(" + U + "))"
		if kind == sicfCos {
			out.add(sicfMul(cA, twoOverS), fc)
			out.add(sicfNeg(sicfMul(sA, twoOverS)), fs)
		} else {
			out.add(sicfMul(sA, twoOverS), fc)
			out.add(sicfMul(cA, twoOverS), fs)
		}
		return out, true
	default:
		// p < 0, p not in {-1, -1/2}: INT u^p cos = u^(p+1) cos/(p+1) + (B/(p+1)) INT u^(p+1) sin ;
		// INT u^p sin = u^(p+1) sin/(p+1) - (B/(p+1)) INT u^(p+1) cos.
		p1 := new(big.Rat).Add(p, big.NewRat(1, 1))
		invP1 := sicfNum(new(big.Rat).Inv(p1))
		out.add(invP1, sicfPowStr(U, p1)+"*"+sicfFn(kind)+"("+arg+")")
		partner := 1 - kind
		sub, ok := sicfIntegrateU(partner, A, B, p1, U)
		if !ok {
			return sicfSum{}, false
		}
		coef := sicfMul(B, invP1)
		if kind == sicfSin {
			coef = sicfNeg(coef)
		}
		out.addSum(coef, sub)
		return out, true
	}
}

// ---------------------------------------------------------------------------------------------
// (L7): INT u^p T(A + B u) du for a rational p that is neither an integer nor a half-integer: upper
// incomplete gamma functions.
// ---------------------------------------------------------------------------------------------

// sicfIntegrateUGamma uses cos(A+Bu) = (e^(i(A+Bu)) + e^(-i(A+Bu)))/2 and sin = (e^(i.) - e^(-i.))/(2i).
// With z = -i sigma B u (sigma = +1, -1) and D_z Gamma(s, z) = -z^(s-1) e^(-z) (NIST Handbook 8.8.13),
//
//	INT u^p e^(i sigma B u) du = (-i sigma/B) * u^p (-i sigma B u)^(-p) * Gamma(p+1, -i sigma B u).
//
// Check: the derivative of the right side is (-i sigma/B) u^p (-i sigma B u)^(-p) * (i sigma B) (-i sigma B u)^p
// e^(i sigma B u) = u^p e^(i sigma B u), because u^p (-i sigma B u)^(-p) is LOCALLY CONSTANT (its logarithmic
// derivative is p/u - p/u = 0; on each branch it is a constant root of unity times (-i sigma B)^(-p)). It is
// therefore kept exactly as written, never simplified to (-i sigma B)^(-p). Summing over sigma with the
// phase factor e^(i sigma A):
//
//	cos: (1/2) sum_sigma e^(i sigma A) (-i sigma/B) G_sigma,     sin: (1/(2i)) sum_sigma sigma e^(i sigma A) (-i sigma/B) G_sigma
//
// where G_sigma = u^p (-i sigma B u)^(-p) GammaInc(p+1, -i sigma B u) and GammaInc is the upper incomplete
// gamma function (the repo's GammaInc spelling, as in the power-sine-incomplete-gamma route). The sin
// coefficient collapses to -e^(i sigma A)/(2B).
func sicfIntegrateUGamma(kind int, A, B sicfCoef, p *big.Rat, U string) (sicfSum, bool) {
	if p.IsInt() || !p.Denom().IsInt64() || p.Denom().Int64() > 12 {
		return sicfSum{}, false
	}
	s1 := new(big.Rat).Add(p, big.NewRat(1, 1))
	negP := new(big.Rat).Neg(p)
	invB := sicfDiv(sicfInt(1), B)
	var out sicfSum
	for _, sigma := range []int64{1, -1} {
		sign := "-i"
		if sigma < 0 {
			sign = "i"
		}
		Z := "(" + sign + "*(" + sicfMulStr(B, U) + "))"
		atom := sicfRatPowStr(U, p) + "*" + Z + "^(" + negP.RatString() + ")*GammaInc(" + s1.RatString() + ", " + Z + ")"
		phase := sicfInt(1)
		if !A.isZero() {
			if sigma > 0 {
				phase = sicfAtom("exp(i*" + A.str() + ")")
			} else {
				phase = sicfAtom("exp(-i*" + A.str() + ")")
			}
		}
		var coef sicfCoef
		if kind == sicfCos {
			// (1/2) e^(i sigma A) (-i sigma / B)
			coef = sicfMul(sicfMul(sicfNum(big.NewRat(-sigma, 2)), sicfAtom("i")), sicfMul(phase, invB))
		} else {
			coef = sicfMul(sicfNum(big.NewRat(-1, 2)), sicfMul(phase, invB))
		}
		out.add(coef, atom)
	}
	return out, true
}

// ---------------------------------------------------------------------------------------------
// (L5): INT w^j T(A + C w^2) dw, j an even or odd integer, C != 0.
// ---------------------------------------------------------------------------------------------

// sicfIntegrateQuad returns an antiderivative in w of w^j * T(A + C*w^2); W is the text of w.
func sicfIntegrateQuad(kind int, A, C sicfCoef, j int, W string) (sicfSum, bool) {
	if j > 2*sicfMaxExponent || j < -2*sicfMaxExponent || !sicfNonzero(C) {
		return sicfSum{}, false
	}
	var out sicfSum
	theta := sicfPhaseArg(A, C, W+"^2")
	if j%2 != 0 {
		if j < 0 {
			return sicfSum{}, false
		}
		// w^(2i+1) dw = u^i du / 2 with u = w^2.
		sub, ok := sicfIntegrateU(kind, A, C, big.NewRat(int64(j-1)/2, 1), "("+W+"^2)")
		if !ok {
			return sicfSum{}, false
		}
		out.addSum(sicfNum(big.NewRat(1, 2)), sub)
		return out, true
	}
	partner := 1 - kind
	switch {
	case j == 0:
		S := sicfFresnelScale(C)
		oneOverS := sicfAtom("(1/" + S + ")")
		cA, sA := sicfCosOf(A), sicfSinOf(A)
		fc := "FresnelC(" + S + "*" + W + ")"
		fs := "FresnelS(" + S + "*" + W + ")"
		if kind == sicfCos {
			out.add(sicfMul(cA, oneOverS), fc)
			out.add(sicfNeg(sicfMul(sA, oneOverS)), fs)
		} else {
			out.add(sicfMul(sA, oneOverS), fc)
			out.add(sicfMul(cA, oneOverS), fs)
		}
		return out, true
	case j > 0:
		// INT w^(2i) cos = w^(2i-1) sin/(2C) - ((2i-1)/(2C)) INT w^(2i-2) sin ;
		// INT w^(2i) sin = -w^(2i-1) cos/(2C) + ((2i-1)/(2C)) INT w^(2i-2) cos.
		twoC := sicfMulRat(C, big.NewRat(2, 1))
		sgn := sicfInt(1)
		if kind == sicfSin {
			sgn = sicfInt(-1)
		}
		out.add(sicfDiv(sgn, twoC), sicfPowStr(W, big.NewRat(int64(j-1), 1))+"*"+sicfFn(partner)+"("+theta+")")
		sub, ok := sicfIntegrateQuad(partner, A, C, j-2, W)
		if !ok {
			return sicfSum{}, false
		}
		out.addSum(sicfNeg(sicfMul(sgn, sicfDiv(sicfInt(int64(j-1)), twoC))), sub)
		return out, true
	default:
		// j = -2i: INT cos/w^(2i) = -cos/((2i-1) w^(2i-1)) - (2C/(2i-1)) INT sin/w^(2i-2) ;
		// INT sin/w^(2i) = -sin/((2i-1) w^(2i-1)) + (2C/(2i-1)) INT cos/w^(2i-2).
		m := int64(-j - 1) // 2i - 1
		out.add(sicfNum(big.NewRat(-1, m)), sicfPowStr(W, big.NewRat(-m, 1))+"*"+sicfFn(kind)+"("+theta+")")
		sub, ok := sicfIntegrateQuad(partner, A, C, j+2, W)
		if !ok {
			return sicfSum{}, false
		}
		coef := sicfMulRat(sicfMulRat(C, big.NewRat(2, 1)), big.NewRat(1, m))
		if kind == sicfCos {
			coef = sicfNeg(coef)
		}
		out.addSum(coef, sub)
		return out, true
	}
}

// ---------------------------------------------------------------------------------------------
// (L6): exact linearisation of T(theta)^n.
// ---------------------------------------------------------------------------------------------

type sicfLinTerm struct {
	w    *big.Rat
	kind int // sicfCos, sicfSin, sicfConst
	j    int // multiple of theta
}

// sicfMaxTrigPower bounds the degree of the trig polynomial (and so the multiples j*theta).
const sicfMaxTrigPower = 12

func sicfBinomial(n, k int) *big.Int { return new(big.Int).Binomial(int64(n), int64(k)) }

// sicfLinearise writes T(theta)^n (1 <= n <= sicfMaxTrigPower) as an exact combination of cos(j theta),
// sin(j theta) and a constant:
//
//	cos^n = 2^(1-n) [ sum_{k=0}^{ceil(n/2)-1} C(n,k) cos((n-2k) theta) + (n even: C(n,n/2)/2) ]
//	sin^n, n odd  = 2^(1-n) sum_{k=0}^{(n-1)/2} (-1)^((n-1)/2-k) C(n,k) sin((n-2k) theta)
//	sin^n, n even = 2^(1-n) [ sum_{k=0}^{n/2-1} (-1)^(n/2-k) C(n,k) cos((n-2k) theta) + C(n,n/2)/2 ]
//
// (the binomial expansion of ((e^(i theta) +- e^(-i theta))/2)^n paired into conjugates; checked against
// direct evaluation for n = 1..12 in the tests).
func sicfLinearise(kind, n int) []sicfLinTerm {
	if n < 1 || n > sicfMaxTrigPower || (kind != sicfCos && kind != sicfSin) {
		return nil
	}
	scale := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), uint(n-1))) // 2^(1-n)
	weight := func(c *big.Int, sign int) *big.Rat {
		w := new(big.Rat).Mul(scale, new(big.Rat).SetInt(c))
		if sign < 0 {
			w.Neg(w)
		}
		return w
	}
	var out []sicfLinTerm
	if kind == sicfCos {
		for k := 0; k <= (n+1)/2-1; k++ {
			out = append(out, sicfLinTerm{weight(sicfBinomial(n, k), 1), sicfCos, n - 2*k})
		}
		if n%2 == 0 {
			w := weight(sicfBinomial(n, n/2), 1)
			out = append(out, sicfLinTerm{w.Quo(w, big.NewRat(2, 1)), sicfConst, 0})
		}
		return out
	}
	if n%2 == 1 {
		for k := 0; k <= (n-1)/2; k++ {
			sign := 1
			if ((n-1)/2-k)%2 == 1 {
				sign = -1
			}
			out = append(out, sicfLinTerm{weight(sicfBinomial(n, k), sign), sicfSin, n - 2*k})
		}
		return out
	}
	for k := 0; k <= n/2-1; k++ {
		sign := 1
		if (n/2-k)%2 == 1 {
			sign = -1
		}
		out = append(out, sicfLinTerm{weight(sicfBinomial(n, k), sign), sicfCos, n - 2*k})
	}
	w := weight(sicfBinomial(n, n/2), 1)
	out = append(out, sicfLinTerm{w.Quo(w, big.NewRat(2, 1)), sicfConst, 0})
	return out
}

// ---------------------------------------------------------------------------------------------
// Polynomials in the integration variable with sicfCoef coefficients.
// ---------------------------------------------------------------------------------------------

func sicfPolyTrim(p []sicfCoef) []sicfCoef {
	for len(p) > 1 && p[len(p)-1].isZero() {
		p = p[:len(p)-1]
	}
	return p
}

func sicfPolyAdd(a, b []sicfCoef, subtract bool) []sicfCoef {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]sicfCoef, n)
	for i := range out {
		x, y := sicfInt(0), sicfInt(0)
		if i < len(a) {
			x = a[i]
		}
		if i < len(b) {
			y = b[i]
		}
		if subtract {
			out[i] = sicfSub(x, y)
		} else {
			out[i] = sicfAdd(x, y)
		}
	}
	return sicfPolyTrim(out)
}

func sicfPolyMul(a, b []sicfCoef) []sicfCoef {
	out := make([]sicfCoef, len(a)+len(b)-1)
	for i := range out {
		out[i] = sicfInt(0)
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j] = sicfAdd(out[i+j], sicfMul(x, y))
		}
	}
	return sicfPolyTrim(out)
}

// sicfPoly reads expr as a polynomial in variable of degree <= maxDeg with coefficients free of the
// variable (numbers or opaque parameter expressions); false for anything else (a call or a quotient
// that depends on the variable, a symbolic or negative exponent, a degree overflow).
func sicfPoly(expr ast.Expr, variable string, maxDeg int) ([]sicfCoef, bool) {
	return sicfPolyLeaf(expr, variable, maxDeg, func(e ast.Expr) ([]sicfCoef, bool, bool) {
		if s, ok := e.(*ast.Symbol); ok && s.Name == variable {
			return []sicfCoef{sicfInt(0), sicfInt(1)}, true, true
		}
		return nil, false, false
	})
}

// sicfPolyLeaf is the polynomial reader with a pluggable generator: leaf is offered every x-dependent
// subexpression first and returns (poly, ok, handled); a handled leaf is the generator (the variable
// itself for sicfPoly, a cos/sin call for the trig-polynomial reader). Everything x-free is a
// coefficient.
func sicfPolyLeaf(expr ast.Expr, variable string, maxDeg int,
	leaf func(ast.Expr) ([]sicfCoef, bool, bool)) ([]sicfCoef, bool) {
	if expr == nil {
		return nil, false
	}
	if !exprDependsOnVariable(expr, variable) {
		return []sicfCoef{sicfConstOf(expr)}, true
	}
	if p, ok, handled := leaf(expr); handled {
		return p, ok
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		p, ok := sicfPolyLeaf(e.Expr, variable, maxDeg, leaf)
		if !ok {
			return nil, false
		}
		if e.Op == ast.UnaryMinus {
			out := make([]sicfCoef, len(p))
			for i, c := range p {
				out[i] = sicfNeg(c)
			}
			return out, true
		}
		if e.Op == ast.UnaryPlus {
			return p, true
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, ok1 := sicfPolyLeaf(e.Left, variable, maxDeg, leaf)
			r, ok2 := sicfPolyLeaf(e.Right, variable, maxDeg, leaf)
			if !ok1 || !ok2 {
				return nil, false
			}
			return sicfPolyAdd(l, r, e.Op == ast.BinarySub), true
		case ast.BinaryMul:
			l, ok1 := sicfPolyLeaf(e.Left, variable, maxDeg, leaf)
			r, ok2 := sicfPolyLeaf(e.Right, variable, maxDeg, leaf)
			if !ok1 || !ok2 {
				return nil, false
			}
			out := sicfPolyMul(l, r)
			if len(out)-1 > maxDeg {
				return nil, false
			}
			return out, true
		case ast.BinaryDiv:
			if exprDependsOnVariable(e.Right, variable) {
				return nil, false
			}
			l, ok := sicfPolyLeaf(e.Left, variable, maxDeg, leaf)
			if !ok {
				return nil, false
			}
			den := sicfConstOf(e.Right)
			if !sicfNonzero(den) {
				return nil, false
			}
			out := make([]sicfCoef, len(l))
			for i, c := range l {
				out[i] = sicfDiv(c, den)
			}
			return out, true
		case ast.BinaryPow:
			n, ok := evalNumericRationalConstant(e.Right)
			if !ok || !n.IsInt() || n.Sign() < 0 || !n.Num().IsInt64() || n.Num().Int64() > int64(maxDeg) {
				return nil, false
			}
			base, ok := sicfPolyLeaf(e.Left, variable, maxDeg, leaf)
			if !ok {
				return nil, false
			}
			out := []sicfCoef{sicfInt(1)}
			for i := int64(0); i < n.Num().Int64(); i++ {
				out = sicfPolyMul(out, base)
				if len(out)-1 > maxDeg {
					return nil, false
				}
			}
			return out, true
		}
	}
	return nil, false
}

// sicfPolySubst returns the coefficients of P(alpha*w + beta) in w.
func sicfPolySubst(p []sicfCoef, alpha, beta sicfCoef) []sicfCoef {
	out := []sicfCoef{sicfInt(0)}
	lin := []sicfCoef{beta, alpha}
	pow := []sicfCoef{sicfInt(1)}
	for i, c := range p {
		if i > 0 {
			pow = sicfPolyMul(pow, lin)
		}
		term := make([]sicfCoef, len(pow))
		for k, pc := range pow {
			term[k] = sicfMul(c, pc)
		}
		out = sicfPolyAdd(out, term, false)
	}
	return sicfPolyTrim(out)
}

// ---------------------------------------------------------------------------------------------
// Decomposition: integrand = K * cofactor * T(theta)^n.
// ---------------------------------------------------------------------------------------------

type sicfCofactor struct {
	base ast.Expr
	q    *big.Rat
}

type sicfDecomp struct {
	variable string
	K        sicfCoef
	kind     int
	theta    ast.Expr
	// tp[k] is the x-free coefficient of G^k, G = kind(theta): the trig part is the polynomial
	// sum_k tp[k] G^k (a plain T(theta)^n is tp = [0, ..., 0, 1]).
	tp  []sicfCoef
	cof []sicfCofactor
}

func sicfIsVariable(e ast.Expr, variable string) bool {
	s, ok := e.(*ast.Symbol)
	return ok && s != nil && s.Name == variable
}

// sicfFlattenPower reads a factor as base^q for a rational q (sqrt and cbrt calls included).
func sicfFlattenPower(f ast.Expr) (ast.Expr, *big.Rat) {
	if call, ok := isSqrtCall(f); ok {
		return call.Args[0], big.NewRat(1, 2)
	}
	if call, ok := f.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 &&
		strings.ToLower(call.Callee.Name) == "cbrt" {
		return call.Args[0], big.NewRat(1, 3)
	}
	if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
		if q, ok := evalNumericRationalConstant(bin.Right); ok {
			return bin.Left, q
		}
	}
	return f, big.NewRat(1, 1)
}

// sicfContainsTrigOfX reports whether e contains a cos or sin call whose argument depends on variable.
func sicfContainsTrigOfX(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "cos", "sin":
				if exprDependsOnVariable(n.Args[0], variable) {
					return true
				}
			}
		}
		for _, a := range n.Args {
			if sicfContainsTrigOfX(a, variable) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return sicfContainsTrigOfX(n.Expr, variable)
	case *ast.BinaryExpr:
		return sicfContainsTrigOfX(n.Left, variable) || sicfContainsTrigOfX(n.Right, variable)
	}
	return false
}

// sicfTrigState records the one generator G = kind(theta) a decomposition may use.
type sicfTrigState struct {
	set   bool
	kind  int
	theta ast.Expr
}

// leaf is the generator recogniser handed to sicfPolyLeaf: a cos or sin call with an x-dependent
// argument is G (every occurrence must be the same call), anything else is not a generator.
func (st *sicfTrigState) leaf(e ast.Expr) ([]sicfCoef, bool, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return nil, false, false
	}
	var kind int
	switch strings.ToLower(call.Callee.Name) {
	case "cos":
		kind = sicfCos
	case "sin":
		kind = sicfSin
	default:
		return nil, false, false
	}
	if !st.set {
		st.set, st.kind, st.theta = true, kind, call.Args[0]
	} else if kind != st.kind || formatExpr(call.Args[0]) != formatExpr(st.theta) {
		return nil, false, true // a second, different trig call: handled, and a failure
	}
	return []sicfCoef{sicfInt(0), sicfInt(1)}, true, true
}

// sicfDecompose reads one additive term as K * cofactor * P(G): K free of the variable, P a polynomial
// of degree <= sicfMaxTrigPower in G = cos(theta) or sin(theta) with x-free coefficients (every trig
// factor of the product, a sum such as a + a cos(theta) included), and the cofactor a product of powers.
func sicfDecompose(expr ast.Expr, variable string) (*sicfDecomp, bool) {
	nums, dens, sign := collectMulFactors(expr)
	d := &sicfDecomp{variable: variable, K: sicfInt(int64(sign)), tp: []sicfCoef{sicfInt(1)}}
	st := &sicfTrigState{}
	groups := map[string]int{}
	for side, factors := range [][]ast.Expr{nums, dens} {
		inverse := side == 1
		for _, f := range factors {
			if !exprDependsOnVariable(f, variable) {
				if inverse {
					c := sicfConstOf(f)
					if !sicfNonzero(c) {
						return nil, false
					}
					d.K = sicfDiv(d.K, c)
				} else {
					d.K = sicfMul(d.K, sicfConstOf(f))
				}
				continue
			}
			if sicfContainsTrigOfX(f, variable) {
				if inverse {
					return nil, false
				}
				p, ok := sicfPolyLeaf(f, variable, sicfMaxTrigPower, st.leaf)
				if !ok {
					return nil, false
				}
				d.tp = sicfPolyMul(d.tp, p)
				if len(d.tp)-1 > sicfMaxTrigPower {
					return nil, false
				}
				continue
			}
			base, q := sicfFlattenPower(f)
			if inverse {
				q = new(big.Rat).Neg(q)
			}
			key := formatExpr(base)
			if idx, seen := groups[key]; seen {
				d.cof[idx].q = new(big.Rat).Add(d.cof[idx].q, q)
			} else {
				groups[key] = len(d.cof)
				d.cof = append(d.cof, sicfCofactor{base: base, q: new(big.Rat).Set(q)})
			}
		}
	}
	d.tp = sicfPolyTrim(d.tp)
	if !st.set || len(d.tp) < 2 || !exprDependsOnVariable(st.theta, variable) {
		return nil, false
	}
	d.kind, d.theta = st.kind, st.theta
	kept := d.cof[:0]
	for _, c := range d.cof {
		if c.q.Sign() != 0 {
			kept = append(kept, c)
		}
	}
	d.cof = kept
	return d, true
}

// ---------------------------------------------------------------------------------------------
// Plans: how to integrate cofactor*T(j*theta) dx and the plain cofactor dx for one front end.
// ---------------------------------------------------------------------------------------------

type sicfPlan struct {
	name  string
	trig  func(kind, j int) (sicfSum, bool) // INT cofactor * T(j*theta) dx, without the factor K
	konst func() (sicfSum, bool)            // INT cofactor dx
}

func sicfInteger(n int) sicfCoef { return sicfInt(int64(n)) }

// sicfMonomialIntegral returns INT V^q dx for the plain power V^q (V atomic) as a sum:
// V^(q+1)/(q+1), or log(V) for q = -1.
func sicfMonomialIntegral(V string, q *big.Rat, scale sicfCoef) sicfSum {
	var out sicfSum
	if q.Cmp(big.NewRat(-1, 1)) == 0 {
		out.add(scale, "log("+V+")")
		return out
	}
	q1 := new(big.Rat).Add(q, big.NewRat(1, 1))
	out.add(sicfMulRat(scale, new(big.Rat).Inv(q1)), sicfRatPowStr(V, q1))
	return out
}

// sicfBasisPrefix marks the unevaluated basis integrals INT T(j q(x))/x dx of the quadratic front end
// (see sicfQuadNeg); they must cancel across the terms of a sum, or the route declines.
const sicfBasisPrefix = "@R:"

func sicfBasisAtom(kind, j int) string {
	return sicfBasisPrefix + sicfFn(kind) + ":" + strconv.Itoa(j)
}

// assembleSum integrates K * cofactor * P(G) dx for one additive term: the k = 0 coefficient against
// the plain cofactor, every k >= 1 power linearised exactly (L6).
func (p *sicfPlan) assembleSum(d *sicfDecomp) (sicfSum, bool) {
	var total sicfSum
	for k, c := range d.tp {
		if c.isZero() {
			continue
		}
		kc := sicfMul(d.K, c)
		if k == 0 {
			sub, ok := p.konst()
			if !ok {
				return sicfSum{}, false
			}
			total.addSum(kc, sub)
			continue
		}
		terms := sicfLinearise(d.kind, k)
		if terms == nil {
			return sicfSum{}, false
		}
		for _, t := range terms {
			var sub sicfSum
			var ok bool
			if t.kind == sicfConst {
				sub, ok = p.konst()
			} else {
				sub, ok = p.trig(t.kind, t.j)
			}
			if !ok {
				return sicfSum{}, false
			}
			total.addSum(sicfMulRat(kc, t.w), sub)
		}
	}
	return total, true
}

// sicfFinalize drops the basis integrals whose coefficients are EXACTLY zero (a literally zero
// coefficient, or an expression radicalStringIsZero proves zero) and declines if any survives: a
// surviving basis integral is not elementary and not Fresnel, so the integral is not handled.
// Of the other terms it drops those whose coefficient is proved zero, such as (-a*a + a^2)*Ci(a*x).
func sicfFinalize(total sicfSum) (string, bool, string) {
	var kept sicfSum
	for _, t := range total.terms {
		if strings.HasPrefix(t.atom, sicfBasisPrefix) {
			if t.coef.isZero() || (!t.coef.isNum() && radicalStringIsZero(t.coef.text())) {
				continue
			}
			return "", false, "basis integral " + strings.TrimPrefix(t.atom, sicfBasisPrefix) + " survives with coefficient " + t.coef.text()
		}
		if sicfCoefProvedZero(t.coef) {
			continue
		}
		kept.terms = append(kept.terms, t)
	}
	out := kept.render()
	if out == "0" {
		return "", false, "the sum is zero"
	}
	return out, true, ""
}

// sicfCoefProvedZero is constantProvedZero of the coefficient. A product of nonzero factors is not zero, so only a sum
// (parenthesised by sicfAdd) is read.
func sicfCoefProvedZero(c sicfCoef) bool {
	if c.isNum() {
		return c.isZero()
	}
	if !strings.ContainsAny(strings.Join(c.mul, ""), "+-") {
		return false
	}
	parsed, errs := parser.Parse(c.text())
	return len(errs) == 0 && constantProvedZero(parsed)
}

// ---- F-lin ----------------------------------------------------------------------------------

func sicfPlanLinear(d *sicfDecomp) (*sicfPlan, bool) {
	th, ok := sicfPoly(d.theta, d.variable, 1)
	if !ok || len(th) != 2 || !sicfNonzero(th[1]) {
		return nil, false
	}
	a, b := th[0], th[1]
	c0, dd := sicfInt(0), sicfInt(1)
	U := d.variable
	q := big.NewRat(0, 1)
	if len(d.cof) > 1 {
		return nil, false
	}
	if len(d.cof) == 1 {
		bp, ok := sicfPoly(d.cof[0].base, d.variable, 1)
		if !ok || len(bp) != 2 || !sicfNonzero(bp[1]) {
			return nil, false
		}
		c0, dd = bp[0], bp[1]
		q = d.cof[0].q
		if !sicfIsVariable(d.cof[0].base, d.variable) {
			U = "(" + formatExpr(d.cof[0].base) + ")"
		}
	}
	if !sicfExponentOK(q) {
		return nil, false
	}
	A := sicfSub(a, sicfDiv(sicfMul(b, c0), dd))
	B := sicfDiv(b, dd)
	invD := sicfDiv(sicfInt(1), dd)
	return &sicfPlan{
		name: "F-lin",
		trig: func(kind, j int) (sicfSum, bool) {
			jc := sicfInteger(j)
			sub, ok := sicfIntegrateU(kind, sicfMul(jc, A), sicfMul(jc, B), q, U)
			if !ok {
				return sicfSum{}, false
			}
			var out sicfSum
			out.addSum(invD, sub)
			return out, true
		},
		konst: func() (sicfSum, bool) {
			return sicfMonomialIntegral(U, q, invD), true
		},
	}, true
}

// ---- F-pow, F-root, F-sqrtlin: theta = a + b * (one x-dependent power) ----------------------

type sicfThetaParts struct {
	a, b sicfCoef
	base ast.Expr
	q    *big.Rat
}

type sicfSignedExpr struct {
	e    ast.Expr
	sign int
}

func sicfSumTerms(e ast.Expr, sign int, out *[]sicfSignedExpr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			sicfSumTerms(n.Left, sign, out)
			sicfSumTerms(n.Right, sign, out)
			return
		case ast.BinarySub:
			sicfSumTerms(n.Left, sign, out)
			sicfSumTerms(n.Right, -sign, out)
			return
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			sicfSumTerms(n.Expr, -sign, out)
			return
		}
		if n.Op == ast.UnaryPlus {
			sicfSumTerms(n.Expr, sign, out)
			return
		}
	}
	*out = append(*out, sicfSignedExpr{e, sign})
}

// sicfSplitTheta reads theta as a + b * base^q with exactly one x-dependent factor.
func sicfSplitTheta(theta ast.Expr, variable string) (sicfThetaParts, bool) {
	var leaves []sicfSignedExpr
	sicfSumTerms(theta, 1, &leaves)
	parts := sicfThetaParts{a: sicfInt(0)}
	dependent := 0
	for _, leaf := range leaves {
		if !exprDependsOnVariable(leaf.e, variable) {
			c := sicfConstOf(leaf.e)
			if leaf.sign < 0 {
				parts.a = sicfSub(parts.a, c)
			} else {
				parts.a = sicfAdd(parts.a, c)
			}
			continue
		}
		dependent++
		if dependent > 1 {
			return sicfThetaParts{}, false
		}
		nums, dens, sgn := collectMulFactors(leaf.e)
		parts.b = sicfInt(int64(sgn * leaf.sign))
		deps := 0
		for side, factors := range [][]ast.Expr{nums, dens} {
			for _, f := range factors {
				if !exprDependsOnVariable(f, variable) {
					c := sicfConstOf(f)
					if side == 1 {
						if !sicfNonzero(c) {
							return sicfThetaParts{}, false
						}
						parts.b = sicfDiv(parts.b, c)
					} else {
						parts.b = sicfMul(parts.b, c)
					}
					continue
				}
				deps++
				base, q := sicfFlattenPower(f)
				if side == 1 {
					q = new(big.Rat).Neg(q)
				}
				parts.base, parts.q = base, new(big.Rat).Set(q)
			}
		}
		if deps != 1 {
			return sicfThetaParts{}, false
		}
	}
	if dependent != 1 || !sicfNonzero(parts.b) {
		return sicfThetaParts{}, false
	}
	return parts, true
}

func sicfPlanMonomialTheta(d *sicfDecomp) (*sicfPlan, bool) {
	parts, ok := sicfSplitTheta(d.theta, d.variable)
	if !ok {
		return nil, false
	}
	a, b := parts.a, parts.b
	if len(d.cof) > 1 {
		return nil, false
	}
	x := d.variable
	if sicfIsVariable(parts.base, x) {
		cofQ := big.NewRat(0, 1)
		if len(d.cof) == 1 {
			if !sicfIsVariable(d.cof[0].base, x) {
				return nil, false
			}
			cofQ = d.cof[0].q
		}
		switch {
		case parts.q.IsInt() && (parts.q.Cmp(big.NewRat(2, 1)) >= 0 || parts.q.Sign() < 0):
			return sicfPlanPow(a, b, int(parts.q.Num().Int64()), cofQ, x)
		case parts.q.Cmp(big.NewRat(1, 2)) == 0:
			return sicfPlanRoot(a, b, 2, cofQ, x)
		case parts.q.Cmp(big.NewRat(1, 3)) == 0:
			return sicfPlanRoot(a, b, 3, cofQ, x)
		}
		return nil, false
	}
	// theta = a + b sqrt(R) or a + b R^(1/3) with R affine in x and a pure 1/x or 1/x^2 cofactor.
	isSqrt := parts.q.Cmp(big.NewRat(1, 2)) == 0
	isCbrt := parts.q.Cmp(big.NewRat(1, 3)) == 0
	if (!isSqrt && !isCbrt) || len(d.cof) != 1 || !sicfIsVariable(d.cof[0].base, x) {
		return nil, false
	}
	rp, ok := sicfPoly(parts.base, x, 1)
	if !ok || len(rp) != 2 || !sicfNonzero(rp[1]) {
		return nil, false
	}
	if isCbrt {
		return sicfPlanCbrtLinear(a, b, rp[0], rp[1], parts.base, d.cof[0].q, x)
	}
	return sicfPlanSqrtLinear(a, b, rp[0], rp[1], parts.base, d.cof[0].q, x)
}

func sicfPlanPow(a, b sicfCoef, n int, mRat *big.Rat, x string) (*sicfPlan, bool) {
	if n == 0 || n > 2*sicfMaxExponent || n < -2*sicfMaxExponent || !sicfRatAbsAtMost(mRat, 2*sicfMaxExponent) ||
		!mRat.Denom().IsInt64() || mRat.Denom().Int64() > 12 {
		return nil, false
	}
	konst := func() (sicfSum, bool) { return sicfMonomialIntegral(x, mRat, sicfInt(1)), true }
	var U string
	if n > 0 {
		U = "(" + x + "^" + strconv.Itoa(n) + ")"
	} else {
		U = "(" + x + "^(" + strconv.Itoa(n) + "))"
	}
	invN := sicfNum(big.NewRat(1, int64(n)))
	if !mRat.IsInt() || ((mRat.Num().Int64()+1)%int64(n) != 0 && n != 2 && n != -2) {
		// u = x^n with a non-integer image exponent (also possible for
		// integer m, e.g. m=4,n=3): with q = (m+1)/n - 1 the image is
		// (1/n) u^q du up to the factor kappa = x^(nq) (x^n)^(-q), which is LOCALLY CONSTANT
		// (D log kappa = nq/x - q n x^(n-1)/x^n = 0) but not 1 on every branch of the principal powers,
		// so it stays in the answer exactly as written (never simplified to 1).
		q := new(big.Rat).Quo(new(big.Rat).Add(mRat, big.NewRat(1, 1)), big.NewRat(int64(n), 1))
		q.Sub(q, big.NewRat(1, 1))
		if !sicfExponentOK(q) {
			return nil, false
		}
		nq := new(big.Rat).Mul(q, big.NewRat(int64(n), 1))
		kappa := sicfAtom("(" + x + "^(" + nq.RatString() + ")*" + U + "^(" + new(big.Rat).Neg(q).RatString() + "))")
		scale := sicfMul(invN, kappa)
		return &sicfPlan{
			name: "F-pow(u=x^n,kappa)",
			trig: func(kind, j int) (sicfSum, bool) {
				jc := sicfInteger(j)
				sub, ok := sicfIntegrateU(kind, sicfMul(jc, a), sicfMul(jc, b), q, U)
				if !ok {
					return sicfSum{}, false
				}
				var out sicfSum
				out.addSum(scale, sub)
				return out, true
			},
			konst: konst,
		}, true
	}
	m := int(mRat.Num().Int64())
	if (m+1)%n == 0 {
		// u = x^n exact: x^m dx = (1/n) u^((m+1)/n - 1) du.
		r := (m + 1) / n
		return &sicfPlan{
			name: "F-pow(u=x^n)",
			trig: func(kind, j int) (sicfSum, bool) {
				jc := sicfInteger(j)
				sub, ok := sicfIntegrateU(kind, sicfMul(jc, a), sicfMul(jc, b), big.NewRat(int64(r-1), 1), U)
				if !ok {
					return sicfSum{}, false
				}
				var out sicfSum
				out.addSum(invN, sub)
				return out, true
			},
			konst: konst,
		}, true
	}
	if n == 2 && m%2 == 0 {
		return &sicfPlan{
			name: "F-pow(n=2)",
			trig: func(kind, j int) (sicfSum, bool) {
				jc := sicfInteger(j)
				return sicfIntegrateQuad(kind, sicfMul(jc, a), sicfMul(jc, b), m, x)
			},
			konst: konst,
		}, true
	}
	if n == -2 && m%2 == 0 {
		// w = 1/x: x^m dx = -w^(-m-2) dw.
		return &sicfPlan{
			name: "F-pow(n=-2)",
			trig: func(kind, j int) (sicfSum, bool) {
				jc := sicfInteger(j)
				sub, ok := sicfIntegrateQuad(kind, sicfMul(jc, a), sicfMul(jc, b), -m-2, "(1/"+x+")")
				if !ok {
					return sicfSum{}, false
				}
				var out sicfSum
				out.addSum(sicfInt(-1), sub)
				return out, true
			},
			konst: konst,
		}, true
	}
	return nil, false
}

func sicfPlanRoot(a, b sicfCoef, k int, q *big.Rat, x string) (*sicfPlan, bool) {
	// u = x^(1/k), x = u^k, dx = k u^(k-1) du, x^q = u^(kq).
	kq := new(big.Rat).Mul(q, big.NewRat(int64(k), 1))
	p := new(big.Rat).Add(kq, big.NewRat(int64(k-1), 1))
	if !sicfExponentOK(p) {
		return nil, false
	}
	U := "sqrt(" + x + ")"
	if k == 3 {
		U = "(" + x + "^(1/3))"
	}
	return &sicfPlan{
		name: "F-root",
		trig: func(kind, j int) (sicfSum, bool) {
			jc := sicfInteger(j)
			sub, ok := sicfIntegrateU(kind, sicfMul(jc, a), sicfMul(jc, b), p, U)
			if !ok {
				return sicfSum{}, false
			}
			var out sicfSum
			out.addSum(sicfInteger(k), sub)
			return out, true
		},
		konst: func() (sicfSum, bool) { return sicfMonomialIntegral(x, q, sicfInt(1)), true },
	}, true
}

// sicfSqrtOf returns sqrt(c) as an exact rational when c is a rational square, else opaque text.
func sicfSqrtOf(c sicfCoef) sicfCoef {
	if c.isNum() && c.r.Sign() >= 0 {
		n, d := c.r.Num(), c.r.Denom()
		sn, sd := new(big.Int).Sqrt(n), new(big.Int).Sqrt(d)
		if new(big.Int).Mul(sn, sn).Cmp(n) == 0 && new(big.Int).Mul(sd, sd).Cmp(d) == 0 {
			return sicfNum(new(big.Rat).SetFrac(sn, sd))
		}
	}
	return sicfAtom("sqrt(" + c.raw() + ")")
}

// sicfPlanCbrtLinear is F-cbrtlin: theta = a + b R^(1/3), R = c0 + d x, cofactor 1/x or 1/x^2. With
// u = R^(1/3) (principal), u^3 = R EXACTLY, x = (u^3 - c0)/d and dx = (3u^2/d) du. For c0 != 0 let r_k
// (k = 0, 1, 2) be the three cube roots of c0, r_0 = c0^(1/3), r_1 = r_0 w, r_2 = r_0 w^2,
// w = (-1 + i sqrt 3)/2. Then the exact partial fractions
//
//	dx/x     = 3u^2/(u^3 - c0) du = sum_k du/(u - r_k)                        (d/du (u^3 - c0) = 3u^2)
//	dx/x^2   = 3d u^2/(u^3 - c0)^2 du = (d/3) sum_k r_k^(-2) du/(u - r_k)^2
//
// (u^2/(u^3-c0)^2 = -(1/3) D[1/(u^3-c0)] and 1/(u^3-c0) = sum_k 1/(3 r_k^2 (u - r_k)), so no simple-pole
// terms survive in the second) reduce to (L1)/(L2) after the shift v = u - r_k:
// cos(a+bu)/(u-r) = cos((a+b r) + b(u-r))/(u-r). (L1), (L2) are identities of analytic functions, so a
// complex shift r is fine. For c0 = 0: x = u^3/d, dx/x = 3 du/u and dx/x^2 = 3d du/u^4.
func sicfPlanCbrtLinear(a, b, c0, dd sicfCoef, radicand ast.Expr, q *big.Rat, x string) (*sicfPlan, bool) {
	isM1 := q.Cmp(big.NewRat(-1, 1)) == 0
	isM2 := q.Cmp(big.NewRat(-2, 1)) == 0
	if !isM1 && !isM2 {
		return nil, false
	}
	U := "((" + formatExpr(radicand) + ")^(1/3))"
	konst := func() (sicfSum, bool) { return sicfMonomialIntegral(x, q, sicfInt(1)), true }
	if !sicfNonzero(c0) {
		return &sicfPlan{
			name: "F-cbrtlin(c0=0)",
			trig: func(kind, j int) (sicfSum, bool) {
				jc := sicfInteger(j)
				p, scale := big.NewRat(-1, 1), sicfInt(3)
				if isM2 {
					p, scale = big.NewRat(-4, 1), sicfMul(sicfInt(3), dd)
				}
				sub, ok := sicfIntegrateU(kind, sicfMul(jc, a), sicfMul(jc, b), p, U)
				if !ok {
					return sicfSum{}, false
				}
				var out sicfSum
				out.addSum(scale, sub)
				return out, true
			},
			konst: konst,
		}, true
	}
	// any cube root of c0 serves as r_0: the set {r_0, r_0 w, r_0 w^2} is all of them
	r0 := sicfCubeRootOf(c0)
	omega := sicfAtom("((-1+i*sqrt(3))/2)")
	omega2 := sicfAtom("((-1-i*sqrt(3))/2)")
	roots := []sicfCoef{r0, sicfMul(r0, omega), sicfMul(r0, omega2)}
	shifted := func(rho sicfCoef) string { return "(" + U + "-" + rho.str() + ")" }
	return &sicfPlan{
		name: "F-cbrtlin",
		trig: func(kind, j int) (sicfSum, bool) {
			jc := sicfInteger(j)
			ja, jb := sicfMul(jc, a), sicfMul(jc, b)
			pm := big.NewRat(-1, 1)
			if isM2 {
				pm = big.NewRat(-2, 1)
			}
			var out sicfSum
			for _, r := range roots {
				sub, ok := sicfIntegrateU(kind, sicfAdd(ja, sicfMul(jb, r)), jb, pm, shifted(r))
				if !ok {
					return sicfSum{}, false
				}
				scale := sicfInt(1)
				if isM2 {
					scale = sicfDiv(dd, sicfMulRat(sicfMul(r, r), big.NewRat(3, 1)))
				}
				out.addSum(scale, sub)
			}
			return out, true
		},
		konst: konst,
	}, true
}

// sicfCubeRootOf returns a cube root of c: exact when c is a rational cube (the real root, negative
// for a negative cube), else the opaque principal root c^(1/3).
func sicfCubeRootOf(c sicfCoef) sicfCoef {
	if c.isNum() {
		cube := func(v *big.Int) *big.Int { // integer cube root of |v|, or nil
			n := new(big.Int).Abs(v)
			lo, hi := big.NewInt(0), new(big.Int).Add(n, big.NewInt(1))
			for new(big.Int).Sub(hi, lo).Cmp(big.NewInt(1)) > 0 {
				mid := new(big.Int).Rsh(new(big.Int).Add(lo, hi), 1)
				if new(big.Int).Exp(mid, big.NewInt(3), nil).Cmp(n) <= 0 {
					lo = mid
				} else {
					hi = mid
				}
			}
			if new(big.Int).Exp(lo, big.NewInt(3), nil).Cmp(n) == 0 {
				return lo
			}
			return nil
		}
		if num, den := cube(c.r.Num()), cube(c.r.Denom()); num != nil && den != nil {
			root := new(big.Rat).SetFrac(num, den)
			if c.r.Sign() < 0 {
				root.Neg(root)
			}
			return sicfNum(root)
		}
	}
	return sicfAtom("((" + c.raw() + ")^(1/3))")
}

func sicfPlanSqrtLinear(a, b, c0, dd sicfCoef, radicand ast.Expr, q *big.Rat, x string) (*sicfPlan, bool) {
	isM1 := q.Cmp(big.NewRat(-1, 1)) == 0
	isM2 := q.Cmp(big.NewRat(-2, 1)) == 0
	if !isM1 && !isM2 {
		return nil, false
	}
	U := "sqrt(" + formatExpr(radicand) + ")"
	konst := func() (sicfSum, bool) { return sicfMonomialIntegral(x, q, sicfInt(1)), true }
	if !sicfNonzero(c0) {
		// x = u^2/d: INT dx/x T = 2 INT T/u du, INT dx/x^2 T = 2d INT T/u^3 du.
		return &sicfPlan{
			name: "F-sqrtlin(c0=0)",
			trig: func(kind, j int) (sicfSum, bool) {
				jc := sicfInteger(j)
				p, scale := big.NewRat(-1, 1), sicfInt(2)
				if isM2 {
					p, scale = big.NewRat(-3, 1), sicfMul(sicfInt(2), dd)
				}
				sub, ok := sicfIntegrateU(kind, sicfMul(jc, a), sicfMul(jc, b), p, U)
				if !ok {
					return sicfSum{}, false
				}
				var out sicfSum
				out.addSum(scale, sub)
				return out, true
			},
			konst: konst,
		}, true
	}
	r := sicfSqrtOf(c0)
	shifted := func(rho sicfCoef) string {
		// the text of u - rho
		if rho.isNum() && rho.r.Sign() < 0 {
			return "(" + U + "+" + sicfNeg(rho).str() + ")"
		}
		return "(" + U + "-" + rho.str() + ")"
	}
	return &sicfPlan{
		name: "F-sqrtlin",
		trig: func(kind, j int) (sicfSum, bool) {
			jc := sicfInteger(j)
			ja, jb := sicfMul(jc, a), sicfMul(jc, b)
			var out sicfSum
			pm := big.NewRat(-1, 1)
			if isM2 {
				pm = big.NewRat(-2, 1)
			}
			plus, ok1 := sicfIntegrateU(kind, sicfAdd(ja, sicfMul(jb, r)), jb, pm, shifted(r))
			minus, ok2 := sicfIntegrateU(kind, sicfSub(ja, sicfMul(jb, r)), jb, pm, shifted(sicfNeg(r)))
			if !ok1 || !ok2 {
				return sicfSum{}, false
			}
			if isM1 {
				// 2u/(u^2-c0) = 1/(u-r) + 1/(u+r)
				out.addSum(sicfInt(1), plus)
				out.addSum(sicfInt(1), minus)
			} else {
				// 2d u/(u^2-c0)^2 = (d/(2r)) (1/(u-r)^2 - 1/(u+r)^2)
				scale := sicfDiv(dd, sicfMulRat(r, big.NewRat(2, 1)))
				out.addSum(scale, plus)
				out.addSum(sicfNeg(scale), minus)
			}
			return out, true
		},
		konst: konst,
	}, true
}

// ---- F-quad ---------------------------------------------------------------------------------

func sicfPlanQuadratic(d *sicfDecomp) (*sicfPlan, bool) {
	x := d.variable
	var (
		A0, C   sicfCoef // theta = A0 + C w^2
		alpha   = sicfInt(1)
		beta    sicfCoef // x = alpha w + beta
		dxScale = sicfInt(1)
		W       string
		general bool // theta = a + b x + c x^2 itself (not the perfect-square form)
		qa      sicfCoef
		qb      sicfCoef
		qc      sicfCoef
	)
	if bin, ok := d.theta.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
		if two, ok := evalNumericRationalConstant(bin.Right); ok && two.Cmp(big.NewRat(2, 1)) == 0 {
			lin, ok := sicfPoly(bin.Left, x, 1)
			if !ok || len(lin) != 2 || !sicfNonzero(lin[1]) {
				return nil, false
			}
			// w = a + b x, theta = w^2, x = (w - a)/b, dx = dw/b.
			A0, C = sicfInt(0), sicfInt(1)
			alpha = sicfDiv(sicfInt(1), lin[1])
			beta = sicfNeg(sicfDiv(lin[0], lin[1]))
			dxScale = alpha
			W = "(" + formatExpr(bin.Left) + ")"
		}
	}
	if W == "" {
		th, ok := sicfPoly(d.theta, x, 2)
		if !ok || len(th) != 3 || !sicfNonzero(th[2]) {
			return nil, false
		}
		qa, qb, qc = th[0], th[1], th[2]
		general = true
		// w = x + b/(2c), theta = (a - b^2/(4c)) + c w^2
		h := sicfDiv(qb, sicfMulRat(qc, big.NewRat(2, 1)))
		A0 = sicfSub(qa, sicfDiv(sicfMul(qb, qb), sicfMulRat(qc, big.NewRat(4, 1))))
		C = qc
		beta = sicfNeg(h)
		if h.isZero() {
			W = x
		} else {
			W = "(" + x + "+" + h.str() + ")"
		}
	}

	// A single cofactor x^(-m), m >= 1: stay in the ORIGINAL x (no shift) and reduce INT T(q)/x^m dx by
	// parts down to the basis integrals INT T(j q)/x dx, which sicfFinalize requires to cancel.
	if general && len(d.cof) == 1 && sicfIsVariable(d.cof[0].base, x) && d.cof[0].q.IsInt() && d.cof[0].q.Sign() < 0 {
		m := int(-d.cof[0].q.Num().Int64())
		if m > 8 {
			return nil, false
		}
		qExp := d.cof[0].q
		return &sicfPlan{
			name: "F-quad(x^-m,basis)",
			trig: func(kind, j int) (sicfSum, bool) {
				return sicfQuadNeg(kind, j, qa, qb, qc, m, x, A0, C, W)
			},
			konst: func() (sicfSum, bool) { return sicfMonomialIntegral(x, qExp, sicfInt(1)), true },
		}, true
	}

	// otherwise the cofactor must be a polynomial in x; sicfIntegrateQuad reduces every monomial by parts
	P := []sicfCoef{sicfInt(1)}
	for _, c := range d.cof {
		if !c.q.IsInt() || c.q.Sign() < 0 || !c.q.Num().IsInt64() || c.q.Num().Int64() > sicfQuadMaxCofactorDegree {
			return nil, false
		}
		bp, ok := sicfPoly(c.base, x, sicfQuadMaxCofactorDegree)
		if !ok {
			return nil, false
		}
		for i := int64(0); i < c.q.Num().Int64(); i++ {
			P = sicfPolyMul(P, bp)
			if len(P)-1 > sicfQuadMaxCofactorDegree {
				return nil, false
			}
		}
	}
	P = sicfPolyTrim(P)
	Q := sicfPolySubst(P, alpha, beta)
	return &sicfPlan{
		name: "F-quad",
		trig: func(kind, j int) (sicfSum, bool) {
			jc := sicfInteger(j)
			var out sicfSum
			for i, qc := range Q {
				if qc.isZero() {
					continue
				}
				sub, ok := sicfIntegrateQuad(kind, sicfMul(jc, A0), sicfMul(jc, C), i, W)
				if !ok {
					return sicfSum{}, false
				}
				out.addSum(sicfMul(dxScale, qc), sub)
			}
			return out, true
		},
		konst: func() (sicfSum, bool) {
			var out sicfSum
			for i, pc := range P {
				if pc.isZero() {
					continue
				}
				out.addSum(pc, sicfMonomialIntegral(x, big.NewRat(int64(i), 1), sicfInt(1)))
			}
			return out, true
		},
	}, true
}

// sicfQuadMaxCofactorDegree bounds the polynomial cofactor of T(q(x)). It is a guard on the size of the answer, not a
// limit of the reduction: (1-u^2)^3*sin(1-u^2), the image of x^3*sin(x)/sqrt(1-x), has degree 6 (RUBI 7.3.4).
const sicfQuadMaxCofactorDegree = 16

// sicfQuadPhaseText spells ja + jb*x + jc*x^2 for the original-x reductions.
func sicfQuadPhaseText(ja, jb, jc sicfCoef, x string) string {
	var parts []string
	if !ja.isZero() {
		parts = append(parts, ja.str())
	}
	if !jb.isZero() {
		parts = append(parts, sicfMulStr(jb, x))
	}
	if !jc.isZero() {
		parts = append(parts, jc.str()+"*"+x+"^2")
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, "+")
}

// sicfQuadNeg returns an antiderivative in the original x of T(j q(x))/x^m, q = a + b x + c x^2, m >= 0,
// by integration by parts with (j q)' = j b + 2 j c x:
//
//	INT cos(jq)/x^m dx = -cos(jq)/((m-1) x^(m-1)) - (1/(m-1)) [ jb INT sin(jq)/x^(m-1) dx + 2jc INT sin(jq)/x^(m-2) dx ]
//	INT sin(jq)/x^m dx = -sin(jq)/((m-1) x^(m-1)) + (1/(m-1)) [ jb INT cos(jq)/x^(m-1) dx + 2jc INT cos(jq)/x^(m-2) dx ]
//
// down to m = 1, the basis integral INT T(jq)/x dx (neither elementary nor Fresnel: RUBI leaves it
// Unintegrable), carried as an unevaluated atom, and m = 0, the Fresnel integral INT T(jq) dx = INT T(jA0 + jC w^2) dw
// with w = x + b/(2c) (L5, j = 0).
func sicfQuadNeg(kind, j int, a, b, c sicfCoef, m int, x string, A0, C sicfCoef, W string) (sicfSum, bool) {
	jc := sicfInteger(j)
	switch {
	case m < 0:
		return sicfSum{}, false
	case m == 0:
		return sicfIntegrateQuad(kind, sicfMul(jc, A0), sicfMul(jc, C), 0, W)
	case m == 1:
		var out sicfSum
		out.add(sicfInt(1), sicfBasisAtom(kind, j))
		return out, true
	}
	ja, jb, jcq := sicfMul(jc, a), sicfMul(jc, b), sicfMul(jc, c)
	phase := sicfQuadPhaseText(ja, jb, jcq, x)
	invM1 := sicfNum(big.NewRat(1, int64(m-1)))
	var out sicfSum
	out.add(sicfNeg(invM1), sicfPowStr(x, big.NewRat(int64(1-m), 1))+"*"+sicfFn(kind)+"("+phase+")")
	partner := 1 - kind
	s1, ok1 := sicfQuadNeg(partner, j, a, b, c, m-1, x, A0, C, W)
	s2, ok2 := sicfQuadNeg(partner, j, a, b, c, m-2, x, A0, C, W)
	if !ok1 || !ok2 {
		return sicfSum{}, false
	}
	scale := invM1 // sin: +1/(m-1)
	if kind == sicfCos {
		scale = sicfNeg(invM1)
	}
	out.addSum(sicfMul(scale, jb), s1)
	out.addSum(sicfMul(scale, sicfMulRat(jcq, big.NewRat(2, 1))), s2)
	return out, true
}

// ---------------------------------------------------------------------------------------------
// The route.
// ---------------------------------------------------------------------------------------------

// tryIntegrateTrigSiCiFresnel integrates an additive integrand sum_j K_j * cofactor_j * P_j(G_j), every
// term in the family of the file comment with the SAME argument theta (G_j = cos(theta) or sin(theta),
// P_j a polynomial of degree <= 12 with x-free coefficients), in terms of Ci, Si, FresnelC, FresnelS and
// GammaInc. Each term is reduced by the identities (L1)-(L7); the unevaluated basis integrals that the
// quadratic front end can leave (INT T(q(x))/x dx) are summed over all terms and must cancel EXACTLY,
// or the route declines. The returned answer is exact by construction and, before it is returned,
// certified by complex AD; *exactProof is set only on that success (every step is one of the exact
// identities and there is no inner integration to certify).
func tryIntegrateTrigSiCiFresnel(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || variable == "" {
		return "", false
	}
	var leaves []sicfSignedExpr
	sicfSumTerms(expr, 1, &leaves)
	if len(leaves) == 0 || len(leaves) > 8 {
		return "", false
	}
	decs := make([]*sicfDecomp, 0, len(leaves))
	var theta ast.Expr
	for _, leaf := range leaves {
		if !sicfContainsTrigOfX(leaf.e, variable) {
			// Polynomial/monomial summands use the same plan's plain
			// cofactor integral, after a trig sibling supplies the phase.
			decs = append(decs, nil)
			continue
		}
		d, ok := sicfDecompose(leaf.e, variable)
		if !ok {
			return "", false
		}
		if leaf.sign < 0 {
			d.K = sicfNeg(d.K)
		}
		if theta != nil && formatExpr(d.theta) != formatExpr(theta) {
			return "", false
		}
		theta = d.theta
		decs = append(decs, d)
	}
	if theta == nil {
		return "", false
	}
	for i, d := range decs {
		if d != nil {
			continue
		}
		// Reuse the cofactor parser with a temporary generator, then select
		// its degree-zero coefficient. This is exactly the original plain
		// summand; no trig function is inserted into the emitted answer.
		plain, ok := sicfDecompose(ast.NewMul(cloneExprAST(leaves[i].e), ast.NewCall("sin", cloneExprAST(theta))), variable)
		if !ok {
			return "", false
		}
		plain.tp = []sicfCoef{sicfInt(1)}
		if leaves[i].sign < 0 {
			plain.K = sicfNeg(plain.K)
		}
		decs[i] = plain
	}
	integrand := formatExpr(expr)
	builders := []func(*sicfDecomp) (*sicfPlan, bool){sicfPlanLinear, sicfPlanMonomialTheta, sicfPlanQuadratic, sicfPlanAffinePower}
	for _, build := range builders {
		var total sicfSum
		name := ""
		built := true
		for _, d := range decs {
			plan, ok := build(d)
			if !ok {
				built = false
				break
			}
			name = plan.name
			sub, ok := plan.assembleSum(d)
			if !ok {
				built = false
				break
			}
			total.addSum(sicfInt(1), sub)
		}
		if !built {
			continue
		}
		answer, ok, why := sicfFinalize(total)
		if !ok {
			reportInnerEvidenceDecline("trig-sici-fresnel", "plan "+name+": "+why, integrand)
			continue
		}
		ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, variable)
		if !ver.Certifies() {
			reportInnerEvidenceDecline("trig-sici-fresnel",
				fmt.Sprintf("plan %s: complex-AD verification did not certify (%s)", name, describeVerificationState(ver)),
				integrand)
			continue
		}
		if exactProof != nil {
			*exactProof = true
		}
		return answer, true
	}
	return "", false
}
