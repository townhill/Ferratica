package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
)

// Linear ordinary differential equations with constant coefficients, of any order:
//
//	a_n*y^(n) + ... + a_1*y' + a_0*y = f(t),    P(r) = a_n*r^n + ... + a_1*r + a_0.
//
// Sources.
//
// E. A. Coddington, N. Levinson, Theory of Ordinary Differential Equations (McGraw-Hill 1955),
// Ch. 3 Sec. 6:
//
//   - Theorem 6.1 (p.83): n solutions are linearly independent iff their Wronskian is nonzero,
//     and every solution is a combination of n independent ones.
//   - Theorem 6.5 (p.89): if the distinct (complex) roots l_i of P have multiplicities m_i, the n
//     functions t^k*e^{l_i*t}, k < m_i, are a fundamental set.
//   - Theorem 6.4 (pp.87-88): variation of constants for order n, formula (6.15),
//     y_p(t) = sum_k phi_k(t) * int W_k(s)/W(s) * b(s) ds.
//
// E. Kreyszig, Advanced Engineering Mathematics, 10th ed. (Wiley 2011):
//
//   - Sec. 3.2 (pp.111-115): the real forms. A real root l of order m gives t^j*e^{l*t}, j < m
//     (formula (7)); a pair g +- i*w of order m gives t^j*e^{g*t}*cos(w*t) and
//     t^j*e^{g*t}*sin(w*t) ((11) and the remark after (12)).
//   - Sec. 3.3 (pp.116-118): y = y_h + y_p; the method of undetermined coefficients with the
//     Modification Rule (multiply by t^k, k least, when the trial term solves the homogeneous
//     equation); variation of parameters, formula (7).
//
// D. A. Cox, Galois Theory (Wiley 2004), for cubic factors: Cardan's formulas (Sec. 1.1, pp.7-8),
// Theorem 1.3.1 (p.15: the sign of the discriminant counts the real roots), the real-radical form
// of the one real root (pp.16-17) and Theorem 1.3.3 (pp.18-19: Viete's trigonometric solution when
// all three roots are real). Theorem 1.3.3 is proved there only as an exercise, so every root
// computed from either form is also checked numerically against the factor.
//
// How completeness is established. The characteristic polynomial is factored over Q with the
// engine's certified factorizer. The factorization is then CHECKED here: the product of the
// factors is P exactly, each distinct factor is squarefree and the distinct factors are pairwise
// coprime (exact gcds). Hence the roots of different factors are different, a factor of degree d
// and multiplicity m contributes d*m functions, and the count is n (Theorem 6.5). The roots of
// each factor are written exactly (degree 1 and 2 directly, biquadratic quartics by two square
// roots, cubics by Cox); any other factor is DECLINED, naming it. No numerical root is ever used
// in an answer.
//
// How particular solutions are computed (the method of undetermined coefficients in closed form).
// For f = p(t)*e^{l*t}, put y = z(t)*e^{l*t}. By Leibniz' rule D(z*e^{l*t}) = ((D + l) z)*e^{l*t},
// so P(D) y = (P(D + l) z)*e^{l*t} and z must satisfy P(D + l) z = p. Write
// P(s + l) = s^m*R(s) with R(0) != 0, where m is the multiplicity of l as a root of P (m = 0 when
// l is not a root). R(D) is invertible on polynomials: with 1/R(s) = u_0 + u_1*s + ... as a power
// series, w = (u_0 + u_1*D + ... + u_d*D^d) p (d = deg p) satisfies R(D) w = p, and z is w
// integrated m times, which raises the degree by m. This is the Modification Rule with k = m. The
// result is not trusted to this derivation: P(D) y_p - f is computed exactly and must be zero.
//
// Parameters. A coefficient may contain symbols only when P(r) = Q(r - u) for a polynomial Q with
// rational coefficients and one expression u in the parameters. Then every root is u plus a
// constant, the multiplicities are those of Q for every value of the parameters, and the basis is
// e^{u*t} times the basis of Q. In every other case two roots coincide for some parameter values
// (y''' - a^3*y = 0 at a = 0), no single basis is valid, and the equation is declined.

// dsolveMaxLinOrder bounds the order of a derivative that dsolve reads. It is a guard on the cost
// of the check that substitutes a solution back (CLAUDE.md §7): the mathematics has no such bound.
const dsolveMaxLinOrder = 32

// ---- rational polynomials, lowest degree first ----

func dsRPTrim(p []*big.Rat) []*big.Rat {
	for len(p) > 0 && p[len(p)-1].Sign() == 0 {
		p = p[:len(p)-1]
	}
	return p
}

func dsRPMul(a, b []*big.Rat) []*big.Rat {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]*big.Rat, len(a)+len(b)-1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i := range a {
		for j := range b {
			out[i+j].Add(out[i+j], new(big.Rat).Mul(a[i], b[j]))
		}
	}
	return dsRPTrim(out)
}

func dsRPEqual(a, b []*big.Rat) bool {
	a, b = dsRPTrim(a), dsRPTrim(b)
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

func dsRPMonic(p []*big.Rat) []*big.Rat {
	p = dsRPTrim(p)
	if len(p) == 0 {
		return nil
	}
	lead := p[len(p)-1]
	out := make([]*big.Rat, len(p))
	for i := range p {
		out[i] = new(big.Rat).Quo(p[i], lead)
	}
	return out
}

func dsRPDeriv(p []*big.Rat) []*big.Rat {
	if len(p) <= 1 {
		return nil
	}
	out := make([]*big.Rat, len(p)-1)
	for i := 1; i < len(p); i++ {
		out[i-1] = new(big.Rat).Mul(p[i], big.NewRat(int64(i), 1))
	}
	return dsRPTrim(out)
}

// dsRPRem is a mod b for b != 0.
func dsRPRem(a, b []*big.Rat) []*big.Rat {
	r := make([]*big.Rat, len(a))
	for i := range a {
		r[i] = new(big.Rat).Set(a[i])
	}
	r = dsRPTrim(r)
	b = dsRPTrim(b)
	for len(r) >= len(b) {
		c := new(big.Rat).Quo(r[len(r)-1], b[len(b)-1])
		shift := len(r) - len(b)
		for i := range b {
			r[i+shift].Sub(r[i+shift], new(big.Rat).Mul(c, b[i]))
		}
		r = dsRPTrim(r[:len(r)-1])
	}
	return r
}

// dsRPGCD is the monic gcd.
func dsRPGCD(a, b []*big.Rat) []*big.Rat {
	a, b = dsRPTrim(a), dsRPTrim(b)
	for len(b) > 0 {
		a, b = b, dsRPRem(a, b)
	}
	return dsRPMonic(a)
}

func dsRPKey(p []*big.Rat) string {
	parts := make([]string, len(p))
	for i, c := range p {
		parts[i] = c.RatString()
	}
	return strings.Join(parts, ",")
}

// dsRPText prints p in r, highest degree first.
func dsRPText(p []*big.Rat) string {
	var terms []dsRealTerm
	for k := len(p) - 1; k >= 0; k-- {
		if p[k].Sign() != 0 {
			terms = append(terms, dsRealTerm{coef: p[k], power: k, alpha: new(big.Rat), beta: new(big.Rat)})
		}
	}
	return dsFormatRealTerms(terms, "r")
}

// ---- characteristic roots ----

// dsCCRoot is a real characteristic root (im == "") or a conjugate pair re +- i*im with im > 0,
// written exactly. reRat and imRat hold the parts that are rational numbers.
type dsCCRoot struct {
	re, im             string
	reRat, imRat       *big.Rat
	mult               int
	approxRe, approxIm float64
}

func (r dsCCRoot) isPair() bool { return r.im != "" }

// gaussian reports whether the root lies in Q(i), and returns it (the one with im >= 0).
func (r dsCCRoot) gaussian() (dsGQ, bool) {
	if r.reRat == nil || (r.isPair() && r.imRat == nil) {
		return dsGQ{}, false
	}
	if !r.isPair() {
		return dsGQRat(r.reRat), true
	}
	return dsGQOf(r.reRat, r.imRat), true
}

func dsRatFloat(r *big.Rat) float64 { f, _ := r.Float64(); return f }

func dsRealRootRat(r *big.Rat) dsCCRoot {
	return dsCCRoot{re: formatRat(r), reRat: new(big.Rat).Set(r), approxRe: dsRatFloat(r)}
}

// dsSqrtRat is sqrt(x) for a rational x > 0, with the square factors taken out:
// sqrt(n/d) = sqrt(n*d)/d and n*d = k^2*s give (k/d)*sqrt(s), printed as "2*sqrt(6)" or
// "1/2*sqrt(3)". When s = 1 the value is the rational number returned. Square factors are looked
// for by trial division up to a fixed bound; a larger one stays under the root, which is still exact.
func dsSqrtRat(x *big.Rat) (string, *big.Rat) {
	if root, ok := perfectSquareRat(x); ok {
		return formatRat(root), root
	}
	inside := new(big.Int).Mul(x.Num(), x.Denom())
	outside := big.NewInt(1)
	for p := int64(2); p <= 1000; p++ {
		square := big.NewInt(p * p)
		if square.Cmp(inside) > 0 {
			break
		}
		for new(big.Int).Rem(inside, square).Sign() == 0 {
			inside.Quo(inside, square)
			outside.Mul(outside, big.NewInt(p))
		}
	}
	coefficient := new(big.Rat).SetFrac(outside, x.Denom())
	radical := "sqrt(" + inside.String() + ")"
	if coefficient.Cmp(big.NewRat(1, 1)) == 0 {
		return radical, nil
	}
	return formatRat(coefficient) + "*" + radical, nil
}

// dsRatTimesSqrt is the text of r*sqrt(x) for rationals r and x > 0, as one product:
// (-1/2)*sqrt(1) is "-1/2" and 2*sqrt(3/4) is "sqrt(3)".
func dsRatTimesSqrt(r, x *big.Rat) string {
	if r.Sign() == 0 {
		return "0"
	}
	if root, ok := perfectSquareRat(x); ok {
		return formatRat(new(big.Rat).Mul(r, root))
	}
	// x = n/d, sqrt(x) = sqrt(n*d)/d: r*sqrt(x) = sqrt(r^2*x) up to the sign of r.
	text, _ := dsSqrtRat(new(big.Rat).Mul(new(big.Rat).Mul(r, r), x))
	if r.Sign() < 0 {
		return "-" + text
	}
	return text
}

// dsRatPlusSqrt is the text of r + sign*sqrt(x) for a rational r and a rational x > 0 that is
// not a square.
func dsRatPlusSqrt(r *big.Rat, sign int, x *big.Rat) string {
	radical, _ := dsSqrtRat(x)
	return dsSignedSum([]dsSigned{dsSignedRat(r), {negative: sign < 0, body: radical}})
}

// dsTimesVar is the text of expr*variable.
func dsTimesVar(expr, variable string) string {
	switch expr {
	case "1":
		return variable
	case "-1":
		return "-" + variable
	}
	if parsed, err := parseStandaloneExpr(expr); err == nil {
		if bin, ok := parsed.(*ast.BinaryExpr); !ok || bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
			return expr + "*" + variable
		}
	}
	return "(" + expr + ")*" + variable
}

// dsSigned is a term of a sum: a body with a sign.
type dsSigned struct {
	negative bool
	body     string
}

// dsSignedSum joins terms as "a + b - c"; "0" when there is none.
func dsSignedSum(terms []dsSigned) string {
	var b strings.Builder
	n := 0
	for _, t := range terms {
		if t.body == "" || t.body == "0" {
			continue
		}
		switch {
		case n == 0 && t.negative:
			b.WriteString("-")
		case n > 0 && t.negative:
			b.WriteString(" - ")
		case n > 0:
			b.WriteString(" + ")
		}
		b.WriteString(t.body)
		n++
	}
	if n == 0 {
		return "0"
	}
	return b.String()
}

// dsSignedRat is the rational r as a signed term.
func dsSignedRat(r *big.Rat) dsSigned {
	if r.Sign() == 0 {
		return dsSigned{}
	}
	return dsSigned{negative: r.Sign() < 0, body: formatRat(new(big.Rat).Abs(r))}
}

// dsWrapSum parenthesizes a text that is not a single number, name or call.
func dsWrapSum(text string) string {
	if !strings.ContainsAny(text, " +-/*") {
		return text
	}
	if strings.HasSuffix(text, ")") && strings.Count(text, "(") == 1 && !strings.ContainsAny(text[:strings.Index(text, "(")], " +-/*") {
		return text
	}
	return "(" + text + ")"
}

// dsCCShiftRoot is the root r + shift, for a rational shift.
func dsCCShiftRoot(r dsCCRoot, shift *big.Rat) dsCCRoot {
	if shift.Sign() == 0 {
		return r
	}
	out := r
	out.approxRe = r.approxRe + dsRatFloat(shift)
	if r.reRat != nil {
		out.reRat = new(big.Rat).Add(r.reRat, shift)
		out.re = formatRat(out.reRat)
		return out
	}
	out.re = dsSignedSum([]dsSigned{dsSignedRat(shift), dsSignedText(r.re)})
	return out
}

// dsSignedText is a text as a signed term: a leading minus sign becomes the sign, and a sum is
// parenthesized.
func dsSignedText(text string) dsSigned {
	if rest, ok := strings.CutPrefix(text, "-"); ok && dsolveBalanced(rest) && !strings.ContainsAny(dsStripParens(rest), "+-") {
		return dsSigned{negative: true, body: rest}
	}
	return dsSigned{body: dsWrapSum(text)}
}

// dsStripParens removes every parenthesized part of text, so that what is left shows the
// operators at the top level.
func dsStripParens(text string) string {
	var b strings.Builder
	depth := 0
	for _, r := range text {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
		default:
			if depth == 0 {
				b.WriteRune(r)
			}
		}
	}
	return b.String()
}

// dsCCQuarticRoots writes the roots of a monic squarefree quartic by Ferrari's method (Cox,
// Galois Theory, sec. 12.1 C, pp. 321-322). Write the quartic as
//
//	x^4 - s1*x^3 + s2*x^2 - s3*x + s4.
//
// When the quartic is a quadratic in (x - s1/4)^2 its roots are those of dsCCBiquadraticRoots,
// moved by s1/4. Otherwise let y be a root of the Ferrari resolvent (12.10),
//
//	y^3 - s2*y^2 + (s1*s3 - 4*s4)*y - s3^2 - s1^2*s4 + 4*s2*s4,
//
// and A = y + s1^2/4 - s2. By (12.11) the roots are those of the two quadratics
//
//	x^2 - (s1/2)*x + y/2 = +-sqrt(A)*(x + (s3 - s1*y/2)/(2*A)).
//
// (12.11) needs A != 0, and for real quadratics a real y with A > 0. Such a y exists: with
// y = x1*x2 + x3*x4, A = (x1 + x2 - x3 - x4)^2/4 (Cox, (12.12)); pair the roots so that each
// complex one is with its conjugate, and then y is real and A >= 0. A = 0 for all such
// pairings only if the quartic is a quadratic in (x - s1/4)^2, the case taken first. The y
// with the largest A is chosen numerically among the real roots of the resolvent; a wrong
// choice gives roots that dsCCRootsCheck rejects.
func dsCCQuarticRoots(f []*big.Rat) ([]dsCCRoot, error) {
	decline := func(why string) ([]dsCCRoot, error) {
		return nil, fmt.Errorf("the characteristic factor %s has no exact root representation here (%s)", dsRPText(f), why)
	}
	rat := func(a, b int64) *big.Rat { return big.NewRat(a, b) }
	mul := func(xs ...*big.Rat) *big.Rat {
		out := rat(1, 1)
		for _, x := range xs {
			out.Mul(out, x)
		}
		return out
	}
	s1, s2, s3, s4 := new(big.Rat).Neg(f[3]), f[2], new(big.Rat).Neg(f[1]), f[0]
	shift := mul(s1, rat(1, 4))
	// The quartic in u = x - s1/4: u^4 + p*u^2 + q*u + r.
	p := new(big.Rat).Sub(s2, mul(rat(3, 8), s1, s1))
	q := new(big.Rat).Neg(s3)
	q.Add(q, mul(rat(1, 2), s1, s2))
	q.Sub(q, mul(rat(1, 8), s1, s1, s1))
	if q.Sign() == 0 {
		r := new(big.Rat).Set(s4)
		r.Sub(r, mul(rat(1, 4), s1, s3))
		r.Add(r, mul(rat(1, 16), s1, s1, s2))
		r.Sub(r, mul(rat(3, 256), s1, s1, s1, s1))
		roots, err := dsCCBiquadraticRoots(p, r)
		if err != nil {
			return decline("it is not squarefree")
		}
		for i := range roots {
			roots[i] = dsCCShiftRoot(roots[i], shift)
		}
		return roots, nil
	}
	c0 := new(big.Rat).Neg(mul(s3, s3))
	c0.Sub(c0, mul(s1, s1, s4))
	c0.Add(c0, mul(rat(4, 1), s2, s4))
	c1 := new(big.Rat).Sub(mul(s1, s3), mul(rat(4, 1), s4))
	resolvent := []*big.Rat{c0, c1, new(big.Rat).Neg(s2), rat(1, 1)}
	candidates, err := dsolveCCRoots(resolvent)
	if err != nil {
		return decline("its Ferrari resolvent " + dsRPText(resolvent) + " was not solved")
	}
	offset := new(big.Rat).Sub(mul(rat(1, 4), s1, s1), s2) // A = y + offset
	var y *dsCCRoot
	best := 0.0
	for i := range candidates {
		if c := candidates[i]; !c.isPair() && c.approxRe+dsRatFloat(offset) > best {
			y, best = &candidates[i], c.approxRe+dsRatFloat(offset)
		}
	}
	if y == nil || best < 1e-9 {
		return decline("no real root of its Ferrari resolvent gives real quadratic factors")
	}
	half := rat(1, 2)
	s := math.Sqrt(best)
	w := (dsRatFloat(s3) - dsRatFloat(s1)*y.approxRe/2) / (2 * s)
	if y.reRat != nil {
		// Everything lies in Q(sqrt(A)): w = wr*sqrt(A), and the discriminant of the quadratic
		// with sign e is da + e*db*sqrt(A).
		bigA := new(big.Rat).Add(y.reRat, offset)
		if _, square := perfectSquareRat(bigA); square {
			return decline("it is not irreducible")
		}
		wr := new(big.Rat).Sub(s3, mul(half, s1, y.reRat))
		wr.Quo(wr, mul(rat(2, 1), bigA))
		da := new(big.Rat).Add(mul(rat(1, 4), s1, s1), bigA)
		da.Sub(da, mul(rat(2, 1), y.reRat))
		db := new(big.Rat).Add(s1, mul(rat(4, 1), wr))
		radical := func(r *big.Rat) dsSigned {
			return dsSigned{negative: r.Sign() < 0, body: dsRatTimesSqrt(new(big.Rat).Abs(r), bigA)}
		}
		var roots []dsCCRoot
		for _, sign := range []int64{1, -1} {
			e := rat(sign, 1)
			m := dsRatFloat(s1)/2 + float64(sign)*s
			disc := dsRatFloat(da) + float64(sign)*dsRatFloat(db)*s
			if math.Abs(disc) < 1e-12*(1+math.Abs(dsRatFloat(da))) {
				return decline("its quadratic factors could not be separated")
			}
			centre := []dsSigned{dsSignedRat(mul(rat(1, 4), s1)), radical(mul(half, e))}
			if disc > 0 {
				inner := "1/2*sqrt(" + dsSignedSum([]dsSigned{dsSignedRat(da), radical(mul(e, db))}) + ")"
				for _, rs := range []float64{1, -1} {
					roots = append(roots, dsCCRoot{
						re:       dsSignedSum(append(append([]dsSigned{}, centre...), dsSigned{negative: rs < 0, body: inner})),
						approxRe: (m + rs*math.Sqrt(disc)) / 2,
					})
				}
				continue
			}
			roots = append(roots, dsCCRoot{
				re:       dsSignedSum(centre),
				im:       "1/2*sqrt(" + dsSignedSum([]dsSigned{dsSignedRat(new(big.Rat).Neg(da)), radical(new(big.Rat).Neg(mul(e, db)))}) + ")",
				approxRe: m / 2,
				approxIm: math.Sqrt(-disc) / 2,
			})
		}
		return roots, nil
	}
	// s = sqrt(A) and w = (s3 - s1*y/2)/(2*s), as texts.
	sText := "sqrt(" + dsSignedSum([]dsSigned{{body: y.re}, dsSignedRat(offset)}) + ")"
	terms := []dsSigned{dsSignedRat(s3)}
	if s1.Sign() != 0 {
		t := dsSignedRat(mul(half, s1))
		body := dsWrapSum(y.re)
		if t.body != "1" {
			body = t.body + "*" + body
		}
		terms = append(terms, dsSigned{negative: !t.negative, body: body})
	}
	wText := dsWrapSum(dsSignedSum(terms)) + "/(2*" + sText + ")"
	yHalf := dsSigned{body: dsWrapSum(y.re) + "/2"}
	var roots []dsCCRoot
	for _, sign := range []float64{1, -1} {
		// x^2 - m*x + n with m = s1/2 +- s and n = y/2 -+ w.
		m := dsRatFloat(s1)/2 + sign*s
		n := y.approxRe/2 - sign*w
		mText := dsSignedSum([]dsSigned{dsSignedRat(mul(half, s1)), {negative: sign < 0, body: sText}})
		nText := dsSignedSum([]dsSigned{yHalf, {negative: sign > 0, body: wText}})
		disc := m*m - 4*n
		switch {
		case math.IsNaN(disc) || math.Abs(disc) < 1e-12*(1+m*m+math.Abs(4*n)):
			return decline("its quadratic factors could not be separated")
		case disc > 0:
			root := "sqrt((" + mText + ")^2 - 4*(" + nText + "))"
			for _, rs := range []float64{1, -1} {
				roots = append(roots, dsCCRoot{
					re:       "(" + dsSignedSum([]dsSigned{{body: mText}, {negative: rs < 0, body: root}}) + ")/2",
					approxRe: (m + rs*math.Sqrt(disc)) / 2,
				})
			}
		default:
			roots = append(roots, dsCCRoot{
				re:       "(" + mText + ")/2",
				im:       "sqrt(4*(" + nText + ") - (" + mText + ")^2)/2",
				approxRe: m / 2,
				approxIm: math.Sqrt(-disc) / 2,
			})
		}
	}
	return roots, nil
}

// dsCCFactorRoots writes the roots of a monic squarefree factor exactly, or declines.
func dsCCFactorRoots(f []*big.Rat) ([]dsCCRoot, error) {
	decline := func(why string) ([]dsCCRoot, error) {
		return nil, fmt.Errorf("the characteristic factor %s has no exact root representation here (%s)", dsRPText(f), why)
	}
	switch len(f) - 1 {
	case 1:
		return []dsCCRoot{dsRealRootRat(new(big.Rat).Neg(f[0]))}, nil
	case 2: // r^2 + b*r + c
		b, c := f[1], f[0]
		disc := new(big.Rat).Mul(b, b)
		disc.Sub(disc, new(big.Rat).Mul(big.NewRat(4, 1), c))
		negB, two := new(big.Rat).Neg(b), big.NewRat(2, 1)
		half := new(big.Rat).Quo(negB, two)
		switch disc.Sign() {
		case 0:
			return decline("it is not squarefree")
		case 1:
			if root, ok := perfectSquareRat(disc); ok {
				r1 := new(big.Rat).Quo(new(big.Rat).Add(negB, root), two)
				r2 := new(big.Rat).Quo(new(big.Rat).Sub(negB, root), two)
				return []dsCCRoot{dsRealRootRat(r1), dsRealRootRat(r2)}, nil
			}
			s := math.Sqrt(dsRatFloat(disc)) / 2
			quarter := new(big.Rat).Quo(disc, big.NewRat(4, 1))
			return []dsCCRoot{
				{re: dsRatPlusSqrt(half, 1, quarter), approxRe: dsRatFloat(half) + s},
				{re: dsRatPlusSqrt(half, -1, quarter), approxRe: dsRatFloat(half) - s},
			}, nil
		}
		negDisc := new(big.Rat).Neg(disc)
		root := dsCCRoot{re: formatRat(half), reRat: half, approxRe: dsRatFloat(half), approxIm: math.Sqrt(dsRatFloat(negDisc)) / 2}
		if sq, ok := perfectSquareRat(negDisc); ok {
			root.imRat = new(big.Rat).Quo(sq, two)
			root.im = formatRat(root.imRat)
		} else {
			root.im, _ = dsSqrtRat(new(big.Rat).Quo(negDisc, big.NewRat(4, 1)))
		}
		return []dsCCRoot{root}, nil
	case 3:
		return dsCCCubicRoots(f)
	case 4:
		if f[1].Sign() != 0 || f[3].Sign() != 0 {
			return dsCCQuarticRoots(f)
		}
		return dsCCBiquadraticRoots(f[2], f[0])
	}
	return decline(fmt.Sprintf("degree %d", len(f)-1))
}

// dsCCBiquadraticRoots are the roots of r^4 + b*r^2 + c (c != 0), from w = r^2, w^2 + b*w + c = 0.
//
// When the discriminant D = b^2 - 4c is negative, w = p +- i*q with p = -b/2 and |w| = sqrt(c),
// and the square roots of p + i*q are +-(x + i*y) with x = sqrt((|w| + p)/2), y = sqrt((|w| - p)/2)
// (both positive because q != 0): (x + i*y)^2 = x^2 - y^2 + 2*i*x*y = p + i*sqrt(|w|^2 - p^2) = p + i*q.
// When D > 0 both w are real and nonzero: w > 0 gives the real roots +-sqrt(w), w < 0 the pair
// +-i*sqrt(-w). The signs of the two w follow from their product c and their sum -b.
func dsCCBiquadraticRoots(b, c *big.Rat) ([]dsCCRoot, error) {
	f := []*big.Rat{c, new(big.Rat), b, new(big.Rat), big.NewRat(1, 1)}
	disc := new(big.Rat).Mul(b, b)
	disc.Sub(disc, new(big.Rat).Mul(big.NewRat(4, 1), c))
	two := big.NewRat(2, 1)
	negB := new(big.Rat).Neg(b)
	if disc.Sign() == 0 || c.Sign() == 0 {
		return nil, fmt.Errorf("the characteristic factor %s is not squarefree", dsRPText(f))
	}
	if disc.Sign() < 0 {
		p := new(big.Rat).Quo(negB, two)
		modText, modRat := dsSqrtRat(c)
		mod := math.Sqrt(dsRatFloat(c))
		part := func(sign int64) (string, *big.Rat, float64) {
			approx := math.Sqrt((mod + float64(sign)*dsRatFloat(p)) / 2)
			signedP := new(big.Rat).Mul(p, big.NewRat(sign, 1))
			if modRat != nil {
				text, rat := dsSqrtRat(new(big.Rat).Quo(new(big.Rat).Add(modRat, signedP), two))
				return text, rat, approx
			}
			return "sqrt((" + dsSignedSum([]dsSigned{{body: modText}, dsSignedRat(signedP)}) + ")/2)", nil, approx
		}
		x, xRat, xApprox := part(1)
		y, yRat, yApprox := part(-1)
		pos := dsCCRoot{re: x, reRat: xRat, im: y, imRat: yRat, approxRe: xApprox, approxIm: yApprox}
		neg := dsCCRoot{re: "-" + dsWrapSum(x), im: y, imRat: yRat, approxRe: -xApprox, approxIm: yApprox}
		if xRat != nil {
			neg.reRat = new(big.Rat).Neg(xRat)
			neg.re = formatRat(neg.reRat)
		}
		return []dsCCRoot{pos, neg}, nil
	}
	// D > 0: w_plus = (-b + sqrt(D))/2 > w_minus = (-b - sqrt(D))/2.
	var out []dsCCRoot
	sqrtD := math.Sqrt(dsRatFloat(disc))
	discRoot, discSquare := perfectSquareRat(disc)
	for _, sign := range []int{1, -1} {
		// c < 0: one w of each sign, w_plus > 0. c > 0: both have the sign of -b.
		positive := c.Sign() < 0 && sign == 1 || c.Sign() > 0 && negB.Sign() > 0
		approx := (dsRatFloat(negB) + float64(sign)*sqrtD) / 2
		var magnitude string // |w| as text
		var magnitudeRat *big.Rat
		switch {
		case discSquare:
			w := new(big.Rat).Quo(new(big.Rat).Add(negB, new(big.Rat).Mul(discRoot, big.NewRat(int64(sign), 1))), two)
			magnitudeRat = new(big.Rat).Abs(w)
			magnitude = formatRat(magnitudeRat)
		case positive:
			magnitude = dsRatPlusSqrt(new(big.Rat).Quo(negB, two), sign, new(big.Rat).Quo(disc, big.NewRat(4, 1)))
		default: // -w = (b - sign*sqrt(D))/2
			magnitude = dsRatPlusSqrt(new(big.Rat).Quo(b, two), -sign, new(big.Rat).Quo(disc, big.NewRat(4, 1)))
		}
		rootText, rootRat := "sqrt("+magnitude+")", (*big.Rat)(nil)
		if magnitudeRat != nil {
			rootText, rootRat = dsSqrtRat(magnitudeRat)
		}
		size := math.Sqrt(math.Abs(approx))
		if positive {
			plus := dsCCRoot{re: rootText, reRat: rootRat, approxRe: size}
			minus := dsCCRoot{re: "-" + dsWrapSum(rootText), approxRe: -size}
			if rootRat != nil {
				minus.reRat = new(big.Rat).Neg(rootRat)
				minus.re = formatRat(minus.reRat)
			}
			out = append(out, plus, minus)
		} else {
			out = append(out, dsCCRoot{re: "0", reRat: new(big.Rat), im: rootText, imRat: rootRat, approxIm: size})
		}
	}
	return out, nil
}

// dsCCCubicRoots are the roots of the monic cubic r^3 + b*r^2 + c*r + d with distinct roots.
//
// Cox, Galois Theory: r = y - b/3 gives y^3 + p*y + q with p = c - b^2/3 and
// q = 2*b^3/27 - b*c/3 + d (1.19, p.13); its discriminant is -4*p^3 - 27*q^2 (1.22, p.15).
// Negative discriminant (Theorem 1.3.1(b), one real root): with D = q^2 + 4*p^3/27 > 0 and the
// REAL cube roots z1 = cbrt((-q + sqrt(D))/2), z2 = cbrt((-q - sqrt(D))/2), the roots are
// y1 = z1 + z2, y2 = w*z1 + w^2*z2 and its conjugate (pp.16-17), w = (-1 + i*sqrt(3))/2; so
// Re(y2) = -(z1 + z2)/2 and |Im(y2)| = sqrt(3)/2*(z1 - z2), z1 > z2.
// Positive discriminant (Theorem 1.3.3, three real roots): p < 0 and
// y_k = 2*sqrt(-p/3)*cos(theta + 2*pi*k/3), theta = arccos(3*sqrt(3)*q/(2*p*sqrt(-p)))/3. The
// two shifted cosines are expanded, cos(theta +- 2*pi/3) = -cos(theta)/2 -+ sqrt(3)/2*sin(theta),
// so that the printed roots do not mention pi.
//
// A real cube root of a negative number x is written -cbrt(-x), so that cbrt is only ever applied
// to a positive number.
func dsCCCubicRoots(f []*big.Rat) ([]dsCCRoot, error) {
	b, c, d := f[2], f[1], f[0]
	rat := func(num, den int64) *big.Rat { return big.NewRat(num, den) }
	mul := func(xs ...*big.Rat) *big.Rat {
		out := big.NewRat(1, 1)
		for _, x := range xs {
			out.Mul(out, x)
		}
		return out
	}
	p := new(big.Rat).Sub(c, mul(rat(1, 3), b, b))
	q := mul(rat(2, 27), b, b, b)
	q.Sub(q, mul(rat(1, 3), b, c))
	q.Add(q, d)
	shift := mul(rat(-1, 3), b)
	disc := mul(rat(-4, 1), p, p, p)
	disc.Sub(disc, mul(rat(27, 1), q, q))
	pf, qf, sf := dsRatFloat(p), dsRatFloat(q), dsRatFloat(shift)

	switch disc.Sign() {
	case 0:
		return nil, fmt.Errorf("the characteristic factor %s is not squarefree", dsRPText(f))
	case -1:
		bigD := new(big.Rat).Quo(disc, rat(-27, 1)) // q^2 + 4*p^3/27 > 0
		sqrtText, sqrtRat := dsSqrtRat(bigD)
		negQ := new(big.Rat).Neg(q)
		// z = cbrt((-q + s*sqrt(D))/2) as a signed term, for s = +1 and s = -1.
		cube := func(s int) (dsSigned, float64) {
			approx := math.Cbrt((-qf + float64(s)*math.Sqrt(dsRatFloat(bigD))) / 2)
			if sqrtRat != nil {
				arg := new(big.Rat).Quo(new(big.Rat).Add(negQ, new(big.Rat).Mul(sqrtRat, rat(int64(s), 1))), rat(2, 1))
				if arg.Sign() == 0 {
					return dsSigned{}, 0
				}
				return dsSigned{negative: arg.Sign() < 0, body: "cbrt(" + formatRat(new(big.Rat).Abs(arg)) + ")"}, approx
			}
			// The sign of -q + s*sqrt(D): D - q^2 = 4*p^3/27, so sqrt(D) > |q| iff p > 0, and
			// then the sign is s; otherwise it is the sign of -q (p != 0 because D is no square).
			sign := s
			if p.Sign() < 0 {
				sign = negQ.Sign()
			}
			inner := []dsSigned{dsSignedRat(negQ), {negative: s < 0, body: sqrtText}}
			if sign < 0 {
				inner = []dsSigned{dsSignedRat(q), {negative: s > 0, body: sqrtText}}
			}
			return dsSigned{negative: sign < 0, body: "cbrt((" + dsSignedSum(inner) + ")/2)"}, approx
		}
		z1, z1f := cube(1)
		z2, z2f := cube(-1)
		minusHalf := func(z dsSigned) dsSigned {
			if z.body == "" {
				return z
			}
			return dsSigned{negative: !z.negative, body: "1/2*" + z.body}
		}
		flip := func(z dsSigned) dsSigned { return dsSigned{negative: !z.negative, body: z.body} }
		return []dsCCRoot{
			{re: dsSignedSum([]dsSigned{dsSignedRat(shift), z1, z2}), approxRe: sf + z1f + z2f},
			{
				re:       dsSignedSum([]dsSigned{dsSignedRat(shift), minusHalf(z1), minusHalf(z2)}),
				im:       "1/2*sqrt(3)*" + dsWrapSum(dsSignedSum([]dsSigned{z1, flip(z2)})),
				approxRe: sf - (z1f+z2f)/2, approxIm: math.Sqrt(3) / 2 * (z1f - z2f),
			},
		}, nil
	}
	scale := new(big.Rat).Quo(p, rat(-3, 1)) // -p/3 > 0
	// 3*sqrt(3)*q/(2*p*sqrt(-p)) = (3*q/(2*p))*sqrt(3/(-p))
	kText := dsRatTimesSqrt(new(big.Rat).Quo(mul(rat(3, 1), q), mul(rat(2, 1), p)), new(big.Rat).Quo(rat(-3, 1), p))
	theta := "arccos(" + kText + ")/3"
	s := math.Sqrt(-pf / 3)
	th := math.Acos(3*math.Sqrt(3)*qf/(2*pf*math.Sqrt(-pf))) / 3
	// The amplitudes 2*sqrt(-p/3), sqrt(-p/3) and sqrt(-p/3)*sqrt(3) = sqrt(-p).
	times := func(amplitude, function string) string {
		if amplitude == "1" {
			return function
		}
		return amplitude + "*" + function
	}
	cosTwice := times(dsRatTimesSqrt(rat(2, 1), scale), "cos("+theta+")")
	cosTerm := times(dsRatTimesSqrt(rat(1, 1), scale), "cos("+theta+")")
	sinTerm := times(dsRatTimesSqrt(rat(1, 1), new(big.Rat).Neg(p)), "sin("+theta+")")
	return []dsCCRoot{
		{re: dsSignedSum([]dsSigned{dsSignedRat(shift), {body: cosTwice}}), approxRe: sf + 2*s*math.Cos(th)},
		{re: dsSignedSum([]dsSigned{dsSignedRat(shift), {negative: true, body: cosTerm}, {negative: true, body: sinTerm}}), approxRe: sf + 2*s*math.Cos(th+2*math.Pi/3)},
		{re: dsSignedSum([]dsSigned{dsSignedRat(shift), {negative: true, body: cosTerm}, {body: sinTerm}}), approxRe: sf + 2*s*math.Cos(th+4*math.Pi/3)},
	}, nil
}

// dsCCRootsCheck evaluates the factor at the approximations of its roots: a guard against a slip
// in the closed forms, which the derivations above already justify.
func dsCCRootsCheck(f []*big.Rat, roots []dsCCRoot) bool {
	count := 0
	for _, r := range roots {
		z := complex(r.approxRe, r.approxIm)
		value, scale := complex(0, 0), 0.0
		for k := len(f) - 1; k >= 0; k-- {
			value = value*z + complex(dsRatFloat(f[k]), 0)
			scale = scale*cmplx.Abs(z) + math.Abs(dsRatFloat(f[k]))
		}
		if cmplx.IsNaN(value) || cmplx.Abs(value) > 1e-8*(1+scale) {
			return false
		}
		count++
		if r.isPair() {
			count++
		}
	}
	return count == len(f)-1
}

// dsolveCCRoots is the complete list of characteristic roots with multiplicities, in the order of
// the basis: real roots from the largest down, then the conjugate pairs.
func dsolveCCRoots(coeffs []*big.Rat) ([]dsCCRoot, error) {
	coeffs = dsRPTrim(coeffs)
	n := len(coeffs) - 1
	factors, _, err := FactorUnivariateQCertified(polyOverFieldFromRatCoeffs(coeffs, "r"))
	if err != nil {
		return nil, fmt.Errorf("the characteristic polynomial %s could not be factored: %v", dsRPText(coeffs), err)
	}
	type counted struct {
		f    []*big.Rat
		mult int
	}
	var distinct []*counted
	byKey := map[string]*counted{}
	product := []*big.Rat{new(big.Rat).Set(coeffs[n])}
	for _, factor := range factors {
		f, err := polyOverFieldRatCoeffs(factor)
		if err != nil {
			return nil, err
		}
		if f = dsRPTrim(f); len(f) <= 1 {
			continue
		}
		f = dsRPMonic(f)
		product = dsRPMul(product, f)
		key := dsRPKey(f)
		if byKey[key] == nil {
			byKey[key] = &counted{f: f}
			distinct = append(distinct, byKey[key])
		}
		byKey[key].mult++
	}
	// The certificate of the factorization: the product is P, every distinct factor is squarefree
	// and they are pairwise coprime. Then the roots below are all the roots, each once.
	if !dsRPEqual(product, coeffs) {
		return nil, fmt.Errorf("the factorization of the characteristic polynomial %s could not be confirmed", dsRPText(coeffs))
	}
	for i, a := range distinct {
		if len(dsRPGCD(a.f, dsRPDeriv(a.f))) != 1 {
			return nil, fmt.Errorf("the characteristic factor %s is not squarefree", dsRPText(a.f))
		}
		for _, b := range distinct[:i] {
			if len(dsRPGCD(a.f, b.f)) != 1 {
				return nil, fmt.Errorf("the characteristic factors %s and %s are not coprime", dsRPText(a.f), dsRPText(b.f))
			}
		}
	}
	var roots []dsCCRoot
	total := 0
	for _, factor := range distinct {
		found, err := dsCCFactorRoots(factor.f)
		if err != nil {
			return nil, err
		}
		if !dsCCRootsCheck(factor.f, found) {
			return nil, fmt.Errorf("the roots of the characteristic factor %s could not be confirmed", dsRPText(factor.f))
		}
		for _, r := range found {
			r.mult = factor.mult
			roots = append(roots, r)
			total += factor.mult
			if r.isPair() {
				total += factor.mult
			}
		}
	}
	if total != n {
		return nil, fmt.Errorf("found %d of the %d characteristic roots of %s", total, n, dsRPText(coeffs))
	}
	sort.SliceStable(roots, func(i, j int) bool {
		a, b := roots[i], roots[j]
		if a.isPair() != b.isPair() {
			return !a.isPair()
		}
		if a.approxRe != b.approxRe {
			return a.approxRe > b.approxRe
		}
		return a.approxIm < b.approxIm
	})
	return roots, nil
}

// dsolveCCBasisTexts is the fundamental system of Kreyszig Sec. 3.2 (7) and (11) for the roots,
// each shifted by the parameter expression shift ("" for none).
func dsolveCCBasisTexts(roots []dsCCRoot, shift, variable string) []string {
	var basis []string
	for _, r := range roots {
		var carrier string
		switch {
		case shift != "" && r.re == "0":
			carrier = "exp(" + dsTimesVar(shift, variable) + ")"
		case shift != "":
			carrier = "exp((" + shift + " + " + dsWrapSum(r.re) + ")*" + variable + ")"
		case r.reRat != nil:
			carrier = dsolveExpRoot(r.reRat, variable)
		default:
			carrier = "exp(" + dsTimesVar(r.re, variable) + ")"
		}
		arg := ""
		if r.isPair() {
			if r.imRat != nil {
				arg = dsolveCoeffTimesVar(r.imRat, variable)
			} else {
				arg = dsTimesVar(r.im, variable)
			}
		}
		for j := 0; j < r.mult; j++ {
			var factors []string
			switch {
			case j == 1:
				factors = append(factors, variable)
			case j > 1:
				factors = append(factors, fmt.Sprintf("%s^%d", variable, j))
			}
			if carrier != "1" {
				factors = append(factors, carrier)
			}
			join := func(extra string) string {
				all := append([]string(nil), factors...)
				if extra != "" {
					all = append(all, extra)
				}
				if len(all) == 0 {
					return "1"
				}
				return strings.Join(all, "*")
			}
			if r.isPair() {
				basis = append(basis, join("cos("+arg+")"), join("sin("+arg+")"))
			} else {
				basis = append(basis, join(""))
			}
		}
	}
	return basis
}

// dsolveCCLinearCombination is C1*y1 + C2*y2 + ... for basis elements that are products.
func dsolveCCLinearCombination(basis []string) string {
	terms := make([]string, len(basis))
	for i, b := range basis {
		// The basis of orders one and two is written x*(exp(2*x)) and x*(1): print it as
		// x*exp(2*x) and x.
		b = strings.TrimSuffix(b, "*(1)")
		if head, tail, cut := strings.Cut(b, "*("); cut && strings.HasSuffix(tail, ")") && !strings.ContainsAny(head, "()") {
			if inner := strings.TrimSuffix(tail, ")"); dsolveBalanced(inner) {
				b = head + "*" + inner
			}
		}
		terms[i] = fmt.Sprintf("C%d", i+1)
		if b != "1" {
			terms[i] += "*" + b
		}
	}
	return strings.Join(terms, " + ")
}

// dsolveBalanced reports whether every parenthesis of s closes inside s, in order.
func dsolveBalanced(s string) bool {
	depth := 0
	for _, r := range s {
		switch r {
		case '(':
			depth++
		case ')':
			if depth--; depth < 0 {
				return false
			}
		}
	}
	return depth == 0
}

// dsolveCCShiftedCoefficients looks for the shift P(r) = Q(r - u) described in the file comment,
// given the coefficients a_0..a_n as texts with a_n a nonzero rational number. It returns Q's
// coefficients and u, or a reason.
func dsolveCCShiftedCoefficients(texts []string, variable string) (coeffs []*big.Rat, shift, reason string) {
	order := len(texts) - 1
	// P(r) = Q(r - u) forces u = -a_{n-1}/(n*a_n) up to a rational constant.
	shift = dsolveClean(fmt.Sprintf("-(%s)/(%d*(%s))", texts[order-1], order, texts[order]), variable)
	coeffs = make([]*big.Rat, order+1)
	for j := 0; j <= order; j++ {
		// q_j = sum_{k >= j} binom(k, j)*a_k*u^(k-j): the coefficients of Q(s) = P(s + u).
		terms := make([]string, 0, order-j+1)
		for k := j; k <= order; k++ {
			binom := new(big.Int).Binomial(int64(k), int64(j)).String()
			terms = append(terms, fmt.Sprintf("%s*(%s)*(%s)^%d", binom, texts[k], shift, k-j))
		}
		value := dsolveClean(strings.Join(terms, " + "), variable)
		parsed, err := parseStandaloneExpr(value)
		if err != nil {
			return nil, "", "the coefficients could not be read"
		}
		r, ok := evalNumericRat(parsed)
		if !ok || r == nil {
			return nil, "", "the coefficients contain parameters, and the characteristic roots are not a common shift of constant roots: " +
				"for particular values of the parameters two roots coincide and the solution needs a different basis, so no single formula is valid for all values"
		}
		coeffs[j] = new(big.Rat).Set(r)
	}
	return coeffs, shift, ""
}

// ---- particular solutions ----

// dsCCShifted is the coefficient list of P(s + lambda).
func dsCCShifted(coeffs []*big.Rat, lambda dsGQ) []dsGQ {
	n := len(coeffs) - 1
	powers := make([]dsGQ, n+1)
	powers[0] = dsGQInt(1)
	for k := 1; k <= n; k++ {
		powers[k] = powers[k-1].mul(lambda)
	}
	out := make([]dsGQ, n+1)
	for j := 0; j <= n; j++ {
		sum := dsGQInt(0)
		for k := j; k <= n; k++ {
			binom := new(big.Rat).SetInt(new(big.Int).Binomial(int64(k), int64(j)))
			sum = sum.add(powers[k-j].mul(dsGQRat(new(big.Rat).Mul(binom, coeffs[k]))))
		}
		out[j] = sum
	}
	return out
}

// dsCCInverseSeries is the multiplicity m of lambda as a root of P and the first `terms`
// coefficients of 1/R(s), where P(s + lambda) = s^m*R(s).
func dsCCInverseSeries(coeffs []*big.Rat, lambda dsGQ, terms int) (m int, u []dsGQ) {
	q := dsCCShifted(coeffs, lambda)
	for m < len(q)-1 && q[m].isZero() {
		m++
	}
	r := q[m:]
	u = make([]dsGQ, terms)
	inv := r[0].inv()
	for k := 0; k < terms; k++ {
		if k == 0 {
			u[0] = inv
			continue
		}
		sum := dsGQInt(0)
		for j := 1; j <= k && j < len(r); j++ {
			sum = sum.add(r[j].mul(u[k-j]))
		}
		u[k] = sum.mul(inv).neg()
	}
	return m, u
}

// dsCCSolveExpPoly is an exponential polynomial y with P(D) y = f, by the method in the file
// comment. The result is certified: ok is false unless P(D) y - f is exactly zero.
func dsCCSolveExpPoly(coeffs []*big.Rat, f *dsExpPoly) (*dsExpPoly, bool) {
	y := newDsExpPoly()
	for _, term := range f.terms {
		d := len(term.poly) - 1
		m, u := dsCCInverseSeries(coeffs, term.rate, d+1)
		var w dsGPoly
		derivative := term.poly
		for k := 0; k <= d; k++ {
			w = dsGPolyAdd(w, dsGPolyScale(derivative, u[k]))
			derivative = dsGPolyDeriv(derivative)
		}
		// Integrate m times with zero constants: t^k -> t^(k+m)*k!/(k+m)!.
		z := make(dsGPoly, len(w)+m)
		for i := range z {
			z[i] = dsGQInt(0)
		}
		for k := range w {
			factor := big.NewRat(1, 1)
			for i := 1; i <= m; i++ {
				factor.Quo(factor, big.NewRat(int64(k+i), 1))
			}
			z[k+m] = w[k].mul(dsGQRat(factor))
		}
		y.addTerm(term.rate, z)
	}
	if !y.applyOperator(coeffs).equal(f) {
		return nil, false
	}
	return y, true
}

// dsolveUCParticular is a particular solution for a forcing function that is a sum of polynomials
// times exponentials, sines and cosines (with constant multipliers), certified exactly.
func dsolveUCParticular(coeffs []*big.Rat, forcing, variable string) (string, bool) {
	parsed, err := parseStandaloneExpr(forcing)
	if err != nil {
		return "", false
	}
	parts, ok := dsForcingParts(parsed, variable)
	if !ok || len(parts) == 0 {
		return "", false
	}
	var texts []string
	for _, part := range parts {
		y, ok := dsCCSolveExpPoly(coeffs, part.poly)
		if !ok {
			return "", false
		}
		text, ok := y.realString(variable)
		if !ok {
			return "", false
		}
		if part.multiplier == "" {
			texts = append([]string{text}, texts...)
			continue
		}
		texts = append(texts, dsWrapSum(part.multiplier)+"*("+text+")")
	}
	return strings.Join(texts, " + "), true
}

// dsCCKernel is the causal Green's function g of P(D): P(D) g = 0, g^(j)(0) = 0 for j < n-1 and
// g^(n-1)(0) = 1/a_n, so that y_p(x) = int_0^x g(x - tau)*f(tau) dtau solves P(D) y_p = f. It is
// read off the partial fractions of 1/P: at a root l of multiplicity m,
// 1/P(s) = sum_{k=1..m} u_{m-k}/(s - l)^k + (regular), with u the series of 1/R, and the term
// 1/(s - l)^k contributes t^(k-1)*e^{l*t}/(k-1)!. The defining conditions are then checked exactly.
func dsCCKernel(coeffs []*big.Rat, roots []dsCCRoot) (*dsExpPoly, bool) {
	n := len(coeffs) - 1
	g := newDsExpPoly()
	for _, root := range roots {
		lambda, ok := root.gaussian()
		if !ok {
			return nil, false
		}
		lambdas := []dsGQ{lambda}
		if root.isPair() {
			lambdas = append(lambdas, lambda.conj())
		}
		for _, l := range lambdas {
			m, u := dsCCInverseSeries(coeffs, l, root.mult)
			if m != root.mult {
				return nil, false
			}
			poly := make(dsGPoly, m)
			factorial := big.NewRat(1, 1)
			for k := 1; k <= m; k++ {
				if k > 1 {
					factorial.Mul(factorial, big.NewRat(int64(k-1), 1))
				}
				poly[k-1] = u[m-k].mul(dsGQRat(new(big.Rat).Inv(factorial)))
			}
			g.addTerm(l, poly)
		}
	}
	if !g.applyOperator(coeffs).isZero() {
		return nil, false
	}
	d := g
	for j := 0; j < n; j++ {
		want := dsGQInt(0)
		if j == n-1 {
			want = dsGQRat(new(big.Rat).Inv(coeffs[n]))
		}
		if !d.valueAtZero().equal(want) {
			return nil, false
		}
		d = d.deriv()
	}
	return g, true
}

// dsolveVoPParticular is variation of constants for any order (Coddington-Levinson Theorem 6.4,
// formula (6.15); Kreyszig Sec. 3.3 (7)). For constant coefficients the kernel of (6.15),
// sum_k phi_k(t)*W_k(s)/W(s), is g(t - s) with g as in dsCCKernel: both are the solution in t of
// the homogeneous equation with data (0, ..., 0, 1/a_n) at t = s. Expanding
// (x - tau)^k*e^{l*(x - tau)} by the binomial theorem separates x from tau,
//
//	y_p(x) = sum_l sum_j A_{l,j}(x) * J_{l,j}(x),   J_{l,j}' = x^j*e^{-l*x}*f(x),
//	A_{l,j}(x) = (-1)^j * e^{l*x} * sum_{k >= j} c_{l,k}*binom(k, j)*x^(k-j),
//
// where c_{l,k} are the coefficients of g. A conjugate pair is combined into real functions:
// with Jc' = x^j*e^{-a*x}*cos(b*x)*f and Js' = x^j*e^{-a*x}*sin(b*x)*f,
// A*(Jc - i*Js) + conj = 2*Re(A)*Jc + 2*Re(-i*A)*Js. Any antiderivatives may be used: changing
// one by a constant adds a solution of the homogeneous equation. It needs every root in Q(i) and
// the integrator to return each J; the result is accepted only if P(D) y_p - f simplifies to
// exactly 0.
func dsolveVoPParticular(coeffs []*big.Rat, roots []dsCCRoot, forcing, variable string) (string, bool) {
	g, ok := dsCCKernel(coeffs, roots)
	if !ok {
		return "", false
	}
	forcingAST, err := parseStandaloneExpr(forcing)
	if err != nil {
		return "", false
	}
	i := dsGQOf(new(big.Rat), big.NewRat(1, 1))
	half := dsGQRat(big.NewRat(1, 2))
	monomial := func(rate dsGQ, j int, c dsGQ) *dsExpPoly {
		poly := make(dsGPoly, j+1)
		for k := range poly {
			poly[k] = dsGQInt(0)
		}
		poly[j] = c
		p := newDsExpPoly()
		p.addTerm(rate, poly)
		return p
	}
	twiceReal := func(p *dsExpPoly) *dsExpPoly { // p + conj(p)
		out := newDsExpPoly()
		for _, term := range p.terms {
			out.addTerm(term.rate, term.poly)
			c := make(dsGPoly, len(term.poly))
			for k := range c {
				c[k] = term.poly[k].conj()
			}
			out.addTerm(term.rate.conj(), c)
		}
		return out
	}
	var pieces []string
	add := func(a, weight *dsExpPoly) bool {
		if a.isZero() {
			return true
		}
		aText, ok1 := a.realString(variable)
		weightText, ok2 := weight.realString(variable)
		if !ok1 || !ok2 {
			return false
		}
		integral, ok := dsolveAntiderivative(dsolveForcingIntegrand(weightText, forcingAST, variable), variable)
		if !ok {
			return false
		}
		pieces = append(pieces, "("+aText+")*("+integral+")")
		return true
	}
	terms := make([]dsExpTerm, 0, len(g.terms))
	for _, t := range g.terms {
		if t.rate.im.Sign() >= 0 {
			terms = append(terms, t)
		}
	}
	sort.Slice(terms, func(a, b int) bool { return terms[a].rate.key() < terms[b].rate.key() })
	for _, t := range terms {
		for j := 0; j < len(t.poly); j++ {
			poly := make(dsGPoly, len(t.poly)-j)
			for k := j; k < len(t.poly); k++ {
				binom := new(big.Rat).SetInt(new(big.Int).Binomial(int64(k), int64(j)))
				if j%2 == 1 {
					binom.Neg(binom)
				}
				poly[k-j] = t.poly[k].mul(dsGQRat(binom))
			}
			a := newDsExpPoly()
			a.addTerm(t.rate, poly)
			if t.rate.im.Sign() == 0 {
				if !add(a, monomial(t.rate.neg(), j, dsGQInt(1))) {
					return "", false
				}
				continue
			}
			decay := dsGQRat(new(big.Rat).Neg(t.rate.re))
			up, down := decay.add(dsGQRat(t.rate.im).mul(i)), decay.sub(dsGQRat(t.rate.im).mul(i))
			cosWeight := monomial(up, j, half).add(monomial(down, j, half))
			sinWeight := monomial(up, j, i.mul(half).neg()).add(monomial(down, j, i.mul(half)))
			if !add(twiceReal(a), cosWeight) || !add(twiceReal(a.scale(i.neg())), sinWeight) {
				return "", false
			}
		}
	}
	if len(pieces) == 0 {
		return "", false
	}
	candidate := strings.Join(pieces, " + ")
	if !dsolveParticularSatisfiesODE(coeffs, candidate, forcing, variable) {
		return "", false
	}
	return candidate, true
}

// dsolveAntiderivative integrates with the exact integrator and requires a verified closed form.
// A sum is integrated term by term when every term has a closed form: the integrator answers
// sec(t) with log(sec(t) + tan(t)), which is real where sec is, but sec(t) - cos(t) with
// logarithms of tan(t/2) -+ 1, whose difference is not real between the poles. When some term
// has none (exp(t)/t - exp(t)/t^2), the sum is integrated whole.
func dsolveAntiderivative(integrand, variable string) (string, bool) {
	if parsed, err := parseStandaloneExpr(integrand); err == nil {
		if terms := dsolveAdditiveTermsAST(parsed); len(terms) > 1 {
			pieces := make([]string, 0, len(terms))
			for _, term := range terms {
				piece, ok := dsolveAntiderivativeWhole(ast.Format(term), variable)
				if !ok {
					pieces = nil
					break
				}
				pieces = append(pieces, "("+piece+")")
			}
			if pieces != nil {
				return strings.Join(pieces, " + "), true
			}
		}
	}
	return dsolveAntiderivativeWhole(integrand, variable)
}

func dsolveAntiderivativeWhole(integrand, variable string) (string, bool) {
	outcome, err := IntegrateExpr(integrand, variable, &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
		return "", false
	}
	formatted := dsolveStripConstant(outcome.Formatted, variable)
	if strings.TrimSpace(formatted) == "" || strings.Contains(formatted, "int(") {
		return "", false
	}
	return formatted, true
}

// dsolveForcingIntegrand is weight*forcing, term by term over both sums, each product put into
// the normal form of dsolveNormalizeProduct.
func dsolveForcingIntegrand(weight string, forcing ast.Expr, variable string) string {
	weightAST, err := parseStandaloneExpr(weight)
	if err != nil {
		return "(" + weight + ")*(" + ast.Format(forcing) + ")"
	}
	var terms []string
	for _, w := range dsolveAdditiveTermsAST(weightAST) {
		for _, f := range dsolveAdditiveTermsAST(forcing) {
			for _, product := range dsolveNormalizeProduct(ast.NewMul(w, f), variable) {
				terms = append(terms, "("+ast.Format(product)+")")
			}
		}
	}
	return strings.Join(terms, " + ")
}

// dsolveNormalizeProduct rewrites a product of powers as a sum of products that the integrator
// recognises. sin, cos, tan, cot, sec and csc of one argument are combined through
// tan = sin/cos, sec = 1/cos, csc = 1/sin, cot = cos/sin, and exponentials are merged:
// sin(3*t)*sec(3*t) becomes tan(3*t), cos(3*t)*sec(3*t) becomes 1, exp(-t)*exp(t)/t becomes 1/t.
// An even power of sin over a power of cos is expanded with sin^2 = 1 - cos^2 (and likewise
// with the two exchanged): sin(t)^2/cos(t) becomes sec(t) - cos(t). Each step is an identity
// wherever the original product is defined. A sum is returned unchanged.
//
// It exists because the integrand of variation of parameters is basis function times forcing, and
// the integrator, given sin(3*t)*sec(3*t), answers in half-angle logarithms whose value at 0 is
// log(-1); given tan(3*t) it answers with a logarithm that is real on the real line.
func dsolveNormalizeProduct(e ast.Expr, variable string) []ast.Expr {
	if bin, ok := e.(*ast.BinaryExpr); ok && (bin.Op == ast.BinaryAdd || bin.Op == ast.BinarySub) {
		return []ast.Expr{e}
	}
	type power struct {
		base ast.Expr
		exp  int64
	}
	type circular struct {
		arg      ast.Expr
		sin, cos int64
	}
	negative := false
	var rest []power
	var expArgs []string
	trig := map[string]*circular{}
	var trigOrder []string
	var walk func(e ast.Expr, exp int64)
	walk = func(e ast.Expr, exp int64) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus && exp%2 != 0 {
				negative = !negative
			}
			walk(n.Expr, exp)
			return
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				walk(n.Left, exp)
				walk(n.Right, exp)
				return
			case ast.BinaryDiv:
				walk(n.Left, exp)
				walk(n.Right, -exp)
				return
			case ast.BinaryPow:
				if k, ok := dsolveIntegerLiteral(n.Right); ok && k >= -64 && k <= 64 {
					walk(n.Left, exp*k)
					return
				}
			}
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				if n.Callee.Name == "exp" {
					expArgs = append(expArgs, fmt.Sprintf("(%d)*(%s)", exp, ast.Format(n.Args[0])))
					return
				}
				var s, c int64
				switch n.Callee.Name {
				case "sin":
					s = 1
				case "cos":
					c = 1
				case "tan":
					s, c = 1, -1
				case "cot":
					s, c = -1, 1
				case "sec":
					c = -1
				case "csc":
					s = -1
				}
				if s != 0 || c != 0 {
					key := ast.Format(n.Args[0])
					if trig[key] == nil {
						trig[key] = &circular{arg: n.Args[0]}
						trigOrder = append(trigOrder, key)
					}
					trig[key].sin += s * exp
					trig[key].cos += c * exp
					return
				}
			}
		}
		rest = append(rest, power{base: e, exp: exp})
	}
	walk(e, 1)

	var exponential ast.Expr
	if len(expArgs) > 0 {
		sum := strings.Join(expArgs, " + ")
		if simple, err := SimplifyAutoString(sum); err == nil && strings.TrimSpace(simple) != "" {
			sum = simple
		} else {
			sum = dsolveClean(sum, variable)
		}
		if !symbolicIsZero(sum) {
			parsed, err := parseStandaloneExpr(sum)
			if err != nil {
				return []ast.Expr{e}
			}
			exponential = ast.NewCall("exp", parsed)
		}
	}

	// Each variant is a coefficient and, for every argument, the powers of sin and cos.
	type variant struct {
		coef   *big.Rat
		powers [][2]int64
	}
	variants := []variant{{coef: big.NewRat(1, 1)}}
	for _, key := range trigOrder {
		s, c := trig[key].sin, trig[key].cos
		// even*other: the pair (even power, the other power, which side the even one is on).
		choices := [][3]int64{{1, s, c}}
		switch {
		case c < 0 && s >= 2 && s%2 == 0: // sin^s = (1 - cos^2)^(s/2)
			choices = choices[:0]
			for j := int64(0); j <= s/2; j++ {
				binom := new(big.Int).Binomial(s/2, j).Int64()
				if j%2 == 1 {
					binom = -binom
				}
				choices = append(choices, [3]int64{binom, 0, c + 2*j})
			}
		case s < 0 && c >= 2 && c%2 == 0: // cos^c = (1 - sin^2)^(c/2)
			choices = choices[:0]
			for j := int64(0); j <= c/2; j++ {
				binom := new(big.Int).Binomial(c/2, j).Int64()
				if j%2 == 1 {
					binom = -binom
				}
				choices = append(choices, [3]int64{binom, s + 2*j, 0})
			}
		}
		var next []variant
		for _, v := range variants {
			for _, choice := range choices {
				powers := append(append([][2]int64(nil), v.powers...), [2]int64{choice[1], choice[2]})
				next = append(next, variant{coef: new(big.Rat).Mul(v.coef, big.NewRat(choice[0], 1)), powers: powers})
			}
		}
		variants = next
	}

	var out []ast.Expr
	for _, v := range variants {
		var numerator, denominator []ast.Expr
		emit := func(base ast.Expr, exp int64) {
			if exp == 0 {
				return
			}
			magnitude := exp
			if magnitude < 0 {
				magnitude = -magnitude
			}
			factor := base
			if magnitude != 1 {
				factor = ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(magnitude, 1)))
			}
			if exp > 0 {
				numerator = append(numerator, factor)
			} else {
				denominator = append(denominator, factor)
			}
		}
		if magnitude := new(big.Rat).Abs(v.coef); magnitude.Cmp(big.NewRat(1, 1)) != 0 {
			numerator = append(numerator, ast.NewNumberLiteral(magnitude))
		}
		for _, p := range rest {
			emit(p.base, p.exp)
		}
		if exponential != nil {
			numerator = append(numerator, exponential)
		}
		for i, key := range trigOrder {
			arg := trig[key].arg
			call := func(name string) ast.Expr { return ast.NewCall(name, arg) }
			s, c := v.powers[i][0], v.powers[i][1]
			if s > 0 && c < 0 { // tan^k
				k := s
				if -c < k {
					k = -c
				}
				emit(call("tan"), k)
				s, c = s-k, c+k
			}
			if s < 0 && c > 0 { // cot^k
				k := -s
				if c < k {
					k = c
				}
				emit(call("cot"), k)
				s, c = s+k, c-k
			}
			if s > 0 {
				emit(call("sin"), s)
			} else {
				emit(call("csc"), -s)
			}
			if c > 0 {
				emit(call("cos"), c)
			} else {
				emit(call("sec"), -c)
			}
		}
		var product ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
		for k, f := range numerator {
			if k == 0 {
				product = f
			} else {
				product = ast.NewMul(product, f)
			}
		}
		for _, f := range denominator {
			product = ast.NewDiv(product, f)
		}
		if negative != (v.coef.Sign() < 0) {
			product = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: product}
		}
		out = append(out, product)
	}
	return out
}
