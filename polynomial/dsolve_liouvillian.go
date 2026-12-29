package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Homogeneous linear equations of the second order over Q(x) with solutions in closed form, by the algorithm of
//
//	J. J. Kovacic, An algorithm for solving second order linear homogeneous differential equations,
//	J. Symbolic Computation 2 (1986), 3-43: sec. 3.1 (case 1) and sec. 4.1 (case 2).
//
// y'' + p*y' + q*y = 0 becomes z'' = r*z with y = z*exp(-int(p)/2) and r = p^2/4 + p'/2 - q.
//
// Case 1: z = N*exp(int(w)) for w in Q(x) and a polynomial N. At each pole and at infinity the expansion of sqrt(r) leaves
// two exponents, a choice of them gives w and the degree of N, and N solves a linear system.
//
// Case 2: z^2 lies in an extension of degree 2 of the field of case 1. The product u = z1*z2 of two solutions is N*prod g^(e_g/2),
// and with v = u'/u the constant c = u^2*(4*r - v^2 - 2*v') gives z = sqrt(u)*exp(+-sqrt(c)/2*int(1/u)), a cosine and
// a sine for c < 0.
//
// What is left out (CLAUDE.md §7): case 3, whose solutions are algebraic functions of degree 4 and more; exponents that are not
// rational or differ between the zeros of one irreducible factor; a pole of order 4 and more at irrational points; and
// coefficients with parameters. So a search without a result proves nothing, and nothing is concluded from it.

// liouvillianFactors bounds the poles, whose choices are tried in all combinations.
const liouvillianFactors = 9

// dsolveSolveLiouvillian solves the equation by cases 1 and 2. When only one solution is found in closed form, known is that
// solution and reason says so; ok is then false.
func dsolveSolveLiouvillian(ctx dsolveContext, part dsolveLinearComponent, classifyOnly bool) (out, known, reason string, ok bool) {
	x := ctx.Variable
	if part.coeffs[2] == nil || part.free != nil && !symbolicIsZero(dsolveFreeText(part, x)) {
		return "", "", "", false
	}
	P, Q, R, ok := dsolvePolynomialCoefficients(part, x)
	if !ok {
		return "", "", "", false
	}
	basis, where, method, err := liouvillianBasis(P, Q, R, x)
	if err != nil {
		if len(basis) == 1 {
			return "", basis[0], fmt.Sprintf("%s = %s is a solution, but no closed form was found for the integral of the second one", ctx.DepName, basis[0]), false
		}
		return "", "", "", false
	}
	fields := []string{"type = liouvillian_linear", "order = 2", "linear = true", "method = " + method}
	if classifyOnly {
		return formatBlumFields(append(fields, "solution = not_requested")...), "", "", true
	}
	hom := dsolveCCLinearCombination([]string{dsolveWrapSumOnly(basis[0]), dsolveWrapSumOnly(basis[1])})
	fields = append(fields, "homogeneous_basis = "+formatStringList(basis), "homogeneous_solution = "+hom)
	if len(where) > 0 {
		fields = append(fields, "valid_where = "+strings.Join(where, " and "))
	}
	return formatBlumFields(append(fields, "general_solution = "+ctx.DepName+" = "+hom)...), "", "", true
}

// ratPart is a rational function of x over Q.
type ratPart struct{ num, den []*big.Rat }

func (a ratPart) reduced() ratPart {
	if len(a.num) == 0 {
		return ratPart{nil, dsRPInt(1)}
	}
	g := dsRPGCD(a.num, a.den)
	n, _ := dsRPDivMod(a.num, g)
	d, _ := dsRPDivMod(a.den, g)
	lead := []*big.Rat{new(big.Rat).Inv(d[len(d)-1])}
	return ratPart{dsRPMul(n, lead), dsRPMul(d, lead)}
}

func (a ratPart) add(b ratPart) ratPart {
	return ratPart{dsRPTrim(dsRPAdd(dsRPMul(a.num, b.den), dsRPMul(b.num, a.den))), dsRPMul(a.den, b.den)}.reduced()
}

func (a ratPart) mul(b ratPart) ratPart {
	return ratPart{dsRPTrim(dsRPMul(a.num, b.num)), dsRPMul(a.den, b.den)}.reduced()
}

func (a ratPart) times(c *big.Rat) ratPart {
	return ratPart{dsRPTrim(dsRPMul(a.num, []*big.Rat{c})), a.den}.reduced()
}

func (a ratPart) deriv() ratPart {
	n := dsRPAdd(dsRPMul(dsRPDeriv(a.num), a.den), dsRPNeg(dsRPMul(a.num, dsRPDeriv(a.den))))
	return ratPart{dsRPTrim(n), dsRPMul(a.den, a.den)}.reduced()
}

func (a ratPart) isZero() bool { return len(a.num) == 0 }

func ratPartInt(n int64) ratPart { return ratPart{dsRPTrim(dsRPInt(n)), dsRPInt(1)} }

// logDerivativeOf is f'/f.
func logDerivativeOf(f []*big.Rat) ratPart { return ratPart{dsRPTrim(dsRPDeriv(f)), f}.reduced() }

// liouvillianNormal is r of z” = r*z, with p = Q/P.
func liouvillianNormal(P, Q, R []*big.Rat) (r, p ratPart) {
	p = ratPart{dsRPTrim(Q), P}.reduced()
	q := ratPart{dsRPTrim(R), P}.reduced()
	return p.mul(p).times(big.NewRat(1, 4)).add(p.deriv().times(halfRat)).add(q.times(big.NewRat(-1, 1))), p
}

// liouvillianBasis is a pair of independent solutions of P*y” + Q*y' + R*y = 0 and what they need to be real. With an error,
// basis may hold one solution.
func liouvillianBasis(P, Q, R []*big.Rat, x string) (basis, where []string, method string, err error) {
	r, p := liouvillianNormal(P, Q, R)
	found := liouvillianCase1(r)
	half := p.times(big.NewRat(-1, 2))
	if len(found) >= 2 {
		for _, f := range found[:2] {
			text, conditions, ok := f.text(half, x)
			if !ok {
				return basis, nil, "", errPolynomialShape
			}
			basis, where = append(basis, text), append(where, conditions...)
		}
		slices.Sort(where)
		return basis, slices.Compact(where), "Kovacic, case 1", nil
	}
	if len(found) == 1 {
		basis, where, err = liouvillianSecond(p, half, found[0], x)
		return basis, where, "Kovacic, case 1, and reduction of order", err
	}
	if basis, where, ok := liouvillianCase2(r, half, x); ok {
		return basis, where, "Kovacic, case 2", nil
	}
	return nil, nil, "", errPolynomialShape
}

// hyperexponential is N*exp(int(w)).
type hyperexponential struct {
	N []*big.Rat
	w ratPart
}

// logDerivative is z'/z.
func (h hyperexponential) logDerivative() ratPart { return h.w.add(logDerivativeOf(h.N)) }

// text is exp(int(extra))*N*exp(int(w)).
func (h hyperexponential) text(extra ratPart, x string) (string, []string, bool) {
	weight, where, ok := weightOf(h.w.add(extra), x)
	if !ok {
		return "", nil, false
	}
	return dsolveTimes(dsolvePolyText(h.N, x), weight), where, true
}

// weightOf is exp(int(w)), "" for 1, and the conditions under which its powers are real.
func weightOf(w ratPart, x string) (string, []string, bool) {
	factors, exponential, pole, ok := dsolveWeight(w.den, dsRPNeg(w.num))
	if !ok {
		return "", nil, false
	}
	text := dsolveWeightText(factors, exponential, x)
	if pole != nil {
		text = "exp(" + dsolvePolyQuotientText(pole[0], pole[1], x) + ")" + strings.TrimSuffix("*"+text, "*")
	}
	var where []string
	for _, f := range factors {
		if c := dsolvePositiveText(f.poly, x); c != "" && !f.exponent.IsInt() {
			where = append(where, c)
		}
	}
	return text, where, true
}

// ---- case 1 ----

// liouvillianChoice is a possible local part: w has the summand part, and its residue there counts exponent for each zero.
type liouvillianChoice struct {
	part     ratPart
	exponent *big.Rat
	degree   int64
}

// liouvillianCase1 finds the solutions N*exp(int(w)) of z” = r*z, two at most, with different z'/z.
func liouvillianCase1(r ratPart) []hyperexponential {
	if r.isZero() {
		return []hyperexponential{{dsRPInt(1), ratPartInt(0)}, {dsRPMonomial(big.NewRat(1, 1), 1), ratPartInt(0)}}
	}
	places, ok := liouvillianPlaces(r)
	if !ok {
		return nil
	}
	infinity, ok := liouvillianInfinity(r)
	if !ok {
		return nil
	}
	var found []hyperexponential
	var walk func(i int, w ratPart, sum *big.Rat)
	walk = func(i int, w ratPart, sum *big.Rat) {
		if len(found) >= 2 {
			return
		}
		if i < len(places) {
			for _, choice := range places[i] {
				walk(i+1, w.add(choice.part), new(big.Rat).Add(sum, new(big.Rat).Mul(choice.exponent, big.NewRat(choice.degree, 1))))
			}
			return
		}
		for _, at := range infinity {
			degree := new(big.Rat).Sub(at.exponent, sum)
			if !degree.IsInt() || degree.Sign() < 0 || degree.Cmp(big.NewRat(dsolvePolynomialMaxDegree, 1)) > 0 {
				continue
			}
			whole := w.add(at.part)
			for _, N := range liouvillianPolynomials(whole, r) {
				h := hyperexponential{N, whole}
				if len(found) == 0 || !h.logDerivative().add(found[0].logDerivative().times(big.NewRat(-1, 1))).isZero() {
					if found = append(found, h); len(found) == 2 {
						return
					}
				}
			}
		}
	}
	walk(0, ratPartInt(0), new(big.Rat))
	return found
}

// liouvillianPolynomials are the polynomials N with N” + 2*w*N' + (w' + w^2 - r)*N = 0.
func liouvillianPolynomials(w, r ratPart) [][]*big.Rat {
	first := w.times(big.NewRat(2, 1))
	zeroth := w.deriv().add(w.mul(w)).add(r.times(big.NewRat(-1, 1)))
	common := dsRPMul(first.den, zeroth.den)
	return dsolvePolynomialSolutions(common, dsRPMul(first.num, zeroth.den), dsRPMul(zeroth.num, first.den))
}

// polyFactorsOf are the monic irreducible factors of den with their multiplicities.
func polyFactorsOf(den []*big.Rat) (factors [][]*big.Rat, orders []int, ok bool) {
	if len(den) < 2 {
		return nil, nil, true
	}
	irreducible, err := cvFactorQ(den)
	if err != nil {
		return nil, nil, false
	}
	seen := map[string]bool{}
	for _, f := range irreducible {
		g := dsRPMonic(f)
		if len(g) < 2 || seen[dsRPKey(g)] {
			continue
		}
		seen[dsRPKey(g)] = true
		order, rest := 0, den
		for {
			q, rem := dsRPDivMod(rest, g)
			if len(rem) > 0 {
				break
			}
			rest, order = q, order+1
		}
		factors, orders = append(factors, g), append(orders, order)
	}
	return factors, orders, len(factors) <= liouvillianFactors
}

// doublePole is the coefficient b of 1/(x-c)^2 in r at every zero c of g, when it is one rational number.
func doublePole(r ratPart, g []*big.Rat) (*big.Rat, bool) {
	rest, _ := dsRPDivMod(r.den, dsRPMul(g, g))
	slope := dsRPDeriv(g)
	inverse, ok := dsRPInverse(dsRPRem(dsRPMul(rest, dsRPMul(slope, slope)), g), g)
	if !ok {
		return nil, false
	}
	b := dsRPTrim(dsRPRem(dsRPMul(r.num, inverse), g))
	return dsRPAt(b, 0), len(b) <= 1
}

// liouvillianPlaces are the choices at the poles of r.
func liouvillianPlaces(r ratPart) ([][]liouvillianChoice, bool) {
	factors, orders, ok := polyFactorsOf(r.den)
	if !ok {
		return nil, false
	}
	var out [][]liouvillianChoice
	for i, g := range factors {
		degree := int64(len(g) - 1)
		choice := func(exponent *big.Rat) liouvillianChoice {
			return liouvillianChoice{logDerivativeOf(g).times(exponent), exponent, degree}
		}
		switch order := orders[i]; {
		case order == 1:
			out = append(out, []liouvillianChoice{choice(big.NewRat(1, 1))})
		case order == 2:
			b, ok := doublePole(r, g)
			if !ok {
				return nil, false
			}
			exponents, ok := kovacicExponents(b)
			if !ok {
				return nil, false
			}
			var choices []liouvillianChoice
			for _, e := range exponents {
				choices = append(choices, choice(e))
			}
			out = append(out, choices)
		case order%2 == 1 || degree > 1:
			return nil, false
		default:
			v := order / 2
			at := new(big.Rat).Neg(g[0])
			rest, _ := dsRPDivMod(r.den, polyPower(g, order))
			series := seriesQuotient(shiftedPoly(r.num, at), shiftedPoly(rest, at), v+1)
			root, ok := seriesRoot(series, v)
			if !ok {
				return nil, false
			}
			// root[0..v-2] belong to t^(-v)..t^(-2); b is what r has at t^(-v-1) beyond the square of that.
			b := new(big.Rat).Set(series[v-1])
			for j := range v - 1 {
				if k := v - 1 - j; k <= v-2 {
					b.Sub(b, new(big.Rat).Mul(root[j], root[k]))
				}
			}
			ratio := b.Quo(b, root[0])
			part := ratPartInt(0)
			for j := range v - 1 {
				part = part.add(ratPart{dsRPTrim([]*big.Rat{root[j]}), polyPower(g, v-j)}.reduced())
			}
			var choices []liouvillianChoice
			for _, sign := range []int64{1, -1} {
				e := new(big.Rat).Mul(ratio, big.NewRat(sign, 1))
				e.Add(e, big.NewRat(int64(v), 1)).Mul(e, halfRat)
				c := choice(e)
				c.part = c.part.add(part.times(big.NewRat(sign, 1)))
				choices = append(choices, c)
			}
			out = append(out, choices)
		}
	}
	return out, true
}

// kovacicExponents are (1 +- sqrt(1+4*b))/2, when they are rational.
func kovacicExponents(b *big.Rat) ([]*big.Rat, bool) {
	d := new(big.Rat).Add(big.NewRat(1, 1), new(big.Rat).Mul(big.NewRat(4, 1), b))
	if d.Sign() < 0 {
		return nil, false
	}
	root, exact := ratSqrtIfPerfectSquare(d)
	if !exact {
		return nil, false
	}
	up := new(big.Rat).Add(big.NewRat(1, 1), root)
	down := new(big.Rat).Sub(big.NewRat(1, 1), root)
	if root.Sign() == 0 {
		return []*big.Rat{up.Mul(up, halfRat)}, true
	}
	return []*big.Rat{up.Mul(up, halfRat), down.Mul(down, halfRat)}, true
}

// liouvillianInfinity are the choices at infinity.
func liouvillianInfinity(r ratPart) ([]liouvillianChoice, bool) {
	order := len(r.den) - len(r.num)
	lead := new(big.Rat).Quo(r.num[len(r.num)-1], r.den[len(r.den)-1])
	none := ratPartInt(0)
	switch {
	case order > 2:
		return []liouvillianChoice{{none, new(big.Rat), 1}, {none, big.NewRat(1, 1), 1}}, true
	case order == 2:
		exponents, ok := kovacicExponents(lead)
		var out []liouvillianChoice
		for _, e := range exponents {
			out = append(out, liouvillianChoice{none, e, 1})
		}
		return out, ok
	case order%2 != 0:
		return nil, false
	}
	v := -order / 2
	reversed := func(p []*big.Rat) []*big.Rat {
		out := slices.Clone(p)
		slices.Reverse(out)
		return out
	}
	series := seriesQuotient(reversed(r.num), reversed(r.den), v+2) // r = x^(2v)*(series[0] + series[1]/x + ...)
	root, ok := seriesRoot(series, v+1)
	if !ok {
		return nil, false
	}
	b := new(big.Rat).Set(series[v+1]) // of x^(v-1)
	for j := 1; j <= v; j++ {
		b.Sub(b, new(big.Rat).Mul(root[j], root[v+1-j]))
	}
	ratio := b.Quo(b, root[0])
	poly := make([]*big.Rat, v+1)
	for j := range poly {
		poly[v-j] = root[j]
	}
	var out []liouvillianChoice
	for _, sign := range []int64{1, -1} {
		e := new(big.Rat).Mul(ratio, big.NewRat(sign, 1))
		e.Sub(e, big.NewRat(int64(v), 1)).Mul(e, halfRat)
		out = append(out, liouvillianChoice{ratPart{dsRPTrim(slices.Clone(poly)), dsRPInt(1)}.times(big.NewRat(sign, 1)), e, 1})
	}
	return out, true
}

// ---- the second solution ----

// liouvillianSecond completes one solution y1 = N*E, E = exp(int(w - p/2)): y = E*u gives an equation for u that the polynomial N
// solves, and dsolveSecondSolution finds its second solution.
func liouvillianSecond(p, half ratPart, h hyperexponential, x string) (basis, where []string, err error) {
	e := h.w.add(half)
	weight, conditions, ok := weightOf(e, x)
	if !ok {
		return nil, nil, errPolynomialShape
	}
	basis = []string{dsolveTimes(dsolvePolyText(h.N, x), weight)}
	inner := p.add(e.times(big.NewRat(2, 1)))
	second, _, more, err := dsolveSecondSolution(inner.den, inner.num, h.N, x)
	if err != nil {
		return basis, nil, err
	}
	basis = append(basis, liouvillianProduct(second, weight, x))
	where = append(conditions, more...)
	slices.Sort(where)
	return basis, slices.Compact(where), nil
}

// liouvillianProduct is sum*weight, term by term, so that exp(-x^2)*exp(x^2/2) is written exp(-x^2/2).
func liouvillianProduct(sum, weight, x string) string {
	if weight == "" {
		return sum
	}
	whole := dsolveWrapSumOnly(sum) + "*" + weight
	e, err := parseStandaloneExpr(sum)
	if err != nil {
		return whole
	}
	var terms []string
	for _, t := range dsolveAdditiveTermsAST(e) {
		terms = append(terms, "("+dsolveSimplifiedText("("+ast.Format(t)+")*"+weight, x)+")")
	}
	text := strings.Join(terms, " + ")
	if tidy, ok := dsolveTidySum(text, x); ok {
		text = tidy
	}
	if !dsolveExprIsZero("("+text+")-("+whole+")", x) {
		return whole
	}
	return text
}

// ---- case 2 ----

// liouvillianCase2 is the pair sqrt(u)*exp(+-sqrt(c)/2*int(1/u)), times exp(int(half)).
func liouvillianCase2(r, half ratPart, x string) (basis, where []string, ok bool) {
	if r.isZero() {
		return nil, nil, false
	}
	factors, orders, ok := polyFactorsOf(r.den)
	if !ok {
		return nil, nil, false
	}
	choices := make([][]int64, len(factors))
	double := func(b *big.Rat) []int64 { // 2, 2 +- 2*sqrt(1+4b), the integers among them
		out := []int64{2}
		d := new(big.Rat).Add(big.NewRat(4, 1), new(big.Rat).Mul(big.NewRat(16, 1), b))
		if d.Sign() > 0 {
			if root, exact := ratSqrtIfPerfectSquare(d); exact && root.IsInt() && root.Num().IsInt64() {
				out = append(out, 2+root.Num().Int64(), 2-root.Num().Int64())
			}
		}
		return out
	}
	for i, g := range factors {
		switch orders[i] {
		case 1:
			choices[i] = []int64{4}
		case 2:
			choices[i] = []int64{2}
			if b, rational := doublePole(r, g); rational {
				choices[i] = double(b)
			}
		default:
			choices[i] = []int64{int64(orders[i])}
		}
	}
	order := len(r.den) - len(r.num)
	infinity := []int64{int64(order)}
	if order > 2 {
		infinity = []int64{0, 2, 4}
	} else if order == 2 {
		infinity = double(new(big.Rat).Quo(r.num[len(r.num)-1], r.den[len(r.den)-1]))
	}
	picked := make([]int64, len(factors))
	var walk func(i int, sum int64) bool
	walk = func(i int, sum int64) bool {
		if i < len(factors) {
			for _, e := range choices[i] {
				picked[i] = e
				if walk(i+1, sum+e*int64(len(factors[i])-1)) {
					return true
				}
			}
			return false
		}
		for _, e := range infinity {
			if degree := e - sum; degree >= 0 && degree%2 == 0 && degree/2 <= dsolvePolynomialMaxDegree {
				theta := ratPartInt(0)
				for j, g := range factors {
					theta = theta.add(logDerivativeOf(g).times(big.NewRat(picked[j], 2)))
				}
				if N, found := case2Polynomial(theta, r, int(degree/2)); found {
					if basis, where, ok = case2Solutions(theta, r, half, N, x); ok {
						return true
					}
				}
			}
		}
		return false
	}
	return basis, where, walk(0, 0)
}

// case2Polynomial is a polynomial N of the given degree with
//
//	N''' + 3*t*N'' + (3*t^2 + 3*t' - 4*r)*N' + (t'' + 3*t*t' + t^3 - 4*r*t - 2*r')*N = 0.
func case2Polynomial(t, r ratPart, degree int) ([]*big.Rat, bool) {
	three, d := big.NewRat(3, 1), t.deriv()
	square := t.mul(t)
	coefficients := []ratPart{
		d.deriv().add(t.mul(d).times(three)).add(square.mul(t)).add(r.mul(t).times(big.NewRat(-4, 1))).add(r.deriv().times(big.NewRat(-2, 1))),
		square.times(three).add(d.times(three)).add(r.times(big.NewRat(-4, 1))),
		t.times(three),
		ratPartInt(1),
	}
	common := dsRPInt(1)
	for _, c := range coefficients {
		q, _ := dsRPDivMod(c.den, dsRPGCD(common, c.den))
		common = dsRPMul(common, q)
	}
	images := make([][]*big.Rat, degree+1)
	rows := 0
	for n := range images {
		derivative := dsRPMonomial(big.NewRat(1, 1), n)
		for _, c := range coefficients {
			factor, _ := dsRPDivMod(common, c.den)
			images[n] = dsRPAdd(images[n], dsRPMul(dsRPMul(factor, c.num), derivative))
			derivative = dsRPDeriv(derivative)
		}
		rows = max(rows, len(images[n]))
	}
	m := make([][]*big.Rat, max(rows, 1))
	for i := range m {
		m[i] = make([]*big.Rat, degree+1)
		for n := range images {
			m[i][n] = new(big.Rat).Set(dsRPAt(images[n], i))
		}
	}
	for _, v := range rationalNullspaceBasis(m) {
		if v = dsRPTrim(v); len(v) == degree+1 {
			return dsRPPrimitive(v), true
		}
	}
	return nil, false
}

func case2Solutions(theta, r, half ratPart, N []*big.Rat, x string) (basis, where []string, ok bool) {
	v := theta.add(logDerivativeOf(N))
	D := r.times(big.NewRat(4, 1)).add(v.mul(v).times(big.NewRat(-1, 1))).add(v.deriv().times(big.NewRat(-2, 1)))
	if D.isZero() {
		return nil, nil, false
	}
	factors, exponential, pole, ok := dsolveWeight(v.den, dsRPNeg(v.num))
	if !ok || pole != nil || len(exponential) > 0 {
		return nil, nil, false
	}
	// u = prod f^e, and c = u^2*D is a constant.
	c := D
	for _, f := range factors {
		twice := new(big.Rat).Mul(f.exponent, big.NewRat(2, 1))
		if !twice.IsInt() {
			return nil, nil, false
		}
		n := int(twice.Num().Int64())
		power := ratPart{polyPower(f.poly, max(n, -n)), dsRPInt(1)}
		if n < 0 {
			power = ratPart{power.den, power.num}
		}
		c = c.mul(power)
		if d := dsolvePositiveText(f.poly, x); d != "" && f.exponent.Sign() != 0 {
			where = append(where, d)
		}
	}
	if len(c.num) != 1 || len(c.den) != 1 {
		return nil, nil, false
	}
	inverse := slices.Clone(factors)
	for i := range inverse {
		inverse[i].exponent = new(big.Rat).Neg(inverse[i].exponent)
	}
	integral, ok := dsolveTimedAntiderivative(dsolveTimes("1", dsolveWeightText(inverse, nil, x)), x)
	if !ok {
		return nil, nil, false
	}
	outside, more, ok := weightOf(v.times(halfRat).add(half), x)
	if !ok {
		return nil, nil, false
	}
	size := new(big.Rat).Quo(c.num[0], new(big.Rat).Mul(big.NewRat(4, 1), c.den[0]))
	root, exact := dsSqrtRat(new(big.Rat).Abs(size))
	if exact != nil {
		root = formatRat(exact)
	}
	angle := dsolveSimplifiedText("("+root+")*("+integral+")", x)
	for _, f := range [2][2]string{{"exp(" + angle + ")", "cos(" + angle + ")"}, {"exp(-(" + angle + "))", "sin(" + angle + ")"}} {
		text := f[0]
		if size.Sign() < 0 {
			text = f[1]
		} else if strings.HasPrefix(text, "exp(-") {
			text = "exp(" + dsolveSimplifiedText("-("+angle+")", x) + ")"
		}
		if outside != "" {
			text = dsolveTimes(text, outside)
		}
		basis = append(basis, text)
	}
	where = append(where, more...)
	slices.Sort(where)
	return basis, slices.Compact(where), true
}

// ---- power series over Q ----

func polyPower(p []*big.Rat, n int) []*big.Rat {
	out := dsRPInt(1)
	for range n {
		out = dsRPMul(out, p)
	}
	return out
}

// shiftedPoly is p(x + at).
func shiftedPoly(p []*big.Rat, at *big.Rat) []*big.Rat {
	var out []*big.Rat
	step := []*big.Rat{at, big.NewRat(1, 1)}
	for i := len(p) - 1; i >= 0; i-- {
		out = dsRPAdd(dsRPMul(out, step), []*big.Rat{p[i]})
	}
	return dsRPTrim(out)
}

// seriesQuotient is a/b to n terms, for b(0) != 0.
func seriesQuotient(a, b []*big.Rat, n int) []*big.Rat {
	out := make([]*big.Rat, n)
	for i := range out {
		sum := new(big.Rat).Set(dsRPAt(a, i))
		for j := range i {
			sum.Sub(sum, new(big.Rat).Mul(out[j], dsRPAt(b, i-j)))
		}
		out[i] = sum.Quo(sum, b[0])
	}
	return out
}

// seriesRoot is the square root of a series to n terms, when its first coefficient is a rational square.
func seriesRoot(a []*big.Rat, n int) ([]*big.Rat, bool) {
	if a[0].Sign() <= 0 {
		return nil, false
	}
	first, exact := ratSqrtIfPerfectSquare(a[0])
	if !exact {
		return nil, false
	}
	out := []*big.Rat{first}
	for i := 1; i < n; i++ {
		sum := new(big.Rat).Set(a[i])
		for j := 1; j < i; j++ {
			sum.Sub(sum, new(big.Rat).Mul(out[j], out[i-j]))
		}
		out = append(out, sum.Quo(sum, new(big.Rat).Mul(big.NewRat(2, 1), first)))
	}
	return out, true
}
