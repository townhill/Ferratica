package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strings"
	"time"

	"ferratica/ast"
)

// Homogeneous linear equations of the second order that a polynomial solves,
//
//	P*y'' + Q*y' + R*y = 0,    P, Q, R polynomials over Q (a common denominator is multiplied out).
//
// The first solution. Let m be the largest of deg P - 2, deg Q - 1 and deg R, and p, q, r the coefficients of x^(m+2) in P, of
// x^(m+1) in Q and of x^m in R. The coefficient of x^(n+m) in L[x^n + ...] is p*n*(n-1) + q*n + r, so that the degree n of a
// polynomial solution is a root of it. The coefficients then solve a linear system.
//
// The second solution is y1*int(W/y1^2) with W = exp(-int(Q/P)) (Kreyszig, Advanced Engineering Mathematics, 10th ed.,
// sec. 2.1 (9), as in dsolve_reduction.go). The integral is reduced in the manner of Hermite, with W'/W = -Q/P:
//
//	W/y1^2 = d/dx (P*S*W/y1) + V*W,    S = -1/(P*y1') mod y1,
//	V = ((1 + P*S*y1')/y1 - P'*S - P*S' + Q*S)/y1.
//
// A zero of y1 where P is not 0 is simple, as y1 and y1' vanish together only for y1 = 0, and the second solution has no
// logarithm there, so that V is a polynomial when gcd(P, y1) = 1. This is checked, not assumed. W = F*U with the factors of W
// that have a positive whole exponent in F, T is the product of the factors of U, and the degree of V*F is lowered with
// d/dx (B*T*U) = (T*B' + (T' + T*U'/U)*B)*U for B = b*x^j. In the end
//
//	y2 = T*U*A + y1*int(V*F*U),    A = (P/T)*F*S + B*y1.
//
// When gcd(P, y1) != 1, or the exponent of W has a pole, the integral goes to
// the general integrator. The caller checks every printed solution against the equation as it was entered.

// dsolvePolynomialMaxDegree bounds the degree of the polynomial solutions looked for (CLAUDE.md §7): the linear system has one
// unknown for each coefficient. A solution of a higher degree is not found, and the equation is declined.
const dsolvePolynomialMaxDegree = 100

var errPolynomialShape = errors.New("not of this form")

// dsolveSolvePolynomial solves the equation when a polynomial does. When only the first solution is found, known is that
// solution and reason says so; ok is then false.
func dsolveSolvePolynomial(ctx dsolveContext, part dsolveLinearComponent, classifyOnly bool) (out, known, reason string, ok bool) {
	x := ctx.Variable
	if part.coeffs[2] == nil || part.free != nil && !symbolicIsZero(dsolveFreeText(part, x)) {
		return "", "", "", false
	}
	P, Q, R, ok := dsolvePolynomialCoefficients(part, x)
	if !ok {
		return "", "", "", false
	}
	found := dsolvePolynomialSolutions(P, Q, R)
	if len(found) == 0 {
		return "", "", "", false
	}
	fields := []string{"type = polynomial_solution_linear", "order = 2", "linear = true"}
	if classifyOnly {
		return formatBlumFields(append(fields, "solution = not_requested")...), "", "", true
	}
	basis, where := []string{dsolvePolyText(found[0], x)}, []string(nil)
	if len(found) > 1 {
		basis = append(basis, dsolvePolyText(found[1], x))
	} else {
		second, wronskian, conditions, err := dsolveSecondSolution(P, Q, found[0], x)
		if err != nil {
			return "", basis[0], fmt.Sprintf("%s = %s is a solution, but no closed form was found for the integral of the second one, %s*int(exp(-int(%s))/(%s)^2)",
				ctx.DepName, basis[0], dsolveWrapSumOnly(basis[0]), dsolvePolyQuotientText(Q, P, x), basis[0]), false
		}
		basis, where = append(basis, second), conditions
		if wronskian != "" {
			fields = append(fields, "wronskian = "+wronskian)
		}
	}
	wrapped := []string{dsolveWrapSumOnly(basis[0]), dsolveWrapSumOnly(basis[1])}
	hom := dsolveCCLinearCombination(wrapped)
	fields = append(fields, "homogeneous_basis = "+formatStringList(basis), "homogeneous_solution = "+hom)
	if len(where) > 0 {
		fields = append(fields, "valid_where = "+strings.Join(where, " and "))
	}
	return formatBlumFields(append(fields, "general_solution = "+ctx.DepName+" = "+hom)...), "", "", true
}

// dsolvePolynomialCoefficients are the coefficients without a common denominator and a common factor.
func dsolvePolynomialCoefficients(part dsolveLinearComponent, variable string) (P, Q, R []*big.Rat, ok bool) {
	var num, den [3][]*big.Rat
	for k := range num {
		num[k], den[k] = nil, dsRPInt(1)
		if part.coeffs[k] == nil {
			continue
		}
		var err error
		if num[k], den[k], err = dsRPQuotientFromAST(part.coeffs[k], variable); err != nil {
			return nil, nil, nil, false
		}
	}
	common := dsRPInt(1)
	for _, d := range den {
		q, _ := dsRPDivMod(d, dsRPGCD(common, d))
		common = dsRPMul(common, q)
	}
	var factor []*big.Rat
	for k := range num {
		q, _ := dsRPDivMod(common, den[k])
		num[k] = dsRPMul(num[k], q)
		factor = dsRPGCD(factor, num[k])
	}
	if len(num[2]) == 0 {
		return nil, nil, nil, false
	}
	for k := range num {
		num[k], _ = dsRPDivMod(num[k], factor)
	}
	return num[2], num[1], num[0], true
}

// dsolvePolynomialSolutions is a basis of the polynomials that solve the equation, up to dsolvePolynomialMaxDegree, the lowest
// degree first.
func dsolvePolynomialSolutions(P, Q, R []*big.Rat) [][]*big.Rat {
	m := max(max(len(P)-3, len(Q)-2), len(R)-1)
	p, q, r := dsRPAt(P, m+2), dsRPAt(Q, m+1), dsRPAt(R, m)
	bound := -1
	for n := int64(0); n <= dsolvePolynomialMaxDegree; n++ {
		sum := new(big.Rat).Mul(p, big.NewRat(n*(n-1), 1))
		sum.Add(sum, new(big.Rat).Mul(q, big.NewRat(n, 1)))
		if sum.Add(sum, r).Sign() == 0 {
			bound = int(n)
		}
	}
	if bound < 0 {
		return nil
	}
	rows := make([][]*big.Rat, bound+m+3)
	for i := range rows {
		rows[i] = make([]*big.Rat, bound+1)
		for j := range rows[i] {
			rows[i][j] = new(big.Rat)
		}
	}
	for n := 0; n <= bound; n++ {
		power := dsRPMonomial(big.NewRat(1, 1), n)
		first := dsRPDeriv(power)
		image := dsRPAdd(dsRPAdd(dsRPMul(P, dsRPDeriv(first)), dsRPMul(Q, first)), dsRPMul(R, power))
		for i, c := range image {
			rows[i][n].Set(c)
		}
	}
	var out [][]*big.Rat
	for _, v := range rationalNullspaceBasis(rows) {
		if v = dsRPTrim(v); len(v) > 0 {
			out = append(out, dsRPPrimitive(v))
		}
	}
	if len(out) == 2 && len(out[0]) > len(out[1]) {
		out[0], out[1] = out[1], out[0]
	}
	return out
}

// dsolveWeightFactor is one factor of W = exp(-int(Q/P)): poly, positive where the solution is written, to the power exponent.
type dsolveWeightFactor struct {
	poly     []*big.Rat
	exponent *big.Rat
}

// dsolveSecondSolution is a solution y2 independent of y1, the Wronskian y1*y2' - y1'*y2 when it is known, and the conditions
// under which the logarithms and powers of y2 are real.
func dsolveSecondSolution(P, Q, y1 []*big.Rat, x string) (y2, wronskian string, where []string, err error) {
	factors, exponential, pole, ok := dsolveWeight(P, Q)
	if !ok {
		return "", "", nil, errPolynomialShape
	}
	if pole != nil {
		return dsolveSecondByIntegrator(P, Q, y1, x)
	}
	// The Hermite step.
	d1 := dsRPDeriv(y1)
	inverse, ok := dsRPInverse(dsRPMul(P, d1), y1)
	if !ok {
		return dsolveSecondByIntegrator(P, Q, y1, x)
	}
	S := dsRPNeg(inverse)
	exact := func(a, b []*big.Rat) []*big.Rat {
		q, r := dsRPDivMod(a, b)
		if len(r) > 0 {
			ok = false
		}
		return q
	}
	V := exact(dsRPAdd(dsRPInt(1), dsRPMul(dsRPMul(P, S), d1)), y1)
	V = dsRPAdd(V, dsRPNeg(dsRPDeriv(dsRPMul(P, S))))
	V = exact(dsRPAdd(V, dsRPMul(Q, S)), y1)
	// W = F*U, and T.
	F, T := dsRPInt(1), dsRPInt(1)
	whole := dsolveWeightText(factors, exponential, x)
	for i, f := range factors {
		if f.exponent.IsInt() && f.exponent.Sign() > 0 {
			for range f.exponent.Num().Int64() {
				F = dsRPMul(F, f.poly)
			}
			factors[i].exponent = new(big.Rat)
		} else if f.exponent.Sign() != 0 {
			T = dsRPMul(T, f.poly)
		}
	}
	slope := dsRPAdd(dsRPDeriv(T), dsRPMul(T, dsRPDeriv(exponential))) // T' + T*U'/U
	for _, f := range factors {
		if f.exponent.Sign() != 0 {
			slope = dsRPAdd(slope, dsRPMul(dsRPMul(exact(T, f.poly), dsRPDeriv(f.poly)), []*big.Rat{f.exponent}))
		}
	}
	V, slope = dsRPTrim(dsRPMul(V, F)), dsRPTrim(slope)
	A := dsRPMul(dsRPMul(exact(P, T), F), S)
	if !ok {
		return dsolveSecondByIntegrator(P, Q, y1, x)
	}
	// Lower the degree of V.
	for j := len(V); j >= 0; j-- {
		power := dsRPMonomial(big.NewRat(1, 1), j)
		image := dsRPTrim(dsRPAdd(dsRPMul(T, dsRPDeriv(power)), dsRPMul(slope, power)))
		if len(image) == 0 {
			continue
		}
		c := new(big.Rat).Quo(dsRPAt(V, len(image)-1), image[len(image)-1])
		if c.Sign() == 0 {
			continue
		}
		V = dsRPTrim(dsRPAdd(V, dsRPMul(dsRPMonomial(new(big.Rat).Neg(c), 0), image)))
		A = dsRPTrim(dsRPAdd(A, dsRPMul(dsRPMonomial(c, j), y1)))
	}
	outside := make([]dsolveWeightFactor, 0, len(factors)) // T*U
	for _, f := range factors {
		e := new(big.Rat)
		if f.exponent.Sign() != 0 {
			e.Add(f.exponent, big.NewRat(1, 1))
		}
		outside = append(outside, dsolveWeightFactor{poly: f.poly, exponent: e})
	}
	weight := dsolveWeightText(outside, exponential, x)

	var integral dsolveIntegralText
	unit := big.NewRat(1, 1)
	if len(V) > 0 {
		if unit = dsRPContent(V); V[len(V)-1].Sign() < 0 {
			unit.Neg(unit)
		}
		V = dsRPMul(V, []*big.Rat{new(big.Rat).Inv(unit)})
		if integral, ok = dsolveWeightIntegral(V, factors, exponential, x); !ok {
			return "", "", nil, errPolynomialShape
		}
		unit.Mul(unit, integral.number)
	}
	// y2/unit without fractions in its polynomial.
	A = dsRPMul(A, []*big.Rat{new(big.Rat).Inv(unit)})
	times := big.NewRat(1, 1)
	if integral.function == "" {
		if len(A) == 0 {
			return "", "", nil, errPolynomialShape
		}
		last := A[len(A)-1]
		A = dsRPPrimitive(A)
		times.Quo(A[len(A)-1], last)
	} else {
		for _, c := range A {
			if g := new(big.Rat).Mul(c, times); !g.IsInt() {
				times.Mul(times, new(big.Rat).SetInt(g.Denom()))
			}
		}
		A = dsRPMul(A, []*big.Rat{times})
	}
	var first, rest string
	if len(A) > 0 {
		first = dsolveTimes(dsolvePolyText(A, x), weight)
	}
	if integral.function != "" {
		rest = dsolveTimes(dsolvePolyText(y1, x), integral.function)
		constant, factor := integral.constant, times
		if head, tail, found := strings.Cut(constant, ")/"); found { // 2*sqrt(pi)/2 is sqrt(pi)
			if n, ok := new(big.Rat).SetString(tail); ok && new(big.Rat).Quo(times, n).IsInt() {
				constant, factor = head+")", new(big.Rat).Quo(times, n)
			}
		}
		if constant != "" {
			rest = constant + "*" + rest
		}
		if factor.Cmp(big.NewRat(1, 1)) != 0 {
			rest = factor.RatString() + "*" + rest
		}
	}
	if weight == "" { // the logarithm before the polynomial
		first, rest = rest, first
	}
	text := first
	switch {
	case first == "":
		text = rest
	case strings.HasPrefix(rest, "-") && (weight != "" || len(dsRPTrimLow(A)) == 1):
		text += " - " + rest[1:]
	case rest != "":
		text += " + " + rest
	}
	for i, f := range factors {
		if integral.region || !outside[i].exponent.IsInt() || !f.exponent.IsInt() {
			if c := dsolvePositiveText(f.poly, x); c != "" {
				where = append(where, c)
			}
		}
	}
	slices.SortStableFunc(where, func(a, b string) int { // the lower bound first
		return strings.Compare(strings.TrimLeft(b[len(x):], " "), strings.TrimLeft(a[len(x):], " "))
	})
	return text, dsolveTimes(formatRat(times.Quo(times, unit)), whole), where, nil
}

// dsolveWeight writes W = exp(-int(Q/P)) as a product of powers of the irreducible factors of P, exp(exponential) and, when Q/P has
// a multiple pole, exp(pole[0]/pole[1]). ok is false when a residue of Q/P is not rational: W is then no such product.
//
// With q/p the proper part of Q/P in lowest terms, D = gcd(p, p') and p = D*r, there are unique B and C with deg B < deg D,
// deg C < deg r and q/p = (B/D)' + C/r (the Hermite reduction of a rational function; Bronstein, Symbolic Integration I,
// sec. 2.2). (B/D)' = (B'*D - B*D')/D^2 and D divides D'*r, so that q = B'*r - B*(D'*r/D) + C*D is a linear system.
func dsolveWeight(P, Q []*big.Rat) (factors []dsolveWeightFactor, exponential []*big.Rat, pole [][]*big.Rat, ok bool) {
	common := dsRPGCD(P, Q)
	p, _ := dsRPDivMod(P, common)
	q, _ := dsRPDivMod(Q, common)
	whole, q := dsRPDivMod(q, p)
	r, C := p, q
	if D := dsRPGCD(p, dsRPDeriv(p)); len(D) > 1 {
		r, _ = dsRPDivMod(p, D)
		inner, _ := dsRPDivMod(dsRPMul(dsRPDeriv(D), r), D)
		n, d := len(p)-1, len(D)-1
		rows := make([][]*big.Rat, n)
		for i := range rows {
			rows[i] = make([]*big.Rat, n)
		}
		for j := range n {
			column := dsRPMul(dsRPMonomial(big.NewRat(1, 1), j-min(j, d)), D)
			if j < d {
				power := dsRPMonomial(big.NewRat(1, 1), j)
				column = dsRPAdd(dsRPMul(dsRPDeriv(power), r), dsRPNeg(dsRPMul(power, inner)))
			}
			for i := range rows {
				rows[i][j] = new(big.Rat).Set(dsRPAt(column, i))
			}
		}
		right := make([]*big.Rat, n)
		for i := range right {
			right[i] = new(big.Rat).Set(dsRPAt(q, i))
		}
		solution, solved := solveRatLinearSystemQRQ(rows, right)
		if !solved || len(solution) != n {
			return nil, nil, nil, false
		}
		pole = [][]*big.Rat{dsRPNeg(dsRPTrim(solution[:d])), D}
		C = dsRPTrim(solution[d:])
	}
	if len(P) > 1 {
		irreducible, err := cvFactorQ(P)
		if err != nil {
			return nil, nil, nil, false
		}
		for _, f := range irreducible {
			factor := dsolveWeightFactor{poly: dsRPPositiveNearZero(dsRPPrimitive(f)), exponent: new(big.Rat)}
			if len(C) > 0 && len(dsRPRem(r, f)) == 0 {
				inverse, ok := dsRPInverse(dsRPRem(dsRPDeriv(r), f), f)
				if !ok {
					return nil, nil, nil, false
				}
				residue := dsRPRem(dsRPMul(C, inverse), f)
				if len(residue) > 1 {
					return nil, nil, nil, false
				}
				factor.exponent.Neg(dsRPAt(residue, 0))
			}
			factors = append(factors, factor)
		}
	}
	exponential = make([]*big.Rat, len(whole)+1)
	exponential[0] = new(big.Rat)
	for i, c := range whole {
		exponential[i+1] = new(big.Rat).Quo(c, big.NewRat(-int64(i+1), 1))
	}
	return factors, dsRPTrim(exponential), pole, true
}

// dsolveIntegralText is number*constant*function; constant holds what is not rational and may be empty. region says that it is
// real only where the factors of the weight are positive.
type dsolveIntegralText struct {
	number             *big.Rat
	constant, function string
	region             bool
}

// dsolveWeightIntegral is int(V*U).
func dsolveWeightIntegral(V []*big.Rat, factors []dsolveWeightFactor, exponential []*big.Rat, x string) (dsolveIntegralText, bool) {
	plain := true
	var single []dsolveWeightFactor
	for _, f := range factors {
		if f.exponent.Sign() != 0 {
			plain, single = false, append(single, f)
		}
	}
	if plain && len(V) == 1 && len(exponential) == 3 {
		constant, function := dsolveGaussText(exponential, x)
		return dsolveIntegralText{number: V[0], constant: constant, function: function}, true
	}
	if text, number, ok := dsolveLogarithms(V, factors, exponential, x); ok {
		return dsolveIntegralText{number: number, function: text, region: true}, true
	}
	if len(single) == 1 && len(V) == 1 && len(exponential) == 0 && len(single[0].poly) == 3 && single[0].exponent.Cmp(big.NewRat(-1, 1)) == 0 {
		out := dsolveQuadraticIntegral(single[0].poly, x)
		out.number.Mul(out.number, V[0])
		return out, true
	}
	text, ok := dsolveTimedAntiderivative(dsolveTimes(dsolvePolyText(V, x), dsolveWeightText(factors, exponential, x)), x)
	if !ok {
		return dsolveIntegralText{}, false
	}
	return dsolveIntegralText{number: big.NewRat(1, 1), function: dsolveWrapSumOnly(text), region: !plain}, true
}

// dsolveQuadraticIntegral is int(1/f) for an irreducible f = a*x^2 + b*x + c. With h = a*x + b/2 and d = b^2/4 - a*c, f = (h^2 - d)/a:
// arctan(h/sqrt(-d))/sqrt(-d) for d < 0, and log((sqrt(d) - h)/(sqrt(d) + h))/(2*sqrt(d)) for d > 0 and a < 0, where f > 0
// between its zeros. For d > 0 and a > 0 the logarithm of (h - sqrt(d))/(h + sqrt(d)) is written with h > 0 at x = 0.
func dsolveQuadraticIntegral(f []*big.Rat, x string) dsolveIntegralText {
	h := []*big.Rat{new(big.Rat).Mul(f[1], halfRat), f[2]}
	d := new(big.Rat).Mul(h[0], h[0])
	d.Sub(d, new(big.Rat).Mul(f[0], f[2]))
	scale := big.NewRat(1, 1)
	if !h[0].IsInt() { // 2*h and 4*d are whole
		scale = big.NewRat(2, 1)
		h, d = dsRPMul(h, []*big.Rat{scale}), new(big.Rat).Mul(d, big.NewRat(4, 1))
	}
	size := new(big.Rat).Abs(d)
	text, root := dsSqrtRat(size)
	out := dsolveIntegralText{number: new(big.Rat).Inv(size), constant: text}
	if root != nil {
		out.number, out.constant = new(big.Rat).Inv(root), ""
	}
	out.number.Mul(out.number, scale)
	if d.Sign() < 0 {
		switch {
		case root != nil:
			out.function = "arctan(" + dsolvePolyText(dsRPMul(h, []*big.Rat{new(big.Rat).Inv(root)}), x) + ")"
		default:
			out.function = "arctan(" + dsolveWrapSumOnly(dsolvePolyText(h, x)) + "/" + dsWrapSum(text) + ")"
		}
		return out
	}
	out.number, out.region = out.number.Mul(out.number, halfRat), true
	if f[2].Sign() > 0 {
		if h[0].Sign() < 0 {
			h = dsRPNeg(h)
			out.function = "log((" + dsolvePolyText(h, x) + " + " + text + ")/(" + dsolvePolyText(h, x) + " - " + text + "))"
		} else {
			out.function = "log((" + dsolvePolyText(h, x) + " - " + text + ")/(" + dsolvePolyText(h, x) + " + " + text + "))"
		}
		return out
	}
	with := func(p []*big.Rat) string {
		s := dsolvePolyText(p, x)
		if strings.HasPrefix(s, "-") {
			return "(" + text + " - " + s[1:] + ")"
		}
		return "(" + text + " + " + s + ")"
	}
	out.function = "log(" + with(dsRPNeg(h)) + "/" + with(h) + ")"
	return out
}

// dsolvePolynomialIntegralTime bounds one general integral of this file (CLAUDE.md §7). An integral that is not found in this
// time leaves the equation declined, with y1 in the reason.
const dsolvePolynomialIntegralTime = 10 * time.Second

func dsolveTimedAntiderivative(integrand, x string) (string, bool) {
	outcome, err := IntegrateExpr(integrand, x, &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true,
		DisplayMode: AlgebraicLogDisplayExplicit, TimeLimit: dsolvePolynomialIntegralTime})
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
		return "", false
	}
	text := dsolveStripConstant(outcome.Formatted, x)
	// An antiderivative with a complex constant factor solves the equation, but it is no solution for real x.
	for _, at := range []float64{0.05, 0.3} {
		v, ok := systemValue(text, map[string]complex128{x: complex(at, 0)})
		w, ok2 := systemValue(integrand, map[string]complex128{x: complex(at, 0)})
		if ok && ok2 && math.Abs(imag(w)) < 1e-9 && math.Abs(imag(v)) > 1e-9*(1+math.Abs(real(v))) {
			return "", false
		}
	}
	if strings.TrimSpace(text) == "" || strings.Contains(text, "int(") {
		return "", false
	}
	if e, err := parseStandaloneExpr(text); err == nil {
		text = ast.Format(dsolveFoldConstants(e))
	}
	return text, true
}

// dsolveSecondByIntegrator is y1*int(W/y1^2) with the general integrator, for a W with a multiple pole in its exponent and for a
// y1 that vanishes where P does.
func dsolveSecondByIntegrator(P, Q, y1 []*big.Rat, x string) (y2, wronskian string, where []string, err error) {
	factors, exponential, pole, ok := dsolveWeight(P, Q)
	if !ok {
		return "", "", nil, errPolynomialShape
	}
	text := dsolveTimes("1", dsolveWeightText(factors, exponential, x))
	if pole != nil {
		text = "exp(" + dsolvePolyQuotientText(pole[0], pole[1], x) + ")*" + text
	}
	text = "(" + text + ")/" + dsWrapSum(dsolvePolyText(dsRPMul(y1, y1), x))
	integral, ok := dsolveTimedAntiderivative(dsolveSimplifiedText(text, x), x)
	if !ok {
		return "", "", nil, errPolynomialShape
	}
	e, err := parseStandaloneExpr(integral)
	if err != nil {
		return "", "", nil, err
	}
	var logarithms [][]*big.Rat
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil && call.Callee.Name == "log" && len(call.Args) == 1 {
			if num, den, err := dsRPQuotientFromAST(call.Args[0], x); err == nil {
				logarithms = append(logarithms, dsRPMul(num, den))
			}
		}
		return n
	})
	for _, f := range factors {
		needed := !f.exponent.IsInt()
		for _, l := range logarithms {
			needed = needed || len(dsRPRem(l, f.poly)) == 0
		}
		if c := dsolvePositiveText(f.poly, x); needed && c != "" {
			where = append(where, c)
		}
	}
	first := dsolvePolyText(y1, x)
	// The product term by term is shorter when the terms cancel y1: x*(log(x) + 1/x).
	if terms := dsolveAdditiveTermsAST(e); len(terms) > 1 {
		var b []string
		for _, t := range terms {
			b = append(b, "("+dsolveSimplifiedText("("+first+")*("+ast.Format(t)+")", x)+")")
		}
		if tidy, ok := dsolveTidySum(strings.Join(b, " + "), x); ok && len(tidy) < len(first)+len(integral)+3 {
			return tidy, "", where, nil
		}
	}
	return dsolveTimes(first, dsolveWrapSumOnly(integral)), "", where, nil
}

func dsolveSimplifiedText(text, x string) string {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	return simplifyStandaloneFormattedExpr(e, x)
}

// dsolveGaussText is int(exp(a*x^2 + b*x)) = sqrt(pi/(4*a))*exp(-b^2/(4*a))*erfi(sqrt(a)*(x + b/(2*a))), with erf for a < 0
// (NIST Handbook 7.2.1).
func dsolveGaussText(exponential []*big.Rat, x string) (constant, function string) {
	a, b := exponential[2], exponential[1]
	size := new(big.Rat).Abs(a)
	name := "erfi"
	if a.Sign() < 0 {
		name = "erf"
	}
	front := new(big.Rat).Inv(new(big.Rat).Mul(big.NewRat(4, 1), size))
	constant = "sqrt(pi)"
	if front.Num().Cmp(big.NewInt(1)) != 0 {
		constant = "sqrt(" + front.Num().String() + "*pi)"
	}
	if !front.IsInt() {
		constant = strings.TrimSuffix(constant, ")") + "/" + front.Denom().String() + ")"
	}
	if root, exact := ratSqrtIfPerfectSquare(front); exact {
		constant = "sqrt(pi)"
		if root.Num().Cmp(big.NewInt(1)) != 0 {
			constant += "*" + root.Num().String()
		}
		if !root.IsInt() {
			constant += "/" + root.Denom().String()
		}
	}
	shift := new(big.Rat).Quo(b, new(big.Rat).Mul(big.NewRat(2, 1), a))
	if b.Sign() != 0 {
		constant += "*exp(" + formatRat(new(big.Rat).Neg(new(big.Rat).Mul(a, new(big.Rat).Mul(shift, shift)))) + ")"
	}
	inner := dsRPTrim([]*big.Rat{shift, big.NewRat(1, 1)})
	argument := ""
	if root, exact := ratSqrtIfPerfectSquare(size); exact {
		argument = dsolvePolyText(dsRPMul(inner, []*big.Rat{root}), x)
	} else {
		argument = "sqrt(" + formatRat(size) + ")*" + dsWrapSum(dsolvePolyText(inner, x))
	}
	return constant, name + "(" + argument + ")"
}

// dsolveLogarithms integrates V*W when W is 1 over a product of different linear factors: the sum of V(r)/D'(r)*log(f) over the
// zeros r of the denominator D.
func dsolveLogarithms(V []*big.Rat, factors []dsolveWeightFactor, exponential []*big.Rat, x string) (string, *big.Rat, bool) {
	if len(exponential) > 0 {
		return "", nil, false
	}
	D := dsRPInt(1)
	var linear [][]*big.Rat
	for _, f := range factors {
		if f.exponent.Sign() == 0 {
			continue
		}
		if len(f.poly) != 2 || f.exponent.Cmp(big.NewRat(-1, 1)) != 0 {
			return "", nil, false
		}
		D, linear = dsRPMul(D, f.poly), append(linear, f.poly)
	}
	if len(linear) == 0 || len(V) >= len(D) {
		return "", nil, false
	}
	var residues []*big.Rat
	var kept [][]*big.Rat
	for _, f := range linear {
		root := new(big.Rat).Neg(new(big.Rat).Quo(f[0], f[1]))
		if c := new(big.Rat).Quo(evalPolyAtRat(V, root), evalPolyAtRat(dsRPDeriv(D), root)); c.Sign() != 0 {
			residues, kept = append(residues, c), append(kept, f)
		}
	}
	if len(kept) == 2 && new(big.Rat).Add(residues[0], residues[1]).Sign() == 0 {
		up, down := kept[0], kept[1]
		number := residues[0]
		if up[1].Sign() < 0 && down[1].Sign() > 0 {
			up, down, number = down, up, residues[1]
		}
		return "log(" + dsWrapSum(dsolvePolyText(up, x)) + "/" + dsWrapSum(dsolvePolyText(down, x)) + ")", number, true
	}
	number := dsRPContent(residues)
	if residues[0].Sign() < 0 {
		number.Neg(number)
	}
	var b strings.Builder
	for i, f := range kept {
		c := new(big.Rat).Quo(residues[i], number)
		sign := " + "
		if c.Sign() < 0 {
			sign = " - "
		}
		if i > 0 {
			b.WriteString(sign)
		}
		if c.Abs(c); c.Cmp(big.NewRat(1, 1)) != 0 {
			b.WriteString(formatRat(c) + "*")
		}
		b.WriteString("log(" + dsolvePolyText(f, x) + ")")
	}
	return dsolveWrapSumOnly(b.String()), number, true
}

// dsolveWeightText writes the product of the factors and the exponential; "" is 1. Factors with the same exponent are multiplied.
func dsolveWeightText(factors []dsolveWeightFactor, exponential []*big.Rat, x string) string {
	var exponents []*big.Rat
	products := map[string][]*big.Rat{}
	for _, f := range factors {
		if f.exponent.Sign() == 0 {
			continue
		}
		key := f.exponent.RatString()
		if products[key] == nil {
			products[key] = dsRPInt(1)
			exponents = append(exponents, f.exponent)
		}
		products[key] = dsRPMul(products[key], f.poly)
	}
	up, down := []string{}, []string{}
	if len(exponential) > 0 {
		up = append(up, "exp("+dsolvePolyText(exponential, x)+")")
	}
	for _, e := range exponents {
		base := dsolvePolyText(products[e.RatString()], x)
		size := new(big.Rat).Abs(e)
		power := dsWrapSum(base)
		switch {
		case size.Cmp(halfRat) == 0:
			power = "sqrt(" + base + ")"
		case !size.IsInt():
			power += "^(" + size.RatString() + ")"
		case size.Cmp(big.NewRat(1, 1)) != 0:
			power += "^" + size.RatString()
		}
		if e.Sign() > 0 {
			up = append(up, power)
		} else {
			down = append(down, power)
		}
	}
	text := strings.Join(up, "*")
	if len(down) == 0 {
		return text
	}
	if text == "" {
		text = "1"
	}
	if len(down) == 1 {
		return text + "/" + down[0]
	}
	return text + "/(" + strings.Join(down, "*") + ")"
}

// dsolveTimes multiplies the text of a polynomial by another text, which is "" for 1.
func dsolveTimes(polynomial, other string) string {
	switch {
	case other == "":
		return polynomial
	case polynomial == "1":
		return other
	case polynomial == "-1":
		return "-" + other
	case strings.HasPrefix(other, "1/"):
		return dsolveWrapSumOnly(polynomial) + other[1:]
	}
	return dsolveWrapSumOnly(polynomial) + "*" + other
}

// dsolvePositiveText says that the polynomial is positive, or "" when it always is.
func dsolvePositiveText(f []*big.Rat, x string) string {
	if len(f) == 2 {
		sign := " > "
		if f[1].Sign() < 0 {
			sign = " < "
		}
		return x + sign + formatRat(new(big.Rat).Neg(new(big.Rat).Quo(f[0], f[1])))
	}
	if len(f) == 3 {
		disc := new(big.Rat).Mul(f[1], f[1])
		if disc.Sub(disc, new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(f[0], f[2]))).Sign() < 0 {
			return ""
		}
	}
	return dsolvePolyText(f, x) + " > 0"
}

// dsolvePolyText writes a polynomial with the highest power first, or last when its coefficient is negative: 3*x^2 - 1, 1 - x^2.
func dsolvePolyText(p []*big.Rat, x string) string {
	p = dsRPTrim(p)
	low := len(p) - len(dsRPTrimLow(p))
	if len(p) == 0 || p[len(p)-1].Sign() > 0 || p[low].Sign() < 0 {
		return formatRatPolynomial(p, x)
	}
	var b strings.Builder
	for i := low; i < len(p); i++ {
		if p[i].Sign() == 0 {
			continue
		}
		term := formatRatPolynomial(dsRPMonomial(p[i], i), x)
		switch {
		case b.Len() == 0:
			b.WriteString(term)
		case strings.HasPrefix(term, "-"):
			b.WriteString(" - " + term[1:])
		default:
			b.WriteString(" + " + term)
		}
	}
	return b.String()
}

// dsolveWrapSumOnly puts a sum in parentheses and leaves a product as it is.
func dsolveWrapSumOnly(text string) string {
	depth, before := 0, '('
	for _, r := range text {
		switch {
		case r == ' ':
			continue
		case r == '(':
			depth++
		case r == ')':
			depth--
		case depth == 0 && (r == '+' || r == '-') && !strings.ContainsRune("(*/^", before):
			return "(" + text + ")"
		}
		before = r
	}
	return text
}

func dsolvePolyQuotientText(num, den []*big.Rat, x string) string {
	if common := dsRPGCD(num, den); len(common) > 0 {
		num, _ = dsRPDivMod(num, common)
		den, _ = dsRPDivMod(den, common)
	}
	if len(den) == 1 {
		return dsolvePolyText(dsRPMul(num, []*big.Rat{new(big.Rat).Inv(den[0])}), x)
	}
	return dsWrapSum(dsolvePolyText(num, x)) + "/" + dsWrapSum(dsolvePolyText(den, x))
}

// ---- rational polynomials, lowest degree first (see dsolve_linear_cc.go) ----

func dsRPInt(n int64) []*big.Rat { return dsRPMonomial(big.NewRat(n, 1), 0) }

// dsRPMonomial is c*x^n.
func dsRPMonomial(c *big.Rat, n int) []*big.Rat {
	out := make([]*big.Rat, n+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	out[n].Set(c)
	return dsRPTrim(out)
}

// dsRPAt is the coefficient of x^n, 0 outside of p.
func dsRPAt(p []*big.Rat, n int) *big.Rat {
	if n < 0 || n >= len(p) {
		return new(big.Rat)
	}
	return p[n]
}

// dsRPTrimLow drops the zeros at the low end: p/x^k.
func dsRPTrimLow(p []*big.Rat) []*big.Rat {
	for len(p) > 0 && p[0].Sign() == 0 {
		p = p[1:]
	}
	return p
}

// dsRPDivMod is the quotient and the remainder of a by b != 0.
func dsRPDivMod(a, b []*big.Rat) (quotient, remainder []*big.Rat) {
	b, remainder = dsRPTrim(b), dsRPTrim(a)
	for len(remainder) >= len(b) {
		term := dsRPMonomial(new(big.Rat).Quo(remainder[len(remainder)-1], b[len(b)-1]), len(remainder)-len(b))
		quotient = dsRPAdd(quotient, term)
		remainder = dsRPTrim(dsRPAdd(remainder, dsRPNeg(dsRPMul(term, b))))
	}
	return dsRPTrim(quotient), remainder
}

// dsRPInverse is 1/a modulo m; ok is false when they have a common factor.
func dsRPInverse(a, m []*big.Rat) (inverse []*big.Rat, ok bool) {
	r0, r1 := m, dsRPRem(a, m)
	var s0 []*big.Rat
	s1 := dsRPInt(1)
	for len(r1) > 0 {
		q, r := dsRPDivMod(r0, r1)
		r0, r1 = r1, r
		s0, s1 = s1, dsRPTrim(dsRPAdd(s0, dsRPNeg(dsRPMul(q, s1))))
	}
	if len(r0) != 1 {
		return nil, false
	}
	return dsRPRem(dsRPMul(s0, []*big.Rat{new(big.Rat).Inv(r0[0])}), m), true
}

// dsRPContent is the positive number c for which p/c has whole coefficients without a common factor.
func dsRPContent(p []*big.Rat) *big.Rat {
	num, den := new(big.Int), big.NewInt(1)
	for _, c := range p {
		num.GCD(nil, nil, num, new(big.Int).Abs(c.Num()))
		g := new(big.Int).GCD(nil, nil, den, c.Denom())
		den.Mul(den, new(big.Int).Quo(c.Denom(), g))
	}
	if num.Sign() == 0 {
		return big.NewRat(1, 1)
	}
	return new(big.Rat).SetFrac(num, den)
}

// dsRPPrimitive has whole coefficients without a common factor, the highest one positive.
func dsRPPrimitive(p []*big.Rat) []*big.Rat {
	if p = dsRPTrim(p); len(p) == 0 {
		return nil
	}
	c := dsRPContent(p)
	if p[len(p)-1].Sign() < 0 {
		c.Neg(c)
	}
	return dsRPMul(p, []*big.Rat{c.Inv(c)})
}

// dsRPPositiveNearZero is p or -p, the one that is positive between 0 and the next zero to its right.
func dsRPPositiveNearZero(p []*big.Rat) []*big.Rat {
	if low := dsRPTrimLow(p); len(low) > 0 && low[0].Sign() < 0 {
		return dsRPNeg(p)
	}
	return p
}

// dsRPQuotientFromAST reads a quotient of polynomials over Q.
func dsRPQuotientFromAST(e ast.Expr, variable string) (num, den []*big.Rat, err error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return dsRPMonomial(n.Value, 0), dsRPInt(1), nil
	case *ast.Symbol:
		if n.Name == variable {
			return dsRPMonomial(big.NewRat(1, 1), 1), dsRPInt(1), nil
		}
	case *ast.UnaryExpr:
		num, den, err = dsRPQuotientFromAST(n.Expr, variable)
		if err == nil && n.Op == ast.UnaryMinus {
			num = dsRPNeg(num)
		}
		return num, den, err
	case *ast.BinaryExpr:
		num, den, err = dsRPQuotientFromAST(n.Left, variable)
		if err != nil {
			return nil, nil, err
		}
		if n.Op == ast.BinaryPow {
			k, ok := evalNumericRat(n.Right)
			if !ok || !k.IsInt() || k.Num().CmpAbs(big.NewInt(dsolvePolynomialMaxDegree)) > 0 {
				return nil, nil, errPolynomialShape
			}
			size := k.Num().Int64()
			if size < 0 {
				if num, den, size = den, num, -size; len(den) == 0 {
					return nil, nil, errPolynomialShape
				}
			}
			a, b := dsRPInt(1), dsRPInt(1)
			for ; size > 0; size-- {
				a, b = dsRPMul(a, num), dsRPMul(b, den)
			}
			return a, b, nil
		}
		num2, den2, err := dsRPQuotientFromAST(n.Right, variable)
		if err != nil {
			return nil, nil, err
		}
		switch n.Op {
		case ast.BinarySub, ast.BinaryAdd:
			if n.Op == ast.BinarySub {
				num2 = dsRPNeg(num2)
			}
			num = dsRPTrim(dsRPAdd(dsRPMul(num, den2), dsRPMul(num2, den)))
			den = dsRPMul(den, den2)
		case ast.BinaryMul:
			num, den = dsRPMul(num, num2), dsRPMul(den, den2)
		case ast.BinaryDiv:
			if len(num2) == 0 {
				return nil, nil, errPolynomialShape
			}
			num, den = dsRPMul(num, den2), dsRPMul(den, num2)
		default:
			return nil, nil, errPolynomialShape
		}
		if common := dsRPGCD(num, den); len(common) > 1 {
			num, _ = dsRPDivMod(num, common)
			den, _ = dsRPDivMod(den, common)
		}
		return num, den, nil
	}
	return nil, nil, errPolynomialShape
}
