package polynomial

// The odd part G(z) = int h(x)*w(x) dx of the nested biquadratic split (integrate_nested_radical_biquadratic.go,
// Ferratica-nc177), w = sqrt(R), R = 2*(p + z*m), h in K(z)(x).
//
// TERM BY TERM. For R = r2*x^2 + r1*x + r0 every element of K(z)(x, w) has an elementary integral. With y = w - sqrt(r2)*x
// (Euler's substitution; y = w when r2 = 0), x and w are rational functions of y, and "rational functions always have
// elementary integrals" (Bronstein, Symbolic Integration I, Chapter 2, p.35; Rothstein-Trager, (2.8), p.47). The same holds
// for R = N/D when N*D is a square times a polynomial of degree at most 2, because K(x, sqrt(N/D)) = K(x, sqrt(N*D)).
// Splitting h therefore loses nothing: with the exact partial fraction decomposition
//
//	h = sum_i c_i*x^i + sum_(F, j, i) c_(F,j,i)*x^i/F^j,     c in K(z),
//
// G is the sum of c*int x^i/F^j*w dx. Each of those integrands carries the parameters of one factor F and of R only. The
// undivided integrand carries all of them, and the exact core did not finish on it: 1/((c+d*x)*(e+f*x)*(g+h*x))
// beside a square root of a quadratic over eight parameters, or a numerator of degree 10 over (c+d*x)^3.
//
// For any other R a term may be non-elementary where the sum is not, so the integrand stays whole.
// GUARD (CLAUDE.md section 7): the undivided integrand is tried only when the poles of h are those of ONE coprime
// factor (nrbWholeMaxPoleFactors). Without the route such a request declines at once, and the exact core does not
// finish on three parametric linear poles over w^2 = 2*(x^3+z). The complete version needs a core that decides those.

import (
	"math/big"

	"ferratica/ast"
)

// nrbMaxTerms bounds the number of terms of the odd part; more is a decline.
const nrbMaxTerms = 40

// nrbWholeMaxPoleFactors is the guard of the file comment.
const nrbWholeMaxPoleFactors = 1

// nrbOdd is the integrand cofactor*w, or cofactor/w when over is set, with w = sqrt(radicand).
type nrbOdd struct {
	cofactor, radicand *RationalFunc
	over               bool
}

// withRoot writes e*w or e/w.
func (o nrbOdd) withRoot(e ast.Expr) (ast.Expr, bool) {
	rad, ok := nrbText(o.radicand)
	if !ok {
		return nil, false
	}
	root := ast.NewCall("sqrt", rad)
	if o.over {
		return ast.NewDiv(e, root), true
	}
	return ast.NewMul(e, root), true
}

// oddPart returns the integrand of G(z) of the file comment of integrate_nested_radical_biquadratic.go, with w1 = z^2.
func (n *nrbTower) oddPart(b nrbInner) (nrbOdd, bool) {
	z := NewRationalFunc(NewPolyVar(n.z), polyOne)
	toZ := map[string]*RationalFunc{n.w: z.Mul(z)}
	b0, err0 := substituteInRational(b.a, toZ)
	b1, err1 := substituteInRational(b.b, toZ)
	if err0 != nil || err1 != nil {
		return nrbOdd{}, false
	}
	zm := z.Mul(n.m)
	h := b0.Add(b1.Mul(n.p.Sub(zm))).Simplify()
	radicand := n.p.Add(zm).Mul(NewRationalFuncFromInt(2)).Simplify()
	// h*u = (h/2)*w = (h*radicand/2)/w; the shorter cofactor is integrated.
	half := NewRationalConst(big.NewRat(1, 2))
	times, over := h.Mul(half).Simplify(), h.Mul(half).Mul(radicand).Simplify()
	timesAST, ok1 := rationalFuncFactoredDenominatorAST(times, n.variable)
	overAST, ok2 := rationalFuncFactoredDenominatorAST(over, n.variable)
	if !ok1 || !ok2 {
		return nrbOdd{}, false
	}
	if len(sfbpKey(overAST)) < len(sfbpKey(timesAST)) {
		return nrbOdd{over, radicand, true}, true
	}
	return nrbOdd{times, radicand, false}, true
}

// integrateOddPart integrates the odd part, term by term when that loses nothing. displayed are the polynomials the
// integrand writes as factors (nrbDisplayedFactors).
func (n *nrbTower) integrateOddPart(odd nrbOdd, displayed []*PolyOverField, params []string, opts *IntegrateOptions) (ast.Expr, bool) {
	den, err := PolyMVToPolyOverFieldSafe(odd.cofactor.Den, n.variable)
	if err != nil {
		return nil, false
	}
	den = normalizePolyOverFieldInput(den)
	var poles nrbPoles
	if den.Degree() > 0 {
		var ok bool
		if poles, ok = nrbCoprimeFactors(den, displayed); !ok {
			return nil, false
		}
	}
	if n.genusZero(odd.radicand) {
		if terms, ok := n.oddTerms(odd, poles); ok {
			return n.integrateOddTerms(odd, terms, params, opts)
		}
	} else if len(poles.factors) > nrbWholeMaxPoleFactors {
		nrbTrace("%d pole factors over a radicand of positive genus", len(poles.factors))
		return nil, false
	}
	// The denominator stays factored: 1/((c+d*x)^2*sqrt(Q)) has a closed form the routes read, and the expanded square
	// hides it behind a root sum.
	cofactor, ok := rationalFuncFactoredDenominatorAST(odd.cofactor, n.variable)
	if !ok {
		return nil, false
	}
	integrand, ok := odd.withRoot(cofactor)
	if !ok {
		return nil, false
	}
	nrbTrace("G(%s) = int %s", n.z, sfbpKey(integrand))
	return n.integrateText(integrand, params, opts)
}

// nrbTerm is coeff*x^power/factor^order; factor nil is the polynomial part.
type nrbTerm struct {
	coeff  *RationalFunc
	power  int
	factor *PolyOverField
	order  int
}

// integrateOddTerms integrates the terms with their coefficients outside.
func (n *nrbTower) integrateOddTerms(odd nrbOdd, terms []nrbTerm, params []string, opts *IntegrateOptions) (ast.Expr, bool) {
	if len(terms) == 0 || len(terms) > nrbMaxTerms {
		nrbTrace("%d terms of the odd part", len(terms))
		return nil, false
	}
	var sum ast.Expr
	for _, t := range terms {
		if opts.integrationDeadlineExpired() {
			return nil, false
		}
		e := egPowInt(ast.NewVariable(n.variable), int64(t.power))
		if t.factor != nil {
			f, ok := sfbpParse(t.factor.String())
			if !ok {
				return nil, false
			}
			e = ast.NewDiv(e, egPowInt(f, int64(t.order)))
		}
		integrand, ok := odd.withRoot(e)
		if !ok {
			return nil, false
		}
		nrbTrace("term of G(%s): int %s", n.z, sfbpKey(integrand))
		piece, ok := n.integrateText(integrand, params, opts)
		if !ok {
			return nil, false
		}
		coeff, ok := nrbText(t.coeff)
		if !ok {
			return nil, false
		}
		piece = ast.NewMul(coeff, piece)
		if sum == nil {
			sum = piece
		} else {
			sum = ast.NewAdd(sum, piece)
		}
	}
	return sum, true
}

// genusZero reports that w^2 = N/D is a conic: K(x, sqrt(N/D)) = K(x, sqrt(N*D)), and the factors of N*D with odd
// multiplicity have degree at most 2 in all.
func (n *nrbTower) genusZero(radicand *RationalFunc) bool {
	num, errN := PolyMVToPolyOverFieldSafe(radicand.Num, n.variable)
	den, errD := PolyMVToPolyOverFieldSafe(radicand.Den, n.variable)
	if errN != nil || errD != nil {
		return false
	}
	product := normalizePolyOverFieldInput(num.Mul(den))
	if product.Degree() <= 2 {
		return true
	}
	layers, err := Squarefree(product)
	if err != nil {
		return false
	}
	degree := 0
	for i := 1; i < len(layers); i += 2 {
		if layers[i] != nil {
			degree += max(normalizePolyOverFieldInput(layers[i]).Degree(), 0)
		}
	}
	return degree <= 2
}

// oddTerms decomposes the cofactor. ok = false leaves the integrand whole: the cofactor has no pole, or it is one term
// already.
func (n *nrbTower) oddTerms(odd nrbOdd, poles nrbPoles) ([]nrbTerm, bool) {
	if len(poles.factors) == 0 {
		return nil, false
	}
	num, err := PolyMVToPolyOverFieldSafe(odd.cofactor.Num, n.variable)
	if err != nil {
		return nil, false
	}
	pf, err := PartialFraction(normalizePolyOverFieldInput(num).Mul(NewPolyOverFieldConst(poles.unit.Inv())), poles.factors, poles.exponents)
	if err != nil || pf == nil {
		return nil, false
	}
	var terms []nrbTerm
	add := func(p, factor *PolyOverField, order int) {
		if p == nil {
			return
		}
		p = normalizePolyOverFieldInput(p)
		for i := 0; i <= p.Degree(); i++ {
			if c := getCoeffAtDegree(p, i).Simplify(); !c.IsZero() {
				terms = append(terms, nrbTerm{c, i, factor, order})
			}
		}
	}
	add(pf.PolynomialPart, nil, 0)
	for _, t := range pf.Terms {
		for j, numerator := range t.Numerators {
			add(numerator, t.Denominator, j+1)
		}
	}
	return terms, len(terms) > 1
}

// nrbPoles is unit*prod_i factors[i]^exponents[i] with pairwise coprime factors of positive degree and unit in K(z).
type nrbPoles struct {
	factors   []*PolyOverField
	exponents []int
	unit      *RationalFunc
}

// nrbCoprimeFactors writes den in that form: the displayed polynomials that divide it and are coprime to the rest, then
// the squarefree layers of what is left.
func nrbCoprimeFactors(den *PolyOverField, displayed []*PolyOverField) (out nrbPoles, ok bool) {
	rest := den
	for _, f := range displayed {
		quotient, k := rest, 0
		for quotient.Degree() >= f.Degree() {
			q, r, err := PolyDivide(quotient, f)
			if err != nil || !r.IsZero() {
				break
			}
			quotient, k = normalizePolyOverFieldInput(q), k+1
		}
		if k == 0 {
			continue
		}
		if quotient.Degree() > 0 {
			if g, err := PolyGCD(quotient, f); err != nil || g == nil || normalizePolyOverFieldInput(g).Degree() > 0 {
				continue // shares a factor with the rest: left to the squarefree layers
			}
		}
		out.factors, out.exponents, rest = append(out.factors, f), append(out.exponents, k), quotient
	}
	if rest.Degree() > 0 {
		layers, err := Squarefree(rest)
		if err != nil {
			return nrbPoles{}, false
		}
		product := NewPolyOverFieldConst(rationalOne)
		for i := 1; i < len(layers); i++ {
			layer := normalizePolyOverFieldInput(layers[i])
			if layer.Degree() <= 0 {
				continue
			}
			power, errP := polyPow(layer, i)
			if errP != nil {
				return nrbPoles{}, false
			}
			out.factors, out.exponents, product = append(out.factors, layer), append(out.exponents, i), product.Mul(power)
		}
		q, r, err := PolyDivide(rest, product)
		if err != nil || !r.IsZero() {
			return nrbPoles{}, false
		}
		rest = normalizePolyOverFieldInput(q)
	}
	if rest.Degree() != 0 || len(out.factors) == 0 {
		return nrbPoles{}, false
	}
	out.unit = getCoeffAtDegree(rest, 0).Simplify()
	return out, !out.unit.IsZero()
}

// nrbDisplayedFactors lists the distinct polynomials in the variable that e writes as factors, radicals excluded.
func nrbDisplayedFactors(e ast.Expr, variable string) []*PolyOverField {
	var out []*PolyOverField
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch t := e.(type) {
		case *ast.UnaryExpr:
			walk(t.Expr)
			return
		case *ast.BinaryExpr:
			switch t.Op {
			case ast.BinaryMul, ast.BinaryDiv:
				walk(t.Left)
				walk(t.Right)
				return
			case ast.BinaryPow:
				if !containsVariable(t.Right, variable) {
					walk(t.Left)
				}
				return
			}
		}
		if !containsVariable(e, variable) || containsRadicalOfVariable(e, variable) {
			return
		}
		p, err := BuildPolyOverField(cloneExprAST(e), variable)
		if err != nil || p == nil {
			return
		}
		if p = normalizePolyOverFieldInput(p); p.Degree() >= 1 && !seen[p.String()] {
			seen[p.String()] = true
			out = append(out, p)
		}
	}
	walk(e)
	return out
}
