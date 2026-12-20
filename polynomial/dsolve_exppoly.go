package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Exponential polynomials over the Gaussian rationals, for dsolve.
//
// An exponential polynomial is a finite sum of p(t)*exp(lambda*t) with lambda in Q(i) and p in
// Q(i)[t]. The functions t^k*exp(lambda*t) are linearly independent (Kreyszig, Advanced
// Engineering Mathematics, 10th ed., Sec. 3.2, Theorem 2, p.113, and the argument for (7) on
// p.115), so the representation below, one polynomial per rate, is a normal form: two exponential
// polynomials are equal as functions exactly when their terms agree. Sums, products and
// derivatives stay inside the ring, and
//
//	cos(b*t) = (exp(i*b*t) + exp(-i*b*t))/2,    sin(b*t) = (exp(i*b*t) - exp(-i*b*t))/(2*i)
//
// bring real exponential, sine and cosine forcing into it. Everything is exact arithmetic on
// big.Rat pairs. The linear constant-coefficient solver (dsolve_linear_cc.go) uses the ring to
// compute particular solutions and to CERTIFY them: P(D) y_p - f is computed here and must be the
// zero element.

// dsGQ is a Gaussian rational re + i*im.
type dsGQ struct{ re, im *big.Rat }

func dsGQRat(r *big.Rat) dsGQ { return dsGQ{new(big.Rat).Set(r), new(big.Rat)} }
func dsGQInt(n int64) dsGQ    { return dsGQ{big.NewRat(n, 1), new(big.Rat)} }
func dsGQOf(re, im *big.Rat) dsGQ {
	return dsGQ{new(big.Rat).Set(re), new(big.Rat).Set(im)}
}

func (a dsGQ) isZero() bool { return a.re.Sign() == 0 && a.im.Sign() == 0 }
func (a dsGQ) add(b dsGQ) dsGQ {
	return dsGQ{new(big.Rat).Add(a.re, b.re), new(big.Rat).Add(a.im, b.im)}
}
func (a dsGQ) sub(b dsGQ) dsGQ {
	return dsGQ{new(big.Rat).Sub(a.re, b.re), new(big.Rat).Sub(a.im, b.im)}
}
func (a dsGQ) neg() dsGQ  { return dsGQ{new(big.Rat).Neg(a.re), new(big.Rat).Neg(a.im)} }
func (a dsGQ) conj() dsGQ { return dsGQ{new(big.Rat).Set(a.re), new(big.Rat).Neg(a.im)} }
func (a dsGQ) mul(b dsGQ) dsGQ {
	re := new(big.Rat).Mul(a.re, b.re)
	re.Sub(re, new(big.Rat).Mul(a.im, b.im))
	im := new(big.Rat).Mul(a.re, b.im)
	im.Add(im, new(big.Rat).Mul(a.im, b.re))
	return dsGQ{re, im}
}

// inv is 1/a for a != 0.
func (a dsGQ) inv() dsGQ {
	d := new(big.Rat).Mul(a.re, a.re)
	d.Add(d, new(big.Rat).Mul(a.im, a.im))
	return dsGQ{new(big.Rat).Quo(a.re, d), new(big.Rat).Neg(new(big.Rat).Quo(a.im, d))}
}
func (a dsGQ) equal(b dsGQ) bool { return a.re.Cmp(b.re) == 0 && a.im.Cmp(b.im) == 0 }
func (a dsGQ) key() string       { return a.re.RatString() + "|" + a.im.RatString() }

// dsGPoly is a polynomial in t over Q(i), lowest degree first, without trailing zeros.
type dsGPoly []dsGQ

func dsGPolyTrim(p dsGPoly) dsGPoly {
	for len(p) > 0 && p[len(p)-1].isZero() {
		p = p[:len(p)-1]
	}
	return p
}

func dsGPolyAdd(a, b dsGPoly) dsGPoly {
	n := max(len(a), len(b))
	out := make(dsGPoly, n)
	for i := range out {
		out[i] = dsGQInt(0)
		if i < len(a) {
			out[i] = out[i].add(a[i])
		}
		if i < len(b) {
			out[i] = out[i].add(b[i])
		}
	}
	return dsGPolyTrim(out)
}

func dsGPolyScale(a dsGPoly, c dsGQ) dsGPoly {
	out := make(dsGPoly, len(a))
	for i := range a {
		out[i] = a[i].mul(c)
	}
	return dsGPolyTrim(out)
}

func dsGPolyMul(a, b dsGPoly) dsGPoly {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(dsGPoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = dsGQInt(0)
	}
	for i := range a {
		for j := range b {
			out[i+j] = out[i+j].add(a[i].mul(b[j]))
		}
	}
	return dsGPolyTrim(out)
}

func dsGPolyDeriv(a dsGPoly) dsGPoly {
	if len(a) <= 1 {
		return nil
	}
	out := make(dsGPoly, len(a)-1)
	for i := 1; i < len(a); i++ {
		out[i-1] = a[i].mul(dsGQInt(int64(i)))
	}
	return dsGPolyTrim(out)
}

// dsExpTerm is poly(t)*exp(rate*t).
type dsExpTerm struct {
	rate dsGQ
	poly dsGPoly
}

// dsExpPoly is a sum of dsExpTerm with distinct rates and nonzero polynomials.
type dsExpPoly struct{ terms map[string]dsExpTerm }

// dsExpPolyMaxTerms bounds the size of an expansion (products of sums of exponentials), so that a
// forcing function such as (sin(t) + cos(2*t))^40 is declined instead of expanded.
const dsExpPolyMaxTerms = 2048

func newDsExpPoly() *dsExpPoly { return &dsExpPoly{terms: map[string]dsExpTerm{}} }

func dsExpPolyConst(c dsGQ) *dsExpPoly {
	p := newDsExpPoly()
	p.addTerm(dsGQInt(0), dsGPoly{c})
	return p
}

// addTerm adds poly*exp(rate*t) in place.
func (p *dsExpPoly) addTerm(rate dsGQ, poly dsGPoly) {
	key := rate.key()
	sum := dsGPolyTrim(append(dsGPoly(nil), poly...))
	if old, ok := p.terms[key]; ok {
		sum = dsGPolyAdd(old.poly, poly)
	}
	if len(sum) == 0 {
		delete(p.terms, key)
		return
	}
	p.terms[key] = dsExpTerm{rate: rate, poly: sum}
}

func (p *dsExpPoly) isZero() bool { return len(p.terms) == 0 }

func (p *dsExpPoly) add(q *dsExpPoly) *dsExpPoly {
	out := newDsExpPoly()
	for _, t := range p.terms {
		out.addTerm(t.rate, t.poly)
	}
	for _, t := range q.terms {
		out.addTerm(t.rate, t.poly)
	}
	return out
}

func (p *dsExpPoly) scale(c dsGQ) *dsExpPoly {
	out := newDsExpPoly()
	for _, t := range p.terms {
		out.addTerm(t.rate, dsGPolyScale(t.poly, c))
	}
	return out
}

func (p *dsExpPoly) sub(q *dsExpPoly) *dsExpPoly { return p.add(q.scale(dsGQInt(-1))) }

func (p *dsExpPoly) equal(q *dsExpPoly) bool { return p.sub(q).isZero() }

// mul is the product; ok is false when it would exceed dsExpPolyMaxTerms.
func (p *dsExpPoly) mul(q *dsExpPoly) (*dsExpPoly, bool) {
	if len(p.terms)*len(q.terms) > dsExpPolyMaxTerms {
		return nil, false
	}
	out := newDsExpPoly()
	for _, a := range p.terms {
		for _, b := range q.terms {
			out.addTerm(a.rate.add(b.rate), dsGPolyMul(a.poly, b.poly))
		}
	}
	return out, true
}

// deriv is d/dt: (p*exp(l*t))' = (p' + l*p)*exp(l*t).
func (p *dsExpPoly) deriv() *dsExpPoly {
	out := newDsExpPoly()
	for _, t := range p.terms {
		out.addTerm(t.rate, dsGPolyAdd(dsGPolyDeriv(t.poly), dsGPolyScale(t.poly, t.rate)))
	}
	return out
}

// applyOperator is P(D) p for P = coeffs[0] + coeffs[1]*D + ... (rational coefficients).
func (p *dsExpPoly) applyOperator(coeffs []*big.Rat) *dsExpPoly {
	out := newDsExpPoly()
	d := p
	for k, c := range coeffs {
		if k > 0 {
			d = d.deriv()
		}
		if c != nil && c.Sign() != 0 {
			out = out.add(d.scale(dsGQRat(c)))
		}
	}
	return out
}

// valueAtZero is p(0).
func (p *dsExpPoly) valueAtZero() dsGQ {
	sum := dsGQInt(0)
	for _, t := range p.terms {
		if len(t.poly) > 0 {
			sum = sum.add(t.poly[0])
		}
	}
	return sum
}

// unitInverse is 1/p when p is a single c*exp(l*t) with c a nonzero constant: those are the units
// of the ring that the parser divides by.
func (p *dsExpPoly) unitInverse() (*dsExpPoly, bool) {
	if len(p.terms) != 1 {
		return nil, false
	}
	for _, t := range p.terms {
		if len(t.poly) != 1 {
			return nil, false
		}
		out := newDsExpPoly()
		out.addTerm(t.rate.neg(), dsGPoly{t.poly[0].inv()})
		return out, true
	}
	return nil, false
}

func (p *dsExpPoly) powInt(k int) (*dsExpPoly, bool) {
	out := dsExpPolyConst(dsGQInt(1))
	for i := 0; i < k; i++ {
		var ok bool
		if out, ok = out.mul(p); !ok {
			return nil, false
		}
	}
	return out, true
}

// linearRate reads p as c*t and returns c: the argument of exp, sin and cos must be such.
func (p *dsExpPoly) linearRate() (dsGQ, bool) {
	if p.isZero() {
		return dsGQInt(0), true
	}
	if len(p.terms) != 1 {
		return dsGQ{}, false
	}
	for _, t := range p.terms {
		if !t.rate.isZero() || len(t.poly) != 2 || !t.poly[0].isZero() {
			return dsGQ{}, false
		}
		return t.poly[1], true
	}
	return dsGQ{}, false
}

// dsExpPolyFromAST reads an expression in the variable as an exponential polynomial. It accepts
// rational numbers, the variable, + - *, division by a number or by c*exp(l*t), integer powers,
// and exp, sin, cos, sinh, cosh of a rational multiple of the variable. Every rewriting it applies
// is an identity of functions, so the result equals the expression wherever both are defined.
// Anything else (another symbol, log, a non-rational constant) gives ok = false.
func dsExpPolyFromAST(e ast.Expr, variable string) (*dsExpPoly, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, false
		}
		return dsExpPolyConst(dsGQRat(n.Value)), true
	case *ast.Symbol:
		if n == nil || n.Name != variable {
			return nil, false
		}
		p := newDsExpPoly()
		p.addTerm(dsGQInt(0), dsGPoly{dsGQInt(0), dsGQInt(1)})
		return p, true
	case *ast.UnaryExpr:
		inner, ok := dsExpPolyFromAST(n.Expr, variable)
		if !ok {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			return inner.scale(dsGQInt(-1)), true
		}
		return inner, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			k, ok := dsolveIntegerLiteral(n.Right)
			if !ok || k > 64 || k < -64 {
				return nil, false
			}
			base, ok := dsExpPolyFromAST(n.Left, variable)
			if !ok {
				return nil, false
			}
			if k < 0 {
				if base, ok = base.unitInverse(); !ok {
					return nil, false
				}
				k = -k
			}
			return base.powInt(int(k))
		}
		left, ok := dsExpPolyFromAST(n.Left, variable)
		if !ok {
			return nil, false
		}
		right, ok := dsExpPolyFromAST(n.Right, variable)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return left.add(right), true
		case ast.BinarySub:
			return left.sub(right), true
		case ast.BinaryMul:
			return left.mul(right)
		case ast.BinaryDiv:
			inverse, ok := right.unitInverse()
			if !ok {
				return nil, false
			}
			return left.mul(inverse)
		}
		return nil, false
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		arg, ok := dsExpPolyFromAST(n.Args[0], variable)
		if !ok {
			return nil, false
		}
		c, ok := arg.linearRate()
		if !ok {
			return nil, false
		}
		i := dsGQOf(new(big.Rat), big.NewRat(1, 1))
		half := dsGQRat(big.NewRat(1, 2))
		pair := func(rate dsGQ, plus, minus dsGQ) *dsExpPoly {
			p := newDsExpPoly()
			p.addTerm(rate, dsGPoly{plus})
			p.addTerm(rate.neg(), dsGPoly{minus})
			return p
		}
		switch n.Callee.Name {
		case "exp":
			p := newDsExpPoly()
			p.addTerm(c, dsGPoly{dsGQInt(1)})
			return p, true
		case "cos":
			return pair(c.mul(i), half, half), true
		case "sin": // (e^{ict} - e^{-ict})/(2i) = -i/2*e^{ict} + i/2*e^{-ict}
			return pair(c.mul(i), i.mul(half).neg(), i.mul(half)), true
		case "cosh":
			return pair(c, half, half), true
		case "sinh":
			return pair(c, half, half.neg()), true
		}
	}
	return nil, false
}

// dsRealTerm is coef * t^power * exp(alpha*t) * {1, cos(beta*t), sin(beta*t)} with beta > 0.
type dsRealTerm struct {
	coef        *big.Rat
	power       int
	alpha, beta *big.Rat
	kind        int // 0: no circular factor, 1: cos, 2: sin
}

// realTerms writes p with real functions. ok is false when p is not real-valued on the real line,
// that is, when the terms at conjugate rates are not conjugate.
//
// For the pair c*t^k*e^{(a+ib)t} + conj(c)*t^k*e^{(a-ib)t} the sum is
// 2*t^k*e^{at}*(Re(c)*cos(bt) - Im(c)*sin(bt)).
func (p *dsExpPoly) realTerms() ([]dsRealTerm, bool) {
	terms := make([]dsExpTerm, 0, len(p.terms))
	for _, t := range p.terms {
		terms = append(terms, t)
	}
	group := func(t dsExpTerm) int {
		switch {
		case t.rate.im.Sign() == 0 && t.rate.re.Sign() == 0:
			return 0 // polynomial
		case t.rate.re.Sign() == 0:
			return 1 // pure sine and cosine
		}
		return 2
	}
	sort.Slice(terms, func(i, j int) bool {
		a, b := terms[i], terms[j]
		if group(a) != group(b) {
			return group(a) < group(b)
		}
		if c := a.rate.re.Cmp(b.rate.re); c != 0 {
			return c > 0
		}
		absA, absB := new(big.Rat).Abs(a.rate.im), new(big.Rat).Abs(b.rate.im)
		if c := absA.Cmp(absB); c != 0 {
			return c < 0
		}
		return a.rate.im.Sign() > b.rate.im.Sign()
	})
	var out []dsRealTerm
	for _, t := range terms {
		switch {
		case t.rate.im.Sign() == 0:
			for k := len(t.poly) - 1; k >= 0; k-- {
				if t.poly[k].im.Sign() != 0 {
					return nil, false
				}
				if t.poly[k].re.Sign() != 0 {
					out = append(out, dsRealTerm{coef: new(big.Rat).Set(t.poly[k].re), power: k, alpha: t.rate.re, beta: new(big.Rat)})
				}
			}
		case t.rate.im.Sign() > 0:
			other, ok := p.terms[t.rate.conj().key()]
			if !ok || len(other.poly) != len(t.poly) {
				return nil, false
			}
			for k := len(t.poly) - 1; k >= 0; k-- {
				c := t.poly[k]
				if !other.poly[k].equal(c.conj()) {
					return nil, false
				}
				if cosCoef := new(big.Rat).Mul(big.NewRat(2, 1), c.re); cosCoef.Sign() != 0 {
					out = append(out, dsRealTerm{coef: cosCoef, power: k, alpha: t.rate.re, beta: t.rate.im, kind: 1})
				}
				if sinCoef := new(big.Rat).Mul(big.NewRat(-2, 1), c.im); sinCoef.Sign() != 0 {
					out = append(out, dsRealTerm{coef: sinCoef, power: k, alpha: t.rate.re, beta: t.rate.im, kind: 2})
				}
			}
		default:
			if _, ok := p.terms[t.rate.conj().key()]; !ok {
				return nil, false
			}
		}
	}
	return out, true
}

// dsRealTermBody is the term without its coefficient, "" for the constant 1.
func dsRealTermBody(t dsRealTerm, variable string) string {
	var factors []string
	switch {
	case t.power == 1:
		factors = append(factors, variable)
	case t.power > 1:
		factors = append(factors, variable+"^"+big.NewInt(int64(t.power)).String())
	}
	if t.alpha.Sign() != 0 {
		factors = append(factors, "exp("+dsolveCoeffTimesVar(t.alpha, variable)+")")
	}
	switch t.kind {
	case 1:
		factors = append(factors, "cos("+dsolveCoeffTimesVar(t.beta, variable)+")")
	case 2:
		factors = append(factors, "sin("+dsolveCoeffTimesVar(t.beta, variable)+")")
	}
	return strings.Join(factors, "*")
}

// dsFormatRealTerms prints a sum of terms in the engine's input syntax, with " + " and " - "
// between the terms and no sign next to another sign.
func dsFormatRealTerms(terms []dsRealTerm, variable string) string {
	if len(terms) == 0 {
		return "0"
	}
	var b strings.Builder
	for i, t := range terms {
		body := dsRealTermBody(t, variable)
		magnitude := new(big.Rat).Abs(t.coef)
		switch {
		case body == "":
			body = formatRat(magnitude)
		case magnitude.Cmp(big.NewRat(1, 1)) != 0:
			body = formatRat(magnitude) + "*" + body
		}
		switch {
		case i == 0 && t.coef.Sign() < 0:
			b.WriteString("-")
		case i > 0 && t.coef.Sign() < 0:
			b.WriteString(" - ")
		case i > 0:
			b.WriteString(" + ")
		}
		b.WriteString(body)
	}
	return b.String()
}

// realString is p in real functions, or ok = false when p is not real.
func (p *dsExpPoly) realString(variable string) (string, bool) {
	terms, ok := p.realTerms()
	if !ok {
		return "", false
	}
	return dsFormatRealTerms(terms, variable), true
}

// dsForcingPart is multiplier * poly, the multiplier being an expression free of the variable
// ("" for 1): a parameter or an irrational constant in front of an exponential polynomial.
type dsForcingPart struct {
	multiplier string
	poly       *dsExpPoly
}

// dsForcingPartsMax bounds the number of distinct multipliers in an expansion.
const dsForcingPartsMax = 64

// dsForcingParts writes an expression as sum_j m_j * E_j, with exponential polynomials E_j and
// multipliers m_j free of the variable: a*t + sqrt(2)*cos(t) has the parts (a, t) and
// (sqrt(2), cos(t)). Sums, products, quotients by a single unit term and nonnegative integer
// powers are followed, so (a*t + cos(t))*(-1) is read as well. For a forcing function, a
// particular solution is then sum_j m_j * y_j with P(D) y_j = E_j, by linearity. ok is false when
// the expression is not of that shape.
func dsForcingParts(e ast.Expr, variable string) ([]dsForcingPart, bool) {
	merge := func(parts []dsForcingPart) ([]dsForcingPart, bool) {
		index := map[string]int{}
		var out []dsForcingPart
		for _, part := range parts {
			if i, seen := index[part.multiplier]; seen {
				out[i].poly = out[i].poly.add(part.poly)
				continue
			}
			index[part.multiplier] = len(out)
			out = append(out, part)
		}
		kept := out[:0]
		for _, part := range out {
			if !part.poly.isZero() {
				kept = append(kept, part)
			}
		}
		return kept, len(kept) <= dsForcingPartsMax
	}
	scale := func(parts []dsForcingPart, c dsGQ) []dsForcingPart {
		out := make([]dsForcingPart, len(parts))
		for i, part := range parts {
			out[i] = dsForcingPart{multiplier: part.multiplier, poly: part.poly.scale(c)}
		}
		return out
	}
	product := func(a, b []dsForcingPart) ([]dsForcingPart, bool) {
		var out []dsForcingPart
		for _, x := range a {
			for _, y := range b {
				poly, ok := x.poly.mul(y.poly)
				if !ok {
					return nil, false
				}
				multiplier := x.multiplier
				switch {
				case multiplier == "":
					multiplier = y.multiplier
				case y.multiplier != "":
					multiplier = "(" + x.multiplier + ")*(" + y.multiplier + ")"
				}
				out = append(out, dsForcingPart{multiplier: multiplier, poly: poly})
			}
		}
		return merge(out)
	}
	var read func(e ast.Expr) ([]dsForcingPart, bool)
	read = func(e ast.Expr) ([]dsForcingPart, bool) {
		if !containsVariable(e, variable) {
			if r, ok := evalNumericRat(e); ok && r != nil {
				return merge([]dsForcingPart{{poly: dsExpPolyConst(dsGQRat(r))}})
			}
			return []dsForcingPart{{multiplier: ast.Format(e), poly: dsExpPolyConst(dsGQInt(1))}}, true
		}
		if whole, ok := dsExpPolyFromAST(e, variable); ok {
			return merge([]dsForcingPart{{poly: whole}})
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			inner, ok := read(n.Expr)
			if !ok {
				return nil, false
			}
			if n.Op == ast.UnaryMinus {
				inner = scale(inner, dsGQInt(-1))
			}
			return inner, true
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				k, ok := dsolveIntegerLiteral(n.Right)
				if !ok || k < 0 || k > 16 {
					return nil, false
				}
				base, ok := read(n.Left)
				if !ok {
					return nil, false
				}
				out := []dsForcingPart{{poly: dsExpPolyConst(dsGQInt(1))}}
				for i := int64(0); i < k; i++ {
					if out, ok = product(out, base); !ok {
						return nil, false
					}
				}
				return out, true
			}
			left, ok := read(n.Left)
			if !ok {
				return nil, false
			}
			right, ok := read(n.Right)
			if !ok {
				return nil, false
			}
			switch n.Op {
			case ast.BinaryAdd:
				return merge(append(left, right...))
			case ast.BinarySub:
				return merge(append(left, scale(right, dsGQInt(-1))...))
			case ast.BinaryMul:
				return product(left, right)
			case ast.BinaryDiv:
				if len(right) != 1 {
					return nil, false
				}
				inverse, ok := right[0].poly.unitInverse()
				if !ok {
					return nil, false
				}
				divisor := dsForcingPart{poly: inverse}
				if right[0].multiplier != "" {
					divisor.multiplier = "1/(" + right[0].multiplier + ")"
				}
				return product(left, []dsForcingPart{divisor})
			}
		}
		return nil, false
	}
	return read(e)
}

// dsolveAdditiveTermsAST lists the terms of a sum, each with its sign folded in.
func dsolveAdditiveTermsAST(e ast.Expr) []ast.Expr {
	var terms []ast.Expr
	var walk func(ast.Expr, bool)
	walk = func(e ast.Expr, negative bool) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd:
				walk(n.Left, negative)
				walk(n.Right, negative)
				return
			case ast.BinarySub:
				walk(n.Left, negative)
				walk(n.Right, !negative)
				return
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				walk(n.Expr, !negative)
				return
			}
		}
		if negative {
			e = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
		}
		terms = append(terms, e)
	}
	walk(e, false)
	return terms
}
