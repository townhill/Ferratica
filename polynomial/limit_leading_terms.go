package polynomial

import (
	"errors"
	"math/big"

	"ferratica/ast"
)

// The limit of a quotient whose numerator and denominator vanish to a high order at the point, from their
// leading terms.
//
// With f = a*h^m*(1 + O(h)) and g = b*h^n*(1 + O(h)), h = x - point and a, b not 0, f/g is
// (a/b)*h^(m-n)*(1 + O(h)). L'Hopital's rule needs min(m, n) steps for that, and each derivative is larger
// than the last: the four steps of (sin(tan(x))-tan(sin(x)))/x^4 take seconds, and the seven for x^7 longer
// than anyone waits. The two expansions take milliseconds, by the power series of series_taylor.go.
//
// Only n has to be searched for. When f has no term up to h^n the limit is 0, whether f is 0 or not. When g
// has none up to the bound, nothing is claimed: g may be 0, and an empty expansion does not prove it.

const (
	// limitLeadingFrom is the order from which the quotient is taken here. Below it L'Hopital's rule is
	// fast, and keeps the form and the steps of its answers.
	limitLeadingFrom = 4
	// limitLeadingBound is the last order at which a term of the denominator is searched for.
	limitLeadingBound = 24
)

// limitByLeadingTerms is the limit of num/den at a real point, from the side dir or from both for "". It
// gives 0, a rational number, an infinity or limitDoesNotExist for sides with different infinities, whose
// texts are the same by any route. ok is false when it does not decide.
func limitByLeadingTerms(num, den ast.Expr, variable string, point ast.Expr, dir string) (out string, ok bool) {
	if point == nil || containsVariable(point, variable) || containsComplexLiteralOrI(point) ||
		!analyticFunctionsOnly(num, variable) || !analyticFunctionsOnly(den, variable) {
		return "", false
	}
	for work := limitLeadingFrom - 1; ; work = min(2*work+2, limitLeadingBound) {
		// The ramification 1 allows whole powers only, and has the engine check that each root and
		// logarithm is the principal one on both sides (series_fractional.go).
		t := &tsEngine{g: newSpGens(), variable: variable, work: work, ramification: 1}
		at, err := spFromAST(point, t.g, true)
		if err != nil {
			return "", false
		}
		t.point = t.reduce(at)
		x := t.trim(&tsSeries{c: []*spPoly{t.point, spConst(big.NewRat(1, 1))}, prec: tsUnbounded})
		g, err := t.eval(den, map[string]*tsSeries{variable: x})
		wider := errors.Is(err, errSeriesWiden)
		if err != nil && !wider {
			return "", false
		}
		var f *tsSeries
		if !wider {
			f, err = t.eval(num, map[string]*tsSeries{variable: x})
			wider = errors.Is(err, errSeriesWiden)
			if err != nil && !wider {
				return "", false
			}
		}
		if t.nearCut || !wider && len(g.c) == 0 && g.prec == tsUnbounded { // the denominator is 0
			return "", false
		}
		if !wider {
			if work < limitLeadingFrom && (len(g.c) > 0 || len(f.c) > 0) {
				return "", false // a low order
			}
			if len(g.c) > 0 && (len(f.c) > 0 || f.prec >= g.val) {
				return t.limitOfLeading(f, g, dir)
			}
		}
		if work == limitLeadingBound {
			return "", false
		}
	}
}

// limitOfLeading is the limit of f/g for a series g with a term, and f with one or known through its order.
func (t *tsEngine) limitOfLeading(f, g *tsSeries, dir string) (string, bool) {
	b := t.reduce(g.c[0])
	if t.nonzero(b) != nil {
		return "", false
	}
	if len(f.c) == 0 || f.val > g.val {
		return "0", true
	}
	a := t.reduce(f.c[0])
	quotient, ok := rationalQuotient(a, b)
	switch {
	case !ok:
		return "", false
	case f.val == g.val:
		return quotient.RatString(), true
	case t.nonzero(a) != nil:
		return "", false
	}
	sign := quotient.Sign()
	if (g.val-f.val)%2 != 0 {
		switch dir {
		case "":
			return limitDoesNotExist, true
		case "-":
			sign = -sign
		}
	}
	if sign < 0 {
		return limitNegativeInfinity, true
	}
	return limitPositiveInfinity, true
}

// rationalQuotient is q with a = q*b, when there is a rational number q.
func rationalQuotient(a, b *spPoly) (*big.Rat, bool) {
	if a.isZero() {
		return new(big.Rat), true
	}
	for key, c := range b.terms {
		d := a.terms[key]
		if d == nil {
			return nil, false
		}
		q := new(big.Rat).Quo(new(big.Rat).SetFrac(d, a.den), new(big.Rat).SetFrac(c, b.den))
		return q, a.add(spScaled(b, q), -1).isZero()
	}
	return nil, false
}
