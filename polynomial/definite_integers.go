package polynomial

import (
	"math/big"
	"sort"
)

// Symbols that stand for an integer, in the normal form of definite_form.go. With an integer n,
//
//   - sin(w + n*pi) = (-1)^n*sin(w), and so on for the other functions with the period 2*pi or pi;
//   - exp(w + i*pi*n) = (-1)^n*exp(w), which is (-1)^n = exp(n*log(-1)) for w = 0;
//   - (-1)^(2*n) = 1 and (-1)^(n^k) = (-1)^n for k >= 1.
//
// The sign (-1)^M of an integer monomial M is an atom, the call dfParityName(M). A sign (-1)^(m + n)
// is the product of the atoms of its terms, and M holds each symbol once, so that equal signs are
// written alike.

const dfParityName = "(-1)^"

func (v *dfEnv) knowInteger(name string) {
	if v.integerNames == nil {
		v.integerNames = map[string]bool{}
	}
	v.integerNames[name] = true
}

// knowAssumedIntegers loads the symbols that the user has assumed to be integers. What else is assumed
// about them comes with the facts (dfEnv.knowAssumptions).
func (v *dfEnv) knowAssumedIntegers() {
	for _, name := range assumedSymbols() {
		if snapshotSymbolAssumptions(name).Integer {
			v.knowInteger(name)
		}
	}
}

// definiteHoldsInteger reports whether a symbol that the user has assumed to be an integer stands in
// one of the texts.
func definiteHoldsInteger(texts ...string) bool {
	v := newDfEnv()
	v.knowAssumedIntegers()
	if len(v.integerNames) == 0 {
		return false
	}
	names := map[string]bool{}
	for _, text := range texts {
		if e, err := parseStandaloneExpr(text); err == nil {
			collectSymbolNames(e, names)
		}
	}
	for name := range v.integerNames {
		if names[name] {
			return true
		}
	}
	return false
}

// isIntegerProduct reports whether the factors multiply to an integer: positive powers of integer
// symbols.
func (v *dfEnv) isIntegerProduct(fs []dfFactor) bool {
	for _, f := range fs {
		if f.a.kind != dfSymbol || !v.integerNames[f.a.name] || !f.e.IsInt() || f.e.Sign() < 0 {
			return false
		}
	}
	return true
}

// isIntegerForm reports whether u is a polynomial in integer symbols with integer coefficients.
func (v *dfEnv) isIntegerForm(u *dfForm) bool {
	for _, t := range u.terms {
		if !t.c.IsInt() || !v.isIntegerProduct(t.f) {
			return false
		}
	}
	return true
}

// parity is (-1)^u for an integer form u.
func (v *dfEnv) parity(u *dfForm) *dfForm {
	odd := map[string]*dfAtom{} // the monomials with an odd coefficient, by key
	sign := int64(1)
	for _, t := range u.terms {
		if t.c.Num().Bit(0) == 0 {
			continue
		}
		if len(t.f) == 0 {
			sign = -sign
			continue
		}
		m := dfTerm{c: big.NewRat(1, 1)}
		for _, f := range t.f {
			m.f = append(m.f, dfFactor{f.a, dfOneRat})
		}
		a := newDfAtom(dfCall, dfParityName, nil, dfTermForm(m))
		if odd[a.key] != nil { // n^2 + n is even
			delete(odd, a.key)
		} else {
			odd[a.key] = a
		}
	}
	out := dfTerm{c: big.NewRat(sign, 1)}
	for _, a := range odd {
		out.f = append(out.f, dfFactor{a, dfOneRat})
	}
	sort.Slice(out.f, func(i, j int) bool { return out.f[i].a.key < out.f[j].a.key })
	return dfTermForm(out)
}

// dfParityExponent reduces the exponent of a sign, whose square is 1, to 0 <= e < 2.
func dfParityExponent(e *big.Rat) *big.Rat { return dfModulo(e, 2) }

func dfModulo(e *big.Rat, m int64) *big.Rat {
	q := new(big.Rat).Quo(e, big.NewRat(m, 1))
	whole := new(big.Int).Div(q.Num(), q.Denom())
	return new(big.Rat).Sub(e, new(big.Rat).SetInt(whole.Mul(whole, big.NewInt(m))))
}

// takeWholeTurns takes the integer multiples of pi*unit with an integer symbol out of u, as they stand
// in the argument of a function f with f(w + turn*pi*unit) = f(w), turn 1 or 2, and with f(w +
// pi*unit) = -f(w) for turn 2: f(u) = parity*f(rest). Other rational multiples are reduced modulo the
// period to -turn/2 < c <= turn/2. ok is false when there is nothing to change.
func (v *dfEnv) takeWholeTurns(u, unit *dfForm, turn int64) (rest, parity *dfForm, ok bool) {
	if len(v.integerNames) == 0 {
		return nil, nil, false
	}
	pi := v.mul2(unit, dfPiForm).terms[0]
	parity = dfOneForm
	sum := v.newSum()
	for _, t := range u.terms {
		var others []dfFactor
		matched := 0
		for _, f := range t.f {
			found := false
			for _, p := range pi.f {
				found = found || p.a.key == f.a.key && p.e.Cmp(f.e) == 0
			}
			if found {
				matched++
			} else {
				others = append(others, f)
			}
		}
		if matched != len(pi.f) || len(others) == 0 || !v.isIntegerProduct(others) {
			sum.add(t, dfOneRat)
			continue
		}
		c := dfModulo(t.c, turn)
		if new(big.Rat).Add(c, c).Cmp(big.NewRat(turn, 1)) > 0 {
			c.Sub(c, big.NewRat(turn, 1))
		}
		if turn == 2 && c.Cmp(dfOneRat) == 0 {
			ok = true
			parity = v.mul2(parity, v.parity(dfTermForm(dfTerm{c: big.NewRat(1, 1), f: others})))
			continue
		}
		ok = ok || c.Cmp(t.c) != 0
		if c.Sign() != 0 {
			sum.add(dfTerm{c: c, f: t.f}, dfOneRat)
		}
	}
	return sum.form(), parity, ok
}

// dfSplitParity takes the signs out of the factors of a term: the exponent of -1, nil for none.
func dfSplitParity(fs []dfFactor) (rest []dfFactor, exponent *dfForm) {
	for _, f := range fs {
		if f.a.kind == dfCall && f.a.name == dfParityName && f.e.Cmp(dfOneRat) == 0 {
			if exponent == nil {
				exponent = &dfForm{}
			}
			exponent.terms = append(exponent.terms, f.a.args[0].terms...)
			continue
		}
		rest = append(rest, f)
	}
	return rest, exponent
}

// dfWithoutParity drops the signs from a product, for its absolute value.
func dfWithoutParity(u *dfForm) *dfForm {
	if len(u.terms) != 1 {
		return u
	}
	rest, exponent := dfSplitParity(u.terms[0].f)
	if exponent == nil {
		return u
	}
	return dfTermForm(dfTerm{c: u.terms[0].c, f: rest})
}
